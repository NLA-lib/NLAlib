"""Import the fixed-form pilot subset into NLAlib.Fortran.Procedure using fparser2."""

import argparse
from contextlib import ExitStack
from dataclasses import dataclass, replace
from decimal import Decimal, InvalidOperation
import hashlib
import importlib.metadata
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

from fparser.common.readfortran import FortranStringReader
from fparser.common.sourceinfo import FortranFormat
from fparser.two.parser import ParserFactory
from fparser.two.utils import FortranSyntaxError


class Unsupported(ValueError):
    pass


def kind(node):
    return type(node).__name__


def quote(value):
    return json.dumps(value, ensure_ascii=False)


def listing(items):
    return "[" + ", ".join(items) + "]"


def items(node):
    return node.items if node is not None else ()


TYPES = {
    "INTEGER": "integer", "LOGICAL": "logical",
    "DOUBLE PRECISION": "double", "CHARACTER": "character",
}
# A "view" is an array element passed by sequence association; double* is a whole matrix.
SUBROUTINES = {
    "DLASWP": ("integer", "double*", "integer", "integer", "integer", "integer*", "integer"),
    "DSWAP": ("integer", "view", "integer", "view", "integer"),
    "DSCAL": ("integer", "double", "view", "integer"),
    "DGER": ("integer", "integer", "double", "view", "integer", "view", "integer", "view", "integer"),
    "XERBLA": ("character", "integer"),
    "DTRSM": ("character", "character", "character", "character", "integer",
              "integer", "double", "double*", "integer", "double*", "integer"),
}
FUNCTIONS = {"LSAME": "logical", "DLAMCH": "double", "IDAMAX": "integer"}
INTRINSICS = {"MAX", "MIN", "ABS"}
MODIFIED_ACTUALS = {"DLASWP": (1,), "DSWAP": (1, 3), "DSCAL": (2,), "DGER": (7,), "DTRSM": (9,)}
RESERVED = set(SUBROUTINES) | FUNCTIONS.keys() | INTRINSICS
MAX_INTEGER = 2**31 - 1
MIN_DOUBLE = Decimal.from_float(float.fromhex("0x0.0000000000001p-1022"))
MAX_DOUBLE = Decimal.from_float(sys.float_info.max)
VERSION = "3"
PIN = "6ec7f2bc4ecf4c4a93496aa2fa519575bc0e39ca"
DGETRS_SHA = "171e13264833ac7ce9007015cb721eaba71d78400af45dd59db72635a5762318"
DGETF2_SHA = "001a765b2a8aca7baf5238da7fc59885413eef5c35695d5ddcaff5602a0b7e3f"
DLASWP_SHA = "8f50f034f7c1c075db12dcb277e743fdd4938d788fde864a1adcca70fedbc102"
DTRTRS_SHA = "b7a90b92b6f03fad832a8481cdce34713f368f5972f13d5f0f7f7c8b37101a45"


@dataclass(frozen=True)
class Expr:
    lean: str
    ty: str
    names: frozenset = frozenset()
    char_length: int | None = None
    base: str | None = None
    indices: tuple = ()


@dataclass
class Decl:
    name: str
    ty: str
    shape: tuple
    intent: str | None
    value: Expr | None = None


@dataclass
class Statement:
    """A checked statement and data needed to infer its external memory access."""

    tag: str
    operands: tuple = ()
    reads: frozenset = frozenset()
    writes: frozenset = frozenset()
    span: tuple | None = None


def block(stmts):
    return Statement("block", tuple(stmts))


def app(name, args, ty):
    return Expr(f".app {quote(name)} {listing(x.lean for x in args)}", ty,
                frozenset().union(*(x.names for x in args)))


def term(expr):
    return "(" + expr.lean + ")"


def emit(stmt, indent=0):
    """Render in continuation order, retaining the last statement at each level."""
    pad = " " * indent
    tag, args = stmt.tag, stmt.operands
    if tag == "block":
        if not args:
            return pad + ".skip"
        tails = [emit(s, indent + 2).lstrip() for s in args]
        return pad + (".seq (" + (")\n" + pad + "  (.seq (").join(tails[:-1])
                      + ")\n" + pad + "  (" + tails[-1] + ")" * (len(tails) - 1)
                      if len(tails) > 1 else tails[0])
    if tag == "branch":
        cond, yes, no = args
        return (pad + ".branch " + term(cond) + "\n" + pad + "  ("
                + emit(yes, indent + 2).lstrip() + ")\n" + pad + "  ("
                + emit(no, indent + 2).lstrip() + ")")
    if tag == "count":
        name, end, body = args
        return (pad + ".count " + quote(name) + " " + term(end) + "\n"
                + pad + "  (" + emit(body, indent + 2).lstrip() + ")")
    if tag == "range":
        name, first, last, step, body = args
        return (pad + ".range " + quote(name) + " " + " ".join(term(e) for e in (first, last, step))
                + "\n" + pad + "  (" + emit(body, indent + 2).lstrip() + ")")
    if tag == "assign":
        return pad + ".assign " + quote(args[0]) + " " + term(args[1])
    if tag == "store":
        name, indices, value = args
        return pad + ".store " + quote(name) + " " + listing(x.lean for x in indices) + " " + term(value)
    if tag == "invoke":
        return pad + ".invoke " + quote(args[0]) + " " + listing(x.lean for x in args[1])
    return pad + "." + tag


def accesses(tree):
    """Conservative definite initialization, including outputs on early returns."""
    written, needs_input, exits = set(), set(), []
    def visit(stmt, available):
        needs_input.update(stmt.reads - available)
        written.update(stmt.writes)
        after = available | stmt.writes
        if stmt.tag == "ret":
            exits.append(after)
            return None
        if stmt.tag == "block":
            for child in stmt.operands:
                if after is None:
                    break
                after = visit(child, after)
        elif stmt.tag == "branch":
            paths = [visit(s, after) for s in stmt.operands[1:]]
            fall = [p for p in paths if p is not None]
            return set.intersection(*map(set, fall)) if fall else None
        elif stmt.tag in {"count", "range"}:
            visit(stmt.operands[-1], after)
        return after
    exit_state = visit(tree, set())
    if exit_state is not None:
        exits.append(exit_state)
    definite = set.intersection(*map(set, exits))
    return written, needs_input, definite


class Frontend:
    def __init__(self, path):
        self.path = path
        self.span = (1, 1)
        self.decls = {}
        self.externals = set()
        self.intrinsics = set()
        self.used = set()
        self.source_map = []
        self.indices = set()
        self.declaration_spans = {}
        self.writes = {}

    def require(self, ok, reason):
        if not ok:
            raise Unsupported(f"{self.path}:{self.span[0]}-{self.span[1]}: {reason}")

    def locate(self, node):
        if getattr(node, "item", None) is not None:
            self.span = node.item.span
            self.source_map.append({"node": kind(node), "lines": list(self.span)})

    def expression(self, node):
        k, args = kind(node), items(node) if hasattr(node, "items") else ()
        if k == "Name":
            name = str(node).upper()
            self.require(name in self.decls, f"unknown variable {name}")
            d = self.decls[name]
            return Expr(".var " + quote(name), d.ty + ("*" if d.shape else ""), frozenset({name}),
                        1 if d.ty == "character" else None, name if d.shape else None)
        if k in {"Int_Literal_Constant", "Real_Literal_Constant", "Char_Literal_Constant"}:
            token, selector = args
            self.require(selector is None, "literal kind selectors are unsupported")
            if k == "Int_Literal_Constant":
                value = int(token)
                self.require(value <= MAX_INTEGER, "literal exceeds supported signed INTEGER range")
                return Expr(f".int {value}", "integer")
            if k == "Real_Literal_Constant":
                self.require("D" in token.upper(), "expected a double-precision literal with D exponent")
                try:
                    value = Decimal(token.upper().replace("D", "E")).copy_abs()
                except InvalidOperation:
                    self.require(False, "invalid double-precision literal exponent")
                self.require(value.is_zero() or MIN_DOUBLE <= value <= MAX_DOUBLE,
                             "literal is outside the supported binary64 magnitude range")
                return Expr(".real " + quote(token.upper()), "double")
            val = token[1:-1].replace(token[0] * 2, token[0])
            self.require(all(" " <= c <= "~" for c in val), "unsupported nonprintable character")
            return Expr(".chr " + quote(val), "character", char_length=len(val))
        if k == "Parenthesis":
            e = self.expression(args[1])
            # Parentheses make a value expression, not a definable BLAS actual.
            return replace(e, base=None, indices=())
        if k in {"Structure_Constructor", "Intrinsic_Function_Reference", "Part_Ref", "Function_Reference"}:
            name = str(args[0]).upper()
            es = [self.expression(n) for n in items(args[1])]
            types = [e.ty for e in es]
            if name == "LSAME" and name in self.externals:
                self.require(types == ["character", "character"] and all(e.char_length for e in es),
                             "LSAME requires two nonempty character values")
                self.used.add(name)
                return app(name, es, "logical")
            if name == "IDAMAX" and name in self.externals:
                self.require(types == ["integer", "double", "integer"] and es[1].indices,
                             "IDAMAX expects a count, a double array element and an increment")
                self.used.add(name)
                return app(name, es, "integer")
            if name == "DLAMCH" and name in self.externals:
                self.require(types == ["character"] and es[0].char_length, "DLAMCH expects a nonempty flag")
                self.used.add(name)
                return app(name, es, "double")
            if name == "ABS" and name not in self.decls and name not in self.externals:
                self.require(types == ["double"], "ABS expects one double")
                self.used.add(name)
                return app(name, es, "double")
            if name in {"MAX", "MIN"} and name not in self.decls and name not in self.externals:
                self.require(types == ["integer", "integer"], f"{name} expects two integers")
                self.used.add(name)
                return app(name, es, "integer")
            d = self.decls.get(name)
            self.require(d and d.shape and types == ["integer"] * len(d.shape),
                         f"unsupported function or invalid array reference {name}")
            index = app(name, es, d.ty)
            return Expr(index.lean, index.ty, index.names | {name}, base=name, indices=tuple(es))
        if k in {"Level_2_Unary_Expr", "And_Operand"} and len(args) == 2:
            op, raw = args
            e = self.expression(raw)
            self.require((op, e.ty) in {("-", "integer"), ("-", "double"), (".NOT.", "logical")},
                         f"unsupported unary operation {op} on {e.ty}")
            if op == "-" and kind(raw) == "Int_Literal_Constant":
                return Expr(f".int (-{int(raw.items[0])})", "integer")
            return app(op, [e], e.ty)
        if k in {"Equiv_Operand", "Or_Operand", "Level_4_Expr", "Level_2_Expr", "Add_Operand"} and len(args) == 3:
            left, op, right = args
            a, b = self.expression(left), self.expression(right)
            if a.ty == b.ty and ((op in {"+", "-", "*", "/"} and a.ty == "integer") or (op == "/" and a.ty == "double")):
                return app(op, [a, b], a.ty)
            allowed = {".GT.": {"integer"}, ".AND.": {"logical"}, ".OR.": {"logical"}, ".GE.": {"integer", "double"}, ".EQ.": {"integer", "double"},
                       ".NE.": {"integer", "double"}, ".LT.": {"integer", "double"}}
            self.require(a.ty == b.ty and a.ty in allowed.get(op, set()),
                         f"unsupported binary operation {a.ty} {op} {b.ty}")
            return app(op, [a, b], "logical")
        self.require(False, f"unsupported expression {k}: {node}")

    def spec(self, node, args):
        self.locate(node)
        k = kind(node)
        if k in {"Implicit_Part", "Specification_Part"}:
            for child in node.content:
                self.spec(child, args)
            return
        if k == "Implicit_Stmt" and str(node).upper() == "IMPLICIT NONE":
            return
        if k == "Type_Declaration_Stmt":
            spec, attrs, entities = node.items
            self.require(str(spec).upper() in TYPES, f"unsupported type {spec}")
            intent = None
            if attrs:
                self.require(len(attrs.items) == 1 and kind(attrs.items[0]) == "Intent_Attr_Spec",
                             f"unsupported attributes {attrs}")
                intent = {"IN": "input", "OUT": "output", "INOUT": "inout"}[str(attrs.items[0].items[1])]
            for entity in entities.items:
                raw, arr, length, init = entity.items
                name = str(raw).upper()
                self.require(name not in self.decls and length is None and init is None,
                             f"duplicate or unsupported declaration {entity}")
                self.require(not intent or name in args, "INTENT requires a dummy argument")
                shape = ()
                if arr:
                    self.require(kind(arr) == "Assumed_Size_Spec", "expected an assumed-size array")
                    dims, lower = arr.items
                    self.require(lower is None and name in args, f"unsupported array shape {arr}")
                    if dims is None:
                        self.require(str(spec).upper() == "INTEGER", "expected INTEGER assumed-size vector")
                        shape = ("*",)
                    else:
                        self.require(len(dims.items) == 1, f"unsupported array shape {arr}")
                        lo, hi = dims.items[0].items
                        self.require(lo is None and kind(hi) == "Name" and str(spec).upper() == "DOUBLE PRECISION",
                                     f"unsupported array {entity}")
                        shape = (str(hi).upper(), "*")
                self.decls[name] = Decl(name, TYPES[str(spec).upper()], shape, intent)
                self.declaration_spans[name] = self.span
            return
        if k in {"External_Stmt", "Intrinsic_Stmt"}:
            names = {str(n).upper() for n in node.items[1].items}
            allowed = set(SUBROUTINES) | FUNCTIONS.keys() if k == "External_Stmt" else INTRINSICS
            self.require(names <= allowed, f"unbound {k}: {', '.join(sorted(names - allowed))}")
            (self.externals if k == "External_Stmt" else self.intrinsics).update(names)
            return
        if k == "Parameter_Stmt":
            for definition in node.items[1].items:
                raw, val = definition.items
                name = str(raw).upper()
                e = self.expression(val)
                d = self.decls.get(name)
                self.require(d and not d.value and not d.shape and d.ty == e.ty and not e.names
                             and name not in args, f"unsupported PARAMETER {name}")
                self.require(e.ty != "character" or e.char_length == 1, "CHARACTER parameter requires length one")
                self.require(e.lean.startswith((".chr ", ".int ", ".real ")), "PARAMETER needs a literal")
                d.value = e
            return
        self.require(False, f"unsupported specification {k}")

    def statement(self, node):
        self.locate(node)
        first = self.span[0]
        if hasattr(node, "content") and node.content:
            first = node.content[0].item.span[0]
        stmt = self.statement_at(node)
        if stmt.span is None:
            stmt.span = (first, self.span[1])
        return stmt

    def statement_at(self, node):
        k = kind(node)
        if k == "Return_Stmt":
            self.require(node.items == (None,), "alternate RETURN is unsupported")
            return Statement("ret")
        if k == "Continue_Stmt":
            return Statement("skip")
        if k == "Assignment_Stmt":
            target, _, raw = node.items
            name, expr = str(target).upper(), self.expression(raw)
            if kind(target) == "Part_Ref":
                dst = self.expression(target)
                self.require(dst.base is not None and dst.indices and dst.ty == expr.ty,
                             f"invalid indexed assignment {target}")
                self.writes.setdefault(dst.base, self.span)
                # A partial write preserves the rest of the array even on early exit.
                return Statement("store", (dst.base, dst.indices, expr), dst.names | expr.names,
                                 frozenset({dst.base}))
            d = self.decls.get(name)
            self.require(d and not d.value and not d.shape and d.ty == expr.ty and name not in self.indices,
                         f"invalid scalar assignment {target} = {raw}")
            self.require(d.ty != "character" or expr.char_length == 1, "CHARACTER assignment requires length one")
            self.writes.setdefault(name, self.span)
            return Statement("assign", (name, expr), expr.names, frozenset({name}))
        if k == "Call_Stmt":
            name, actual = node.items
            name = str(name).upper()
            self.require(name in SUBROUTINES and name != self.procedure_name, f"unbound external call {name}")
            es = tuple(self.expression(n) for n in items(actual))
            sig = SUBROUTINES[name]
            self.require(len(es) == len(sig) and all(
                (e.ty == "double" and e.indices) if t == "view" else
                (e.ty == t and e.base is not None) if t.endswith("*") else e.ty == t
                for e, t in zip(es, sig)), f"signature mismatch calling {name}")
            self.used.add(name)
            outputs = frozenset(es[j].base for j in MODIFIED_ACTUALS.get(name, ()))
            for out in outputs:
                self.writes.setdefault(out, self.span)
            if name == "DTRSM":
                self.require(es[7].names != es[9].names, "DTRSM matrix arguments must have separate storage")
                self.require(all(e.char_length for e in es[:4]), "DTRSM flags must be nonempty")
            return Statement("invoke", (name, es), frozenset().union(*(e.names for e in es)), outputs)
        if k == "If_Stmt":
            c, action = node.items
            test = self.expression(c)
            self.require(test.ty == "logical", "IF expects LOGICAL")
            return Statement("branch", (test, self.statement(action), Statement("skip")), test.names)
        if k == "If_Construct":
            groups, body = [], []
            for child in node.content:
                ck = kind(child)
                if ck in {"If_Then_Stmt", "Else_If_Stmt", "Else_Stmt", "End_If_Stmt"}:
                    self.locate(child)
                    if ck == "End_If_Stmt":
                        break
                    body = []
                    cond = None if ck == "Else_Stmt" else self.expression(child.items[0])
                    self.require(cond is None or cond.ty == "logical", "IF expects LOGICAL")
                    groups.append((cond, body, self.span))
                else:
                    body.append(self.statement(child))
            tail = Statement("skip")
            for cond, group, span in reversed(groups):
                tail = (Statement("branch", (cond, block(group), tail), cond.names, span=span)
                        if cond else block(group))
            return tail
        if k in {"Block_Label_Do_Construct", "Block_Nonlabel_Do_Construct"}:
            start, *children, end = node.content
            self.locate(start)
            control = start.items[-1]
            self.require(control and control.items[0] is None and control.items[1]
                         and control.items[3] is None, "expected counted DO")
            raw_name, bounds = control.items[1]
            name = str(raw_name).upper()
            self.require(len(bounds) in {2, 3}, "expected two or three DO parameters")
            first, last = (self.expression(e) for e in bounds[:2])
            step = self.expression(bounds[2]) if len(bounds) == 3 else Expr(".int 1", "integer")
            self.require(all(e.ty == "integer" for e in (first, last, step)),
                         "DO parameters must be INTEGER")
            self.require(step.lean != ".int 0", "DO increment must be nonzero")
            d = self.decls.get(name)
            self.require(d and d.ty == "integer" and not d.value and not d.shape
                         and name not in self.indices, f"invalid DO counter {name}")
            self.require(kind(end) in {"Continue_Stmt", "End_Do_Stmt"}, "unsupported DO terminal")
            self.writes.setdefault(name, self.span)
            self.indices.add(name)
            body = block(self.statement(s) for s in children)
            self.indices.remove(name)
            self.locate(end)
            if first.lean == ".int 1" and step.lean == ".int 1":
                return Statement("count", (name, last, body), last.names, frozenset({name}))
            return Statement("range", (name, first, last, step, body),
                             first.names | last.names | step.names, frozenset({name}))
        self.require(False, f"unsupported statement {k}")

    def translate(self, tree):
        self.require(len(tree.content) == 1 and kind(tree.content[0]) == "Subroutine_Subprogram",
                     "expected exactly one SUBROUTINE")
        start, *parts, end = tree.content[0].content
        self.locate(start)
        prefix, subname, dummies, binding = start.items
        self.require(not prefix and not binding, "subroutine prefixes and BIND are unsupported")
        name = str(subname).upper()
        self.require(all(kind(a) == "Name" for a in items(dummies)), "alternate return argument")
        args = [str(n).upper() for n in items(dummies)]
        self.require(len(set(args)) == len(args), "duplicate dummy argument")
        execs = []
        for part in parts:
            if kind(part) == "Specification_Part":
                self.spec(part, args)
            elif kind(part) == "Execution_Part":
                execs = part.content
            else:
                self.require(False, f"unsupported subprogram component {kind(part)}")
        self.require(set(args) <= self.decls.keys(), "all arguments need explicit declarations")
        for ext in self.externals:
            self.require(ext not in args, f"procedure-valued argument {ext}")
            typ = self.decls.pop(ext, None)
            self.require((ext in FUNCTIONS and typ and typ.ty == FUNCTIONS[ext] and not typ.shape and not typ.value)
                         or (ext in SUBROUTINES and typ is None), f"invalid external declaration {ext}")
        self.procedure_name = name
        self.require(name not in RESERVED or name == "DLASWP", f"procedure name {name} shadows a pilot binding")
        for n in self.decls:
            self.span = self.declaration_spans[n]
            self.require(n != name and n not in RESERVED, f"declaration shadows procedure or binding {n}")
        for d in self.decls.values():
            if len(d.shape) == 2:
                ld = self.decls.get(d.shape[0])
                self.require(ld and ld.name in args and ld.ty == "integer" and not ld.shape,
                             f"{d.name} needs a scalar integer leading dimension argument")
        body = block(self.statement(s) for s in execs)
        self.locate(end)
        self.require(end.items[1] is None or str(end.items[1]).upper() == name, "mismatched END name")
        _, incoming, definite = accesses(body)
        written = set(self.writes)
        for d in self.decls.values():
            if len(d.shape) == 2:
                ld = self.decls[d.shape[0]]
                self.span = self.writes.get(ld.name, self.declaration_spans[ld.name])
                self.require(ld.name not in written and ld.intent in {None, "input"},
                             f"leading dimension {ld.name} must remain an input")
        incoming.update(d.shape[0] for d in self.decls.values() if len(d.shape) == 2)
        uninitialized = {n for n in incoming - set(args) if not self.decls[n].value}
        self.require(not uninitialized, "read of uninitialized local(s): " + ", ".join(sorted(uninitialized)))
        for n in args:
            d = self.decls[n]
            self.span = self.writes.get(n, self.declaration_spans[n])
            if d.intent == "input":
                self.require(n not in written, f"write to INTENT(IN) {n}")
            if d.intent == "output":
                self.require(n not in incoming and n in definite, f"uninitialized INTENT(OUT) {n}")
            if not d.intent:
                d.intent = ("input" if n not in written else "inout"
                            if n in incoming or n not in definite else "output")
        ordered = [self.decls[n] for n in args] + [d for d in self.decls.values() if d.name not in args]
        return name, args, ordered, body


class SingleFileReader(FortranStringReader):
    def next(self, ignore_comments=None):
        # Leave INCLUDE in the stream for the unsupported-statement diagnostic.
        # The default fparser reader otherwise opens and inlines it before parsing.
        return self._next(self._ignore_comments if ignore_comments is None else ignore_comments)


def parse_source(source, path):
    lines = []
    source_lines = set()
    continuation_count = 0
    for i, line in enumerate(source.splitlines(), 1):
        def reject(reason):
            raise Unsupported(f"{path}:{i}: {reason}")
        if re.match(r"\s*(?:#|!(?:\$|DIR\$|DEC\$|F2PY))|[Cc*](?:\$|DIR\$|DEC\$|F2PY)", line, re.I):
            reject("compiler directives and preprocessing are unsupported")
        if line[:1] in {"C", "c", "*", "!"} or not line.strip():
            lines.append("")
            continue
        if "\t" in line or not re.fullmatch(r"[ 0-9]*", line[:5]):
            reject("invalid fixed-form label field or tab")
        if line[72:].strip():
            reject("nonblank source past fixed-form column 72")
        # Literal continuation and padding differ across compilers. Keep complete
        # quoted tokens on one physical line in this pilot's dialect.
        if not re.fullmatch(r"""(?:[^'"!]|'(?:[^']|'')*'|"(?:[^"]|"")*")*(?:!.*)?""", line[6:]):
            reject("unterminated or continued character literal")
        literal_pattern = r"'(?:[^']|'')*'" + "|" + r'"(?:[^"]|"")*"'
        tokens = re.sub(literal_pattern, "s", line[6:]).split("!", 1)[0]
        if ";" in tokens:
            reject("multiple statements on one physical line are unsupported")
        if tokens.strip():
            if line[5:6] in {"", " ", "0"}:
                continuation_count = 0
            else:
                continuation_count += 1
                if continuation_count > 255:
                    reject("more than 255 fixed-form continuation lines")
            source_lines.add(i)
        lines.append(line)
    reader = SingleFileReader("\n".join(lines) + "\n", ignore_comments=True)
    reader.set_format(FortranFormat(False, False))
    try:
        tree = ParserFactory().create(std="f2008")(reader)
    except FortranSyntaxError as exc:
        raise Unsupported(f"{path}: {exc}") from exc
    front = Frontend(path)
    procedure = front.translate(tree)
    # fparser can recover from a malformed labeled DO by omitting the entire
    # construct. Require coverage by individual grammar statements, never the
    # broad span of an enclosing subroutine or conditional block.
    covered = set()
    for entry in front.source_map:
        first, last = entry["lines"]
        covered.update(range(first, last + 1))
    missing = source_lines - covered
    if missing:
        raise Unsupported(f"{path}:{min(missing)}: source line missing from parsed statements")
    return front, procedure


def source_map(stmt, path="body"):
    """Use the emitted binary Code tree's child names, including expanded ELSE IFs."""
    if stmt.span:
        yield {"code": path, "node": stmt.tag, "lines": list(stmt.span)}
    if stmt.tag == "block":
        for i, child in enumerate(stmt.operands):
            if i + 1 == len(stmt.operands):
                yield from source_map(child, path)
            else:
                yield from source_map(child, path + ".first")
                path += ".then"
    elif stmt.tag == "branch":
        yield from source_map(stmt.operands[1], path + ".yes")
        yield from source_map(stmt.operands[2], path + ".no")
    elif stmt.tag in {"count", "range"}:
        yield from source_map(stmt.operands[-1], path + ".body")


def wrap_terms(text):
    """Wrap at list commas outside string literals, preserving every token."""
    rows = []
    for line in text.splitlines():
        indent = len(line) - len(line.lstrip()) + 4
        while len(line) > 100:
            breaks = [m.end() for m in re.finditer(r'"(?:[^"\\]|\\.)*"|, ', line)
                      if m.group() == ", " and m.end() <= 100]
            if not breaks:
                break
            cut = breaks[-1]
            rows.append(line[:cut].rstrip())
            line = " " * indent + line[cut:]
        rows.append(line)
    return "\n".join(rows)


def lean_module(decl_name, proc):
    name, args, decls, body = proc
    # Lean imports can extend its keyword table. Quote caller-selected names
    # rather than trying to maintain a second copy of that table. Keep the
    # checked pilot and round-trip declarations stable for regeneration.
    ident = decl_name if decl_name in {"dtrtrs", "dgetf2", "reimported"} else f"«{decl_name}»"
    decl_terms = []
    for d in decls:
        fields = [f"name := {quote(d.name)}", "ty := ." + d.ty]
        if d.shape:
            fields.append("shape := " + listing(map(quote, d.shape)))
        if d.value:
            fields.append("value := some " + term(d.value))
        if d.intent:
            fields.append("access := ." + d.intent)
        decl_terms.append("{ " + ", ".join(fields) + " }")
    fields = ("  name := " + quote(name) + "\n  args := " + listing(map(quote, args))
              + "\n  vars := [\n    " + ",\n    ".join(decl_terms)
              + "]\n  body :=\n" + emit(body, 4))
    return f"""/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Generated {name} procedure

The fixed-form importer generated this syntax from the input source.

## Main results

* `{decl_name}` stores the parsed interface and executable statements.
-/

@[expose] public section

namespace NLAlib.Fortran

/-- Typed translation of the {name} subroutine in the pilot Fortran subset. -/
def {ident} : Procedure where
{wrap_terms(fields)}

end NLAlib.Fortran
"""


def write_outputs(outputs):
    """Prepare all files on their target filesystems before publishing any."""
    with ExitStack() as cleanup:
        prepared = []
        for path, contents in outputs:
            target = path.resolve()
            if target.exists() and not target.is_file():
                raise Unsupported(f"{target}: expected a regular output file")
            tempdir = Path(cleanup.enter_context(tempfile.TemporaryDirectory(dir=target.parent)))
            new = tempdir / "new"
            new.write_bytes(contents.encode("utf-8"))
            previous = None
            if target.exists():
                previous = tempdir / "previous"
                shutil.copy2(target, previous)
                shutil.copymode(previous, new)
            prepared.append((target, new, previous))
        installed = []
        try:
            for target, new, previous in prepared:
                new.replace(target)
                installed.append((target, previous))
        except OSError:
            for target, previous in reversed(installed):
                if previous is None:
                    target.unlink()
                else:
                    previous.replace(target)
            raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--decl", help="Lean declaration name (defaults to the lowercase Fortran name)")
    parser.add_argument("--manifest", type=Path)
    opt = parser.parse_args()
    try:
        paths = [p.resolve() for p in (opt.source, opt.lean, opt.manifest) if p]
        if len(paths) != len(set(paths)):
            raise Unsupported("source, Lean output and manifest must have distinct paths")
        raw = opt.source.read_bytes()
        front, proc = parse_source(raw.decode("ascii"), opt.source)
        decl = opt.decl or proc[0].lower()
        if not re.fullmatch(r"[a-z][A-Za-z0-9_]*", decl):
            raise Unsupported("expected a lower-camel-case Lean declaration identifier")
        digest = hashlib.sha256(raw).hexdigest()
        generated = lean_module(decl, proc)
        manifest = {
            "source": opt.source.name, "source_sha256": digest,
            "profile": ("fixed-form ASCII columns 1..72, default INTEGER/LOGICAL/CHARACTER and DOUBLE PRECISION, "
                        + ("signed counted DO" if any(e["node"] == "range" for e in source_map(proc[3]))
                           else "1-based DO with step 1") + ", explicit variable types"),
            "importer_version": VERSION, "parser": "fparser " + importlib.metadata.version("fparser"),
            "generated_declaration": "NLAlib.Fortran." + decl,
            "generated_sha256": hashlib.sha256(generated.encode()).hexdigest(),
            "dependencies": {n: ("Fortran intrinsic" if n in INTRINSICS else
                                 {"DLASWP": "LAPACK helper", "LSAME": "flag comparison", "XERBLA": "error handler",
                                  "DLAMCH": "machine parameter"}.get(n, "BLAS")) for n in sorted(front.used)},
            "source_statements": front.source_map, "code_map": list(source_map(proc[3])),
            "translation_status": "parsed by trusted fparser and AST adapter",
        }
        if digest in {DLASWP_SHA, DTRTRS_SHA, DGETF2_SHA, DGETRS_SHA}:
            manifest.update(upstream="Reference-LAPACK/lapack", release="v3.12.1",
                            commit=PIN, upstream_path=f"SRC/{proc[0].lower()}.f")
        outputs = [(opt.lean, generated)]
        if opt.manifest:
            outputs.append((opt.manifest, json.dumps(manifest, indent=2) + "\n"))
        write_outputs(outputs)
    except (Unsupported, UnicodeError, OSError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
