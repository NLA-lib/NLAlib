"""Extract the consecutive panel operations, with their split expressions, from pinned DGETRF2."""
import argparse
import hashlib
from pathlib import Path

from fparser.common.sourceinfo import FortranFormat
from fparser.two.parser import ParserFactory
from fparser.two.utils import walk

from import_fortran import Frontend, SingleFileReader, Statement, block, emit, kind, wrap_terms

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "fixtures" / "dgetrf2.f"
OUTPUT = HERE.parents[1] / "NLAlibTools" / "Fortran" / "Dgetrf2Fragment.lean"
DIGEST = "b3431df86dc051eeef0b3fe753709eb5f5ff1747016173ce883b3923200c98a4"


def extract():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != DIGEST:
        raise ValueError("DGETRF2 differs from pinned Reference-LAPACK source")
    reader = SingleFileReader(data.decode(), ignore_comments=True)
    reader.set_format(FortranFormat(False, False))
    tree = ParserFactory().create(std="f2008")(reader)
    front = Frontend(SOURCE)
    for node in walk(tree):
        if kind(node) in {"Type_Declaration_Stmt", "Parameter_Stmt"}:
            front.spec(node, {"M", "N", "A", "LDA", "IPIV", "INFO"})
    if front.decls["ONE"].value.lean != '.real "1.0D+0"':
        raise ValueError("expected double precision parameter ONE")
    pairs = []
    for parent in walk(tree):
        children = getattr(parent, "content", []) or []
        for first, second in zip(children, children[1:]):
            if (kind(first), kind(second)) == ("Call_Stmt", "Call_Stmt"):
                if (str(first.items[0]), str(second.items[0])) == ("DTRSM", "DGEMM"):
                    pairs.append((children, first, second))
    (children, first, second), = pairs
    split = [node for node in children[:children.index(first)]
             if kind(node) == "Assignment_Stmt" and str(node.items[0]) in {"N1", "N2"}]
    if [str(node.items[0]) for node in split] != ["N1", "N2"]:
        raise ValueError("missing recursive split")
    split_code = block([front.statement(node) for node in split])
    calls = []
    for node in [first, second]:
        front.locate(node)
        name, actuals = node.items
        calls.append(Statement("invoke", (str(name), [front.expression(n) for n in actuals.items])))
    return split_code, block(calls), (first.item.span[0], second.item.span[1])


def render():
    split, calls, lines = extract()
    header = '''/-
Copyright (c) 2026 NLAlib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: NLAlib contributors
-/
module

public import NLAlibTools.Fortran.Basic

/-!
# Recursive DGETRF2 panel fragment from Reference-LAPACK

The generator selects sibling call statements in the pinned DGETRF2 recursive branch.
The split precedes its first recursive factorization and row swaps. The two BLAS calls follow
those operations and precede the second recursive factorization.

## Main definitions

* `split` contains the two dimension assignments.
* `calls` contains the adjacent triangular solve and trailing update.
-/

@[expose] public section

namespace NLAlib.Fortran.Dgetrf2Panel
'''
    return (header + '\n/-- Imported split dimensions of the recursive case. -/\ndef split : Code :=\n'
            + wrap_terms(emit(split, 2))
            + f'\n\n/-- Imported calls on source lines {lines[0]} through {lines[1]}. -/\ndef calls : Code :=\n'
            + wrap_terms(emit(calls, 2)) + '\n\nend NLAlib.Fortran.Dgetrf2Panel\n')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    generated = render()
    if args.check:
        if OUTPUT.read_text() != generated:
            parser.error(f"stale {OUTPUT.name}")
    else:
        OUTPUT.write_text(generated)
