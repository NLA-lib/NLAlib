#!/usr/bin/env python3
"""Add presentation roles and source fingerprints to freshly extracted explorer data.

Run through explore_data.sh after building NLAlib. Hashes let the explorer safely use a
source checkout or a release archive, including a local preview of uncommitted doc edits.
Named bounds are supporting API by default; their constants.toml entry may explicitly set
explorer_role = "concept" when the definition itself is a headline mathematical concept.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
import subprocess
import tomllib


def operation_models(path, root, declarations):
    """Check that the preferred profiles and their dense whitelist match this extraction."""
    registry = tomllib.loads(path.read_text())
    profiles, dense = registry["profiles"], registry["dense"]
    if registry.get("schema_version", 1) >= 2:
        groups = registry.get("profile_groups")
        if not isinstance(groups, list) or not groups:
            raise ValueError("preferred Ops profiles need ordered display groups")
        ordered = []
        for group in groups:
            if (not isinstance(group, dict) or not isinstance(group.get("title"), str)
                    or not group["title"].strip() or not isinstance(group.get("profiles"), list)
                    or not group["profiles"] or not all(isinstance(k, str) for k in group["profiles"])):
                raise ValueError("each Ops display group needs a title and profile IDs")
            ordered.extend(group["profiles"])
        if sorted(ordered) != sorted(profiles):
            raise ValueError("list every preferred Ops profile exactly once in the display groups")
    if registry.get("schema_version", 1) >= 3:
        from graphlib import TopologicalSorter
        imports = {}
        for key, profile in profiles.items():
            parents = profile.get("imports")
            if not isinstance(parents, list) or any(parent not in profiles for parent in parents):
                raise ValueError(f"invalid imported model for {key}")
            for parent in parents:
                for field in ("operations", "queries"):
                    if not set(profiles[parent][field]) <= set(profile[field]):
                        raise ValueError(f"{key} omits a family imported from {parent}")
            imports[key] = parents
        tuple(TopologicalSorter(imports).static_order())
    refs = {dense["signature"], dense["resources"], dense["cost_example"]}
    families = {group for profile in profiles.values() for group in profile["operations"] + profile["queries"]}
    # The theorem kernel whitelist is validated even without a catalog profile for its signature.
    families.add(dense["signature"])
    refs.update(families)
    for key, profile in profiles.items():
        if registry.get("schema_version", 1) >= 2:
            accounting = profile.get("accounting")
            if not isinstance(accounting, str) or not accounting.strip():
                raise ValueError(f"preferred Ops profile {key} needs a cost accounting convention")
        if registry.get("schema_version", 1) >= 3:
            for field in ("summary", "meaning", "accuracy_parameters", "accounting"):
                if not isinstance(profile.get(field), str) or not profile[field].strip():
                    raise ValueError(f"preferred Ops profile {key} needs {field}")
        refs.update(profile["sources"])
    for kernel in dense["kernels"].values():
        refs.update((kernel["functional"], kernel["accuracy"]))
    missing = refs - declarations.keys()
    if missing:
        raise ValueError(f"registered Ops declarations missing from extraction: {sorted(missing)}")

    members = {}
    for group in sorted(families):
        declaration = declarations[group]
        if declaration["kind"] != "inductive":
            raise ValueError(f"expected a closed operation or query type: {group}")
        source = root.joinpath(*declaration["module"].split(".")).with_suffix(".lean")
        lines = source.read_text().splitlines()[declaration["line"] - 1:declaration["endLine"]]
        body = re.sub(r"/-[\s\S]*?-/", "", "\n".join(lines))
        members[group] = re.findall(r"(?:^|\s)\|\s+([\w']+)", body, re.M)
        if not members[group]:
            raise ValueError(f"no constructors found for {group}")
    if registry.get("schema_version", 1) >= 4:
        for key, profile in profiles.items():
            families = set(profile["operations"] + profile["queries"])
            if set(profile["contracts"]) != families or set(profile["prices"]) != families:
                raise ValueError(f"{key} needs contracts and prices for every family")
            for family in families:
                contracts = registry["operation_contracts"][profile["contracts"][family]]
                prices = registry["call_prices"][profile["prices"][family]]
                if set(contracts) != set(members[family]):
                    raise ValueError(f"{key}: contracts disagree with {family}")
                for op in members[family]:
                    if not (contracts[op]["name"] and contracts[op]["guarantee"] and
                            prices.get(op, prices.get("default"))):
                        raise ValueError(f"{key}: missing contract or price for {family}.{op}")
                for parent in profile["imports"]:
                    base = profiles[parent]
                    if family in base["contracts"] and any(profile[field][family] != base[field][family]
                                                          for field in ("contracts", "prices")):
                        raise ValueError(f"{key}: imported contract or price changed for {family}")
    assigned = set()
    for key, interface in registry.get("interfaces", {}).items():
        variants = interface["guarantees"]
        if not variants or key in profiles or assigned.intersection(variants):
            raise ValueError(f"conflicting operation interface {key}")
        first = profiles[next(iter(variants))]
        for variant in variants:
            for field in ("operations", "queries", "prices"):
                if profiles[variant][field] != first[field]:
                    raise ValueError(f"{key}: guarantee selector changes {field}")
        assigned.update(variants)
    registry["members"] = members
    admitted = set(members[dense["signature"]])
    if admitted != dense["kernels"].keys():
        raise ValueError(f"preferred dense kernels differ from {dense['signature']}: "
                         f"{sorted(admitted.symmetric_difference(dense['kernels']))}")
    return registry


def enrich(data, root):
    root = Path(root).resolve()
    registry = tomllib.loads((root / "docs/constants.toml").read_text())
    roles = {}
    for entry in registry.get("constant", []):
        role = entry.get("explorer_role", "support")
        if role not in {"support", "concept"}:
            raise ValueError(f"invalid explorer_role for {entry['name']}: {role!r}")
        roles[entry["name"]] = role
    names = {d["name"] for d in data["decls"]}
    missing = roles.keys() - names
    if missing:
        raise ValueError(f"registered bounds missing from extraction: {sorted(missing)}")
    for decl in data["decls"]:
        if decl["name"] in roles:
            decl["explorerRole"] = roles[decl["name"]]
    hashes = {}
    for module in data["modules"]:
        relative = Path(module["path"])
        source = (root / relative).resolve()
        if relative.is_absolute() or ".." in relative.parts or not source.is_relative_to(root):
            raise ValueError(f"unsafe module path: {relative}")
        hashes[relative.as_posix()] = hashlib.sha256(source.read_bytes()).hexdigest()
    profiles = root / "docs/ops-models.toml"
    if profiles.is_file():
        data["operationModels"] = operation_models(profiles, root, {d["name"]: d for d in data["decls"]})
    data["sourceHashes"] = hashes
    return data


def add_provenance(data, root, artifact=None):
    """Attribute clean snapshots to a commit and dirty previews only to their base."""
    def git(*argv):
        return subprocess.check_output(["git", "-C", str(root), *argv], text=True).strip()
    head = git("rev-parse", "HEAD")
    status_args = ["status", "--porcelain", "--untracked-files=normal"]
    if artifact is not None:
        artifact = Path(artifact).resolve()
        if artifact.is_relative_to(Path(root).resolve()):
            # Extraction creates this output before metadata is stamped. Its own untracked
            # file cannot make an otherwise clean publication snapshot into a dirty preview.
            relative = artifact.relative_to(Path(root).resolve()).as_posix()
            status_args += ["--", ".", f":(exclude,literal){relative}"]
    dirty = bool(git(*status_args))
    data["dirty"] = dirty
    if dirty:
        data["base_commit"] = head
        data["commit"] = None
        data["date"] = None
    else:
        data.pop("base_commit", None)
        data["commit"] = head
        data["date"] = git("show", "-s", "--format=%cI", "HEAD")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    data = add_provenance(enrich(json.loads(args.data.read_text()), root), root, args.data)
    args.data.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n")
    snapshot = (f"working-tree preview (base {data['base_commit'][:10]})" if data["dirty"]
                else data["commit"][:10])
    print(f"{args.data}: {len(data['modules'])} modules, {len(data['decls'])} declarations, "
          f"{snapshot}")


if __name__ == "__main__":
    main()
