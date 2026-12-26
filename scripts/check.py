#!/usr/bin/env python3
"""Check source separation and report transitive axioms of the main results.

Run from the repository root after building Solution. Only Python's standard
library and the pinned Lean toolchain are needed. This script does not build,
download dependencies or run an external verifier.
"""
from pathlib import Path
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
IMPORT = re.compile(r"^(?:public\s+)?import\s+(?:all\s+)?([\w.]+)", re.M)
PLACEHOLDER = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|implemented_by|unsafe|extern)\b")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def sources():
    names = [Path("Challenge.lean"), Path("Solution.lean"), Path("Kirchhoff.lean")]
    names += sorted(Path("Kirchhoff").rglob("*.lean"))
    modules = {}
    for path in names:
        require(path.is_file() and not path.is_symlink(), f"Invalid source {path}")
        text = path.read_text(encoding="utf-8")
        limit = 1000 if path.name == "Challenge.lean" else 10000
        require(len(text.splitlines()) <= limit, f"Oversized source {path}")
        require(text.startswith("module\n"), f"Missing module header in {path}")
        module = ".".join(path.with_suffix("").parts)
        require(module not in modules, f"Duplicate module {module}")
        modules[module] = text
        if module != "Challenge":
            m = PLACEHOLDER.search(text)
            require(not m, f"Unexpected proof token in {path} near {m and m.start()}")
    return modules


def check_imports(modules):
    """Check the project's single-module-per-import source convention."""
    challenge = modules["Challenge"]
    require(len(challenge.encode("utf-8")) <= 102400, "Challenge exceeds 100 KiB")
    imports = IMPORT.findall(challenge)
    require(imports and all(i.startswith("Mathlib.") for i in imports),
            "Unexpected import in Challenge")
    seen = set()
    todo = ["Solution"]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        require(m != "Challenge", "Challenge is reachable from Solution")
        require(m in modules, f"Missing source {m}")
        seen.add(m)
        for child in IMPORT.findall(modules[m]):
            if child.split(".")[0] not in {"Init", "Mathlib"}:
                todo.append(child)
    missing = set(modules) - seen - {"Challenge"}
    require(not missing, f"Proof modules outside the build {sorted(missing)}")
    print(f"Solution reaches all {len(seen)} proof modules. Challenge is separate.")


def results(modules):
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    require(config["challenge_module"] == "Challenge" and
            config["solution_module"] == "Solution", "Unexpected module names")
    require(set(config["permitted_axioms"]) <= ALLOWED, "Unexpected permitted axiom")
    compared = config["theorem_names"]
    require(compared and len(set(compared)) == len(compared), "Invalid theorem list")
    challenge = modules["Challenge"]
    holes = re.findall(r":=\s*by\s+sorry\s*$", challenge, re.M)
    require(len(holes) == len(compared) == len(PLACEHOLDER.findall(challenge)),
            "Unexpected placeholder count in the statement file")
    table = Path("THEOREMS.md").read_text(encoding="utf-8")
    names = set(re.findall(r"\x60(Kirchhoff\.[\w.']+)\x60", table))
    require(set(compared) <= names, f"Missing from the table {set(compared) - names}")
    require(all(re.fullmatch(r"Kirchhoff\.[\w.']+", name) for name in names),
            "Invalid theorem name")
    print(f"{len(compared)} compared theorems, {len(names)} results in THEOREMS.md")
    return sorted(names)


def report(names):
    code = "import Solution\n" + "".join(f"#print axioms {name}\n" for name in names)
    run = subprocess.run(["lake", "env", "lean", "-j1", "--stdin"],
                         input=code, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    print(run.stdout, end="")
    require(run.returncode == 0, "Lean failed to inspect the proofs")
    output = {}
    for key, values in re.findall(
            r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", run.stdout):
        output[key] = {x.strip() for x in values.split(",") if x.strip()}
    for key in re.findall(r"'([^']+)' does not depend on any axioms", run.stdout):
        output[key] = set()
    for name in names:
        require(name in output, f"No axiom report for {name}")
        require(output[name] <= ALLOWED, f"Unexpected axiom for {name}")
    print(f"All {len(names)} transitive axiom checks passed.")


def main():
    os.chdir(ROOT)
    modules = sources()
    check_imports(modules)
    names = results(modules)
    if sys.argv[1:] != ["--sources-only"]:
        require(len(sys.argv) == 1, "Usage: python3 scripts/check.py [--sources-only]")
        report(names)


if __name__ == "__main__":
    main()
