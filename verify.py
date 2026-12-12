"""Run from a clean temporary directory using Lean 4.36.0 and Python 3.10+."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = "CoreG ParityG Ordinary Streams Realize Spikes Freeze Cover Pulse Testing Size Collapse Finite Ring Delay FirstGap Extremal Results".split()
EXPECTED = {"propext", "Quot.sound", "Classical.choice"}
VERSION = "4.36.0"
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)

def require(ok, msg):
    if not ok:
        raise SystemExit(msg)

def run(*args):
    print("$", *args)
    proc = subprocess.run(args, cwd=clean, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    print(proc.stdout, end="")
    print("exit", proc.returncode)
    require(proc.returncode == 0, "Command failed")
    require(not re.search(r"(?:warning|error):", proc.stdout), "Diagnostic")
    return proc.stdout

with tempfile.TemporaryDirectory(prefix="gap-test-") as tmp:
    clean = Path(tmp)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(clean)
    for key in ["LEAN_SRC_PATH", "LEAN_SYSROOT"]:
        env.pop(key, None)
    pin = (ROOT / "lean-toolchain").read_text().strip()
    require(pin == "leanprover/lean4:v" + VERSION, "Pin mismatch")
    (clean / "lean-toolchain").write_text(pin + "\n")
    require("version " + VERSION + "," in run("lean", "--version"), "Wrong Lean")
    expected = set(MODULES + ["Audit"])
    require({p.stem for p in ROOT.glob("*.lean")} == expected, "Unexpected sources")
    names = []
    theorems = 0
    for mod in MODULES + ["Audit"]:
        path = ROOT / (mod + ".lean")
        src = path.read_text(encoding="utf-8")
        require(not re.search(r"\b(?:sorry|sorryAx|admit|axiom|unsafe|native_decide|"
                              r"implemented_by|extern|set_option|opaque|run_tac)\b", src),
                "Unexpected command in " + mod)
        for kind, name in re.findall(r"^(theorem|def|abbrev)\s+(\w+)", src, re.M):
            names.append("Gilbreath." + name)
            theorems += kind == "theorem"
        data = src.encode("utf-8")
        print(hashlib.sha256(data).hexdigest(), path.name)
        (clean / path.name).write_bytes(data)
        out = run("lean", "-o", mod + ".olean", path.name)

    found = []
    used = set()
    for line in out.splitlines():
        hit = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
        require(hit, "Unexpected audit output " + line)
        found.append(hit[1])
        if hit[2]:
            used.update(hit[2].split(", "))
    require(found == names and len(names) == len(set(names)), "Audit coverage mismatch")
    require(used <= EXPECTED, "Unexpected dependencies " + str(used - EXPECTED))
    print("PASS", theorems, "theorems and", len(names) - theorems, "definitions/abbreviations")
    print("Axioms in use", sorted(used))
    # In fresh mode LeanChecker logs the one target and replays its imported
    # constants too. Check that the target really includes every source module.
    pending = ["Results"]
    seen = set()
    while pending:
        module = pending.pop()
        if module in seen or module == "Std":
            continue
        seen.add(module)
        source = (clean / (module + ".lean")).read_text(encoding="utf-8")
        pending.extend(re.findall(r"^import (\w+)$", source, re.M))
    require(seen == set(MODULES), "Incomplete replay target")
    print("Results imports checked against", len(seen), "modules including itself")
    replay = run("leanchecker", "--fresh", "--verbose", "Results")
    require("replaying Results with --fresh" in replay, "Replay not confirmed")
    print("PASS fresh kernel replay for all project modules and imports")
