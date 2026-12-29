"""From the pinned, built Mathlib checkout run lake env python /path/to/audit.py."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import sys

# Default is a clean full run. An optional trusted project cache lets us
# rebuild the changed dependency chain and the new module.
cache = Path(sys.argv[1]).resolve() if len(sys.argv)==2 else None

PIN = "b5eba595428809e96f3ed113bc7ba776c5f801ac"
EXPECTED = {'MovingUnit': 19, 'Crossing': 18, 'Density': 10, 'Escape': 7, 'Frontier': 4, 'Cycle': 32, 'RadixSeries': 18, 'RadixSquares': 5, 'Marks': 6, 'SquareSieve': 7, 'InverseForest': 7, 'Chain': 7, 'Waiting': 9, 'Endpoints': 9, 'OddEndpoint': 6, 'Ordinary': 4, 'Deadline': 6, 'WordMerge': 9}
HERE = Path(__file__).resolve().parent
env = os.environ.copy()
env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.8.0"


def run(args, folder="."):
    p = subprocess.run(args, cwd=folder, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf8")
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout.strip()


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


check(run(["git", "rev-parse", "HEAD"]) == PIN, "Mathlib pin mismatch")
check(not run(["git", "status", "--porcelain", "--untracked-files=no"]), "Tracked changes")
with tempfile.TemporaryDirectory() as temp:
    env["LEAN_PATH"] = os.pathsep.join([temp] + [str(Path(p).resolve()) for p in
                                         env["LEAN_PATH"].split(os.pathsep) if p])
    lean = shutil.which("lean")
    version = run([lean, "--version"], temp)
    check("version 4.8.0," in version, version)
    print(version, flush=True)
    print("Mathlib", PIN, flush=True)
    checked = set()
    for module,count in EXPECTED.items():
        name = module+".lean"
        path = Path(temp)/name
        base = HERE
        if not (HERE/name).is_file():
            base = HERE.parent/"formal"
            if module == "Cycle":
                base = HERE.parents[1]/"weirdness/formal"
            if module == "RadixSeries":
                base = HERE.parents[1]/"weirdness/radix-series"
        shutil.copyfile(base/name, path)
        code = path.read_text(encoding="utf8")
        if cache and module in ("MovingUnit","Crossing","Density","Escape","Frontier","Cycle","Ordinary"):
            check((cache/name).read_bytes()==path.read_bytes(), name)
            obj = module+".olean"
            shutil.copyfile(cache/obj, Path(temp)/obj)
            print("Cached",name,hashlib.sha256(path.read_bytes()).hexdigest())
            continue
        check(not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b", code), name)
        names = re.findall(r"^theorem (\w+)", code, re.M)
        ns = "Cycle" if module == "Cycle" else "MovingUnit"
        names = [ns+"."+s for s in names]
        log = run([lean, "--trust=0", "-o", module+".olean", name], temp)
        rows = re.findall(r"^'([\w.]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log, re.M)
        check(len(log.splitlines()) == len(set(names)) == count, log)
        check([n for n,_ in rows] == names and not checked.intersection(names), log)
        for n, deps in rows:
            check(set(deps.split(", ")) <= {"","propext","Classical.choice","Quot.sound"}, n)
        checked.update(names)
        print(name, hashlib.sha256(path.read_bytes()).hexdigest(), count)
        print(log, flush=True)
    print("PASS.",len(checked),"named checks in this run.")
