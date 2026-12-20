"""From the pinned, built Mathlib checkout run lake env python /path/to/audit.py."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

PIN = "b5eba595428809e96f3ed113bc7ba776c5f801ac"
EXPECTED = {"MovingUnit":19,"Crossing":18,"Density":10,"Escape":7,"Frontier":4,
            "Visits":5,"Reciprocal":4,"UnitSum":7,"Barrier":6,"Pattern":12,
            "Shadow":7,"Decay":3,"Separation":2,"Windows":6,"Balance":5,"Cycles":6,"Finish":9,"Distance":5,"Ordinary":4,"Purple":6,"Dual":7,"Signals":5,"Crests":7,"Five":5,"Tree":5,"Threshold":5,"Lamp":6,"PulseCount":8,"Thin":6}
HERE = Path(__file__).resolve().parent.parent / "formal"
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
        shutil.copyfile(HERE/name, path)
        code = path.read_text(encoding="utf8")
        check(not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b", code), name)
        names = re.findall(r"^theorem (\w+)", code, re.M)
        log = run([lean, "--trust=0", "-o", module+".olean", name], temp)
        rows = re.findall(r"^'MovingUnit\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log, re.M)
        check(len(log.splitlines()) == len(set(names)) == count, log)
        check([n for n,_ in rows] == names and not checked.intersection(names), log)
        for n, deps in rows:
            check(set(deps.split(", ")) <= {"","propext","Classical.choice","Quot.sound"}, n)
        checked.update(names)
        print(name, hashlib.sha256(path.read_bytes()).hexdigest(), count)
        print(log, flush=True)
    print("PASS.",len(checked),"named checks including the 179 previous checks.")







