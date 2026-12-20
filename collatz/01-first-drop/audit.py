"""Run via lake env python /absolute/path/to/audit.py at the pinned Mathlib root."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

pin = "b5eba595428809e96f3ed113bc7ba776c5f801ac"
src = Path(__file__).resolve().parent.parent / "formal" / "MovingUnit.lean"
env = os.environ.copy()
env["LEAN_PATH"] = os.pathsep.join(str(Path(p).resolve()) for p in
                                   env["LEAN_PATH"].split(os.pathsep) if p)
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


check(run(["git", "rev-parse", "HEAD"]) == pin, "Mathlib pin mismatch")
check(not run(["git", "status", "--porcelain", "--untracked-files=no"]), "Tracked changes")
with tempfile.TemporaryDirectory() as temp:
    path = Path(temp)/src.name
    shutil.copyfile(src, path)
    code = path.read_text(encoding="utf8")
    lean = shutil.which("lean")
    version = run([lean, "--version"], temp)
    check("version 4.8.0," in version, version)
    check(not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b", code), "Review source")
    names = re.findall(r"^theorem (\w+)", code, re.M)
    log = run([lean, "--trust=0", path.name], temp)
    rows = re.findall(r"^'MovingUnit\.(\w+)' depends on axioms: \[([^\]]+)\]$", log, re.M)
    check(len(log.splitlines()) == len(set(names)) == 19, log)
    check([n for n,_ in rows] == names, log)
    for name, axioms in rows:
        check(set(axioms.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, name)
    print(version, "\nMathlib", pin)
    print("SHA256", hashlib.sha256(path.read_bytes()).hexdigest())
    print(log)
    print("PASS. The finite premises of reduction are checked separately.")
