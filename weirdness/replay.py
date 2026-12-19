"""Replay the Lean 4.36.0 branch in isolation, plus the Python controls.
Use formal/replay.py for Lean 4.8.0 including Monge."""
import json
from pathlib import Path
import re
from shutil import copytree,copy2
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Assertions required")

def invoke(cmd,cwd):
    p=subprocess.run(cmd,cwd=cwd,encoding="utf8",errors="replace",
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout

with tempfile.TemporaryDirectory() as td:
    tmp=Path(td)
    for f in ("lean-toolchain","Kernels.lean"):
        copy2(base.parent/f,tmp)
    w=tmp/"weirdness"
    copytree(base,w,ignore=lambda _,names:[s for s in names if s in (".lake","__pycache__")])
    assert "version 4.36.0," in invoke(["lean","--version"],tmp)
    for f in sorted(tmp.rglob("*.lean")):
        if "Monge" in f.parts or "formal" in f.parts or f.name in ("Identity.lean","Minimum.lean","Integers.lean"):
            continue
        output=invoke(["lean",f.name],f.parent)
        assert not re.search("sorryAx|error:",output),output
        reports=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",output)
        assert len(reports)==f.read_text(encoding="utf-8-sig").count("#print axioms")>0
        for name,deps in reports:
            assert set(deps.split(", "))<={"","propext","Quot.sound","Classical.choice"},name
        print(f.name,len(reports))
    def py(folder,script):
        return invoke([sys.executable,"-B",script],w/folder)
    print(py("IdentityAudit","verify.py"))
    for folder,file in [("Significance","results.txt"),("Grid","results.json"),("Monge","results.json"),("formal","partitions.txt")]:
        result=py(folder,"partitions.py" if folder=="formal" else "check.py")
        expected=(w/folder/file).read_text(encoding="utf-8-sig")
        if file.endswith(".json"):
            assert json.loads(result)==json.loads(expected),folder
        else:
            assert result.strip()==expected.strip(),folder
        print(folder,"matches")
