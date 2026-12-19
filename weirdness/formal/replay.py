"""From a clean Mathlib v4.8.0 checkout with dependencies built, run
lake env python /absolute/path/to/replay.py . Uses only Python's standard library."""
from pathlib import Path
from shutil import copyfile
import hashlib,os,re,subprocess,tempfile

src=Path(__file__).resolve().parent
def run(command,cwd,env):
    p=subprocess.run(command,cwd=cwd,env=env,stdout=subprocess.PIPE,
                     stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout.strip()

def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

with tempfile.TemporaryDirectory() as temp:
    work=Path(temp)
    env=os.environ.copy()
    env["ELAN_TOOLCHAIN"]="leanprover/lean4:v4.8.0"
    # Preserve absolute search paths when leaving the Mathlib checkout.
    paths=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    env["LEAN_PATH"]=os.pathsep.join([str(work)]+paths)
    lean=env.get("LITERAL_LEAN","lean")
    version=run([lean,"--version"],work,env)
    require("version 4.8.0," in version,version)
    print(version,flush=True)
    for module in ("TerminalProof","Literal","Weirdness","Cycle","Bridge","Gap","Transcendence","Thirds","ExactThirds","Monge"):
        record=module+".txt"
        file=module+".lean"
        folder=src.parent/"Monge" if module=="Monge" else src
        copyfile(folder/file,work/file)
        data=(work/file).read_bytes()
        source=data.decode("utf-8-sig")
        require(not re.search(r"\b(axiom|sorry|admit|unsafe)\b",source),file)
        names=re.findall(r"^theorem (\w+)",source,re.M)
        printed=re.findall(r"^#print axioms ([\w.]+)",source,re.M)
        require(sorted(names)==sorted(q.split(".")[-1] for q in printed) and len(set(names))==len(names),file)
        log=run([lean,"--trust=0","-o",module+".olean",file],work,env)
        rows=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
        require(len(log.splitlines())==len(names) and [x for x,_ in rows]==printed,log)
        for name,deps in rows:
            require(set(deps.split(", "))<={"","propext","Classical.choice","Quot.sound"},name)
        expected=(folder/"audit.txt" if module=="Monge" else src/"audits"/record).read_text(encoding="utf-8-sig").strip()
        require(expected==log, "Log changed, inspect "+record)
        print(file,len(rows),"reports matched",hashlib.sha256(data).hexdigest(),flush=True)
