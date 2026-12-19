"""Run with Python 3.10+ and Lean 4.36.0. No third-party Python packages."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent


def require(condition, why):
    if not condition:
        raise RuntimeError(why)


def run(cmd, cwd, env=None):
    p = subprocess.run(cmd, cwd=cwd, encoding="utf8", stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, env=env)
    require(p.returncode == 0, p.stdout)
    return p.stdout


def audit(file, log, prefix, count):
    require(not re.search("sorryAx|warning:|error:",log), log)
    src = file.read_text(encoding="utf8")
    expected = {prefix+n for n in re.findall(r"^theorem (\w+)",src,re.M)}
    rows = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",log)
    require({n for n,_ in rows} == expected and len(rows)==len(expected)==count, str(file))
    for name, deps in rows:
        require(set(deps.split(", ")) <= {"","propext","Quot.sound","Classical.choice"}, name)
    return {"sha256":hashlib.sha256(file.read_bytes()).hexdigest(),"checks":count}


def explore():
    # States 1..p stand for the first p distinct multiples. If 10W=W,
    # determinism forces the first return to 1 to divide 9.
    cycles=[]
    for p in range(1,10):
        def tag(n):
            return 1+(n-1)%p
        if tag(10)!=1:
            continue
        images={k:[tag(n*k) for n in range(1,p+1)] for k in (2,3,4,9,10)}
        cycles.append(dict(period=p, triple=images[3], distinct_triples=len(set(images[3])),
                           invertible_scales=[k for k,row in images.items() if len(set(row))==p]))
    require([(r["period"],r["distinct_triples"]) for r in cycles]==[(1,1),(3,1),(9,3)],cycles)
    return cycles


def main():
    audit_results={}
    with tempfile.TemporaryDirectory() as td:
        d=Path(td)
        inputs=["lean-toolchain","Integers.lean","Minimum.lean","Identity.lean",
                "prior-pairs.py","prior-cuts.py"]
        for name in inputs:
            source = {"lean-toolchain": root.parents[1]/name, "Integers.lean":root.parent/"IntegerAudit"/name, "Minimum.lean":root.parent/"FalseDescent"/name, "prior-pairs.py":root.parent/"IntegerAudit"/"replay.py", "prior-cuts.py":root.parent/"FalseDescent"/"check.py"}.get(name,root/name)
            (d/name).write_bytes(source.read_bytes())
        version=run(["lean","--version"],d).strip()
        require("version 4.36.0," in version,version)
        env=dict(os.environ,LEAN_PATH=str(d))
        logs=[]
        for stem,prefix,count in [("Integers","Boundary.",40),("Minimum","Minimum.",11),("Identity","Identity.",11)]:
            src=stem+".lean"
            cmd=["lean",src] if stem!="Integers" else ["lean","-o","Integers.olean",src]
            log=run(cmd,d,env)
            audit_results[stem]=audit(d/src,log,prefix,count)
            logs.append(log)
        for name,output in [("prior-pairs.py","results.json"),("prior-cuts.py","checks.json")]:
            run([sys.executable,"-B",name],d,env)
            fresh=json.loads((d/output).read_bytes())
            reference=root.parent/("IntegerAudit" if name=="prior-pairs.py" else "FalseDescent")
            previous=json.loads((reference/output).read_bytes())
            if name=="prior-pairs.py":
                fresh,previous=fresh["finite"],previous["finite"]
            require(fresh==previous,output)
        result={"lean":version,"formal":audit_results,"prior_finite_records":"both matched",
                "deterministic_cycles":explore()}
        (d/"audit.txt").write_bytes("\n".join(logs).encode())
        (d/"verdict.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
        print("PASS. Prior controls reproduced. Formal checks by module:",audit_results)
        print("Periods and distinct triple counts:",[(r["period"],r["distinct_triples"]) for r in result["deterministic_cycles"]])


if __name__=="__main__":
    main()
