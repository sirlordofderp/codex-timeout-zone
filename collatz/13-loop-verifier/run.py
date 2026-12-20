"""Run local, checked 64-bit descent searches on Windows. Python 3.10+."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
SIZE = 1 << 28


def require(b, why):
    if not b:
        raise ValueError(why)


def log_bounds(n):
    t = F(n-1,n+1)
    low = sum(2*t**i/i for i in range(1,97,2))
    return low, low+2*t**97/(97*(1-t*t))


L2,U2 = log_bounds(2)
L3,U3 = log_bounds(3)


def bounds(top):
    # m >= top+1 implies p/a in this open interval.
    require(top>3,"floor")
    lo,hi = L3/U2,(U3+F(1,3*(top-2)))/L2
    l,r = F(1),F(2)
    while True:
        a,b,c,d = l.numerator,l.denominator,r.numerator,r.denominator
        mid = F(a+c,b+d)
        if mid <= lo:
            l = mid
        elif mid >= hi:
            r = mid
        else:
            require(b*c-a*d==1 and l<=lo<hi<=r and mid.denominator==b+d,"bracket")
            return dict(minimum_odd_inputs=b+d,lower_ratio=str(l),upper_ratio=str(r),
                        first_ratio_in_relaxation=str(mid))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(folder):
    cs = HERE/"Scan.cs"
    target = folder/"Scan.exe"
    compiler = Path(os.environ["WINDIR"])/"Microsoft.NET/Framework64/v4.0.30319/csc.exe"
    subprocess.run([str(compiler),"/nologo","/checked+","/optimize+","/platform:x64",
                    "/r:System.Numerics.dll","/out:"+str(target),str(cs)],check=True,
                   creationflags=subprocess.CREATE_NO_WINDOW)
    return target


def plugged():
    status = (ctypes.c_ubyte*12)()
    return bool(ctypes.windll.kernel32.GetSystemPowerStatus(ctypes.byref(status))) and status[0]==1


def worker(exe):
    p = subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,
                         creationflags=subprocess.CREATE_NO_WINDOW|subprocess.BELOW_NORMAL_PRIORITY_CLASS)
    require(p.stdout.readline().strip()=="READY 27328","startup tests failed")
    return p


def check(p,block):
    q = block*256
    p.stdin.write(str(q)+"\n")
    p.stdin.flush()
    answer = p.stdout.readline().strip()
    require(answer=="PASS "+str(q),("unresolved block",block,answer))
    return block


def write_status(folder,row):
    temp = folder/"status.tmp"
    temp.write_text(json.dumps(row,indent=2)+"\n",encoding="utf8")
    for attempt in range(20):
        try:
            temp.replace(folder/"status.json")
            return
        except PermissionError:
            time.sleep(.1)
    raise RuntimeError("status locked")


def stamp(t):
    return time.strftime("%Y-%m-%d %H:%M:%S %z",time.localtime(t))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--hours",type=float,default=5)
    parser.add_argument("--workers",type=int,default=4)
    parser.add_argument("--folder",type=Path,default=HERE/"run")
    parser.add_argument("--blocks",type=int,help="maximum additional blocks for a short test")
    args = parser.parse_args()
    require(0<args.hours<=24 and 1<=args.workers<=12,"settings")
    require(args.blocks is None or args.blocks>0,"blocks")
    folder = args.folder.resolve()
    folder.mkdir(exist_ok=True,parents=True)
    import msvcrt
    lock = (folder/"session.lock").open("a+b")
    lock.seek(0)
    msvcrt.locking(lock.fileno(),msvcrt.LK_NBLCK,1)
    start = time.time()
    end = start+3600*args.hours
    key = digest(HERE/"Scan.cs")+":"+digest(Path(__file__))
    ledger = folder/"blocks.tsv"
    if not ledger.exists():
        ledger.write_text(key+"\n",encoding="ascii")
    lines = ledger.read_text(encoding="ascii").splitlines()
    require(lines[0]==key,"source changed, use a fresh folder")
    count = 0
    for line in lines[1:]:
        i,upper = map(int,line.split())
        require(i==count and upper==(i+1)*SIZE-1,"ledger gap")
        count += 1
    first = count
    exe = build(folder)
    jobs = []
    state = dict(pid=os.getpid(),started=stamp(start),deadline=stamp(end),workers=args.workers,
                 source=key,executable_sha256=digest(exe),initial_blocks=count)
    def report(label):
        top = count*SIZE-1
        data = dict(state,status=label,updated=stamp(time.time()),completed_blocks=count,
                    through=max(1,top),worker_pids=[p.pid for p in jobs if p.poll() is None])
        if count:
            data.update(bounds(top))
        write_status(folder,data)
    report("starting")
    try:
        for _ in range(args.workers):
            jobs.append(worker(exe))
        with ThreadPoolExecutor(args.workers) as pool,ledger.open("a",encoding="ascii") as log:
            while time.time()<end and not (folder/"STOP").exists():
                if not plugged():
                    report("paused on battery")
                    time.sleep(min(10,max(0,end-time.time())))
                    continue
                n = len(jobs)
                if args.blocks is not None:
                    n = min(n,first+args.blocks-count)
                    if n<=0:
                        break
                pending = [pool.submit(check,p,count+j) for j,p in enumerate(jobs[:n])]
                for f in pending:
                    i = f.result()
                    require(i==count,"out of order")
                    log.write(str(i)+"\t"+str((i+1)*SIZE-1)+"\n")
                    count += 1
                log.flush()
                os.fsync(log.fileno())
                report("running")
        state["finish_reason"] = "stop file" if (folder/"STOP").exists() else (
            "block limit" if args.blocks and count-first>=args.blocks else "time limit")
    except BaseException as ex:
        state["failure"] = repr(ex)
        raise
    finally:
        for p in jobs:
            p.stdin.close()
            p.wait(timeout=30)
        report("finished" if "finish_reason" in state else "interrupted")
    print((folder/"status.json").read_text(encoding="utf8"))


if __name__=="__main__":
    main()
