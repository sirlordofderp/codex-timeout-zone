"""One adversarial batch. Default mode independently checks the saved witnesses."""
from pathlib import Path
from collections import Counter
import hashlib
import heapq
import json
import sys
import time

HERE = Path(__file__).resolve().parent
LIMIT = 12
STATE_LIMIT = 180000
OUT = HERE/"meetings.json"


def require(ok, info):
    if not ok:
        raise ValueError(info)


def T(x):
    return (x//2 if x%2==0 else (3*x+1)//2)


def inputs():
    # The congruences force b odd steps followed by exactly one even.
    for b in (27,28,29,31,33,40,54,63,81,108,127,162,243,324,405,486,511):
        for a in (27, min(b+3,100)):
            v = 3**a
            q = pow(2,-b,v)
            q += ((3*pow(3,b,4)-q)*pow(v,-1,4)%4)*v
            n = (q<<b)-1
            require(n%v==0 and (3**b*q)%4==3,"CRT")
            yield "climb",n
    # Record setters for ordinary first descent in a disjoint range.
    top = 0
    for n in range(65539,500000,4):
        if n%3==2 or n%16==3:
            continue
        x = n
        for i in range(1,LIMIT*n.bit_length()+1):
            x = T(x)
            if x<n:
                break
        if i>top or x>=n:
            yield "delay",n
            top = max(i,top)
    # Long odd starts with very small odd factor.
    for b in (17,21,25,31,41,63,99,127,199,255,383,511):
        for q in (1,5,9,13,17):
            yield "small-factor",(q<<b)-1


def parents(x):
    yield 2*x
    if x%3==2:
        yield (2*x-1)//3


def window(n,h):
    orbit = {}
    x = n
    for i in range(h+1):
        if x<n:
            return orbit,[i,0,x]
        if x in orbit:
            break
        orbit[x] = i
        x = T(x)
    return orbit,None


def certificate(y,j,orbit):
    x = y
    for _ in range(j):
        x = T(x)
    return [orbit[x],j,y]


def beam(n,orbit,h,end):
    # Only positive witnesses count. Losing a branch here cannot prove failure.
    layer = sorted(orbit)[:192]
    for j in range(1,h+1):
        if time.monotonic()>end:
            return None
        nxt = set()
        for x in layer:
            if x%3:
                for z in parents(x):
                    if z<n:
                        return certificate(z,j,orbit)
                    if z%3 and z not in orbit:
                        nxt.add(z)
        if not nxt:
            return None
        layer = heapq.nsmallest(192,nxt)
    return None


def exhaustive(n,orbit,h,end):
    # BFS discovery gives the minimum remaining distance to any target.
    seen = set(orbit)
    layer = sorted(orbit)
    for j in range(1,h+1):
        remaining = h-j+1
        cutoff = (n*3**remaining)>>remaining
        nxt = []
        for x in layer:
            if x%3==0 or x+1>cutoff:
                continue
            for z in parents(x):
                if z<n:
                    return certificate(z,j,orbit)
                if z not in seen:
                    if len(seen)>=STATE_LIMIT or time.monotonic()>end:
                        return "unknown"
                    seen.add(z)
                    nxt.append(z)
        if not nxt:
            return "excluded"
        layer = nxt
    return "excluded"


def step_check(x):
    if x&1:
        x = x+x+x+1
    require(x%2==0,x)
    return x>>1


def independent_negative(n,h,end):
    # No pruning except repeated states. No negative claim on exhaustion of resources.
    roots = {n}
    x = n
    for _ in range(h):
        x = step_check(x)
        roots.add(x)
    require(min(roots)>=n,"direct drop")
    live,seen = roots,roots.copy()
    for _ in range(h):
        nxt = set()
        for z in live:
            nxt.add(z+z)
            a,r = divmod(2*z-1,3)
            if not r:
                require(a>=n,"smaller parent")
                nxt.add(a)
            if len(nxt)+len(seen)>STATE_LIMIT or time.monotonic()>end:
                return False
        live = nxt-seen
        seen |= live
        if not live:
            break
    return True


def hunt():
    start = time.monotonic()
    end = start+880
    results = []
    seen = set()
    for group,n in inputs():
        if time.monotonic()>end:
            break
        if n in seen:
            continue
        seen.add(n)
        h = LIMIT*n.bit_length()
        require(65536<n and n.bit_length()<=700,n)
        orbit,w = window(n,h)
        if w is None:
            w = beam(n,orbit,h,end)
            if w is None:
                w = exhaustive(n,orbit,h,end)
            if w=="excluded" and not independent_negative(n,h,end):
                w = "unknown"
        results.append([group,n,w])
        if w=="excluded":
            break
    print("elapsed seconds",round(time.monotonic()-start,2))
    OUT.write_bytes((json.dumps(results,separators=(",",":"))+"\n").encode())


def verify():
    rows = json.loads(OUT.read_text())
    counts = Counter()
    seen = set()
    worst = (0,0)
    for group,n,w in rows:
        require(n>65536 and n not in seen,n)
        seen.add(n)
        h = LIMIT*n.bit_length()
        if isinstance(w,str):
            require(w in ("unknown","excluded"),w)
            counts[w] += 1
            if w=="excluded":
                require(independent_negative(n,h,time.monotonic()+60),"cannot reproduce")
            continue
        i,j,y = w
        require(0<y<n and 0<=min(i,j)<=max(i,j)<=h,(n,w))
        a,b = n,y
        for _ in range(i):
            a = step_check(a)
        for _ in range(j):
            b = step_check(b)
        require(a==b,(n,w))
        counts[(group,"direct" if not j else "merge")] += 1
        worst = max(worst,(max(i,j),n.bit_length()))
    print(len(rows),dict(counts),"longest saved path and input bits",worst)
    print("sha256",hashlib.sha256(OUT.read_bytes()).hexdigest())


if __name__=="__main__":
    if sys.argv[1:]==["--hunt"]:
        hunt()
    verify()
