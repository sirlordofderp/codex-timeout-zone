"""Compare three methods on the same starts. Build mode writes only local artifacts."""
from collections import Counter
from pathlib import Path
import argparse
import json
import sys
import time
import tracemalloc
import zlib
from verify import base_check, pair_check, verify

HERE = Path(__file__).resolve().parent
B, Q = 512, 2187
INV = pow(B,-1,Q)


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def take(x):
    return (3*x+1)//2 if x%2 else x//2


def walk(m,a,p,c,j=0,x=None,b=0):
    x = m if x is None else x
    for t in range(j+1,p+1):
        c["tail_steps"] += 1
        b += x%2
        x = take(x)
        if x < m:
            return ("drop",t)
        if x == m:
            return ("return" if t == p and b == a else "wrong return",t)
        if b > a or a-b > p-t:
            return ("odd count",t)
    return ("miss",p)


def direct(m,a,p,c):
    tag,t = walk(m,a,p,c)
    check(tag == "drop",(m,tag,t))
    return t


def local(m):
    return m%16 in (7,11,15) and m%3 != 0


def candidate(m):
    return local(m) and (m%3 != 2 or 2*(m//3)+1 > 1000000)


def prefix(m,k,table,c):
    # Use one affine map per visited residue at each depth.
    x = m
    b = 0
    for j in range(1,k+1):
        r = m % (1<<j)
        key = (j,r)
        if key not in table:
            c["prefix_nodes"] += 1
            b += x%2
            x = take(x)
            table[key] = (b,x-(m>>j)*3**b)
        else:
            b,y = table[key]
            x = y+(m>>j)*3**b
        check(x != m and b <= 2966 and j-b <= 4701-2966,m)
        if x < m:
            c["prefix_drops"] += 1
            return j,x,b
    return k,x,b


def suffix(m):
    # One legal seven-odd suffix per surviving representative suffices
    # to prove membership of its residue in the union of suffix classes.
    y = m
    es = []
    for _ in range(7):
        e = next(i for i in range(2,8) if ((y<<i)%9)==4)
        z = ((y<<e)-1)//3
        check(z > y and z%2 == 1 and z%3 == 1 and 3*z+1 == y<<e,z)
        es.append(e)
        y = z
    s = corr = 0
    for e in reversed(es):
        corr = 3*corr+(1<<s)
        s += e
    check((m<<s) == Q*y+corr and m%Q == (pow(2,-s,Q)*corr)%Q,m)
    return s


def build(method):
    c = Counter()
    out = bytearray()
    for m in range(2048,3207):
        if local(m):
            out.append(direct(m,94,149,c))
    table = {}
    pending = {}
    done = {}
    for m in range(1000001,1500012):
        if not candidate(m):
            continue
        a,p = (2966,4701) if m <= 1161959 else (3631,5755)
        if method == "direct":
            done[m] = direct(m,a,p,c)
            continue
        k = 19 if method == "forward19" else 9
        j,x,b = prefix(m,k,table,c)
        if x < m:
            done[m] = j
        else:
            pending[m] = (a,p,x,b)
    if method == "two_ends":
        # Project suffixes onto the whole set of units, then exhibit
        # a suffix for each retained m. No sampled-word rejection.
        residues = sorted({m%B for m in pending})
        c["live_prefix_classes"] = len(residues)
        c["suffix_classes"] = 2*Q//3
        seen = set()
        for r in residues:
            for u in range(Q):
                if u%3 == 0:
                    continue
                c["class_pairs"] += 1
                m = r+B*((u-r)*INV%Q)
                if m < 1000001:
                    m += B*Q
                if m > 1500011:
                    c["empty_pairs"] += 1
                    continue
                if m not in pending:
                    c["already_filtered"] += 1
                    continue
                check(m%B == r and m%Q == u and m not in seen,m)
                a,p,x,b = pending[m]
                s = suffix(m)
                check(9+s <= p and 0 <= a-b-7 <= p-s-9,m)
                seen.add(m)
        check(seen == pending.keys(),"lost CRT representative")
        c["suffix_witnesses"] = len(seen)
        c["suffix_edges"] = 7*len(seen)
    for m,(a,p,x,b) in pending.items():
        tag,t = walk(m,a,p,c,k,x,b)
        check(tag == "drop" and t <= p-49,(m,t,tag))
        done[m] = t
    check(len(done)==31252 and 1500011 in done,len(done))
    out.extend(done[m] for m in sorted(done))
    return bytes(out),dict(c)


def controls():
    check(walk(1,1,2,Counter()) == ("return",2),"small loop")
    check(walk(1,2,4,Counter()) == ("wrong return",2),"double turn")
    for k in range(2,130):
        x = 2**k+1
        check(take(take(x)) == 3*2**(k-2)+1 < x,k)
    for t in range(14,129):
        for M in (3207,1000001,2**71):
            a = (M-3) << (9*(t+1))
            check((M-3)*(2**(9*(t+1))-1) < 3*a and
                  (M//2)*(2**(10*t)-1) > 10*a,(M,t))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--build",action="store_true")
    args = parser.parse_args()
    base_check()
    pair_check()
    controls()
    results = {}
    expected = None
    for method in ("direct","forward19","two_ends"):
        start = time.perf_counter()
        raw,stats = build(method)
        elapsed = time.perf_counter()-start
        tracemalloc.start()
        again,counts = build(method)
        peak = tracemalloc.get_traced_memory()[1]
        tracemalloc.stop()
        check((again,counts)==(raw,stats),method)
        if expected is None:
            expected = raw
        check(expected == raw,method)
        data = zlib.compress(raw,9)
        start = time.perf_counter()
        verify(zlib.decompress(data))
        replay = time.perf_counter()-start
        results[method] = dict(stats,certificate_bytes=len(data),peak_python_bytes=peak,
                               seconds=round(elapsed,5),replay_seconds=round(replay,5))
    if args.build:
        (HERE/"drops.zlib").write_bytes(data)
        (HERE/"benchmark.json").write_bytes((json.dumps(results,indent=2)+"\n").encode())
    else:
        check(expected==zlib.decompress((HERE/"drops.zlib").read_bytes()),"certificate")
        old = json.loads((HERE/"benchmark.json").read_text())
        for method,row in results.items():
            for k,v in row.items():
                if k not in {"peak_python_bytes","seconds","replay_seconds","certificate_bytes"}:
                    check(old[method][k] == v,(method,k))
    print(json.dumps(results,indent=2))


if __name__ == "__main__":
    main()
