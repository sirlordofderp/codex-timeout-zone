"""Cross-check every integer using ordinary Collatz steps. No search imports."""
from pathlib import Path
import hashlib
import json
import zlib

HERE = Path(__file__).resolve().parent
ROWS = [(94,149,2048,3206),(2966,4701,1000001,1161959),(3631,5755,1000001,1500011)]


def demand(ok, info):
    if not ok:
        raise ValueError(info)


def ordinary(x):
    return 3*x+1 if x & 1 else x//2


def base_check():
    # Strong induction, independent of the Chapter IX bridge file.
    for n in range(2, 1000001):
        x = n
        for _ in range(2000):
            x = ordinary(x)
            if x < n:
                break
        else:
            raise ValueError(("base budget", n))


def pair_check():
    # A period above the first possible one would give D > 2.
    L = 1000001-3
    demand(511*L > 3*4096, "one period")
    ok = []
    for a in range(1,4097):
        b = 3**a
        p = b.bit_length()
        if L*(2**(9*p)-b**9) <= 3*a*b**9:
            ok.append((a,p))
    demand(ok == [r[:2] for r in ROWS[1:]], ok)
    for a,p,lo,hi in ROWS:
        scale = 3**(9*a)
        den = 2**(9*p)-scale
        demand(den > 0 and (hi-3)*den <= 3*a*scale < (hi-2)*den, hi)
    # Identify the first pair outside the planned checkpoint.
    demand(511*L > 3*4296, "extended period uniqueness")
    for a in range(4097,4297):
        b = 3**a
        p = b.bit_length()
        cap = 3+3*a*b**9//(2**(9*p)-b**9)
        if a < 4296:
            demand(cap < 1000001,(a,p,cap))
    demand((a,p,cap)==(4296,6809,1876997),"next pair")
    demand(500000*2**(10*p) <= (500000+10*a)*b**10,"next tenth")
    return ok


def verify_drop(m, t, p):
    demand(0 < t <= p, (m,t))
    x = m
    for j in range(1,t+1):
        odd = x & 1
        x = ordinary(x)
        if odd:
            demand(x%2 == 0, x)
            x = ordinary(x)
        demand(0 < x < m if j == t else x > m, (m,j,x))
    return x


def verify(raw):
    pos = 0
    rows = []
    prior = {}
    for a,p,lo,hi in ROWS:
        local = pred = cache = longest = total = 0
        for m in range(lo,hi+1):
            if m & 15 not in {7,11,15} or m%3 == 0:
                continue
            local += 1
            u, rem = divmod(2*m-1,3)
            if lo > 2048 and rem == 0 and u <= 10**6:
                demand(u > 0 and u%2 and ordinary(u) == 2*m, u)
                pred += 1
                continue
            if m not in prior:
                demand(pos < len(raw), "missing drop")
                prior[m] = raw[pos]
                pos += 1
            t = prior[m]
            x = verify_drop(m,t,p)
            longest = max(t,longest)
            total += t
            cache += int(lo > 2048 and x <= 1000000)
        rows.append(dict(odd=a,period=p,low=lo,high=hi,local=local,
                         rejected_local=hi-lo+1-local,predecessors=pred,
                         first_drops=local-pred,into_base=cache,max_steps=longest,
                         sum_steps=total,unresolved=0,returns=0))
    demand(len(raw) == pos == 31396 and 1500011 in prior, pos)
    demand(3*1000007+1 == 2*1500011, "edge")
    demand([r["first_drops"] for r in rows] == [144,10122,31252], rows)
    return rows


def main():
    base_check()
    pairs = pair_check()
    data = (HERE/"drops.zlib").read_bytes()
    raw = zlib.decompress(data)
    rows = verify(raw)
    for broken in [bytes([raw[0]+1])+raw[1:],raw[:-1],raw+b"0"]:
        try:
            verify(broken)
        except ValueError:
            continue
        raise ValueError("accepted a damaged witness")
    report = dict(range_checked=1000000,through_odd=4295,pairs_through_4096=pairs,
                  next_pair=[4296,6809],next_cap=1876997,rows=rows,
                  distinct_starts=len(raw),compressed_bytes=len(data),
                  digest=hashlib.sha256(raw).hexdigest(),bad_streams_rejected=3)
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()
