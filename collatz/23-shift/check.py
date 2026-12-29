"""Rebuild XXII before testing individual paths, exact levels and ordered pairs."""
import runpy
from pathlib import Path
from math import isqrt
from collections import defaultdict

old = runpy.run_path(str(Path(__file__).resolve().parents[1]/"22-peak/check.py"))
step, floor_at = old["step"], old["floor_at"]
cap = 10**6


def candidates(x):
    # Reverse paths carry H=N/4^k and w^2=P/4^k.
    # lo,hi track all states strictly between the current source and x.
    stack = [(x, 0, 1, 1, 1, x, 0)]
    strongest = False
    levels = set()
    while stack:
        y,k,N,P,D,lo,hi = stack.pop()
        if (5*N+4*D)*x >= 9*D*(x+1)**2:
            strongest = True
        low = max(y+1, isqrt(hi)+1)
        high = min(lo, isqrt(x))
        if low <= high:
            assert (5*N+4*D)*x >= 9*D*(x+1)**2
            for m in range(low,high+1):
                assert 2*x+2 <= 3*m*m and 2*m <= 3*y+1
                levels.add(m)
        if k == x:
            continue
        for z,f in ((2*y,1), ((2*y-1)//3,9)):
            if floor_at(x) <= z <= x and step(z) == y:
                assert z != y or x <= 2
                stack.append((z,k+1,4*N+P*f,P*f,4*D,min(lo,y),max(hi,y if k else 0)))
    return strongest, levels


def survives(x,m,d):
    for _ in range(d):
        x = step(x)
        if x < m:
            return False
    return True


def linked(x,m,targets):
    # A later crossing must precede the first fall below m.
    for _ in range(10000):
        x = step(x)
        if x < m:
            return False
        if x in targets:
            return True
    raise RuntimeError("unresolved edge")


def direct(m):
    peaks = set()
    for a in range(max(3,(2*m+1)//3),m):
        v = a
        for _ in range(m*m):
            v = step(v)
            if v < m:
                break
            if v >= m*m:
                peaks.add(v)
                break
        else:
            raise RuntimeError("bounded repeat")
    return peaks


if __name__ == "__main__":
    mass,_ = old["forward"](cap)
    alarms = sorted(x for x,h in mass.items() if 9*h >= 4*x)
    print("XXII total alarms",len(alarms))
    gates = {x:candidates(x) for x in alarms}
    print("Single path shifted bound", sum(s for s,_ in gates.values()))
    print("Exact last-exit and first-crossing geometry",sum(bool(ms) for _,ms in gates.values()))
    rows = defaultdict(set)
    for x,(_,ms) in gates.items():
        for m in ms:
            rows[m].add(x)
    for m in range(3,817):
        assert rows[m] == direct(m)
    print("All 814 complete levels match independent launch enumeration")
    for c in (0,1,2,4,8):
        live = {m:{x for x in rows[m] if survives(x,m,c*x.bit_length())}
                for m in range(3,817)}
        single = [m for m in live if live[m]]
        both = [m for m in range(3,409) if live[m] and live[2*m]]
        pair = [m for m in both if any(linked(x,m,live[2*m]) for x in live[m])]
        print("factor", c, "live levels",len(single), "largest",max(single,default=None),
              "both",len(both),"linked",len(pair),"largest linked",max(pair,default=None))
    print("Peaks with a level surviving four times bit length",
          [x for x,(_,ms) in gates.items() if any(survives(x,m,4*x.bit_length()) for m in ms)])
