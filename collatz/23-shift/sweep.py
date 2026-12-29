"""Enumerate all crossing levels at once, with no assumed time bound."""
from math import isqrt
from collections import defaultdict
from check import step, linked, survives, direct


def sweep(limit):
    events = []
    for a in range(3,limit):
        v = step(a)
        lo = min(limit,v)
        high = a
        k = 1
        while lo > a and high < lo*lo:
            if k > 10000:
                raise RuntimeError(("unfinished",a))
            if v > high:
                start = max(a+1,isqrt(high)+1)
                end = min(lo,isqrt(v))
                if start <= end:
                    assert k <= v and 2*v+2 <= 3*start*start
                    events.append((start,end,v,a,k))
                high = v
            v = step(v)
            lo = min(lo,v)
            k += 1
    return events


if __name__ == "__main__":
    limit = 1000000
    events = sweep(limit)
    print("Levels 3 through",limit,"peak ceiling",(3*limit**2-2)//2)
    print("Intervals",len(events),"distinct peaks",len({x for _,_,x,_,_ in events}))
    for m in range(3,817):
        assert {x for a,b,x,_,_ in events if a<=m<=b} == direct(m)
    print("Direct agreement 3..816")
    print("Last interval (first, last, peak, launch, steps)",max(events,key=lambda t:t[1]))
    for c in (0,1,2,4,8):
        live = defaultdict(set)
        for a,b,x,_,_ in events:
            top = x
            v = x
            for _ in range(c*x.bit_length()):
                v = step(v)
                top = min(top,v)
            for m in range(a,min(top,b)+1):
                live[m].add(x)
        both = [m for m in live if 2*m in live]
        pairs = [m for m in both if any(linked(x,m,live[2*m]) for x in live[m])]
        print("factor",c,"live levels",len(live),"largest",max(live,default=None),
              "both",len(both),"linked",len(pairs),"largest linked",max(pairs,default=None))
        if c == 4 and live:
            m = max(live)
            print("Witness at largest live level",m, sorted(live[m]))
            assert all(survives(x,m,4*x.bit_length()) for x in live[m])
