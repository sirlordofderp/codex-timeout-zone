"""Exhaust two 12-step windows on unbounded progressions. Python 3.10+."""
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from collections import defaultdict
import json

K = 12
R = 2**K
S = 3**K
FLOOR = 10_259_603_128_320
ALLOWED = (0,1,3,6,7)


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def population(r):
    # Twice the conditional density of passing the neighbor filter.
    if r%16 not in (7,11,15):
        return 0
    d = ((r+1)&-(r+1)).bit_length()-1
    # With zero or one known bit of the odd quotient, the missing
    # bit selects the passing half independently of all powers of 3.
    if d >= K-1:
        return 1
    return 2 if 3**d*((r+1)>>d)%4 == 3 else 0


def walk(x, steps):
    A = 1
    C = 0
    yield x,A,C
    for t in range(steps):
        if x%2:
            x = (3*x+1)//2
            A *= 3
            C = 3*C+2**t
        else:
            x //= 2
        yield x,A,C


@lru_cache(None)
def regular(word):
    B = 1
    for h,b in enumerate(word,1):
        if b == "O":
            B *= 3
        if B < 2**h:
            return False
    return True


def parents(n,u,x,v):
    # n+u*k reaches x+v*k. Split k mod 3 only when the odd inverse requires it.
    yield n,u,2*x,2*v,"E"
    if v%3 == 0:
        if x%3 == 2:
            yield n,u,(2*x-1)//3,2*v//3,"O"
    else:
        k = ((2-x)*pow(v,-1,3))%3
        yield n+k*u,3*u,(2*(x+k*v)-1)//3,2*v,"O"


def cylinders(i,x,A,C,r):
    nodes = [(r,R,x,A*(R>>i),"")]
    for j in range(1,K+1):
        new = []
        for n,u,z,v,w in nodes:
            for m,M,y,Y,c in parents(n,u,z,v):
                word = c+w
                new.append((m,M,y,Y,word))
                # Use the first lift >= FLOOR. Smaller endpoints must stay smaller.
                k = (FLOOR-m+M-1)//M
                small = y+k*Y < m+k*M
                need(small == (Y<M or (Y==M and y<m)), "nonuniform comparison")
                if small:
                    need(0 < y and M%R==0 and S%(M//R)==0,"progression")
                    yield j,m,M,y,Y,word
        nodes = new


def replay(i,A,C,j,n,M,y,Y,word):
    # Read the proposed route forward on the whole progression, checking parity.
    B,D = 1,0
    z,v = y,Y
    for t,c in enumerate(word):
        need(v%2==0 and z%2==(c=="O"),"parity lift")
        if c=="O":
            z,v = (3*z+1)//2,3*v//2
            B,D = 3*B,3*D+2**t
        else:
            z,v = z//2,v//2
    need(2**i*z==A*n+C and 2**i*v==A*M,"forward meeting")
    need(2**j*z==B*y+D and 2**j*v==B*Y,"inverse meeting")
    need(2**j*A<=2**i*B,"scale")
    need(2**i*D < FLOOR and 2**j*C < FLOOR,"intercept")
    return (M//R,n%(M//R))


def count(classes):
    # Congruences modulo powers of 3 are disjoint or nested.
    seen = {}
    total = 0
    for d,a in sorted(classes):
        if any(a%g in residues for g,residues in seen.items()):
            continue
        seen.setdefault(d,set()).add(a)
        if d<9:
            total += sum(S//9 for b in ALLOWED if b%d==a)
        elif a%9 in ALLOWED:
            total += S//d
    return total


def independent_words():
    # Alternative construction from all parity words. Index by the shared
    # 3-adic divisibility condition for (2^i D - 2^j C).
    tables = defaultdict(list)
    for r in range(R):
        for j,(x,B,D) in enumerate(walk(r,K)):
            if not j or r>=2**j:
                continue
            safe = all(V>=2**h for h,(_,V,_) in enumerate(walk(r,j)))
            for a in range(K+1):
                g = min(3**a,B)
                tables[a,j,g,D%g].append((B,D,safe))
    return tables


def forward_check(i,A,C,tables):
    a = 0
    while 3**a<A:
        a += 1
    all_hits,safe_hits = set(),set()
    for j in range(1,K+1):
        # B < A may occur, so use separate keys for those smaller powers.
        for g in (3**b for b in range(min(j,a)+1)):
            key = (2**j*C*pow(2**i,-1,g))%g
            for B,D,safe in tables[a,j,g,key]:
                delta = 2**i*D-2**j*C
                if (2**i*B-2**j*A)*FLOOR+delta<=0:
                    continue
                d = B//g
                u = (delta//g*pow(2**j*(A//g),-1,d))%d
                hit = (j,d,u)
                all_hits.add(hit)
                if safe:
                    safe_hits.add(hit)
    return all_hits,safe_hits


def survey():
    tables = independent_words()
    stats = Counter()
    by_depth = {s:[0]*(K+1) for s in ("either_minimum","least_miss")}
    example = None
    for r in range(R):
        weight = population(r)
        if not weight:
            continue
        mult = weight*len(ALLOWED)*(S//9)
        stats["after_old"] += mult
        route = list(walk(r,K))
        if any(A<2**i for i,(_,A,_) in enumerate(route)):
            continue
        stats["no_crossing"] += mult
        groups = {key:set() for key in by_depth}
        for i,(x,A,C) in enumerate(route):
            all_hits,safe_hits = set(),set()
            for j,n,M,y,Y,word in cylinders(i,x,A,C,r):
                d,u = replay(i,A,C,j,n,M,y,Y,word)
                stats["verified_paths"] += 1
                all_hits.add((j,d,u))
                if regular(word):
                    safe_hits.add((j,d,u))
                else:
                    stats["rejected_unsafe"] += 1
                    if example is None and (d<9 or u%9 in ALLOWED):
                        example = dict(forward=i,alternate=word,n=[n,M],y=[y,Y])
            need((all_hits,safe_hits)==forward_check(i,A,C,tables),("disagreement",r,i))
            groups["either_minimum"].update(safe_hits)
            groups["least_miss"].update(all_hits)
        for key,hits in groups.items():
            for depth in range(1,K+1):
                by_depth[key][depth] += weight*count({(d,u) for j,d,u in hits if j<=depth})
    need(stats["after_old"]*144==10*(2*R*S),"old density")
    for row in by_depth.values():
        need(sorted(row)==row and row[-1]<stats["no_crossing"],"bad union")
    need(by_depth["either_minimum"]==by_depth["least_miss"],"normalization")
    need(not regular("EOOO") and regular("OOE"),"unsafe prefix test")
    return dict(window=K,minimum=FLOOR,weight_denominator=2*R*S,
                totals=dict(stats),cumulative=by_depth,unsafe_control=example,
                ratios={s:str(Fraction(row[-1],stats["no_crossing"])) for s,row in by_depth.items()})


if __name__=="__main__":
    print(json.dumps(survey(),indent=2))
