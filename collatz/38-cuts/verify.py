"""Exact finite routing and checks on the arithmetic in the accompanying proof."""
import sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / '37-plan'))
from pilot import A, R, cell, T, G


def ball(q, r):
    seen = {q}
    for _ in range(r):
        seen |= {v for u in seen for v in (*cell(u), G(u))}
    return seen


def cut(qs, radius):
    ns = {u: ball(u, radius) for u in qs}
    demand = {u: -R(u) + A(2*u)/16 for u in qs}
    assert all(R(u) <= 0 for u in qs)
    worst, witness = F(0), ()
    for k in range(1, len(qs)+1):
        for subset in combinations(qs, k):
            suppliers = set().union(*(ns[u] for u in subset))
            if 1 in suppliers:
                continue
            deficit = sum(demand[u] for u in subset)-sum(max(0,R(v)) for v in suppliers)
            if deficit > worst:
                worst, witness = deficit, subset
    return worst, witness


def route():
    qs = (1031,2062,1306,653)
    assert all(1741 in ball(v,2) for v in qs[:3])
    first_three = sum(-R(v)+A(2*v)/16 for v in qs[:3])
    assert first_three < R(1741)
    assert G(2062)==1031 and G(1031)==1741 and G(1741)==1306
    assert G(653)==490 and -R(653)+A(1306)/16<R(490)
    print('1741 pays 1031,2062,1306 at radius 2:',first_three < R(1741))
    for r in range(5):
        amount, witness = cut(qs,r)
        print('radius',r,'maximum deficit (rounded)',float(amount),'witness',witness)
    assert cut(qs,1)[0]>0 and cut(qs,2)[0]==0


def endpoints(limit, pinned=False):
    step = (lambda x: 5 if x == 5 else T(x)) if pinned else T
    # Weights expressed in units of 4^(-2*limit). Endpoints x<=limit
    # only receive mass from launches y<=2*x, even when the last edge drops.
    W, last = defaultdict(int), defaultdict(int)
    marked = set()
    for y in range(1, 2*limit+1):
        unit = 4**(2*limit-y)
        z = y
        for _ in range(max(1,y.bit_length()-1)):
            W[z] += unit
            z = step(z)
            if z<y:
                break
        last[z] += unit
        if z>=y:
            marked.add(z)
    for x in range(1,limit+1):
        incoming = W[2*x] + (W[(2*x-1)//3] if x%3==2 else 0)
        if pinned:
            if x==8:
                incoming -= W[5]
            if x==5:
                incoming += W[5]
        residual = W[x]-incoming
        assert residual == 4**(2*limit-x)-last[x]
        assert (residual <= 0) == (x in marked)
    if pinned:
        assert 5 in marked and W[5]>0 and step(5)==5
        print('Pin at 5:', end=' ')
    print('New signed balance and membership verified through', limit)


if __name__ == '__main__':
    route()
    endpoints(4096)
    endpoints(4096, True)
