"""Independent exact certificate. Uses interval endpoints, not a sampled grid."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product

# (width multiplier, lower cell, upper cell, weight), cells in 48ths
rows = [
    (2,3,9,Q(4,15)), (2,9,12,Q(8,45)), (2,18,27,Q(11,45)),
    (2,27,36,Q(37,135)), (2,36,48,Q(1,3)),
    (3,0,4,Q(1,5)), (3,16,24,Q(11,60))
]
events = defaultdict(Q)
mass = Q()
for k, i, j, weight in rows:
    assert 0 < weight <= Q(1,3)
    mass += Q(j-i,48)*weight
    for shift, scale in [(0,1), (1,k), (0,k+1)]:
        for edge, sign in [(i,1), (j,-1)]:
            u = (Q(edge,48)+shift)/scale
            assert 0 <= u <= 1 and 576 % u.denominator == 0
            events[u] += sign*scale*weight
load = area = last = peak = Q()
for u in sorted(events):
    area += load*(u-last)
    load += events[u]
    assert 0 <= load <= 1
    peak = max(peak,load)
    last = u
assert load == 0 and area == 3*mass and mass == Q(49,180)
print('mass',mass,'peak',peak,'load integral',area,'directed bound',(1-mass)/2)

# Integer edge errors at y=ki+r. Each index i lies in one group per k.
# E3 includes residual error at 2i+1 as well as errors internal to 3i..3i+2.
for k in (2,3,4):
    for bits in product((0,1),repeat=k+1):
        vals, root = bits[:-1], bits[-1]
        if k!=3 and vals[0]!=root:
            continue
        actual=sum(v!=root for v in vals)
        bound=(k-1)*sum(v!=w for v,w in zip(vals,vals[1:]))
        if k==3:
            bound += 3*(vals[-1]!=root)
        assert actual<=bound
print('All local halving, tripling and quadrupling error inequalities passed.')
