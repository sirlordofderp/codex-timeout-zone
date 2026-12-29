"""Exact forward accumulation, with an independent inverse check."""
from fractions import Fraction as F
from math import isqrt
from collections import defaultdict


def step(y):
    return (3*y+1)//2 if y%2 else y//2


def floor_at(x):
    m = isqrt((2*x+1)//3)+1
    return max(3, (2*m+1)//3)


def forward(cap):
    mass = defaultdict(int)
    residual = defaultdict(int)
    for y in range(3, cap+1):
        u = lo = hi = y
        num, odds = 1, 0
        for k in range(cap+1):
            if hi > cap or lo < floor_at(hi):
                break
            if u == hi and k <= u:
                term = F(num, 1 << (2*k))
                mass[u] += term
                if 16*num > 1 << (2*k) and 108*num > 5*u*(1 << (2*odds)):
                    residual[u] += term
            if u%2:
                num *= 9
                odds += 1
            u = step(u)
            lo, hi = min(lo, u), max(hi, u)
    return mass, residual


def inverse(x):
    lo = floor_at(x)
    layer = {x: 1}
    total = 1
    for k in range(1, x+1):
        new = {}
        for u, weight in layer.items():
            if 2*u <= x:
                new[2*u] = weight
            if u%3 == 2 and (2*u-1)//3 >= lo:
                new[(2*u-1)//3] = 9*weight
        if not new:
            break
        total += F(sum(new.values()), 1 << (2*k))
        layer = new
    return total


def discharge(x):
    u = x
    for k in range(1, 10001):
        u = step(u)
        if u < floor_at(x):
            return k
    raise RuntimeError(x)


if __name__ == "__main__":
    mass, residual = forward(1000000)
    assert len(mass) == 999998
    for x in range(3, 5001):
        assert inverse(x) == mass[x]
    print("Forward and reverse agree for 3..5000")
    alarms = sorted(x for x,h in mass.items() if 9*h >= 4*x)
    joint = [x for x in alarms if 4*residual[x] > x]
    print("Also pass the deep slope test",len(joint))
    print("Peak range 3..1000000, alarms", len(alarms))
    print("First", alarms[:10], "last", alarms[-10:])
    print("Longest discharge (steps, peak)", max((discharge(x),x) for x in alarms))
    for c in (1, 2, 4, 8):
        live = [x for x in alarms if discharge(x) > c*x.bit_length()]
        print("Deadline", c, "times bit length, live", len(live), "last", live[-5:])
    # Every m in this range has its full crossing interval inside the pilot.
    for c in (0, 1, 2, 4, 8):
        live = [x for x in alarms if discharge(x) > c*x.bit_length()]
        covered = [m for m in range(3,817)
                   if any(m*m <= x and 2*x <= 3*m*m-2 for x in live)]
        print("m=3..816, deadline factor", c, "covered", len(covered),
              "largest covered", max(covered, default=None))
    print("Joint survivors at 4 steps per binary digit",
          [x for x in joint if discharge(x) > 4*x.bit_length()])
    for j in range(1,6):
        a,b = 10**j, 10**(j+1)
        top = max(range(a,b), key=lambda x: F(mass[x],x))
        print(a,b-1, "alarms", sum(a<=x<b for x in alarms), "worst",top,
              "H/x (rounded)", round(float(mass[top]/top),6))
