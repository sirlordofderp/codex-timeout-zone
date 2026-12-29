"""Finite checks for the critical-window bound. Integer arithmetic only."""
from collections import Counter
from math import isqrt


def critical(n):
    r = 0
    while 4**(r+1) <= 4**n * 3**(r+1):
        r += 1
    return r


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def pin_check(d):
    a = 2**(d+1)-1
    assert a%3 and step(a)-a == 2**d
    # Exact phase equality for the generator of every dyadic level <= d.
    assert all((step(a)-a)%(2**i) == 0 for i in range(d+1))
    assert (step(a)-a)%(2**(d+1)) == 2**d
    # The first changed decision of the path starting at a.
    u = a
    for j in range(d+1):
        assert u%2 == 1
        u = step(u)
    assert u%2 == 0


def calc(n,pin):
    x = 2**n
    r = critical(n)
    t = n
    dist = Counter(range(1,x+1))
    left = right = outside = 0
    for j in range(r+t):
        if j == r:
            bits = sum(v.bit_length()*w for v,w in dist.items())
            initial = dist.copy()
        nxt = Counter()
        for v,w in dist.items():
            z = pin if v == pin else step(v)
            nxt[z] += w
            if j >= r-t:
                sig = (2*(v%2)-1)*w
                if j < r:
                    left += sig
                else:
                    right += sig
                    outside += w*(v>2)
        dist = nxt
    assert sum(dist.values()) == x
    assert right <= outside+x
    assert outside <= 9*right+10*bits
    # Replay the window independently by launch, retaining exact endpoint costs.
    d = 1+isqrt((n*bits)//x)
    approx = tail = 0
    for v in initial:
        u = v
        e = b = 0
        for _ in range(t):
            e += 2*(u%2)-1
            b += u>2
            u = pin if u == pin else step(u)
        assert b <= 9*e+10*v.bit_length() and e <= b+1
        z = 1+(v-1)%(2**d)
        tail += initial[v]*(z!=v)
        for _ in range(t):
            approx += initial[v]*(2*(z%2)-1)
            z = pin if z == pin else step(z)
    assert abs(right-approx) <= 2*t*tail
    assert d*tail <= bits
    print(n,r,pin or "-",bits,left,right,outside,dist[pin],d,tail,approx)


if __name__ == "__main__":
    for d in range(2,257,2):
        pin_check(d)
    print("128 pinned edges pass exact visibility tests")
    print("bits R pin total_entry_bits signed_before signed_after outside pinned_end depth tail projected_after")
    for n in [8,12,16,18]:
        for pin in [None,7,31,127]:
            calc(n,pin)
