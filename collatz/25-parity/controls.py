"""Exact finite controls. Run with Python 3.10+ and assertions enabled."""
from collections import Counter
from fractions import Fraction


def step(x, pin):
    if x == pin:
        return x
    return (3*x+1)//2 if x%2 else x//2


def run(n, pin=None):
    X = 1 << n
    dist = Counter(range(1,X+1))
    sign = contrast = hits = 0
    for i in range(2*n*n):
        if i%2 == 0:
            contrast += sum(w*((x%4 == 3)-(x%4 == 0)) for x,w in dist.items())
        change = sum(w*(2*(x%2)-1) for x,w in dist.items())
        sign += change
        if pin is None and i < n:
            assert change == 0
        new = Counter()
        for x,w in dist.items():
            new[step(x,pin)] += w
        dist = new
        if i%2:
            assert sign == 2*contrast
        if i+1 in (n,2*n*n):
            t = i+1
            assert sum(dist.values()) == X
            if pin:
                hits = dist[pin]
            print(n, pin or "-", t, sign, hits, Fraction(9*sign+10*n*X,t*X))


if __name__ == "__main__":
    print("bits pin horizon signed_excess pinned_at_end normalized_bound")
    for n in (6,8,10,12,14,16):
        run(n)
        run(n,7)
    # The extreme residue class defeats any fixed number of extra prefix tests.
    for k in range(1,257):
        x = 2**k - 1
        for _ in range(k):
            assert x%2
            x = step(x,None)
        assert x+1 == 3**k
    print("All-odd prefixes checked through 256 steps")

    for h in range(3,13):
        size = 2**h
        v = list(range(1,size+1))
        words = [0]*size
        for i in range(h):
            words = [w+((x%2)<<i) for w,x in zip(words,v)]
            v = [step(x,None) for x in v]
        assert len(set(words)) == size
        n = h//3
        sample = 2**n
        assert {w%sample for w in words[:sample]} == set(range(sample))
        worst = [i+size-sample for i in range(sample)]
        assert {w%sample for w in worst} == set(range(sample))
        assert sum(2*w.bit_count()-h for w in worst) == (h-n)*sample
        assert sum((2*w.bit_count()-h)**2 for w in words) == h*size
    print("Full-word energy and adversarial permutation checked for depths 3..12")
    # Numerical cross-check only. Earlier decisions and counts are integers.
    from cmath import exp, pi
    from functools import lru_cache

    starts = list(range(1,33))

    @lru_cache(None)
    def fourier(j,s):
        if j == 0:
            return sum(exp(2j*pi*s*x) for x in starts)/len(starts)
        f = lambda v: fourier(j-1,v % 1)
        return (f(s/2)+f((s+1)/2)+exp(1j*pi*s)*(f(3*s/2)-f((3*s+1)/2)))/2

    v = starts[:]
    for j in range(12):
        assert abs(fourier(j,0.5)-sum(1-2*(x%2) for x in v)/len(v)) < 1e-10
        v = [step(x,None) for x in v]
    print("Fourier recurrence agrees numerically through time 11 for 32 starts")
