"""Exact cycle screens. No floating point or orbit search at large scales."""
import json
from fractions import Fraction as Q


def require(ok, witness):
    if not ok:
        raise ValueError(witness)


def window(minimum, limit):
    L = minimum-3
    require(3*limit < 511*L, "check multiple possible periods")
    w, z, d = 1, 1, 1
    survivors = []
    extra = []
    for a in range(1, limit+1):
        w *= 3
        p = w.bit_length()
        keep = L << (9*p) <= (L+3*a)*w**9
        if keep:
            survivors.append([a, p])
        if a <= 1024:
            z *= 3*minimum+1
            d *= minimum
            old = (d << p) <= z
            if not old:
                require(not keep, (minimum, a, p))
            if old and not keep:
                extra.append([a,p])
    for (a,_), (b,_) in zip(survivors, survivors[1:]):
        if b <= 4*L:
            require(b-a >= 2, (a,b))
        if 5*b <= 3*L:
            require(b-a >= 5, (a,b))
    return dict(minimum=minimum,through=limit,passed=len(survivors),
                first=survivors[:10],extra_rejections_through_1024=extra)


def log_bounds(x, terms=60):
    # log x = 2 atanh((x-1)/(x+1)). Majorize the positive tail geometrically.
    t = (x-1)/(x+1)
    require(0 < t < 1, x)
    lo = sum(2*t**(2*i+1)/(2*i+1) for i in range(terms))
    return lo, lo + 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))


def very_large():
    # An odd COUNT of the form 2^N+1. M is a lower bound on the cycle minimum.
    M = 2**71
    a = M+1
    p = 3742386895005421916114
    l2,h2 = log_bounds(Q(2))
    l3,h3 = log_bounds(Q(3))
    lo,hi = p*l2-a*h3, p*h2-a*l3
    require(Q(272,1000) < lo < hi < Q(273,1000) < l2, "first power")
    # log(1+x) >= x/(1+x) proves that the old ceiling admits this pair.
    require(hi < Q(a,3*M+1), "old ceiling")
    # exp(lo)>1+lo>5/4. Larger periods make the lower bound even larger.
    require(1+lo > Q(5,4) and (M-3)*5**9 > (M-3+3*a)*4**9, "new ceiling")
    return dict(minimum=M,odd_count=a,first_period=p,log_ratio_interval=["0.272","0.273"])


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def run():
    for i in range(128):
        for r in (7,11,15):
            start = x = 16*i+r
            for j in range(240):
                x = step(x)
                if x < start:
                    break
            require(x < start, start)
    for b in (2, 4, 6, 10, 144):
        for t in (2, 3, 71, 1000, 8192):
            H = b**t
            y = step(step(H+1))
            require(4*y == 3*H+4 and y < H+1, (b,t))
    # Exact constants in the written spacing consequences.
    require(Q(4,3)**9 > 13 and Q(9,8)**9 > Q(14,5), "spacing constants")
    for gap in range(1,5):
        ratio = 3**gap
        lower = 1 << (ratio.bit_length()-1)
        require(Q(ratio,lower) >= Q(9,8) and Q(2*lower,ratio) >= Q(9,8), gap)
    # Three consecutive exponents in the written plus-one count test.
    require(Q(6,5)**9 > 1+Q(3*2049,2045), "ceiling")
    require(Q(3,4)*Q(6,5)**2 == Q(27,25) and Q(3,4)*Q(27,25)**2 < 1, "triple")
    # Control for the ordinary loop.
    require(step(1) == 2 and step(2) == 1, "original loop")
    require((2**214)*(2048**135) <= 6145**135, "old 135")
    require(2045*2**(214*9) > (2045+405)*3**(135*9), "new 135")
    return {"screens":[window(2048,4096), window(1_000_000,4096)],
            "large_example": very_large()}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
