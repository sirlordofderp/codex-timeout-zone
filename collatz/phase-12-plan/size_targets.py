"""Size the proposed tests using integer arithmetic. No trajectory search."""
from math import lcm


def check(ok, message):
    if not ok:
        raise ValueError(message)


def upper(a, p):
    d = (1 << (9*p)) - 3**(9*a)
    check(d > 0, (a, p))
    c = 3*a*3**(9*a)
    u = 3+c//d
    check((u-3)*d <= c < (u-2)*d, u)
    return u


def first_screen(m):
    return m % 16 in (7, 11, 15) and m % 3 != 0


def predecessor_clears(m, certified):
    return m % 3 == 2 and (2*m-1)//3 <= certified


def count(lo, hi, certified):
    candidates = [m for m in range(lo, hi+1) if first_screen(m)]
    kept = [m for m in candidates if not predecessor_clears(m, certified)]
    # Cross-check the interval counts by splitting into progressions.
    mod = lcm(16, 3)
    first = last = 0
    for r in range(mod):
        if not first_screen(r):
            continue
        def size(lower):
            return max(0, (hi-r)//mod - (lower-1-r)//mod)
        first += size(lo)
        # 2m = 3u+1. Keep the predecessor case iff 2m > 3*certified+1.
        last += size(max(lo, (3*certified+1)//2+1) if r%3 == 2 else lo)
    check((first,last) == (len(candidates),len(kept)), (lo,hi))
    return first, last


if __name__ == "__main__":
    print("odd_count,period,lower,upper,local,after_certified_predecessor")
    for a,p,lo,cert in [(94,149,2048,0),(2966,4701,1000001,1000000),
                        (3631,5755,1000001,1000000)]:
        hi = upper(a,p)
        print(a,p,lo,hi,*count(lo,hi,cert),sep=",")
    check(first_screen(1500011) and not predecessor_clears(1500011,1000000), "edge")
    check(3*1000007+1 == 2*1500011, "predecessor")
    check(2**9*3**7 > 1500011-1000001, "unique lift")
