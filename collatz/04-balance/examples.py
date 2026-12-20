"""Exact tests for checkpoint IV. Run python examples.py or python examples.py --write."""
import json
import sys
from math import isqrt
from pathlib import Path


def check(ok, *details):
    if not ok:
        raise AssertionError(details)


def path(n, length):
    x, a = [n], [0]
    for _ in range(length):
        v = x[-1]
        a.append(a[-1] + v % 2)
        x.append((3*v+1)//2 if v % 2 else v//2)
    return x, a


def spread(a, stop=None):
    # Directly compare all pairs of windows by taking extrema at each length.
    for k in range(1, len(a)):
        w = [y-x for x,y in zip(a, a[k:])]
        d = max(w)-min(w)
        if stop is not None and d > stop:
            return d
        if k == 1 or d > largest:
            largest = d
    return largest


def upper(t):
    # ceil(t / sqrt(2)), without any floating-point operations
    return 1 + isqrt((t*t-1)//2) if t else 0


def irrational_example():
    n, x, factor, changes = 1, 1, 1, 0
    out = []
    for k in range(4096):
        bit = upper(k+1) - upper(k)
        if x % 2 != bit:
            n += 1 << k
            x += factor
            changes += 1
        check(x % 2 == bit, k)
        x = (3*x+1)//2 if bit else x//2
        if bit:
            factor *= 3
        check(factor >= (1 << (k+1)), k)
        if k+1 in (10, 20, 40, 80, 160, 320, 640, 1280, 2560, 4096):
            K = k+1
            J = K//2
            xs, a = path(n,K)
            check(0 < n <= 2**K and xs[-1] == x and factor == 3**a[-1], K)
            check(a == [upper(t) for t in range(K+1)], K)
            check(spread(a) == 1, K)
            b = a[J]
            # Strict inequality gives floor + 1, even for an integral quotient.
            floor_n = ((1 << (2*J-1)) - b*3**b)//(3**(b+1)) + 1
            check(n >= floor_n and (1 << (J-1)) < 3*xs[J], K)
            out.append(dict(K=K, J=J, a_J=b, start=str(n), bits=n.bit_length(),
                            lower=str(floor_n), guaranteed_bits=floor_n.bit_length(),
                            lifts=changes, midpoint=str(xs[J]), endpoint=str(x)))
    return out


def sweep():
    tested = balanced = eligible = 0
    relaxed = {}
    for n in range(1, 65537):
        xs, a = path(n, 40)
        crosses = next((t for t in range(1,21) if 2**t > 3**a[t]), 21)
        # For each positive seed, test every even length from 4 to 40.
        # Once balance fails, no extension can restore it.
        for J in range(2,21):
            if spread(a[:2*J+1], 1) > 1:
                break
            balanced += 1
            if J % 5 == 0 and n < 2**(2*(J//5)-1):
                tested += 1
                check(1 in xs[:J+1], n, J)
            if crosses > J:
                eligible += 1
                check(2**(J-1) < 3*xs[J], n,J)
                check(2**(2*J-1) < 3**a[J]*(3*n+a[J]), n,J)
        for J in range(2, min(crosses,21)):
            if 2**(2*J-1) >= 3**a[J]*(3*n+a[J]):
                d = spread(a[:2*J+1])
                if str(d) not in relaxed:
                    relaxed[str(d)] = dict(n=n,J=J,a_J=a[J],lhs=2**(2*J-1),
                        rhs=3**a[J]*(3*n+a[J]),prefix=xs[:2*J+1])
    check(eligible > 0 and tested > 0 and relaxed, eligible, tested)
    return dict(seeds=65536,even_lengths=19,balanced=balanced,measured_cases=eligible,
                hit_cases=tested,first_failures_by_spread=relaxed)


def two_choices():
    # At depth j the pairs are the least positive seed and its current endpoint.
    states = [(1,1)]
    smallest = []
    for j in range(12):
        following = []
        for seed, x in states:
            for delta in (19,23):
                lifts = [q for q in range(16) if (27*(x+27**j*q)+delta) % 16 == 0]
                check(len(lifts)==1)
                q, = lifts
                n = seed + 16**j*q
                changed = x + 27**j*q
                xs, a = path(changed,4)
                check(a == ([0,1,2,3,3] if delta==19 else [0,1,2,2,3]))
                check(16*xs[4] == 27*changed+delta)
                following.append((n,xs[4]))
        states = following
        check(len({n for n,x in states}) == 2**(j+1))
        for n,x in states:
            xs,a = path(n,4*(j+1))
            check(xs[-1]==x and 0<n<=16**(j+1))
            check(all(-1 <= 4*b-3*t <= 3 and 2**t<=3**b for t,b in enumerate(a)))
            check(spread(a)<=2)
        smallest.append(min(states)[0])
    return dict(depth=12,words=len(states),minimum_starts=[str(v) for v in smallest])


data = dict(sweep=sweep(), irrational=irrational_example(),blocks=two_choices())
print(data["blocks"])
file = Path(__file__).with_name("examples.json")
if sys.argv[1:] == ["--write"]:
    file.write_text(json.dumps(data, indent=2)+"\n", encoding="utf8")
check(json.loads(file.read_text(encoding="utf8")) == data, "reproduction mismatch")
s = data["sweep"]
print({key: value for key,value in s.items() if isinstance(value,int)})
print("Relaxed failures (spread, seed, half-length)", [(d,r['n'],r['J'])
    for d,r in s["first_failures_by_spread"].items()])
for row in data["irrational"]:
    print(row["K"], row["start"] if row["K"] < 45 else row["bits"],
          row["lower"] if row["K"] < 45 else row["guaranteed_bits"],row["lifts"])

