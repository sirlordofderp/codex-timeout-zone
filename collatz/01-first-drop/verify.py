"""Exact finite checks for the moving unit. Python 3.10+, no dependencies."""
from collections import Counter
import json

LIMIT = 25_000
SPLIT = 18


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def bounds(limit):
    p, cap, maximum = 1, 0, 0
    records = []
    for a in range(1, limit + 1):
        cap = 3*cap + (1 << (p.bit_length() - 1))
        p *= 3
        first = p.bit_length()
        gap = (1 << first) - p
        cutoff = cap // gap
        if cutoff > maximum:
            maximum = cutoff
            records.append([a, first, cutoff])
    return maximum, records


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def certify(maximum, split):
    """Residues r modulo 2^j, with T^j(r+q*2^j) = s+q*p."""
    histogram = Counter()
    early_classes = 0
    individual = 0
    last = (0, 0)
    stack = [(0, 1, 0, 1, 0)]
    while stack:
        r, d, s, p, j = stack.pop()
        if r > maximum:
            continue
        # Least represented starting value >= 2.
        q0 = max(0, (2-r+d-1)//d)
        low = r + d*q0
        if low > maximum:
            continue
        if d > p:
            # The difference between start and endpoint increases with q.
            require(s+p*q0 < low, (r, d, s, p, j, low))
            count = (maximum-low)//d+1
            histogram[j] += count
            early_classes += 1
            last = max(last, (j, low+(count-1)*d))
            continue
        if j == split:
            for n in range(low, maximum+1, d):
                individual += 1
                x = s + p*((n-r)//d)
                power = p
                t = j
                # 2^t > power iff t >= power.bit_length().
                while t < power.bit_length():
                    if x & 1:
                        x = (3*x+1)//2
                        power *= 3
                    else:
                        x //= 2
                    t += 1
                    require(t <= 10_000, ('unresolved', n, t))
                require(x < n, ('failed crossing', n, t, x))
                histogram[t] += 1
                last = max(last, (t, n))
            continue
        for bit in (0, 1):
            y = s + bit*p
            stack.append((r+bit*d, 2*d, step(y), 3*p if y%2 else p, j+1))
    require(sum(histogram.values()) == maximum-1, 'coverage')
    return dict(starts=maximum-1, early_classes=early_classes, individual=individual,
                longest_crossing_and_largest_tied_start=last, histogram=dict(sorted(histogram.items())))


def main():
    maximum, records = bounds(LIMIT)
    result = certify(maximum, SPLIT)
    print(json.dumps(dict(odd_limit=LIMIT, split=SPLIT, cutoff=maximum,
                          records=records, finite_check=result), indent=2))


if __name__ == '__main__':
    main()
