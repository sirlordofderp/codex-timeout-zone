"""Independent finite audit with a flat 2^14 table and ordinary Collatz steps."""
from collections import Counter
from pathlib import Path
import json


def check(test, msg):
    if not test:
        raise ArithmeticError(msg)


def audit_bounds(limit):
    # Track consecutive powers of two by doubling. Do not use bit_length.
    p, d, c, best = 1, 1, 0, 0
    rows = []
    for a in range(1, limit+1):
        check(d <= p < 2*d, a)
        c = 3*c+d
        p *= 3
        while 2*d <= p:
            d *= 2
        q, r = divmod(c, 2*d-p)
        if q > best:
            best = q
            rows.append((a, q))
        check(c == q*(2*d-p)+r and 0 <= r < 2*d-p, a)
    return rows


def direct(n):
    y, p, d, t = n, 1, 1, 0
    while True:
        if y % 2:
            y = 3*y+1
            p *= 3
        y //= 2
        d *= 2
        t += 1
        if y < n:
            check(d > p, ('drop', n, t))
            return t
        if d > p or t > 10_000:
            raise ArithmeticError(('miss', n, t, y))


def audit_range(maximum):
    width = 14
    mod = 2**width
    totals = Counter()
    remaining = []
    # Flat enumeration of residue classes. No recursive pruning.
    for low in range(2, mod+2):
        y, p = low, 1
        for j in range(1, width+1):
            if y % 2:
                p *= 3
                y = 3*y+1
            y //= 2
            if y < low or p < 2**j:
                check(y < low and p < 2**j, ('prefix', low, j))
                totals[j] += 1 + (maximum-low)//mod
                break
        else:
            remaining.append(low)
    for r in remaining:
        for n in range(r, maximum+1, mod):
            totals[direct(n)] += 1
    return {str(k): v for k, v in totals.items()}


if __name__ == '__main__':
    data = json.loads(Path(__file__).with_name('results.json').read_text())
    check(data['odd_limit'] == 25000, 'horizon')
    rows = audit_bounds(25000)
    check(rows == [(a,b) for a,_,b in data['records']], 'records')
    top = rows[-1][1]
    check(top == data['cutoff'], 'maximum')
    counts = audit_range(top)
    check(counts == data['finite_check']['histogram'], 'histogram')
    check(sum(counts.values()) == top - 1, 'coverage')
    print('PASS. All cutoff records and the full first-drop histogram matched.')
    print('Starts:', top-1, 'Maximum halving count:', max(map(int, counts)))
