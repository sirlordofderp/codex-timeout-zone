"""Finite controls on a moving obstruction, using exact integers."""
from fractions import Fraction

RESIDUES = {7, 15, 27, 39, 43, 55, 63, 75, 79, 87, 91, 111, 123, 127, 135}


def step(n):
    return (3*n+1)//2 if n % 2 else n//2


def passes(n):
    if n % 144 not in RESIDUES:
        return False
    x = n
    while x % 2:
        x = step(x)
    return x % 4 == 2


def check(ok, label):
    if not ok:
        raise ValueError(label)


def main():
    for k in range(101):
        t = 7*k+3
        seed = 2**(6*k+3)-1
        check(passes(seed), k)
        y = seed
        for _ in range(t):
            y = step(y)
        check(y > 2, k)
        for b in (2, 3, 6, 10, 145):
            upper = b**t
            for v in [7, seed]:
                position = Fraction(v, upper)
                check(0 < position <= Fraction(1, 2**k), (v, b))
                check(position*upper == v, (k, b))
    # Reuse exact hitting times instead of walking a known tail.
    delay = {1: 0, 2: 0}
    first = 3
    last = 0
    print("k,steps,first_waiting_start,steps_to_loop")
    for k in range(20):
        t = 7*k+3
        while first <= 1_000_000:
            if passes(first):
                path = []
                v = first
                while v not in delay:
                    check(len(path) < 10000, first)
                    path.append(v)
                    v = step(v)
                for x in reversed(path):
                    delay[x] = delay[v]+1
                    v = x
                if delay[first] > t:
                    break
            first += 2
        check(first <= 1_000_000, k)
        check(first <= 2**(6*k+3)-1, k)
        if first != last:
            print(k, t, first, delay[first], sep=",")
        last = first


if __name__ == "__main__":
    main()
