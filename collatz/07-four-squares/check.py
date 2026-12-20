"""Independent finite checks with Python integers and exact fractions."""
from fractions import Fraction
from itertools import product
from math import isqrt


def require(ok, witness):
    if not ok:
        raise ArithmeticError(witness)


def step(n):
    return n // 2 if n % 2 == 0 else (3*n + 1) // 2


def iterate(n, t):
    for _ in range(t):
        n = step(n)
    return n


def passes(n):
    return n % 16 in (7, 11, 15) and n % 9 in (0, 1, 3, 6, 7)


def mark(x, n):
    return n == 0, n % (x - 1)


def square_sum(x, roots):
    terms = [mark(x, a) for a in roots]
    return all(z for z, _ in terms), sum(r*r for _, r in terms) % (x-1)


def direct(n):
    if min(iterate(n, i) for i in (1, 2, 4)) < n:
        return False
    for src, t in [(2*(n//3)+1, 1), (8*(n//9)+3, 3)]:
        if 0 < src < n and iterate(src, t) == n:
            return False
    return True


def check():
    live = [r for r in range(144) if passes(r)]
    require(len(live) == 15, live)
    for n in range(2, 144*1000+2):
        require(direct(n) == passes(n), n)
    print("Direct path comparison, 144000 consecutive starts. Survivors mod 144:", live)
    shifts = [d for d in range(1, 145) if all(passes(i) == passes(i+d) for i in range(144))]
    require(shifts == [144], shifts)
    print("Smallest period of this particular screen:", shifts[0])
    # Every root's square and parity repeat after 72. Equal square residues
    # force equal parity. Grouping leaves only the distinct square residues.
    squares = {a*a % 144: a for a in range(72)}
    visited = set()
    kept = set()
    for roots in product(squares.values(), repeat=4):
        n = sum(a*a for a in roots)
        require(square_sum(145, roots) == mark(145, n), roots)
        visited.add(n % 144)
        if passes(n):
            require(sum(a % 2 for a in roots) == 3, roots)
            kept.add(n % 144)
    require(visited == set(range(144)) and kept == set(live), kept)
    print("Ordered square residue tuples:", len(squares)**4, "All 144 sums attained.")
    require(mark(10, 0) != mark(10, 9), "zero")
    require(mark(10, 10) == mark(10, 19), "parity collision")
    pairs = {a*a+b*b:(a,b) for a in range(isqrt(4096)+1) for b in range(a+1)}
    for x in range(2, 4097):
        s = next(s for s in pairs if x-s in pairs)
        roots = pairs[s]+pairs[x-s]
        require(square_sum(x, roots) == mark(x, 1), (x, roots))
        for depth in (1, 2, 7, 31):
            v = sum(Fraction(a, x**depth)**2 for a in roots)
            require(v == Fraction(1, x**(2*depth-1)), (x, depth))
            require(x**(2*depth)*v == x, (x, depth))
    print("PASS. Bases 2 through 4096, depths 1, 2, 7, 31.")


if __name__ == "__main__":
    check()
