"""Finite controls for the signed lifting lemma and the record statistic."""
from itertools import product
from math import gcd


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def lift_tests():
    count = 0
    for m in range(1, 8):
        for r in range(1, 1 << m, 2):
            for c in range(9):
                w = next(r+(j << m) for j in range(9) if (r+(j << m)) % 9 == c)
                y, odds = w, 0
                for _ in range(m):
                    odds += y % 2
                    y = step(y)
                mod = 9*3**odds
                assert gcd(y, 3) == 1
                for sign in (1, -1):
                    j, z = 0, sign
                    while (z-y) % mod:
                        j += 1
                        assert j <= mod
                        z *= 2
                    x = w+((z-y)//3**odds << m)
                    assert x % 9 == c and x % (1 << m) == r and sign*x > 0
                    for _ in range(m):
                        x = step(x)
                    assert x == z
                    count += 1
    print('Signed binary and ternary lifts:', count)


def g(w):
    return max(map(len, w.split('1')[1:-1]), default=0) % 2 == 0


def counts(n):
    # A[k][l] counts length-l strings ending in 1, max enclosed run at most k.
    A = []
    for k in range(n):
        a, window = [0], 0
        for length in range(1, n+1):
            a.append(1+window)
            window += a[-1]
            if length > k+1:
                window -= a[length-k-1]
        A.append(a)
    out = [0, 0]
    for k in range(1, n):
        for j in range(k):
            if (j-k) % 2:
                out[j%2] += A[j][n-k] - (A[j-1][n-k] if j else 0)
    return out


def main():
    lift_tests()
    for n in range(1, 15):
        raw = [0, 0]
        for bits in product('01', repeat=n):
            w = ''.join(bits)
            if g(w) != g(w+'1'):
                raw[int(not g(w))] += 1
        assert raw == counts(n)
    print('Direct enumeration agrees with recurrence for widths 1 through 14')
    print('n, n*Pr[1 to 0], n*Pr[0 to 1] for appending a fair bit to the record statistic')
    for n in (32, 64, 128, 256, 512):
        print(n, *[round(n*x/2**(n+1), 6) for x in counts(n)])


if __name__ == '__main__':
    main()
