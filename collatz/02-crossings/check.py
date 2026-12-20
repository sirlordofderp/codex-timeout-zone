"""Independent rational checks of the two fraction intervals and finite blocks."""
from fractions import Fraction as F
from math import comb


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def log_interval(x, N=60):
    # log x = 2 atanh((x-1)/(x+1)), positive terms for x>1.
    z = F(x-1, x+1)
    total = 2*sum(z**(2*j+1)/(2*j+1) for j in range(N))
    rem = 2*z**(2*N+1)/((2*N+1)*(1-z*z))
    return total, total+rem


def verify(M, p, q, r, s):
    a, b = log_interval(2)
    c, d = log_interval(3)
    # 1/(3M+1) < log(1+1/(3M)) < 1/(3M).
    require(r*q-p*s == 1, 'determinant')
    require(p*b < q*c, 'left bracket')
    require(s*(d+F(1,3*M)) < r*a, 'right bracket')
    u, v = p+r, q+s
    require(v*d < u*a and u*b < v*(c+F(1,3*M+1)), 'mediant')
    print('M',M,'minimum possible numerator and denominator from interval',u,v)


def check_blocks():
    for k in range(14):
        for L in (32, 37, 12345, 2**71+117):
            counts = [0]*(k+1)
            for n in range(L,L+2**k):
                x, odd, least = n, 0, n
                for _ in range(k):
                    odd += x%2
                    x = (3*x+1)//2 if x%2 else x//2
                    least = min(least,x)
                counts[odd] += 1
                require(least<n or 8*odd>=5*k, 'odd proportion')
            require(counts == [comb(k,a) for a in range(k+1)], 'multiplicity')
    require(84375**512 > 65536**512*10**56, 'ratio')
    print('56 block checks passed, including the full odd-count distribution.')
    print('Exact integer check for the 4096-step proportion passed.')


if __name__ == '__main__':
    verify(28*10**18, 9809721694,6189245291,630138897,397573379)
    verify(2**71,103768467013,65470613321,10439860591,6586818670)
    check_blocks()
