"""Small adversarial cases. Independent of the large-start sieve."""
from fractions import Fraction


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def trace(n, length):
    x, u, X = n, Fraction(1), Fraction(n)
    for t in range(1, length+1):
        if x % 2:
            X += u/3
            u /= 3
            x = 3*x+1
        check(x % 2 == 0, x)
        x //= 2
        u *= 2
        check(X == x*u, (n,t))
        yield x,u,X


# The equality X=U is exactly the integer hit. Test the strict inequality separately.
for n in range(1,1001):
    for x,u,X in trace(n,60):
        check((X == u) == (x == 1), (x,u))
        check((X < n*u) == (x < n), (x,u))
print('60000 rational comparisons passed for each of the two tests.')

seven = list(trace(7,8))
check([x for x,_,_ in seven] == [11,17,26,13,20,10,5,8], seven)
check(next(t for t,(_,u,_) in enumerate(seven,1) if u>1) == 7, seven)
check(seven[-1][:2] == (8,Fraction(256,243)), seven)
print('Start 7 drops at step 7, then exceeds 7 at step 8 despite U>1.')

# Any fixed number of final senary digits can hide the next parity.
for k in range(1,129):
    m, n = 6**k-1, 6**(k+1)-1
    check(m % 6**k == n % 6**k and (m-n)%5 == 0, k)
    x = list(trace(m,k))[-1][0]
    y = list(trace(n,k))[-1][0]
    check((x,y) == (9**k-1,6*9**k-1) and x%2 != y%2, k)
print('128 senary suffix collisions confirmed.')

# Compare the analytic cap to exhaustive enumeration of first-crossing words.
best = {}
frontier = [(1,0,0)]
for t in range(1,21):
    nxt = []
    for p,a,c in frontier:
        for P,A,C in [(p,a,c),(3*p,a+1,3*c+2**(t-1))]:
            if P < 2**t:
                best[A] = max(best.get(A,0),C)
            else:
                nxt.append((P,A,C))
    frontier = nxt
for a,c in best.items():
    predicted = sum(3**(a-i-1) * 2**((3**i).bit_length()-1) for i in range(a))
    check(c == predicted, (a,c,predicted))
print('All first-crossing words through 20 steps matched the predicted maxima.')
