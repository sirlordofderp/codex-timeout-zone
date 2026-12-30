"""Exact planning checks. No orbit cutoff or trajectory sweep."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

a,b = F(177,500), F(46,25)
lam = a+b/3
assert lam == F(1451,1500)
K=1024
D=1024
slop=1+F(1,D*isqrt(K))
assert a*a >= slop**2/8 and b*b >= slop**2*F(3*K,2*K-1)**3

def depth(x):
    k=0
    while x>=3:
        x//=3
        k+=1
    return k

@lru_cache(None)
def L(j,x):
    if not j:
        return F(1)
    p=3**(j-1)
    return a*L(j-1,2*x%p)+(b*L(j-1,((2*x-1)//3)%p) if x%3==2 else 0)

def layer(j,x):
    return L(j,x%3**j)

@lru_cache(None)
def A(x):
    return sum(layer(j,x) for j in range(depth(x)+1))*D/(x*(1+isqrt(D*D*x-1)))

def r(x):
    return A(x)-A(2*x)-(A((2*x-1)//3) if x%3==2 else 0)

def cell(u):
    x=2*u
    yield x
    while x%3==2:
        x=(2*x-1)//3
        yield x

@lru_cache(None)
def R(u):
    return A(2*u)-sum(A(2*x) for x in cell(u))

def T(x):
    return (3*x+1)//2 if x%2 else x//2

def G(x):
    while x%2:
        x=T(x)
    return x//2

def main():
    for j in range(9):
        assert sum(L(j,x) for x in range(3**j)) == (3*lam)**j
    print('Full period means checked at depths 0..8')
    for u in range(1,4097):
        xs=list(cell(u))
        assert all(G(x)==u for x in xs)
        assert R(u)==sum(r(x) for x in xs)
        for x in xs:
            if x>=K:
                k=depth(x)
                w=F(D,x*(1+isqrt(D*D*x-1)))
                assert r(x)>=w*(1-layer(k+1,x)-layer(k+2,x))
    print('Cell identities and applicable residual bounds checked on cells 1..4096')
    assert list(cell(1031)) == [2062] and R(1031)<0 and R(2062)<0
    for lo in (1024,4096,16384):
        debt=[u for u in range(lo,2*lo) if R(u)<=0]
        live=debt[:]
        sizes=[len(live)]
        blocked=[u for u in debt if all(R(v)<=0 for v in cell(u))]
        for h in range(1,5):
            live=[u for u in live if sum(credit(v,h) for v in cell(u))<=-R(u)]
            sizes.append(len(live))
        print('block',lo,'counts at depth 0..4',sizes,'blocked',len(blocked),'examples',blocked[:3])

@lru_cache(None)
def credit(v,h):
    if h==0 or R(v)<=0:
        return F(0)
    return R(v)+sum(credit(x,h-1) for x in cell(v))

if __name__=='__main__':
    main()
