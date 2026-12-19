"""Trevor Ponto's terminal digit. Exact controls for the grid model. No floating point."""
from fractions import Fraction as F
from math import gcd
from itertools import product
from collections import Counter
import json

def c(k,b):
    return 0 if k==0 else 1+(k-1)%(b-1)

def colour(r,s,b):
    if r==0:
        assert s.denominator==1 and s>=0
        return ('tail' if s else 'zero',c(int(s),b))
    assert r>0
    u=(b-1)*r
    while u.denominator!=1:
        assert gcd(u.denominator,b)>1
        u*=b
    return ('head',c(int(u),b))

def merge(a,d,b):
    if a[0]==d[0]: return a[0],c(a[1]+d[1],b)
    return max((a,d),key=lambda x:['zero','tail','head'].index(x[0]))

def check(b):
    counts=Counter()
    # Use decimal words directly, independent of the two-coordinate formulas
    z=0
    for n in range(1,101):
        z=b*z+1
        assert (b-1)*z+1==b**n
        if b==10: assert 3*int('3'*n)+1==10**n
        counts['remainder']+=1
    for n in range(1,26):
        assert gcd(b**n-1,b**(n+1)-1)==b-1
        for m in range(1,81):
            assert (all((b**i-1)%m==0 for i in (n,n+1)))==((b-1)%m==0)
            counts['divisibility']+=1
    # Generate germs from a numerator p at depth two and a constant next digit d.
    inputs=[]
    for p,d in product(range(-3,9),range(-2*b,2*b+1)):
        r=F((b-1)*p+d,(b-1)*b*b)
        s=F(-d,b-1)
        v=p
        for n in range(2,12):
            assert r*b**n+s==v
            v=b*v+d
            counts['grid']+=1
        if r<0 or (r==0 and s<0): continue
        assert colour(r,s,b)==colour(r/b,s,b)==colour(r,b*s,b)
        inputs.append((r,s))
    inputs+= [(F(0),F(i)) for i in range(1,2*b+2)]
    colours={colour(r,s,b) for r,s in inputs}
    assert len(colours)==2*b-1
    for (r,s),(u,t) in product(inputs,repeat=2):
        assert colour(r+u,s+t,b)==merge(colour(r,s,b),colour(u,t,b),b)
        counts['sum']+=1
    for a,d,e in product(colours,repeat=3):
        assert merge(merge(a,d,b),e,b)==merge(a,merge(d,e,b),b)
        counts['associativity']+=1
    # Squaring repeated ones and rounding down at the original depth
    if b>2:
        p=[((b**n-1)//(b-1))**2//(b**n) for n in range(1,3*b+1)]
        diff=[y-b*x for x,y in zip(p,p[1:])]
        assert len(set(diff))>1
        counts['square_digit_changes']=sum(x!=y for x,y in zip(diff,diff[1:]))
    return dict(counts,observed_classes=len(colours),positive_tail_classes=b-1)
if __name__=='__main__':
    out={b:check(b) for b in (2,3,4,5,7,8,10,12,16)}
    print(json.dumps(out,indent=2))

