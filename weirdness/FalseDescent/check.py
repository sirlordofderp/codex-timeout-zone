"""Exact finite checks. The infinite constructions are proved in the note."""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
import json
from pathlib import Path

Z = (Q(0), 0)
W = (Q(0), 1)

def add(x,y):
    return x[0]+y[0], max(x[1],y[1])

def mul(x,y):
    return x[0]*y[0], int(x!=Z and y!=Z and (x[1] or y[1]))

def digit(n):
    return 0 if n==0 else 1+(n-1)%9

def check():
    vals = [(Q(v),b) for v in (0,'1/100','1/10','1/3','1/2',1,2,3,9,10,100) for b in range(2)]
    assert min(x for x in vals if x!=Z)==W
    assert [x for x in vals if mul((10,0),x)==W]==[W]
    assert add(W,W)==mul(W,W)==W and add((1,0),W)>(1,0)
    counts=Counter()
    for x,y,z in product(vals,repeat=3):
        assert add(add(x,y),z)==add(x,add(y,z))
        assert mul(mul(x,y),z)==mul(x,mul(y,z))
        assert mul(x,add(y,z))==add(mul(x,y),mul(x,z))
        if x<=y:
            assert add(x,z)<=add(y,z) and mul(x,z)<=mul(y,z)
        counts['cut_triples']+=1
    for a,b in product(range(1,10),repeat=2):
        for m in range(1,301):
            if digit(m)==digit(a+b):
                # At a common scale one decimal place deeper.
                u,v=a,10*m-a
                assert u>0 and v>0 and digit(u)==a and digit(v)==b
                assert Q(u+v,10)==m
                counts['sum_splits']+=1
            if digit(m)==digit(a*b):
                # Can a representative with the right product label
                # actually be factored into the specified two labels?
                if a%3 and not b%3:
                    left,right=a,b
                elif b%3 or a==9:
                    left,right=b,a
                else:
                    left,right=a,b
                base=1 if left%3 else 3 if left!=9 else 9
                found=False
                for k in range(6):
                    u=base*2**k
                    v,rem=divmod(m*10**6,u)
                    if rem==0 and digit(u)==left and digit(v)==right:
                        assert Q(u*v,10**6)==m
                        found=True
                        break
                if a%3 or b%3:
                    predicted=True
                elif a!=9 and b!=9:
                    predicted=(m-a*b)%27==0
                else:
                    predicted=m%(81 if a==b==9 else 27)==0
                assert found==predicted,(m,a,b)
                if not found:
                    counts['impossible_product_splits']+=1
                counts['product_attempts']+=1
    log=[]
    for n in range(1,101):
        p=Q(1,10**n)
        q=Q(1,10**(n+1))
        assert p>q>0
        assert mul((Q(1,10),0),W)==W
        log.append(dict(step=n,raw_before=str(p),raw_after=str(q),
                        raw_difference=str(p-q),boundary_before='W',boundary_after='W',
                        boundary_equal=True,threshold=None))
    return dict(counts=counts,trace=log)

if __name__=='__main__':
    report=check()
    print(report['counts'])
    Path(__file__).with_name('checks.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')

