"""All equivalence relations on ten symbols, checked without external packages."""
from fractions import Fraction
from itertools import product

def partitions(prefix=(0,)):
    if len(prefix)==10:
        yield prefix
        return
    for v in range(max(prefix)+2):
        yield from partitions(prefix+(v,))

def code(n):
    return 0 if n==0 else 1+(n-1)%9

def compatible(p):
    # Congruence for the generator implies congruence under all translations.
    nxt={}
    for i,j in enumerate(p):
        value=p[code(i+1)]
        if nxt.setdefault(j,value)!=value:
            return False
    return True

def main():
    if not __debug__: raise RuntimeError("Assertions are required")
    count=0
    survivors=[]
    for p in partitions():
        count+=1
        if not compatible(p): continue
        survivors.append(p)
        for i,j,k in product(range(10),repeat=3):
            if p[i]==p[j]:
                assert p[code(i+k)]==p[code(j+k)]
        assert (len(set(p))==10)==(p[0]!=p[9] and p[1]!=p[4])
    assert count==115975 and len(survivors)==6
    print("Partitions",count)
    for p in survivors:
        print("  classes for 0..9",p,"distinct",len(set(p)))
    print("Compatible",len(survivors))
    print("Separate 0 from 9 and 1 from 4",sum(p[0]!=p[9] and p[1]!=p[4] for p in survivors))
    for n in range(1,201):
        assert Fraction(10,10**(n+1))==Fraction(1,10**n)<Fraction(10,10**n)
        for m in range(1,101):
            assert code(m)==code((10**n)*m)==code(m+9)
    print("200 rational depth tests and 20000 checks of decimal normalization passed")
if __name__=="__main__": main()
