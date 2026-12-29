"""Exact windows. Counts come from first entry into {1,2}, never from a timeout."""
from functools import lru_cache
from itertools import chain

def check(ok):
    if not ok:
        raise ValueError('control failed')

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

@lru_cache(None)
def entry(x):
    return 0 if x<=2 else 1+entry(step(x))

def windows(values,w):
    return [min(values[i:i+w]) for i in range(len(values)-w+1)]

def example(n,H):
    X=1<<n
    w=(n-1).bit_length()
    check(w==n.bit_length())
    even=[entry(i) for i in range(X,2*X)]
    odd=[entry(3*i+2) for i in range(X,2*X)]
    merged=list(chain.from_iterable(zip(even,odd)))
    check(merged==[entry(i)-1 for i in range(2*X,4*X)])
    a,b=max(windows(even,w)),max(windows(odd,w))
    bad=[2*X+i for i,x in enumerate(windows(merged,w)) if x>H]
    check(max(a,b)<=H and len(bad)**5>n+1)
    print(n,H,w,a,b,bad,merged[bad[0]-2*X:bad[0]-2*X+w])

def main():
    for args in [(5,43),(12,115)]:
        example(*args)
    X=8192
    E={i for i in range(X,2*X) if entry(i)>171}
    O={i for i in range(X,2*X) if entry(3*i+2)>171}
    check((len(E),len(O),len(E&O))==(1,8,1))
    print('single-slot excess over independence',X*len(E&O)//(len(E)*len(O)))
    for q in range(10000):
        u=4*q+2
        check(step(step(u))==step(step(3*u+2))==3*q+2)
    print('10000 shared-source controls passed')

if __name__=='__main__':
    main()
