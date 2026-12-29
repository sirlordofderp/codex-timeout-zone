"""Exact parity-word enumeration and symbolic merger controls, Python 3."""
from itertools import product
from functools import lru_cache
from collections import Counter
import json

def check(condition):
    if not condition:
        raise ArithmeticError("failed identity")

def bias(w):
    u = 0
    for i,c in enumerate(w):
        u = 3*u if c=="O" else u+(1<<i)
    return u

@lru_cache(None)
def maximum(h,u):
    if not h:
        return 0 if not u else -1
    best = -1
    if u>=1<<(h-1):
        best = maximum(h-1,u-(1<<(h-1)))
    if u%3==0:
        previous = maximum(h-1,u//3)
        if previous >= 0:
            best = max(best,1+previous)
    return best

def census(h):
    words = ["E"+"".join(t) for t in product("EO",repeat=h-1)]
    best = {}
    for w in words:
        u = bias(w)
        if u not in best or best[u].count("O") < w.count("O"):
            best[u] = w
    hist = Counter()
    for w in words:
        u = bias(w)
        a = best[u].count("O")
        check(a==maximum(h,u))
        if w.startswith("EO"):
            hist[a-w.count("O")] += 1
            if a>w.count("O"):
                verify(max(27,2*h),w,best[u])
    maximum.cache_clear()
    return dict(sorted(hist.items()))

def follow(n,w):
    for c in w:
        check(n%2==int(c=="O"))
        n = (3*n+1)//2 if n%2 else n//2
    return n

def verify(b,w,v):
    h = len(w)
    g = v.count("O")-w.count("O")
    check(h==len(v) and 0<g<b and bias(w)==bias(v))
    mod = 2**h
    q = (-bias(w)*pow(3,-b-w.count("O"),mod))%mod
    q += mod*((pow(2,-b,3**27)-q)*pow(mod,-1,3**27)%3**27)
    n = (q<<b)-1
    y = (n+1)//2**g-1
    check(q%3!=0 and q%2==1 and n%3**27==0 and 0<y<n)
    check(follow(n,"O"*b+w)==follow(y,"O"*(b-g)+v))
    return {"n":n,"y":y,"i":b+h,"j":b-g+h}

if __name__=="__main__":
    result = {h:census(h) for h in (8,12,16,18)}
    for b in (27,40,140):
        for k in (0,1,4,11,27,90,256):
            verify(b,"EOOEEEE"+"O"*k+"EO","EOOOE"+"O"*(k+2)+"EE")
        for e,v in [(5,"EOEOOOEE"),(11,"EOEEOOEOEEOOEE"),(15,"EOEOEEOEOEOOOEEOEE")]:
            verify(b,"EO"+"E"*e+"O",v)
    print(json.dumps({"gains":result,"example":verify(27,"EOEEEEEO","EOEOOOEE")},indent=2))
