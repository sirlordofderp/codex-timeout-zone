"""Check finite identities and the deliberate one-edge negative control."""
from collections import Counter
from functools import lru_cache
from math import inf

def check(ok):
    if not ok:
        raise ArithmeticError('failed control')

def T(x):
    return x//2 if x%2==0 else (3*x+1)//2

@lru_cache(None)
def time(x):
    if x < 3:
        return 0
    if x == 5:
        return inf
    return 1+time(T(x))

def check_shell(n):
    N=2**n
    w=(n-1).bit_length()
    t=n-3
    labels=[]
    deadlines=[]
    for u in range(N,2*N):
        x=u
        a=0
        for _ in range(t):
            check(x>5)
            a+=x%2
            x=T(x)
        labels.append((a,x))
        deadlines.append(time(u))
    edges=0
    for j in range(N-1):
        if labels[j]!=labels[j+1]:
            edges+=1
        else:
            check(deadlines[j]==deadlines[j+1])
    # Threshold counts change only at the finite arrival times.
    def compare(arr):
        starts=Counter(arr)
        windows=Counter(min(arr[i:i+w]) for i in range(N-w+1))
        d,u=N,N-w+1
        peak=0
        for h in sorted(starts):
            if h==inf:
                continue
            d-=starts[h]
            u-=windows[h]
            check(0<=d-u<=(edges+1)*(w-1))
            peak=max(peak,d-u)
        return d,u,peak
    # Ordinary paths at the pin go 5,8,4,2. Recompute independently.
    def true_time(x):
        j=0
        while x>2:
            j+=1
            x=T(x)
            check(j<5000)
        return j
    real=[true_time(i) for i in range(N,2*N)]
    check(compare(real)[:2]==(0,0))
    d,u,peak=compare(deadlines)
    print(n,w,edges,d,u,peak)

def local_time(depth):
    # Enumerate the exact dyadic probability tree and check the level identity.
    pop=[(0,1,0,0)]
    for _ in range(depth):
        nxt=[]
        jumps=Counter()
        for x,y,a,b in pop:
            for digit in (0,1):
                u,v=x+digit*3**a,y+digit*3**b
                if u%2!=v%2:
                    jumps[a-b]+=1
                nxt.append((T(u),T(v),a+u%2,b+v%2))
        old=Counter(a-b for _,_,a,b in pop)
        new=Counter(a-b for _,_,a,b in nxt)
        for k in set(old)|set(new):
            check(sum(abs(i-k)*m for i,m in new.items())-
                  2*sum(abs(i-k)*m for i,m in old.items())==jumps[k])
        pop=nxt
    print('level identity passed through',depth,'bits')

if __name__=='__main__':
    local_time(15)
    print('n width unmatched_edges pinned_late pinned_windows peak_pinned_difference')
    for n in (6,8,10,12,14,16):
        check_shell(n)
