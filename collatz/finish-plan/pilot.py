"""Compare unrestricted inverse gaps, single parents, and forward windows."""
from itertools import combinations

def check(ok):
    if not ok:
        raise ArithmeticError('mismatch')

def schedules(K):
    for m in range(K+1):
        for cuts in combinations(range(1,K+1),m):
            y = 1
            prev = 0
            for t in cuts:
                y,rem = divmod((y << (t-prev))-1,3)
                if rem:
                    break
                prev=t
            else:
                yield y << (K-prev)

def intervals(points,lo,hi,w):
    # Inclusive [lo,hi] of integers. Work with half-open ranges of bases.
    limit=hi-w+2
    last=lo
    missed=[]
    for x in sorted(points):
        if lo<=x<=hi:
            if last<x-w+1:
                missed.extend(range(last,x-w+1))
            last=max(last,x+1)
    missed.extend(range(last,limit))
    return missed

def forward_misses(row,lo,w):
    run=0
    out=[]
    for i,x in enumerate(row):
        run=0 if x in (1,2) else run+1
        if run>=w:
            out.append(lo+i-w+1)
    return out

def main():
    check(intervals([4,8],4,8,3)==[5])
    check(intervals([7],4,10,3)==[4,8])
    P={1}
    rows={n:list(range(2**n,2**(n+1))) for n in range(4,13)}
    total=0
    for K in range(20):
        exact=list(schedules(K))
        check(len(exact)==len(P) and set(exact)==P)
        if K:
            for n,row in rows.items():
                w=(n-1).bit_length()
                lo=2**n
                miss=intervals(prev|P,lo,2*lo-1,w)
                check(miss==forward_misses(row,lo,w))
                total+=lo-w+1
                rows[n]=[x//2 if x%2==0 else (3*x+1)//2 for x in row]
        prev=P
        P={2*y for y in P}|{(2*y-1)//3 for y in P if y%3==2}
    print('PASS',2**20-1,'schedules,',total,'window/deadline comparisons')

if __name__=='__main__':
    main()
