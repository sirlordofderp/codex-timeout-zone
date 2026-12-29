"""Exact finite controls. Run with Python 3.9+. No logarithms in the checks."""
from fractions import Fraction

def check(b):
    if not b:
        raise ArithmeticError("invalid certificate")

def step(x):
    return x//2 if x%2==0 else (3*x+1)//2

def run(x,k):
    for _ in range(k):
        x = step(x)
    return x

def chart(B,z,block):
    # The three-slot certificate is (r,t,a,c)=(4,5,1+1,2).
    a,c = (2,2) if block else (0,1)
    P = 2*3**(a-1) if a else 1
    D = 2*3**a if a else 4
    h = (B//2//P)*P
    y = z<<h
    s = 0
    A = 1
    points = set()
    first = None
    for m in range(1,B//(8*D)+1):
        if a:
            k = next(i for i in range(1,D+1) if ((y<<i)-1-3*c)%(3**(a+1))==0)
        else:
            k = {1:2,2:1,4:2,5:3,7:4,8:1}[y%9]
        y,rem = divmod((y<<k)-1,3)
        s += k
        A *= 3
        check(rem==0 and y%3 and s<=D*m)
        if (m-1)%P:
            continue
        if first is None:
            first = s%P
        check(s%P==first)
        # Shift into the first dyadic shell at or above 2^B, then test neighbors.
        j = max(0,(B-y.bit_length()+1)//P)
        for pad in range(max(0,j-1)*P,(j+3)*P,P):
            K = h+s+pad
            x = y<<pad
            check(A*x<=z<<K<=(A*x)+(A<<(K-h)))
            check(run(x,K)==z)
            if block:
                q,rem = divmod(x-c,9)
                check(rem==0 and q>=0)
                b = 4+32*q
                check(all(run(b+i,5)==x for i in range(3)))
            if 2**B<=x<2**(B+1):
                points.add(x)
    return points

def controls():
    for B in (128,512,2048,8192):
        for block in (False,True):
            pts=chart(B,1,block)
            if block:
                print(B,"bits, three-slot routes into one, intermediate points",len(pts))
            else:
                pts.update((2**B,2**(B+1)))
                v=sorted(pts)
                gap=max(Fraction(y-x,x) for x,y in zip(v,v[1:]))
                print(B,"bits, certified points",len(pts),"max relative gap ppm (ceiling)",-(-gap*10**6//1))
            check(chart(B,7,False))
    check(len(chart(8192,7,True))>0)

def merge_controls():
    def v2(x):
        return (x & -x).bit_length()-1
    for k in range(1,41):
        p=3**k
        v=v2(p-1)
        for d in range(-1000,1001):
            x=d
            t=0
            if x%(2**(v+1))==0:
                x=(3*x+p-1)//2
                t+=1
            check(x!=0)
            while x%2==0:
                x//=2
                t+=1
            x=(x+p//3)//2
            check(t<=v and 4*abs(x)<=(3 if k%2 else 2)*abs(d)+4*p)
    for d in range(1,50001):
        x=d
        cost=0
        while x:
            if x%2==0:
                x//=2
                cost+=1
            else:
                sign=1 if x==1 or (3*x+1)%4==0 else -1
                v=v2(3*x+sign)
                x=(((3*x+sign)>>v)-sign)//2
                cost+=v+1
        check(2**cost<=16*d**4)
    print("80040 signed exponent transitions and 50000 equal-exponent gaps passed")

if __name__=="__main__":
    merge_controls()
    controls()
