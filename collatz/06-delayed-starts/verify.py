"""Construct and verify the finite rational inequalities in checkpoint VI.
Python 3.10+. No floating point is used. --write regenerates the data files.
"""
from math import comb, isqrt
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
Q, B, SCALE, C = 16, 512, 10000, 50000
N = Q * B
K = 4096


def require(ok, *msg):
    if not ok:
        raise AssertionError(msg)


def build():
    # An integer supersolution on the grid. This search is not trusted by verify().
    f = [SCALE] * (N+1) + [isqrt((C*C*i-1)//Q)+1 for i in range(N+1, 2*N+1)]
    arcs = []
    for i in range(N+1):
        a, b = (i+Q+1)//2, (3*(i+Q)+1)//2
        arcs.append((i,a,b,1 if a<5*Q else 10,1 if b<5*Q else 10))
    for _ in range(1000):
        done = True
        for i,a,b,p,q in arcs:
            lower = (1000*(p*f[a]+q*f[b])+19339)//19340
            if f[i] < lower:
                f[i] = lower
                done = False
        if done:
            return f[:N+1]
    raise AssertionError("no certificate")


def verify(f):
    require(len(f)==8193 and all(type(y) is int for y in f))
    require(f[0]==SCALE and all(x<=y for x,y in zip(f,f[1:])))
    # On (256,512] the grid values must lie below C sqrt(r).
    for i in range(N//2+1,N+1):
        require(Q*f[i]**2 <= C*C*(i-1), "envelope",i)
    # For r>512, both children are >256. Square the exact tail coefficient.
    # (2+sqrt(3))/4 * 513/512 <= (967/1000)^2
    denom=513*1000**2
    z=4*512*967**2-2*denom
    require(z>0 and z*z>=3*denom**2, "tail")
    # At a parent endpoint i/16, child v/32, weight is 1 or 1/10.
    # Bound tail children directly at their exact rational argument.
    def upper(v):
        if v <= 32*B:
            w=f[-(-v//2)]
        else:
            w=isqrt(C*C*v//32)
            if 32*w*w < C*C*v:
                w+=1
            require(32*w*w>=C*C*v)
        return w if v<160 else 10*w
    for i,w in enumerate(f):
        require(1000*(upper(i+16)+upper(3*i+48)) <= 2*967*10*w,"parent",i)


def signal_times(n,k):
    u, d, b = 1,1,0
    times = []
    for t in range(1,k+1):
        q = 3 if n%2 else 1
        n = (q*n + (q==3))//2
        u, d, b = 2*u, q*d, q*(b+u)
        if b<5*u:
            times.append(t)
    return times


def exact_small():
    # Match ordinary block counts with a progression and an independent word traversal.
    out={}
    def count(t,b,u,hits):
        if hits>=5:
            return 0
        if not t:
            return 1
        return sum(count(t-1,q*(b+u),2*u,hits+(q*(b+u)<10*u)) for q in (1,3))
    for k in (4,8,12,16):
        delay=count(k,0,1,0)
        for a,b in ((1,1),(101,27)):
            tally=sum(len(signal_times(a+b*i,k))<5 for i in range(1<<k))
            require(tally==delay,k,a,b)
        out[k]=delay
    return out


def bounds():
    a=0
    while 3**a < 2**K:
        a+=1
    require(a==2585 and 3**(a-1)<2**K<3**a)
    low=(comb(K,a)+K-1)//K
    high=(2**K*10**4*967**K)//1000**K
    require(low*10**68>2**K and high*10**55<2**K)
    require(20**4*197**K*10**21<200**K)
    require(low<=high)
    return dict(steps=K,odd_weight=a,lower_count=str(low),upper_count=str(high),
                delayed_in_small_blocks=exact_small())


def main(write):
    cert=HERE/"grid.txt"
    data=HERE/"counts.json"
    if write:
        f=build()
        verify(f)
        cert.write_bytes(("".join(str(w)+"\n" for w in f)).encode())
    verify([int(s) for s in cert.read_text().splitlines()])
    result=bounds()
    payload=(json.dumps(result,indent=2)+"\n").encode()
    if write:
        data.write_bytes(payload)
    require(data.read_bytes()==payload)
    print("PASS. 8193 envelope values and both bounds checked.")
    print(result['delayed_in_small_blocks'])


if __name__=="__main__":
    main(sys.argv[1:]==["--write"])

