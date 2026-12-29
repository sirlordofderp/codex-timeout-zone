"""Build consecutive synchronized Collatz starts and replay them independently."""
from collections import Counter

def check(ok):
    if not ok:
        raise ValueError("certificate failed")

def step(x):
    return (3*x+1)//2 if x%2 else x//2

def v2(x):
    check(x != 0)
    return (x & -x).bit_length()-1

def align(c,a):
    # After t low bits, slot i represents 3**a[i] * q + c[i].
    c,a=list(c),list(a)
    length=len(c)
    r=t=0
    cases=Counter()
    def choose(i,bit):
        nonlocal t,r
        b=(c[i]^bit)&1
        r+=b<<t
        for u in range(length):
            x=c[u]+b*3**a[u]
            c[u]=step(x)
            a[u]+=x%2
        t+=1
    for i in range(1,length):
        while a[0]!=a[i]:
            h,l=(0,i) if a[0]>a[i] else (i,0)
            D=3**(a[h]-a[l])*c[l]-c[h]
            cases['nonzero' if D else 'zero']+=1
            old=a[h]-a[l]
            choose(h,int(D==0))
            if not D:
                check(3**old*c[l]-c[h]==(3**old-1)//2)
            elif D%2:
                check(a[h]-a[l]==old-1)
            else:
                check(3**old*c[l]-c[h]==D//2)
        while c[0]!=c[i]:
            l,h=(0,i) if c[0]<c[i] else (i,0)
            d=c[h]-c[l]
            if d%2==0:
                cases['even']+=1
                choose(l,0)
            else:
                cases['odd']+=1
                choose(l,0)
                D=(3*d+1)//2
                for _ in range(v2(D)+1):
                    choose(h,0)
            check(a[0]==a[i] and abs(c[0]-c[i])<d)
        check(len(set(zip(c[:i+1],a[:i+1])))==1)
    return r,t,a[0],c[0],dict(cases)

def replay(r,t,a,c,length,q):
    for i in range(length):
        x=r+i+(q<<t)
        odds=0
        for _ in range(t):
            odds+=x%2
            x=step(x)
        check((odds,x)==(a,c+3**a*q))


def build(length):
    return align(range(length),[0]*length)

def route(a,c,z):
    # Solve 2^e z = c mod 3^a, one trit at a time.
    e=0
    P=1
    for _ in range(a):
        P*=3
        period=1 if P==3 else 2*(P//9)
        e=next(j for j in (e,e+period,e+2*period) if (pow(2,j,P)*z-c)%P==0)
    e+=2*(P//3)*(c.bit_length()+1)
    check((pow(2,e,P)*z-c)%P==0 and e>=c.bit_length())
    return e

def controls():
    pairs=0
    branches=Counter()
    for x in range(10):
        for y in range(10):
            for b in range(6):
                for d in range(6):
                    r,t,a,c,k=align([x,y],[b,d])
                    branches.update(k)
                    for q in (0,7):
                        for u,v in ((x,b),(y,d)):
                            n=u+3**v*(r+(q<<t))
                            j=v
                            for _ in range(t):
                                j+=n%2
                                n=step(n)
                            check((j,n)==(a,c+3**a*q))
                    pairs+=1
    check(set(branches)=={'zero','nonzero','odd','even'})
    print(pairs,"affine pairs passed",dict(branches))
    for n in (2,3,4,8,16,32,64,128,256,512):
        r,t,a,c,_=build(n)
        check(0<r<2**t and c%3 and a>0)
        for q in (0,1,17):
            replay(r,t,a,c,n,q)
        for z in (1,5,7,11,25,101):
            e=route(a,c,z)
            if e<20000:
                q=((z<<e)-c)//3**a
                replay(r,t,a,c,n,q)
                u=c+3**a*q
                for _ in range(e):
                    u=step(u)
                check(u==z)
        print(n,"starts",t,"steps",a,"odd",r,"base",c,"endpoint")

if __name__=="__main__":
    controls()
