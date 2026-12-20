"""Deterministic algebra controls, no additional search for deadline violations."""
from fractions import Fraction as F
from functools import lru_cache


def check(condition):
    if not condition:
        raise ValueError("control failed")


def word(x,length):
    w = []
    for _ in range(length):
        w.append("O" if x%2 else "E")
        x = (3*x+1)//2 if x%2 else x//2
    return "".join(w),x


def splice(s,b,u):
    # Fix d modulo 3^(s+5) and 2^(b+2) independently.
    r = s+5
    M,N = 3**r,2**(b+2)
    d0 = (-2*pow(4**(s+1),-1,M))%M
    d1 = ((2**b*(3**(b+1)%4)-1)*pow(3**s,-1,N))%N
    d = d0+M*((d1-d0)*pow(M,-1,N)%N+N*u)
    q,w = divmod(4**(s+1)*d+2,M)
    n,y = 3**s*d,2**r*q-1
    check(d%3==1 and not w and n%2==1 and 0<y<n)
    check((n+1)%2**(b+1)==2**b)
    check(3**b*((n+1)>>b)%4==3)
    check(word(n,b+2)[0]=="O"*b+"EO")
    check(word(y,3*s+8)==("O"*r+"OE"*(s+1)+"E",(3*n+1)//2))
    check(3*s+8<=12*n.bit_length())
    return n,y


@lru_cache(None)
def weight(depth,p,q):
    if p<q:
        return F(1)
    if not depth:
        return F(0)
    return weight(depth-1,2*p,q)+weight(depth-1,2*p,3*q)/3


def anchors(s,b,limit):
    # Rational constant and coefficient of n. Include the compulsory
    # final even step back from x_i. Stop on s+i inverse odd steps.
    total = 0
    for i in range(1,b+1):
        A = 2*F(3,2)**i
        stack = [(0,0,A-2,A)]
        while stack:
            t,a,v,B = stack.pop()
            check(0<v<B and v.denominator & (v.denominator-1)==0)
            if t>=i-1:
                check(v.denominator==1)
            if t==i-1 and i>1:
                check(v>=5)
            if a==s+i:
                e = t-a
                check(B==F(2**(s+e+1),3**s))
                check(v%2==1 and (v!=1 or (i==1 and t==2*(s+1))))
                total += 1
            elif t<limit:
                stack.append((t+1,a,2*v,2*B))
                if (2*v-1).numerator%3==0:
                    stack.append((t+1,a+1,(2*v-1)/3,2*B/3))
    return total


if __name__=="__main__":
    for s in (27,28,40,81,256,511):
        for b in (27,28,73,144,512):
            for u in (0,1,31):
                splice(s,b,u)
    for p,q in ((4,1),(5,3),(17,4),(65,9)):
        check(0<weight(24,p,q)<=F(q*q,p*p))
    total = sum(anchors(s,14,16) for s in range(1,5))
    check(total>0)
    print("90 CRT constructions, four rational bounds,",total,"terminal reverse prefixes")
    print("s=b=27 example (n, y)",splice(27,27,0))
