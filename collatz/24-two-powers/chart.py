"""Two powers, one column. Python 3.10+, no packages."""
import argparse
from random import Random


def step(x):
    return (3*x+1)//2 if x & 1 else x//2


def chart(x, j):
    assert j >= 1 and x & 1
    t = 2*j+3
    h = 2*t
    b = 1
    for i in range(1,t):
        if (x - (1 << (2*j)) - b**3) & (1 << i):
            b += 1 << i
    c = 1
    for i in range(t,h):
        if (x - b**3 - ((c*c) << (2*j))) & (1 << i):
            c += 1 << (i-2*j-1)
    a = c << j
    y = a*a+b**3
    q,rem = divmod(x-y,1 << h)
    assert not rem and b < 1 << t and c%4 == 1 and c < 1 << (t+2)
    assert y < 1 << (6*j+11)
    return a,b,q,h


def check(x, j):
    a,b,q,h = chart(x,j)
    y = a*a+b**3
    v,u,p = x,y,1
    drop = None
    for i in range(1,h+1):
        assert (v-u)%2 == 0
        if u%2:
            p *= 3
        v,u = step(v),step(u)
        assert v-u == (q*p << (h-i))
        if q >= 0:
            assert u*x >= v*y
            if u < y:
                assert v < x
                drop = drop or i
    assert (v-u)%2 == q%2
    return a,b,q,h,drop


def tests():
    for j in range(1,4):
        t = 2*j+3
        m = 1 << (2*t)
        residues = set()
        cleared = 0
        for b in range(1,1 << t,2):
            for c in range(1,1 << (t+2),4):
                a = c << j
                r = (a*a+b**3)%m
                assert r not in residues and r%2
                residues.add(r)
                y = a*a+b**3
                u = y
                for _ in range(2*t):
                    u = step(u)
                    if u < y:
                        cleared += 1
                        break
                assert chart(r,j)[:2] == (a,b)
        assert len(residues) == m//2
        print("depth",2*t,"odd classes, all unique",len(residues),"columns with descent",cleared)
    rng = Random(24173)
    for bits in (18,35,65,128,256,512,1024):
        j = (bits-12)//6
        samples = [rng.getrandbits(bits) | (1 << (bits-1)) | 1 for _ in range(128)]
        rows = [check(x,j) for x in samples]
        assert all(q > 0 for _,_,q,_,_ in rows)
        print("bits",bits,"depth",rows[0][3],"drops transferred out of 128",
              sum(bool(r[-1]) for r in rows))
        assert check((1 << bits)-1,j)[-1] is None
    for x in (123456789, (1 << 35)-1):
        a,b,q,h,d = check(x,(x.bit_length()-12)//6)
        print("x",x,"square base",a,"cube base",b,"q",q,"depth",h,"drop",d)
    # The smallest allowed base pair at j=1 has an odd-quotient neighbor.
    assert check(5+1024,1)[:4] == (2,1,1,10)
    print("5 and 1029 have identical first 10 decisions and opposite decision 11")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("numbers",type=int,nargs="*")
    args = parser.parse_args()
    if not args.numbers:
        tests()
    for x in args.numbers:
        if x < 1:
            parser.error("use positive integers")
        if not x%2:
            print(x,"even, drops to",x//2)
            continue
        j = max(1,(x.bit_length()-12)//6)
        a,b,q,h,d = check(x,j)
        print(x,"=",a,"^2 +",b,"^3 + 2^",h,"*",q,
              "first transferred drop",d if q >= 0 else "signed column only")
