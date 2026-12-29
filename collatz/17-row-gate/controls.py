"""Exact controls for RowGate. No convergence cutoff or assumed labels."""
from itertools import product

def require(test):
    if not test:
        raise ArithmeticError("invalid certificate")

def step(x):
    return x//2 if x%2 == 0 else (3*x+1)//2

def path(x, depth):
    yield x
    for _ in range(depth):
        x = step(x)
        yield x

def convert(a, c):
    h = 0
    while a:
        k = {1:2, 2:1, 4:2, 5:3, 7:4, 8:1}[c%9]
        d, rem = divmod(2**k*c-1, 3)
        require(rem == 0 and d%3 and d%2)
        a, h, c = a-1, h+k, d
        require(0 < c < 2**h*3**a)
    return h, c

def main():
    checked = 0
    for a in range(1,10):
        for c in range(1,3**a):
            if c%3 == 0:
                continue
            h, r = convert(a,c)
            require(a <= h <= 4*a)
            for q in (0,1,17,2**64-1):
                x = 2**h*q+r
                for _ in range(h):
                    x = step(x)
                require(x == 3**a*q+c)
                checked += 1
    print(checked, "ternary endpoints checked")

    tests = 0
    for h,L in product(range(11),(1,2,5,10,17,32,64,128)):
        q = 2**L-1
        n = 2**(h+1)*q+2**(h+1)-1
        top = set(path(n,L+h+1))
        K = 0
        while 3**(K+1) <= 2**L:
            K += 1
        for r in range(2**h):
            require(top.isdisjoint(path(2**h*q+r,K)))
            tests += 1
    print(tests,"shorter endings separated through the proved window")
    # Outside the window the two orbits can meet.
    require(step(3)==5 and list(path(2,1))==[2,1])
    require(1 in path(3,5) and 1 in path(1,0))
    print("PASS")

if __name__ == "__main__":
    main()
