"""Exact finite-prefix examples. Run python examples.py to reproduce examples.json."""
import json


def require(test, detail):
    if not test:
        raise ArithmeticError(detail)


def step(n):
    return (3*n+1)//2 if n%2 else n//2


def bits(n, k):
    out = []
    for _ in range(k):
        out.append(str(n % 2))
        n = step(n)
    return ''.join(out)


def generate(limit):
    # Initially the representative of the empty prefix is 1.
    n = x = p = 1
    a = changes = 0
    level = 4**129
    scale = 3**128
    for t in range(limit):
        target = (t+5)**129 << (128*(t+1))
        odd = int(level < target)
        if x % 2 != odd:
            # Lift by 2^t. Earlier decisions persist, current state increases by p.
            n += 1 << t
            x += p
            changes += 1
        require(x%2 == odd, t)
        if odd:
            a += 1
            p *= 3
            level *= scale
        x = step(x)
        require(target <= level < scale*target, ('threshold', t))
        require(p >= 1 << (t+1), ('crossing', t))
        require(1 <= n <= 1 << (t+1) and x >= n, ('descent', t))
        yield n, a, odd, x, changes


def main():
    # A separate complete parity table through 14 steps.
    for k in range(1,15):
        require(len({bits(i,k) for i in range(1,2**k+1)}) == 2**k, ('bijection', k))
    prefix = ''
    samples = []
    old, old_k = 1, 0
    for k,(n,a,odd,x,changes) in enumerate(generate(4096),1):
        prefix += str(odd)
        if k <= 24 or k in (32,64,128,256,512,1024,2048,4096):
            y = n
            for j,bit in enumerate(prefix):
                require(y%2 == int(bit), ('wrong bit', k, j))
                y = step(y)
                require(y >= n, ('early drop', k, j))
            require(y==x, ('endpoint', k))
            require((n-old) % (1 << old_k) == 0, ('lift', k))
            require(3**(128*a) * 4**129 >= 2**(128*k)*(k+4)**129, k)
            require(3**(128*(a-1))*4**129 < 2**(128*k)*(k+4)**129, k)
            samples.append(dict(k=k, odds=a, start=str(n), end=str(x), lifts=changes))
            old,old_k = n,k
    print(json.dumps(dict(bits=prefix, samples=samples),indent=2))


if __name__ == '__main__':
    main()
