"""Deterministic controls. Python 3.10+, keep assertions enabled."""
from math import comb, log2
from random import Random

rng = Random(270055)


def draw(n):
    # For n divisible by 1000 both endpoints are even powers of two.
    assert n % 1000 == 0
    while True:
        j = rng.randrange(n, n+n//1000)
        a = (1 << j) + (rng.getrandbits(j-1) << 1) + 1
        if rng.randrange(a) < (1 << j):
            return a


def orbit_word(x, n):
    word = bytearray()
    pin = None
    while x != 1 and len(word) < 201*n:
        if x == 7:
            pin = len(word)
        word.append(x % 2)
        x = (3*x+1)//2 if x%2 else x//2
    if x != 1:
        raise RuntimeError("unresolved sample")
    return word, pin


def hot(v,w):
    a = sum(v[:w])
    if 20*a >= 11*w:
        return True
    for i in range(w,len(v)):
        a += v[i]-v[i-w]
        if 20*a >= 11*w:
            return True
    return False


def pair_check(v, pin, n):
    trace = v if pin is None else v[:pin]
    # Reconstruct the residue from the two signs. The pin is 3 mod 4.
    count = 0
    for i in range(0,len(trace),2):
        first = trace[i]
        second = trace[i+1] if i+1<len(trace) else 1
        count += first+second-1
    t = len(trace)+(len(trace)%2)
    if pin is not None:
        count += (200*n-t)//2
    left = 2*sum(trace)-len(trace)
    left += (200*n-len(trace)) if pin is not None else len(trace)%2
    assert left == 2*count
    return count


def controls():
    for h in range(1,13):
        words = set()
        for x in range(1,2**h+1,2):
            a = 0
            for i in range(h):
                a |= (x%2)<<i
                x = (3*x+1)//2 if x%2 else x//2
            words.add(a)
        assert words == set(range(1,2**h,2))
    for k in range(1,15):
        for w in range(1,k+1):
            count = 0
            for v in range(2**k):
                b = bytes((v>>i)&1 for i in range(k))
                assert hot(b,w) == any(20*sum(b[i:i+w])>=11*w for i in range(k-w+1))
                count += hot(b,w)
            if w == k:
                assert count == sum(comb(k,j) for j in range((11*k+19)//20,k+1))
    print("Odd residue check through 12 bits, exhaustive window checks through 14")
    print("n samples pin7 max_time | width hits hit_on_pinned_map")
    for n in (1000,2000,4000):
        rows = [orbit_word(draw(n),n) for _ in range(96)]
        print(n,len(rows),sum(p is not None for _,p in rows),max(len(v) for v,_ in rows))
        print("pair differences (ordinary, pinned, denominator)",
              sum(pair_check(v,None,n) for v,p in rows),
              sum(pair_check(v,p,n) for v,p in rows),100*n*len(rows))
        for c in (64,139):
            w = (n**c-1).bit_length()
            assert w <= 100*n
            hits = pinned = 0
            for v,p in rows:
                assert len(v)+w <= 201*n
                # Include all windows straddling the start of the alternating loop.
                hit = hot(v+bytes([1,0])*w,w)
                hits += hit
                pinned += p is not None or hit
            print(c,w,hits,pinned)
    I = 1+.55*log2(.55)+.45*log2(.45)
    print("Rate and inverse (rounded)",round(I,10),round(1/I,6))


if __name__ == "__main__":
    controls()
