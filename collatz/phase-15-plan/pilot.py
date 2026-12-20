"""Exact pilot for the proposed meeting deadline. Run with Python 3."""
def step(x):
    return (3*x+1)//2 if x%2 else x//2


def first_visits(n):
    result = {}
    while n not in result:
        if len(result) >= 10000:
            raise RuntimeError("incomplete trajectory")
        result[n] = len(result)
        n = step(n)
    return result


def window(n, k):
    out = {n}
    for _ in range(k):
        n = step(n)
        out.add(n)
    return out


def main():
    best = {}
    num, den = 0, 1
    for n in range(1, 65537):
        visits = first_visits(n)
        if n > 1:
            h,i,j,y,x = min((max(i,best[x][0]),i,*best[x],x)
                            for x,i in visits.items() if x in best)
            bits = n.bit_length()
            if h > 12*bits:
                raise ValueError((n,h))
            if h*den > num*bits:
                print("record", n, "steps", h, "bits", bits, "meeting", i,j,y,x)
                num,den = h,bits
        for x,i in visits.items():
            best[x] = min(best.get(x,(i,n)),(i,n))
    early = window(27,58)
    if any(early & window(y,58) for y in range(1,27)) or 23 not in window(27,59):
        raise ValueError("27 endpoint")
    print("Complete through 65536. The worst steps per bit were", num, "/", den)


if __name__ == "__main__":
    main()
