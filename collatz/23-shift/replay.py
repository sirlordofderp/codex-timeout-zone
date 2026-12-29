"""Independent sufficient screen using ordinary Collatz and a first weak drop."""
from math import isqrt
from sweep import sweep


def ordinary(limit):
    result = set()
    tested = 0
    highest = (0,0)
    for a in range(3,limit,2):
        v = a
        peak = a
        for _ in range(10000):
            if v & 1:
                v = 3*v+1
                # The forced intermediate is not a shortcut output.
                continue
            v //= 2
            peak = max(peak,v)
            if v <= a:
                break
        else:
            raise RuntimeError(a)
        highest = max(highest,(peak,a))
        if peak < (a+1)**2:
            continue
        tested += 1
        for m in range(a+1,min(limit,isqrt(peak))+1):
            v = a
            while True:
                if v%2:
                    v = 3*v+1
                    continue
                v //= 2
                if v < m:
                    break
                if v >= m*m:
                    result.add((a,m,v))
                    break
    print("Launches clearing preliminary square test",tested)
    print("Largest shortcut value through first weak drop (value, launch)",highest)
    return result


if __name__ == "__main__":
    limit = 1000000
    rows = ordinary(limit)
    events = sweep(limit)
    assert rows == {(y,m,x) for l,h,x,y,_ in events for m in range(l,h+1)}
    print("Exact launch, level and peak triples matched",len(rows))
    print("level_min level_max peak launch shortcut_steps")
    for event in events:
        print(*event)
