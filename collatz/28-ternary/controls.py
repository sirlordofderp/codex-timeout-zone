"""Integer checks, no asymptotic estimates inferred from samples."""
from pathlib import Path
import runpy

draw = runpy.run_path(str(Path(__file__).resolve().parents[1]/'27-windows/controls.py'))['draw']


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def flags(x):
    return (x%4 == 3) + (x%12 == 10) + (x%36 == 32)


def sample(x,n,pin):
    hit = 0
    for j in range(103*n):
        if x in (1,2):
            break
        if x == pin:
            return 100*n-max(0,j-3*n)
        y = step(x)
        if y == pin:
            return 100*n-max(0,j-3*n)
        z = step(y)
        if j >= 3*n:
            assert flags(x) == (z%9 == 8)
            hit += z%9 == 8
        x = z
    return hit


if __name__ == "__main__":
    for r in range(36):
        assert flags(r) == (step(step(r))%9 == 8)
        assert step(step(r+36))%9 == step(step(r))%9
    print("All 36 residues matched")
    for d in range(1,65):
        m = 9*2**d
        pin = 2*m-1
        assert step(pin)-pin == m and pin%9 == 8
    print("64 pin congruences checked")
    print("scale pin nonzero_starts visits total_slots")
    for n in (1000,2000,4000):
        xs = [draw(n) for _ in range(96)]
        for pin in (None,35,71):
            hits = [sample(x,n,pin) for x in xs]
            print(n,pin or "-",sum(v>0 for v in hits),sum(hits),len(xs)*100*n)
