"""Reverse discovery only. The independent verifier uses forward edge identities."""
from array import array
from collections import Counter
import csv
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CAP = 2**24 - 1  # odd vertices only
LIMIT = 1_000_000


def require(ok, witness):
    if not ok:
        raise ValueError(witness)


def previous_screen(n):
    return n % 16 in (7, 11, 15) and n % 9 in (0, 1, 3, 6, 7)


def after_neighbor(n):
    # Previous screen assumed. beta = 1 iff 3**a * q = 3 mod 4.
    bit = (n+1) & -(n+1)
    q = (n+1) // bit
    return (pow(3, bit.bit_length()-1, 4)*q) % 4 == 3


def forest(cap):
    require(1 <= cap < 2**32 and cap % 2 == 1, cap)
    size = (cap+1)//2
    root = array("I", [0])*size
    depth = array("H", [0])*size

    def grow(anchor):
        require(root[anchor >> 1] == 0, anchor)
        root[anchor >> 1] = anchor
        stack = [anchor]
        while stack:
            y = stack.pop()
            r = y % 3
            if r == 0:
                continue
            # For y=1, skip the sole root self-edge 1 -> 1.
            x = (2*y-1)//3 if r == 2 else (4*y-1)//3
            if x == 1:
                x = 5
            while x <= cap:
                if root[x >> 1]:
                    raise ValueError(("unexpected second parent", x, y))
                root[x >> 1] = anchor
                depth[x >> 1] = depth[y >> 1]+1
                stack.append(x)
                x = 4*x+1

    grow(1)
    # Odd parents coming from outside y > cap can only use exponent 1.
    # Enumerate those y = 5 mod 6 in the exact feasible interval.
    for y in range(cap+1+(5-(cap+1)) % 6, (3*cap+1)//2+1, 6):
        grow((2*y-1)//3)
    return root, depth


def verify(cap, root, depth):
    # Verify every vertex from its defining forward equation. Do not use
    # the inverse generator, its residue test, or its sibling recurrence.
    counts = Counter()
    for i, anchor in enumerate(root):
        x = 2*i+1
        v = 3*x+1
        parent = v//(v & -v)
        if not anchor:
            raise ValueError(("unclassified component, investigate", x))
        if depth[i] == 0:
            require(anchor == x and ((x == parent == 1) or parent > cap), x)
            counts["roots"] += 1
        else:
            j = parent >> 1
            if parent > cap or anchor != root[j] or depth[i] != depth[j]+1:
                raise ValueError(("rank or root mismatch", x, parent))
        if anchor == 1:
            counts["reached_one"] += 1
            if x % 3 == 0:
                counts["reached_one_no_odd_children"] += 1
    return dict(counts)


def summarize(cap, limit, root, depth, verified):
    all_exits, raw_exits, screened, remaining = (Counter() for _ in range(4))
    first = {}
    samples = {}
    for n in range(1, limit+1):
        x = n//(n & -n)
        tag = root[x >> 1]
        all_exits[tag] += 1
        if n == x:
            raw_exits[tag] += 1
        if previous_screen(n):
            screened[tag] += 1
            if after_neighbor(n):
                remaining[tag] += 1
                first.setdefault(tag, n)
        if tag != 1:
            samples.setdefault(tag, n)

    def stats(c):
        return dict(total=sum(c.values()), reached_one=c[1],
                    boundary=sum(c.values())-c[1], exits=len(set(c)-{1}))

    rows = []
    for tag in sorted(set(all_exits)-{1}):
        rows.append([tag, (3*tag+1)//2, samples[tag], all_exits[tag], raw_exits[tag],
                     screened[tag], remaining[tag], first.get(tag, "")])
    result = dict(odd_cap=cap, target_limit=limit, vertices=len(root),
                  verified=verified, max_depth=max(depth),
                  max_depth_to_one=max(d for r,d in zip(root,depth) if r == 1),
                  first_boundary_odd=next((2*i+1 for i,t in enumerate(root) if t != 1), None),
                  all_starts=stats(all_exits), odd_starts=stats(raw_exits),
                  previous_screen=stats(screened), after_neighbor=stats(remaining))
    return result, rows


def main():
    root, depth = forest(CAP)
    verified = verify(CAP, root, depth)
    result, rows = summarize(CAP, LIMIT, root, depth, verified)
    report = json.dumps(result, indent=2, sort_keys=True)+"\n"
    print(report)
    (HERE/"counts.json").write_bytes(report.encode())
    with (HERE/"exits.csv").open("w", encoding="ascii", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["exit_odd","next_outside_odd","first_start","starts","odd_starts",
                    "screened","after_neighbor","first_after_neighbor"])
        w.writerows(rows)


if __name__ == "__main__":
    main()
