"""Small exhaustive controls and aggregate checks for the published odd forest."""
import csv
import json
from forest import HERE, forest, verify, require, after_neighbor, previous_screen


def reference(x, cap):
    # Test oracle only. Compare the ordinary Collatz map with the inverse labels.
    t = 0
    while x != 1:
        y = 3*x+1
        while y % 2 == 0:
            y //= 2
        if y > cap:
            return x, t
        x = y
        t += 1
        require(t <= cap, (cap, x))
    return 1, t


def test():
    for cap in range(1, 512, 2):
        root, depth = forest(cap)
        verify(cap, root, depth)
        for i, r in enumerate(root):
            require(reference(2*i+1, cap) == (r, depth[i]), (cap, i))
    depth[2] = 0  # 5 must lead to 1, it cannot be a root here
    try:
        verify(cap, root, depth)
    except ValueError:
        pass
    else:
        raise ValueError("bad certificate accepted")

    for n in range(1, 100001, 2):
        if previous_screen(n):
            y = (3*n+1)//2
            require(y % 6 == 5 and 2*(y//3)+1 == n and not previous_screen(y), n)
            while y % 2:
                y = (3*y+1)//2
            require(after_neighbor(n) == (y % 4 == 2), n)

    data = json.loads((HERE/"counts.json").read_text())
    with (HERE/"exits.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    for key, col in [("all_starts","starts"), ("odd_starts","odd_starts"),
                     ("previous_screen","screened"), ("after_neighbor","after_neighbor")]:
        s = data[key]
        counts = [int(r[col]) for r in rows]
        require(sum(counts) == s["boundary"] == s["total"]-s["reached_one"], key)
        require(sum(v > 0 for v in counts) == s["exits"], key)
    require(len({r["exit_odd"] for r in rows}) == len(rows), "duplicate exit")
    for r in rows:
        x, y = int(r["exit_odd"]), int(r["next_outside_odd"])
        require(x <= data["odd_cap"] < y and 2*y == 3*x+1 and y%2 == 1, x)
    print("PASS: 256 odd caps, damaged rank, screen and exit checks")


if __name__ == "__main__":
    test()
