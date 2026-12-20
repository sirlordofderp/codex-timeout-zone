"""Checks against a fake cycle, corrupted certificates and earlier exit data."""
from chain import CAP, HERE, build, read, replay, require, queue, link
from forest import forest
import csv
import json


def rejects(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("bad evidence accepted")


def main():
    # Synthetic graph, deliberately independent of Collatz. Labels 3, 5 and
    # 7 are mock exits. No visit to a cached vertex may call advance again.
    mock = [1, 3, 5, 7]
    calls = []

    def fake(x):
        require(x not in calls and x != 1, x)
        calls.append(x)
        return {3:5, 5:1, 7:3}[x], 1

    _, s = build([3,5,7], mock, fake)
    require(calls == [3,5,7] and s["exit_cache_hits"] == 1 and
            s["met_cached_bridge"] == 1, s)
    rejects(lambda: build([3], mock, lambda x: (8-x, 1)))  # 3 <-> 5
    rejects(lambda: build([3], mock, lambda x: (x, 1)))
    rejects(lambda: build([3], mock, fake, budget=0))
    root, _ = forest(CAP)
    live, _ = queue(root)
    with (HERE.parent/"08-inverse-forest/exits.csv").open(newline="", encoding="ascii") as f:
        old = {int(row["exit_odd"]):int(row["after_neighbor"])
               for row in csv.DictReader(f) if int(row["after_neighbor"])}
    require(live == old, "prior exit list disagrees")
    rows = list(read())
    x, y, powers = rows[0]
    rejects(lambda: replay([(x,y,(powers[0]+1,)+powers[1:])]+rows[1:], root, live))
    rejects(lambda: replay([(x,x,powers)]+rows[1:], root, live))
    rejects(lambda: replay(rows+rows[:1], root, live))
    rejects(lambda: replay([], root, live))
    # Reproduce the counters while enforcing that each fresh vertex is
    # expanded once. No seed or previously closed component is traversed.
    seen = set()

    def once(x):
        require(x > 1 and x not in seen, x)
        require(x > CAP or root[x >> 1] == x, x)
        seen.add(x)
        return link(x)

    generated, stats = build(live, root, once)
    require(generated == rows, "order or edge mismatch")
    require(stats == json.loads((HERE/"counts.json").read_text())["search"], stats)
    require(seen == replay(rows, root, live)-{1}, "coverage mismatch")
    print("PASS: loop, budget, cache, previous exits, tamper and unique-link checks")


if __name__ == "__main__":
    main()
