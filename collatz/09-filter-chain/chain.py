"""Compose the old filters. Search only uncached odd links. Replay in reverse."""
from collections import Counter
from pathlib import Path
import argparse
import csv
import json

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent/"08-inverse-forest"))
from forest import CAP, LIMIT, after_neighbor, forest, previous_screen, require, verify

HERE = Path(__file__).resolve().parent


def queue(root):
    live = Counter()
    stages = Counter()
    for n in range(1, LIMIT+1, 2):
        if not previous_screen(n):
            continue
        stages["residue"] += 1
        if not after_neighbor(n):
            continue
        stages["neighbor"] += 1
        tag = root[n >> 1]
        if tag != 1:
            require(tag > 0, n)
            live[tag] += 1
    stages["unattached_starts"] = sum(live.values())
    stages["distinct_exits"] = len(live)
    return live, stages


def tag(x, root):
    return root[x >> 1] if x <= CAP else x


def link(x):
    # Only called on an unresolved exit or a fresh outside vertex.
    v = 3*x+1
    e = (v & -v).bit_length()-1
    return v >> e, e


def build(live, root, advance=link, budget=2_000_000):
    known = {1}
    stats = Counter()
    records = []
    for seed in sorted(live):
        if seed in known:
            stats["exit_cache_hits"] += 1
            continue
        path = set()
        pieces = []
        x = seed
        while x not in known:
            start = x
            exps = []
            while True:
                if x in path:
                    raise ValueError(("uncertified repeat", seed, x))
                if len(path) >= budget:
                    raise ValueError(("unresolved at budget", seed, budget))
                require(x not in known and x == tag(x, root), x)
                path.add(x)
                y, e = advance(x)
                exps.append(e)
                x = tag(y, root)
                if y <= CAP or x in known:
                    pieces.append((start, y, tuple(reversed(exps))))
                    break
        if x == 1:
            stats["met_original_tree"] += 1
        else:
            stats["met_cached_bridge"] += 1
        # Nothing on this path becomes usable until the endpoint is certified.
        records.extend(reversed(pieces))
        known.update(path)
        stats["searched_exits"] += 1
        stats["fresh_odd_links"] += len(path)
        stats["longest_fresh_path"] = max(stats["longest_fresh_path"], len(path))
    require(len(known) == stats["fresh_odd_links"] + 1, "duplicate work")
    stats["bridge_records"] = len(records)
    stats["exit_cache_hits"] += 0
    return records, stats


def replay(records, root, live):
    # Only inverse arithmetic here. Every row must attach to an existing proof.
    known = {1}
    for start, end, powers in records:
        require(powers and end > 0 and end % 2 and tag(end, root) in known, end)
        y = end
        for i, e in enumerate(powers):
            require(1 <= e <= 128, e)
            x, rem = divmod((y << e)-1, 3)
            require(rem == 0 and x > 0 and x % 2 and x not in known, (y, e))
            if i+1 == len(powers):
                require(x == start and x <= CAP and tag(x, root) == x, (x, start))
            else:
                require(x > CAP, x)
            known.add(x)
            y = x
    require(set(live) <= known, "uncertified exits remain")
    return known


def independent_targets(root, known):
    # Different formulation of both filters: the published list and runs of
    # consecutive odd inputs followed by the first even input.
    residues = {7,15,27,39,43,55,63,75,79,87,91,111,123,127,135}
    expected = Counter()
    nlive = 0
    for n in range(2, LIMIT+1):
        if n % 144 not in residues:
            continue
        x = n
        while x % 2:
            x = (3*x+1)//2
        if x % 4 == 0:
            continue
        nlive += 1
        r = root[n >> 1]
        require(r in known, (n, r))
        if r != 1:
            expected[r] += 1
    return expected, nlive


def save(records):
    with (HERE/"bridges.csv").open("w", newline="", encoding="ascii") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(["exit", "attached_to", "inverse_exponents"])
        for x,y,es in records:
            w.writerow([x,y," ".join(map(str, es))])


def read():
    with (HERE/"bridges.csv").open(newline="", encoding="ascii") as f:
        for row in csv.DictReader(f):
            yield (int(row["exit"]), int(row["attached_to"]),
                   tuple(map(int,row["inverse_exponents"].split())))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--build", action="store_true", help="recreate bridge certificates")
    args = parser.parse_args()
    root, depth = forest(CAP)
    if not args.build:
        verify(CAP, root, depth)
    live, stages = queue(root)
    if args.build:
        records, stats = build(live, root)
        known = replay(records, root, live)
        save(records)
        counts = dict(limit=LIMIT, stages=dict(stages), search=dict(stats))
        (HERE/"counts.json").write_bytes((json.dumps(counts, indent=2, sort_keys=True)+"\n").encode())
        print(counts)
    else:
        known = replay(read(), root, live)
        expected, nlive = independent_targets(root, known)
        require(expected == live and nlive == stages["neighbor"], "selection mismatch")
        counts = json.loads((HERE/"counts.json").read_text())
        require(counts["stages"] == stages and counts["limit"] == LIMIT, counts)
        require(len(known)-1 == counts["search"]["fresh_odd_links"], counts)
    print("All", len(live), "required exits attached. Verified range 1 through", LIMIT)


if __name__ == "__main__":
    main()
