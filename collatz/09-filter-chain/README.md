# Collatz IX · Chain the filters and reuse cleared branches

Trevor Ponto proposed chaining multiple filters and stopping at known branches. Codex developed the proofs, bridge search and certificate replay. **All starts from 1 through 1,000,000 are covered by this run.** This is a bounded reproducibility test. Collatz in general remains open.

## What the chain does

The filters answer two questions. Can this start be the first failure? Can we prove that it connects to 1? Strong induction connects the answers. It lets us skip a start that would depend on an earlier one, without treating a pending dependency as a certified path.

| Stage | Remaining work |
|---|---:|
| Positive starts through one million | 1,000,000 |
| Keep odd starts only | 500,000 |
| Apply forward drops and smaller predecessors modulo 144 | 104,167 |
| Reuse the adjacent start when two halvings follow the initial odd run | 69,444 |
| Look up the previous inverse forest and remove 65,803 already attached | 3,641 |
| Group by the first common exit from that forest | 2,357 exits |
| Attach missing links to the known loop or to an already certified branch | **0 open exits** |

The [Lean proof](../formal/Chain.lean) establishes the rule for **any** finite cutoff $N$. The theorem `chain_through` takes convergence of the surviving starts as a premise. The [integer computation](counts.json) checks that premise for this cutoff separately. No proof of the numerical premise is claimed inside Lean.

### The neighbor filter

Write $n+1=2^a q$ with $q$ odd and $a$ positive. The shortcut map halves an even input and sends an odd input to $(3n+1)/2$. The first $a$ steps take $n$ to $3^a q-1$. When $3^a q$ is 1 modulo 4, two halvings follow. The start $n-1$ reaches the same place at time $a+2$. For instance 15 and 14 reach 20 together. Strong induction supplies the earlier start. This proves the merger used in the previous planning note. The Lean exponent is written as $a'+1$ to encode positivity.

### Reuse at the boundary

The [previous forest](../08-inverse-forest/forest.py) supplies a component label for every odd vertex through 16,777,215. The index is reconstructed from its generator once per process. Tag 1 denotes the known loop. Other tags identify exits. Even copies have no separate search state.

The search expands only an unresolved exit or a fresh outside odd vertex. On re-entry it jumps straight to the component label. It never calls the odd transition on an already cleared vertex. Every new path is pending until it attaches to 1 or to an earlier certificate. An unfamiliar repeat or a budget limit stops the run without certifying that path.

- **73** queued exits were already cleared when their turn came.
- Of **2,284** searches, **2,158** met the original tree and **126** joined a previously saved bridge.
- **18,231** distinct odd transitions were expanded. The longest search needed 80 fresh transitions. These counts exclude forest reconstruction and independent validation.

## Check the result without searching for bridges

The [bridge list](bridges.csv) is in proof order. The first row attaches exit 11,944,967 to 7,558,925. The second row immediately reuses 11,944,967 to clear 11,185,775. Each row starts its verification at the certified endpoint. Read the exponents from left to right and replace $y$ by $(2^e y-1)/3$, checking exact division, oddness and positivity. The result must be the declared exit. A single search can cross several unresolved components, hence 3,695 rows.

Run these commands in this directory with Python 3.10 or later.

- `python -B chain.py` reconstructs and verifies the earlier forest, checks all saved links in reverse, and independently reconstructs the selection using the explicit residue list and initial run lengths. It performs no bridge search.
- `python -B test_chain.py` checks the [earlier queue](../08-inverse-forest/exits.csv), synthetic cycles, cache hits, damaged rows, missing evidence and the search counts. It repeats discovery for testing and rejects duplicate expansions.
- `python -B chain.py --build` deliberately regenerates the two data files. Normal replay reads them.

The [Lean replay](audit.txt) covers 7 new named checks and 133 earlier checks. From a clean built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with Lean 4.8.0 run `lake env python -B /absolute/path/to/audit.py`. See the [runner](audit.py), [search and replay](chain.py), [controls](test_chain.py) and [manifest](SHA256SUMS).
