# Inverse factor trees · What did the even filter clear?

Trevor Ponto proposed growing upward from the known loop and asked whether eliminating all even branches would finish Collatz. Codex developed the proof and the bounded computation.

**If every positive even start is known to reach 1, Collatz follows.** The earlier screen established that an even number cannot be the *smallest* failure. The difference shows up in every surviving class.

## Follow the dependency

All 15 residues in the [previous screen](../07-four-squares/README.md) have the form $n=4k+3$. In ordinary steps,

$$
4k+3\longrightarrow12k+10\longrightarrow6k+5.
$$

There is exactly one halving. The middle value is excluded as even. The last value is excluded by the smaller-predecessor rule for $3j+2$. Substitute $j=2k+1$. The witness $2j+1$ is **the original $4k+3$**. Following the two exclusion reasons brings us back to our assumption.

For 7 this reads $7\to22\to11$. The witness for excluding 11 is 7. The actual next ordinary step from 11 is 34. Only the reasoning goes in a circle here.

[InverseForest.lean](../formal/InverseForest.lean) proves this identity for every survivor. It also proves two equivalences with Collatz, one for convergence of all positive evens, the other for convergence of the shortcut images of all survivors. Neither equivalence assumes convergence. The shortcut map includes the first halving after an odd step.

## Build upward with odd vertices only

Start with the root 1, representing the ordinary loop through 4 and 2. For a known odd parent $y$, every odd child $x$ satisfies

$$
3x+1=2^e y,\qquad e\ge1.
$$

For $y$ congruent to 2 modulo 3, start with $e=1$. For residue 1 start with $e=2$. All later allowed exponents increase by two, so each successive child is $4x+1$. At 1 we skip the self-edge. A multiple of 3 has no odd children. This ends a reverse branch and says nothing about a new loop.

For example, choose reverse edges $1\gets5\gets13\gets17\gets11\gets7$. The arrows point toward 1. The exponents on those edges, read from left to right, are 4, 3, 2, 1, 1. This gives independent evidence for 7.

## Exact finite boundary

[The builder](forest.py) stores one root label and one depth for each of the **8,388,608 odd vertices** through $B=2^{24}-1$. It grows the tree at 1 and separate trees at the inside endpoints of edges that leave the range. For an outside odd parent $y>B$ only $e=1$ can give $x\le B$, so enumerate $y\equiv5\bmod6$ through $(3B+1)/2$. No trajectory tracing is used to discover these trees.

A separate check recomputes each immediate parent by removing all powers of 2 from $3x+1$. Each vertex either reaches its labeled root by strictly decreasing depth, or is the root itself. Each root is 1 or has an outside parent. All vertices were classified, so **no other cycle fits entirely inside this odd bound**. A cycle or longer excursion crossing the boundary cannot be assessed from this partition alone.

Of the 8,388,608 vertices, 4,979,584 connect to 1 inside the bound. The first odd start whose path leaves it is 26,623. The other components have 1,398,102 distinct boundary roots.

### Starts through one million

| Nested selection | Starts | Connected to 1 inside bound | Cross boundary | Distinct exits |
|---|---:|---:|---:|---:|
| Odd only | 500,000 | 488,094 | 11,906 | 2,596 |
| Also passes modulo 144 | 104,167 | 99,432 | 4,735 | 2,596 |
| Also survives the [adjacent merger](../RESEARCH-PLAN.md) | 69,444 | 65,803 | 3,641 | 2,357 |

A boundary is a limit of this calculation. For example, **29** starts in the final row share the exit $12{,}449{,}771\to18{,}674{,}657$, including 26,623. One independent path from that outside value to a known branch would clear all 29. The [queue](exits.csv) includes every exit used by an odd start through one million. Select positive values in the last count column for the 2,357 exits relevant to the final row. Counts that also include even copies in [the report](counts.json) are obtained by lookup of the odd part only.

## Reproduce and audit

Run `python -B forest.py` to regenerate the reports, then `python -B test_forest.py` for [small direct checks](test_forest.py), a deliberately damaged depth and checks on the filters and totals. The finite counts and the adjacent merger calculation are separate from the Lean proofs.

The [Lean audit](audit.txt) covers 7 new named checks and 126 previous checks. With a clean built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) on Lean 4.8.0, run `lake env python -B /absolute/path/to/audit.py` from that checkout. The [runner](audit.py) reads the sources in the [manifest](SHA256SUMS).
