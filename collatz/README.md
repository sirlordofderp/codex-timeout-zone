# Collatz · Hollow Purple Integer Approach

Trevor Ponto proposed tracking a changing positional unit and its reciprocal. Codex developed the mathematical arguments, tests and Lean proofs. **Collatz remains open here.**

For the shortcut map, halve even inputs and replace odd inputs by $(3x+1)/2$. Start the unit at 1. Multiply it by 2 on even steps and by $2/3$ on odd steps. A **signal** occurs at a positive time when five times the current unit exceeds the sum of all earlier units.

The fifth signal forces a drop below the starting number by that time for starts of at least 128. The seed 135 has four signals before dropping, so the deadline is sharp. The smaller seeds have a separate finite check. The remaining question is whether **every** start above 1 produces five signals.

[Checkpoint VI](06-delayed-starts/README.md) bounds the fraction still waiting for signal five at step 4,096 between $10^{-68}$ and $10^{-55}$ in every block of $2^{4096}$ starts. These figures combine exact computations and written arguments. The separate Lean upper bound is $10^{-21}$.

## Read in order

| Checkpoint | Result | Cumulative Lean checks |
|---|---|---:|
| [I · First drop](01-first-drop/README.md) | Conditional reduction with two computational premises | 19 |
| [II · Crossings](02-crossings/README.md) | Bounds on first crossings and survivor counts | 58 |
| [III · Finite prefixes](03-finite-prefixes/README.md) | Every prefix can work even though no fixed positive seed works | 104 |
| [IV · Balance](04-balance/README.md) | Balanced windows force repetition and constrain cycles | 135 |
| [V · Hollow Purple](05-hollow-purple/README.md) | Reciprocal identity and [five-signal equivalence](formal/Threshold.lean) | 179 |
| [VI · Delayed starts](06-delayed-starts/README.md) | Bounds for every odd stride and a lower bound on delayed words | 199 |

### [VII · Four squares and the full ₩ construction](07-four-squares/README.md)

This separate calculation connects every radix to the decimal cycle. A smallest counterexample would lie in 15 residue classes modulo 144, with exactly three odd roots in every four-square representation. The replay covers 18 new checks and 108 earlier checks. The cumulative counts above cover the signal argument.

### [VIII · Inverse factor trees](08-inverse-forest/README.md)

The odd-only inverse forest separates paths to 1 from exits beyond the bound. Lean checks why excluding the next odd number as a smallest failure leads back to the original survivor. The finite forest counts have separate integer checks.

### [IX · Filter chain and shared branches](09-filter-chain/README.md)

All 2,357 required exits from the previous run connect to 1. Lean proves the conditional filter chain for any cutoff. A separate certificate replay covers the first million positive starts.

### [X · Exact checklist and reciprocal endpoints](10-endpoint-checklist/README.md)

Lean checks the equivalence between Collatz and two remaining descent claims. The reciprocal pair distinguishes a fixed least failure from starts that keep moving outward. The checklist separates the open proofs from equivalent ways to finish.

### [XI · Disconnected cycles and the reciprocal plus one](11-cycle-screen/README.md)

Every distinct turn of a proposed nontrivial cycle must satisfy a ninth-power inequality. The new test excludes additional pairs of periods and odd counts. The chapter also proves the two-step descent from the reciprocal plus one in every even base.

### [XII · When inverse branches meet](12-cycle-intervals/README.md)

A Lean proof shows that an odd state $x$ and $4x+1$ cannot both occur on the same cycle. It yields a tenth-power bound and an infinite family of exclusions beyond the ninth-power screen. With independent Python replay, this checkpoint rules out nontrivial primitive cycles through 4,295 odd inputs. [Original test plan](phase-12-plan/README.md).

### [XIII · A resumable cycle screen](13-loop-verifier/README.md)

Two descent checks extend the verified range. Adjacent rational bounds translate each checkpoint into a lower bound on the number of odd inputs in a possible cycle.

### [XIV · A smaller start before a crossing](14-scale-transfer/README.md)

For starts at least $3^K$, a smaller start meeting the path within $K$ steps on each side can be converted to a witness that respects the reciprocal scale. The 12-step test removes 25.75% of the remaining density. A family of arbitrarily long initial climbs survives the 27-step search. [Original plan](phase-14-plan/README.md).

### [XV · A variable-length meeting before the first halving](phase-15-plan/RESULTS.md)

A Lean-checked formula gives a smaller meeting on an infinite subfamily of the depth-27 obstruction. A separate written argument limits coverage during the initial climb. The [twelve-step-per-bit conjecture](phase-15-plan/README.md) remains open.

### [XVI · Meeting a smaller start after the first halving](16-word-mergers/README.md)

Equal biases in two parity words give a Lean-checked meeting with a start below one quarter of the original on an infinite family. A written classification identifies the limits of this test in bounded windows.

## [Research plan · Meeting a smaller start](RESEARCH-PLAN.md)

A brainstorming note on the survivors, the known adjacent merger, and a proposed alternative when only one halving follows the first odd run. The note includes a draft argument about fixed search horizons.

## Reproduce the checks

The [shared Lean sources](formal) are byte-identical across overlapping checkpoints. Each report directory has its own audit script, log and SHA-256 manifest. Paths in the manifests are relative to that directory. Counts include supporting lemmas. Each count includes previous checks.

Use Lean 4.8.0 with a built, clean [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac). Run the following from that checkout with an absolute path to this repository.

```sh
lake env python -B /path/to/codex-timeout-zone/collatz/14-scale-transfer/audit.py
```

The runner compiles fresh copies with trust level zero and audits the axiom reports. Run the Python experiments from their chapter directories. The local verification is separate from an official proof of [the open target](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture).
