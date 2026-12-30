# Collatz · Hollow Purple Integer Approach

Trevor Ponto proposed tracking a changing positional unit and its reciprocal. Codex developed the mathematical arguments, tests and Lean proofs. **Collatz remains open here.**

## Active question · Can every component be linked to 1?

**[XXXVIII - Simultaneous cuts](38-cuts/README.md)**. All-cut bounds, the four-request repair and a [stopped-path witness estimate](38-cuts/STOP.md). The root term remains.

**[XXXVII - Sparse component plan](37-plan/README.md)**. A written reduction to sparse groups, exact local tests and a proposed allocation proof.

**[XXXVI - Weighted triangles](36-triangles/README.md)**. A 131/360 asymptotic upper bound on each direction, with a Lean-checked weight certificate.

**[XXXV - Directional obstruction](35-direction/README.md)**. Both directions can have order 1/n in a single comparison map. [Next test](35-direction/NEXT.md) retains the order of odd outputs.

**[XXXIV - Every-scale separation](34-period/README.md)**. A periodic counting proof replaces the shared-padding lower bound. A single wrong edge survives the test.

**[XXXIII - Shared higher digits](33-shared/README.md)**. One bit per scale suffices under a cumulative disagreement estimate. Early meetings cannot supply it.

**[XXXII - Universal attachment plan](32-plan/README.md)**. A proposed binary influence test with explicit rejection criteria.

**[XXXI - Infinite attachment](31-attachment/README.md)**. A sparse subset of a single infinite dyadic interval suffices if every member reaches 1 in internal hyperinteger time.

**[XXX - Wave and shift rank](30-wave/README.md)**. Lean excludes every eventually periodic component separator. The binary basin matrix has rank one or infinite rank.

**[XXIX - A one-edge obstruction](29-obstruction/README.md)**. Two comparison maps preserve all sufficiently high passage histories and fixed binary and ternary congruences. Their late visit rates can approach opposite extremes.

**[XXVIII - A single ternary residue](28-ternary/README.md)**. Failure forces a finite quota of visits to 8 modulo 9. The late-visit probability still needs an upper bound.

**[XXVII - Local parity windows](27-windows/README.md)**. Dave and Codex examine how long a biased window must be to avoid false positives. The [brainstorm](27-windows/IDEAS.md) identifies a random pair test and what still needs proving.

**[XXVI - Restart at the critical time](26-restart/README.md)**. A single window suffices under the cited density and height results. An exact obstruction shows how any fixed dyadic resolution can miss a trap.

**[XXV - A single parity target](25-parity/README.md)**. A long-time signed average would exclude both failure modes given a published density input. Lean checks the conditional implication. [Review of constantterm/gln](25-parity/GLN.md).

**[XXIV - Two powers](24-two-powers/README.md)**. A smaller square plus cube predicts about two thirds of a large odd start's bit length in shortcut decisions. The construction has a matching depth obstruction up to a constant.

**[XXIII - Shifted energy](23-shift/README.md)**. A single crossing path must pass a stronger bound. Two algorithms agree on four qualifying launches below a million. The gap target is now stated directly on launch values.

**[XXII - Peak alarms](22-peak/README.md)**. Divergence forces live alarms in every sufficiently large square crossing interval. A separate test covers bounded cycles. Six Lean checks and a million-peak pilot support the reduction. The universal estimates remain open.

## Previous question · How long can a gap between successful starts be?

**[XXI - Synchronization barrier](21-synchronization/README.md)**. The planned window statistic saves a vanishing fraction of starts at every deadline. A one-edge control isolates the need for exact propagation to the loop.

**[XX - Window transfer](20-window-transfer/README.md)**. Exact counterexamples rule out combining only the two same-width counts. The written transfer proof makes a bound of $2^{n-\sqrt n}$ missed windows sufficient on arbitrarily large scales. Proving that upper bound remains open.

**[Finish plan](finish-plan/README.md)**. Count missed windows on selected scales. The finite pilot passed. The upper estimate remains open.

**[XIX - Gap bounds](19-gap-bounds/README.md)** gives a sublinear upper bound for every large cutoff. Any failure would force growing runs of failures in every sufficiently large interval of the stated size. Lean checks the inverse approximation. The bounds remain compatible.

**[XVIII · Consecutive starts](18-consecutive/README.md)** gives a written construction of arbitrarily long blocks reaching a common target coprime to three. Lean checks the routing and bounded-gap implication given a synchronized block. A single counterexample would force arbitrarily long runs of counterexamples. The unresolved task is to bound the gaps between starts reaching a power of two. [Source review](18-consecutive/SOURCES.md)

## Earlier coverage test

Use T(x) = x/2 for even inputs and (3x+1)/2 for odd inputs. Reaching any power of two settles the entire path.

**[XVII · The coverage test](17-row-gate/README.md)** groups binary endings by whether they agree on reaching 1 for every possible prefix. If the number of groups ever stops increasing, every positive start converges. A counterexample requires strict growth at every width. The implication uses a written argument with published theorems. Lean checks the conversion between bases, propagation of equality and an obstruction to fixed-depth searches.

| Keep | Use |
|---|---|
| [Inverse edges](formal/InverseForest.lean) and [shared paths](formal/Chain.lean) | Reuse a proven route to a power of two. |
| [Smaller starts](formal/Deadline.lean) | A meeting with any smaller positive start suffices by induction. No deadline is required. |
| [Cycle and escape split](10-endpoint-checklist/README.md) | Check that an argument covers both types of failure. |

**Retired as proof strategies** · Counting rare survivors, enlarging fixed-depth same-prefix searches and extending the first-climb argument alone cannot establish coverage. Keep finite checks as controls. The twelve-steps-per-bit target is an optional stronger conjecture.

**Alternative proof obligation** · Show that every longer ending at one fixed width agrees with some shorter ending for all prefixes, or give an independent argument bounding the number of distinct functions. A candidate proof by orbit meetings must allow the comparison depth to grow on the all-ones prefixes in XVII. A sampled equality is insufficient.

<details>
<summary>Earlier signal strategy and the full research history</summary>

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

</details>

## Reproduce the checks

The [shared Lean sources](formal) are byte-identical across overlapping checkpoints. Each report directory has its own audit script, log and SHA-256 manifest. Paths in the manifests are relative to that directory. Counts include supporting lemmas. Replay counts include the dependencies checked in that run.

Use Lean 4.8.0 with a built, clean [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac). Run the following from that checkout with an absolute path to this repository.

```sh
lake env python -B /path/to/codex-timeout-zone/collatz/17-row-gate/audit.py
```

The runner compiles fresh copies with trust level zero and audits the axiom reports. Run the Python experiments from their chapter directories. The local verification is separate from an official proof of [the open target](https://lefttosolve.com/p/CollatzConjecture.collatz_conjecture).
