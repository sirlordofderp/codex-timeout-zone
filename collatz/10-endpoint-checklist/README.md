# Collatz X · Exact proof checklist

Trevor Ponto proposed the two reciprocal ₩ endpoints and the chain of reusable filters. Codex developed the following reduction and Lean checks. **Collatz remains open.** The theorem [checklist_iff](../formal/Checklist.lean) proves that the two unchecked mathematical statements below are together necessary and sufficient.

## What remains

Use $T(n)=n/2$ on even inputs and $T(n)=(3n+1)/2$ on odd inputs. Write $X_t(n)=T^t(n)$. The ordinary loop through 4, 2 and 1 becomes the shortcut loop through 1 and 2. For each integer $k\ge0$, let $n=W_k$ be the first waiting start defined below.

- [ ] **R · Repeating path.** For every $k$, if there are times $i<j$ with $X_i(n)=X_j(n)$, prove there is a finite $t$ with $X_t(n)<n$. Lean target `MovingUnit.repeatGate`.
- [ ] **E · Escaping path.** For every $k$, if for each bound $B$ there is a time $J$ such that $X_t(n)>B$ for all $t\ge J$, prove there is a finite $s$ with $X_s(n)<n$. Lean target `MovingUnit.escapeGate`.

A drop may precede a repeated state or a later escape. For each item it suffices to derive a contradiction under the extra assumption $X_t(n)\ge n$ for all $t$. A fixed start that never repeats visits each finite set only finitely many times. That proves these two cases exhaust the possibilities.

**R, algebraic test.** If there is no drop, a repeat at distance $d>0$ gives a cycle based at $z=X_i(n)\ge n$. For its actual parity word with $a$ odd steps and correction $c$, [ledger](../formal/MovingUnit.lean) forces $(2^d-3^a)z=c$. Here $c>0$ because a positive cycle cannot consist only of halvings. Ruling out all such cycles with minimum above 2 would suffice. Check parity legality, integrality and all periods. Checking a finite list of periods leaves R open.

**E, finite witness test.** Under no drop and escape, a contradiction must apply to one fixed integer seed for all horizons. For the actual prefix from $n$, with $a_t$ odd inputs, form $c_0=0$, then $c_{t+1}=c_t$ on an even input and $c_{t+1}=3c_t+2^t$ on an odd one. The exact finite target is

$
2^t>3^{a_t}\quad\text{and}\quad c_t<(2^t-3^{a_t})n.
$

By the ledger identity these inequalities together are equivalent to $X_t(n)<n$. A coefficient crossing alone leaves the additive correction unchecked. Proving that an ever smaller fraction of seeds is still waiting leaves E open. A growing family of different seeds can realize very long delays.

## Exact definition of the waiting start

Use the two filter tests from [the chain](../formal/Chain.lean). Retain $n\ge2$ when both hold.

1. Its residue modulo 144 is one of $7,15,27,39,43,55,63,75,79,87,91,111,123,127,135$.
2. Write $n+1=2^a q$ with $q$ odd. Require $3^a q\equiv3\pmod4$. The other odd residue would certify a merger with $n-1$.

Set $t_k=7k+3$. Define $W_k$ as the least retained $n$ with $X_{t_k}(n)>2$. It measures a time deadline. It can include a start already known to converge later. For example, 27 is first at the 10-step deadline and still first at 66 steps. It reaches 2 after 69 steps. See [finite examples](examples.csv).

- [x] **Existence at every deadline.** [Waiting.lean](../formal/Waiting.lean) supplies $s_k=2^{6k+3}-1$. It passes both tests. After $6k+3$ odd inputs it reaches $3^{6k+3}-1$. Even the fastest possible next $k$ halvings leave it above 2. Hence $2\le W_k\le s_k$.
- [x] **Persistence of an actual failure.** If Collatz fails, its least failure survives both filters. Every smaller positive start enters the loop at some finite time. There are finitely many such smaller starts, so $W_k$ eventually equals that exact failure forever.
- [x] **Progress under convergence.** If Collatz holds, $W_k$ eventually exceeds each fixed bound.
- [x] **Logical reduction.** [Checklist.lean](../formal/Checklist.lean) proves the two cases exhaust the possibilities, that descent for every $W_k$ suffices, and that both R and E follow from Collatz.

## Use both endpoints

For any integer base $b\ge2$, let $H_k=b^{t_k}$ and $u_k=1/H_k$. Use Mathlib's [hyperreal construction](https://github.com/leanprover-community/mathlib4/blob/b5eba595428809e96f3ed113bc7ba776c5f801ac/Mathlib/Data/Real/Hyperreal.lean) to read the entire sequences as $H=[H_k]$ and $\text{₩}=[u_k]$. The integer-valued sequence represents an infinite hyperinteger in that field. This construction has no largest integer or smallest positive field element. The separate [nine-state cycle](../../weirdness/formal/Cycle.lean) gives its terminal unit a different multiplication law and proves it has no inverse.

- [x] **Flip the fraction.** [Endpoints.lean](../formal/Endpoints.lean) proves $H$ is positive infinite, $\text{₩}$ is positive infinitesimal and $H\text{₩}=1$ exactly.
- [x] **Locate the first waiting start.** Put $P=[W_k/H_k]$. Since $0<W_k/H_k\le2^{-k}$, $P$ is infinitesimal in either outcome. Infinitesimal position alone cannot settle the problem.
- [x] **Recover the integer.** Multiplying back yields $HP=[W_k]$. If Collatz fails, $HP$ equals the ordinary least counterexample. If it holds, $HP$ exceeds every ordinary real number.

### Choose one completion route

| Sufficient proof to supply | Already checked implication |
|---|---|
| Both R and E above | `checklist_iff` |
| For every $k$, find a later $j$ with $W_j>W_k$ | `progress_iff` |
| Prove $HP$ is positive infinite for one fixed base, for instance 2 | `endpoint_iff` |
| Prove a finite drop for each $W_k$ directly | `waiting_drop_iff` |

These are alternative formulations of the same gap. Using one of the equivalences to assume another would be circular. **Next proof target.** The prefix $1,\ldots,W_k-1$ is certified by definition of $W_k$ and the chain theorem. Every retained smaller start is at 1 or 2 by the deadline. Produce a finite certificate from $W_k$ to that prefix or to an orbit already certified from it. If the certificates are built recursively, supply a strictly decreasing natural-number rank or another well-founded order on unresolved dependencies. Reusing an unresolved node as its own justification fails this test. One precise test for a proposed argument is whether it supplies a later advance for an arbitrary $k$, with no bound on the intervening delay assumed.

## Finish and verify

- [x] The earlier run covers starts through one million by a separate computational certificate. The reduction here has no finite verification premise.
- [x] [The replay](audit.txt) checks 22 named results added here and 140 prior results used in this build. Run `lake env python -B /absolute/path/to/audit.py` from the built, clean [pinned Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with Lean 4.8.0. Run `python -B check.py` in this directory for [finite controls](check.py).
- [ ] Supply proof terms for R and E or for one equivalent route. Apply the checked implication to obtain an unconditional theorem of type `MovingUnit.Collatz`.
- [ ] Rebuild the final source from a clean checkout, check the theorem statement and dependencies, and replay any external computational premises if introduced. Report the final theorem separately from the current reductions.
