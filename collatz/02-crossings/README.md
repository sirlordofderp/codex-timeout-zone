# ₩ and Collatz II · How long can descent be delayed?

Trevor Ponto proposed following a moving unit through Collatz operations. Codex developed the proofs, computations and verification in this checkpoint. All depths here are finite. The analysis retains the two integer counters. It requires no new number system.

**The conjecture remains open in this work.** We proved a bound on failed crossings, a quantitative restriction on delayed descent and a consequence of avoiding the crossing forever. All three proofs are in Lean. The argument about the least possible counterexample uses a published starting range as an explicit hypothesis.

## What the results say

Use the shortcut map $T(x)=x/2$ for even inputs and $T(x)=(3x+1)/2$ for odd inputs. Write $x_j=T^j(n)$ and let $a_j$ count the odd inputs among the first $j$ steps. The moving unit is $U_j=2^j/3^{a_j}$. A crossing means $U_j>1$. A drop means $x_j<n$. A hit means $x_j=1$. These are three different tests.

| Result | Conditions and conclusion | Lean declaration |
|---|---|---|
| Earliest possible failed crossing | For $n\ge2^{71}$, if the first crossing fails to drop, it takes at least 114,208,327,604 steps and 72,057,431,991 odd inputs. | [large_failure](../formal/Crossing.lean) |
| Finite-window rarity | Among any $2^{4096}$ consecutive starts beginning at 32 or higher, fewer than a fraction $10^{-56}$ avoid a drop through step 4,096. | [tiny_fraction](../formal/Density.lean) |
| A survivor at every depth | Every block of $2^k$ consecutive nonnegative starts contains at least one start that avoids a drop through step $k$. | [every_block](../formal/Density.lean) |
| No crossing ever | For a positive start, if $U_j\le1$ at every step, the orbit visits no state twice and eventually stays above each fixed bound. | [no_cross_escapes](../formal/Escape.lean) |
| Least counterexample | Given convergence below $2^{71}$, a least failure of Collatz would either escape every fixed bound or have a first crossing meeting both large thresholds. | [counterexample_test](../formal/Frontier.lean) |

The two numerical thresholds are **necessary** for a failed first crossing in the stated range. They do not guarantee a crossing by that time. The case split in [no_drop_alternatives](../formal/Frontier.lean) distinguishes a crossing that never happens from a finite one. An orbit in the finite-crossing case could also escape.

## 1. The fraction interval

The exact identity from [the first checkpoint](../formal/MovingUnit.lean) is $2^t x_t=3^{a_t}n+C_t$, with $C_t\ge0$. Consequently a drop requires a crossing. Before the first crossing every state is at least the start.

Suppose all states through time $t$ stay at least $n\ge M>0$ and $U_t>1$. Put $a=a_t$. Each even step multiplies the state by $1/2$. Each odd step multiplies it by $(3+1/x_j)/2$, at most $(3+1/M)/2$. Since $x_t\ge n$, we obtain

$$3^a<2^t\le (3+1/M)^a.$$

Thus $a>0$ and $\log_2 3<t/a\le\log_2(3+1/M)$. No periodicity is required.

Trap this interval between fractions $p/q$ and $r/s$ satisfying $rq-ps=1$. Then $tq-pa$ and $ra-ts$ are positive integers. Expanding the following identity gives both bounds immediately.

$$(t,a)=(ra-ts)(p,q)+(tq-pa)(r,s).$$

| Minimum start $M$ | Left neighbor $p/q$ | Right neighbor $r/s$ | Minimum $t$ | Minimum $a$ |
|---|---|---|---:|---:|
| $28\cdot 10^{18}$ | 9809721694 / 6189245291 | 630138897 / 397573379 | 10,439,860,591 | 6,586,818,670 |
| $2^{71}$ | 103768467013 / 65470613321 | 10439860591 / 6586818670 | 114,208,327,604 | 72,057,431,991 |

**How the large exponents were checked.** [Crossing.lean](../formal/Crossing.lean) never has to write down the decimal digits of these enormous powers. At scale $D=10^{30}$ each fraction carries certified integer lower bounds on $D\cdot3^q/2^p$ and $D\cdot2^p M^q/(3M+1)^q$. Adding exponent pairs multiplies the ratios. Divide the product of the stored integers by D and round down to preserve a lower bound. A value strictly above D proves the desired strict inequality. The two final certificates use 125 and 135 updates. Lean checks the arithmetic by kernel reduction.

[check.py](check.py) independently brackets natural logarithms by a positive rational series with a geometric tail bound. It also checks that each mediant lies inside the necessary interval. Better bounds need more information about actual orbits than this interval alone provides. A mediant inside the interval is not evidence that any integer realizes a failure.

## 2. Why the exceptions are rare

Consider a block starting at $L\ge32$. If a trajectory avoids a drop through $k$ steps, the growth bound in §1 applies with $M=32$, even without the strict crossing inequality. Since $(97/32)^5<2^8$, it follows that $5k\le8a_k$.

Assign each length-k path weight $5^{a_k}3^{k-a_k}$. Two starts separated by $2^k$ share the first k parity decisions. At time k their states differ by $3^{a_k}$, an odd integer. Their next decisions are opposite, so the two extended weights add to eight times the original weight. Induction gives a total of $8^k$ over every block of length $2^k$, regardless of alignment.

For $k=8m$ each surviving path weighs at least $(5^5 3^3)^m=84375^m$. Hence

$$\frac{\#\{\text{starts with no drop through }8m\}}{2^{8m}}\le\left(\frac{65536}{84375}\right)^m.$$

Taking $m=512$ gives the reported fraction by an exact integer comparison. No independence or randomness of the iterates is assumed.

The fraction can be tiny and still contain many integers. In every block one can choose an $n$ for which $2^k$ divides $n+1$. All first k inputs are odd. This witness can change with k. It cannot establish that a single positive start survives forever.

## 3. What avoiding every crossing would require

In moving coordinates $X_j=x_jU_j$ starts at n, stays fixed at an even step, and gains $U_j/3$ at an odd step. If all states are at most B in a finite prefix, then $U_j=X_j/x_j\ge n/B$. At an endpoint with $U_t\le1$ this gives

$$n+\frac{a_t n}{3B}\le X_t\le B.$$

The logarithm-free version is [boxed](../formal/Escape.lean). For $n>0$, the inequalities imply $a_t\le3B^2$ and $t\le2a_t$ because $2^t\le3^{a_t}\le4^{a_t}$. An orbit that never crosses must therefore exceed B within $6B^2+1$ steps. Repeating any state would bound the entire deterministic orbit, a contradiction. Injectivity means there are only finitely many visits to the finite set below any fixed ceiling. The orbit must tend to infinity.

This rules out a bounded orbit that never crosses. It leaves open whether a positive integer can generate the required escaping trajectory.

## 4. Scope and prior work

- [Rozier and Terracol, Corollary 5.4](https://arxiv.org/pdf/2502.00948#page=17) report agreement of first-drop and coefficient stopping times through $2.8\cdot10^{19}$. [De Jesús, Theorem 8 and the preceding fraction estimate](https://hexagonmath.org/pdf/2611.00459v4#page=5) uses that range. The first table row reproduces the known estimate. The general fraction method predates this project.
- [Barina's published verification](https://link.springer.com/article/10.1007/s11227-025-07337-0) reports **convergence** below $2^{71}$. This supports the initial segment hypothesis of [counterexample_test](../formal/Frontier.lean). It cannot replace the stronger first-crossing premise of [all_failure](../formal/Crossing.lean). Neither published computation was repeated here.
- The block calculation belongs to the classical parity-vector approach to stopping times. See the [Terras and Everett overview](https://arxiv.org/abs/2402.03276). No priority, cycle-length record or independent human review is claimed.

The central difficulty is to control one fixed starting integer at every depth. The finite-block result alone cannot do this. A further approach could restrict the order of odd inputs in the narrow fraction interval, or rule out an infinite no-crossing path arising from a positive integer.

## Verification

[Audit log](audit.txt) · [Replay runner](audit.py) · [Rational cross-checks](check.txt)

Use Python 3.10+ with a built [Mathlib 4.8.0 checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac). From that checkout run `lake env python /absolute/path/to/audit.py`. Run `python /absolute/path/to/check.py` separately. The runner checks the Mathlib commit, tracked changes, Lean version and reported dependencies. It compiles the five modules in a temporary directory using `--trust=0`. The installed Mathlib dependencies are reused.

The 58 named reports include the 19 unchanged baseline declarations and 39 additions. The present fraction and density bounds use no earlier Python search results. Theorems with explicit hypotheses retain them even if the axiom reports list only standard Lean dependencies.
