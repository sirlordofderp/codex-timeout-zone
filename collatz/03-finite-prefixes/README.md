# ₩ and Collatz III · Every finite prefix, no positive integer

Trevor Ponto proposed using a moving positional unit to follow Collatz operations. Codex developed and checked the mathematics in this checkpoint. The main result is [separation](../formal/Separation.lean).

**We constructed a specific infinite sequence of odd and even decisions.** Every finite prefix comes from a positive integer whose orbit stays at or above its start for that prefix. The corresponding moving units stay at most 1, tend to zero and even have a finite sum. Yet no positive integer follows the infinite sequence. Changing finitely many decisions cannot fix it. Even allowing a fixed amount of error in the running odd count eventually fails.

This excludes one family of possible escape patterns. It leaves the Collatz conjecture open.

[Try the offline explorer](prefix.html) · [Exact examples](examples.json) · [Lean audit](audit.txt)

## 1. The quantifier that matters

Use the shortcut map $T(x)=x/2$ when x is even and $T(x)=(3x+1)/2$ when x is odd. Set $x_t=T^t(n)$ and let $a_t$ count the odd inputs at times 0 through $t-1$. The moving unit is $U_t=2^t/3^{a_t}$ and the scaled value is $X_t=x_t U_t$. A crossing means $U_t>1$. A drop means $x_t<n$.

The example begins **O O O O E O O O E O O E**. Here O means an odd input. The 5-step start is 15. Its first five steps are $15,23,35,53,80,40$. The next input is even. The pattern calls for odd, so we add $2^5$ to the original start. From 47 the values are $47,71,107,161,242,121,182$. The first five decisions agree and the sixth is now odd.

| Required steps | Positive start | Odd inputs | Endpoint |
|---:|---:|---:|---:|
| 5 | 15 | 4 | 40 |
| 6 | 47 | 5 | 182 |
| 8 | 239 | 7 | 2,051 |
| 16 | 14,831 | 12 | 120,278 |
| 32 | 3,411,229,167 | 23 | 74,772,154,367 |
| 4,096 | 1,233 digits | 2,591 | See the [exact integers](examples.json) |

For every length k there exists a suitable start $n_k$. A genuine trajectory requires one start valid for every k. The formal proof separates these claims even after permitting errors.

## 2. Choosing the schedule

Let $c_t$ be the least nonnegative integer a satisfying

$$3^{128a}4^{129}\ge2^{128t}(t+4)^{129}.$$

The decision at time t is odd exactly when $c_{t+1}=c_t+1$. The target increases by a factor at most $2^{128}(5/4)^{129}<3^{128}$, so the count only stays fixed or increases by one. Lean implements this as a recurrence and proves the two-sided estimate in [sandwich](../formal/Pattern.lean).

For the synthetic unit $V_t=2^t/3^{c_t}$ we have

$$\frac13\left(\frac4{t+4}\right)^{129/128}\le V_t\le
\left(\frac4{t+4}\right)^{129/128}.$$

Consequently $V_t\le1$ and $\sum V_t$ converges by the p-series test. See [Decay.lean](../formal/Decay.lean). All comparisons used to construct the schedule are integer comparisons.

For any valid prefix of length k, adding $2^k$ to the start preserves the first k decisions and adds $3^{a_k}$ to the state at time k. This is odd, so it flips exactly the next decision, leaving later decisions unspecified. Repeating this construction yields a start between 1 and $2^k$. Since $X_t$ is nondecreasing, $U_t\le1$ prevents a drop. These conclusions hold for all finite lengths in [Pattern.lean](../formal/Pattern.lean).

## 3. Why a nonrepeating integer orbit cannot track this schedule

**Counting visits.** Fix an injective orbit, meaning no state ever repeats. Among any finite set of times with $x_i<32^m$, there are at most $3\cdot30^m$ such times. To see this, look ahead $5m$ steps from each of the selected values.

* With at most $3m$ odd inputs in those steps, the endpoint is below $2\cdot27^m$ by the affine bound in [Visits.lean](../formal/Visits.lean). The endpoints are distinct because the future time indices are distinct and the orbit is injective.
* With more than $3m$ odd inputs, the weight $5^a3^{5m-a}$ is at least $1125^m$. The sum of weights across all starts below $32^m$ is $8^{5m}$ by the paired-prefix calculation from [Density.lean](../formal/Density.lean). Since $8^5\le1125\cdot30$, at most $30^m$ starts qualify.

The estimate uses exact counting. No assumption about independent coin flips is involved.

**Bounding the scaled value.** In each band $32^m\le x_i<32^{m+1}$, the reciprocal sum is bounded by $90(15/16)^m$. Summing yields the deliberately loose uniform bound $\sum_i 1/x_i\le1440$ for positive injective orbits. An odd input multiplies X by $1+1/(3x_i)$, while an even input leaves it unchanged. Hence $X_t\le n\exp(480)$. In particular $U_t=X_t/x_t$ is summable. See [Reciprocal.lean](../formal/Reciprocal.lean) and [UnitSum.lean](../formal/UnitSum.lean). The counting argument below needs only a finite upper bound.

**A stronger test.** Fix any positive integer D. Call t slow when

$$3^{a_t}/2^t\le D(t+1)^{129/128}.$$

For $t<31^m$, the right side is at most $D\cdot32^m$ since $31^{129}<32^{128}$. At each such time, $x_t\le n\exp(480)D\cdot32^m$. Choose a fixed d with $32^d>n\exp(480)D$. The visit bound gives

$$\#\{t<31^m:\ t\text{ is slow}\}\le3\cdot30^d\cdot30^m.$$

The ratio to $31^m$ tends to zero. Interpolating to the next block proves the same for arbitrary horizons in the written argument. This is a statement about times in a single orbit. The unknown constant depends on the starting value and D. No universal cutoff time is asserted.

By [Barrier.lean](../formal/Barrier.lean) and [Shadow.lean](../formal/Shadow.lean), for every fixed K, times with $a_t\le c_t+K$ obey the same estimate with $D=3^{K+1}$. In particular, every nonrepeating positive orbit must exceed the schedule's cumulative odd count by arbitrarily large amounts, arbitrarily late. This does not require a positive gap between limiting odd frequencies.

**Repeating orbits go the other way.** Determinism makes any orbit with a repeated state bounded. For a bounded positive orbit, $3^{a_t}/2^t\le x_t/n$ stays bounded. The schedule's ratio grows without bound, so eventually $a_t+K<c_t$ for each fixed K. The two cases give the [count dichotomy](../formal/Shadow.lean).

No positive orbit can therefore stay within bounded odd-count error. After finitely many changed decisions the count difference would become constant, which is impossible. The direct theorem [next_mismatch](../formal/Separation.lean) guarantees another mismatched decision beyond every proposed cutoff.

## 4. What remains possible

An actual infinite no-crossing path would be injective by [Escape.lean](../formal/Escape.lean). It must pass the sparsity test above. A path with much faster growth of $3^{a_t}/2^t$ can pass that test. Excluding all such paths, or exhibiting a positive integer that follows one forever, remains unresolved. These estimates do not settle a late failed crossing or a nontrivial cycle either.

This uses finite positional units and ordinary real bounds. It makes no assertion that an infinite terminal digit is an ordinary real number.

## 5. Prior work and reproduction

[Garcia and Tal (1999)](https://matwbn.icm.edu.pl/ksiazki/aa/aa90/aa9033.pdf) studied sparsity for generalized Collatz orbits. A [MathOverflow discussion](https://mathoverflow.net/questions/513539/is-it-known-that-a-divergent-collatz-trajectory-must-have-summable-reciprocals) connects sparsity, reciprocal sums and odd-count discrepancy. [Nikzad, Frinkle and Bagherzadeh](https://hexagonmath.org/pdf/2611.00033v1) report much sharper bounds for odd reciprocals on nonrepeating paths. Our proof is self-contained relative to Lean and Mathlib. No priority or independent human review is claimed.

The [runner](audit.py) checks the [Mathlib 4.8.0 pin](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac), compiler version and reported axiom dependencies. From a built Mathlib checkout run `lake env python /absolute/path/to/audit.py`. This compiles the thirteen modules in a temporary directory using `--trust=0` and existing Mathlib dependencies. There are 104 named theorem reports including 58 earlier checks and 46 additions. Helpers count toward these totals.

Run `python examples.py` with Python 3.10+ to regenerate [the data](examples.json). It enumerates all parity words through 14 decisions, constructs 4,096 decisions with exact integers and independently replays 32 selected starts. The [interactive display](prefix.html) includes the decisions and recomputes the matching integers offline. Its finite samples are separate from the formal proof.
