# ₩ and Collatz IV · How long can the odd steps stay balanced?

Trevor Ponto proposed tracking Collatz with a moving positional unit. Codex developed and checked this installment. Everything here uses exact integer arithmetic. No assumption about an infinitesimal is needed.

**Main result.** If an orbit avoids 1, its odd steps must become uneven in a measurable way. This holds on every tail of the orbit. We also bound how many decisions would need to change to make a long prefix balanced. The Collatz conjecture remains open.

[Lean audit](audit.txt) · [Exact examples](examples.json) · [Reproduction code](examples.py)

## What balance means

Use the shortcut map $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. Let $x_t=T^t(n)$ and let $a_t$ count odd inputs at times $0$ through $t-1$. The unit $U_t=2^t/3^{a_t}$ crosses 1 when $2^t>3^{a_t}$. A drop means $x_t<n$. A drop requires a crossing.

Write O or E for the input to each step. A finite word is **balanced** if any two contiguous pieces of the same length differ by at most one O. Overlaps count. For instance the prefix O O E O O E is balanced. In O O E E the pieces O O and E E already differ by two.

## The finite test

Choose an integer $m\ge1$ with $0<n<2^{2m-1}$. If the first $10m$ decisions are balanced, **the orbit hits 1 by time $5m$**. This test has no drift assumption. A convenient choice for a seed of bit length $b$ is $m=\lceil(b+1)/2\rceil$.

For example, any positive start under 128 with 40 balanced decisions reaches 1 within 20 shortcut steps. Failure of the balance test gives no verdict on convergence.

If the unit has not crossed by time $5m$, a balanced prefix of length $10m$ instead forces $n\ge2^{2m-1}$. For $n>1$ a hit at 1 is a drop. For $n=1$ the unit crosses by step 2. These are [balanced_hit and balanced_lower](../formal/Finish.lean).

### A bound that uses the actual odd count

Suppose the first $2J$ steps are balanced, $J\ge2$, and $U_t\le1$ throughout $0\le t\le J$. The following three conclusions hold simultaneously.

$$
\max_{0\le i\le J}x_i > 2^{J-1},\qquad
3x_J > 2^{J-1},\qquad
3^{a_J}(3n+a_J)>2^{2J-1}.
$$

The last inequality is useful when the trajectory grows slowly. It gives a lower bound on any admissible start from just the prefix length and midpoint count, once the hypotheses are checked.

As an example take $a_t=\lceil t/\sqrt{2}\rceil$. Counts on a length-$s$ interval are the floor or ceiling of $s/\sqrt{2}$, so this word is balanced. Since $1/\sqrt{2}>2/3$ and $3^2>2^3$, it never crosses. Every finite prefix has a positive representative. Its minimum size grows without bound.

| Steps | Least positive start | Lower bound from the midpoint |
|---:|---:|---:|
| 10 | 167 | 1 |
| 20 | 556,199 | 24 |
| 40 | 389,677,612,199 | 12,767 |
| 320 | 316 bits | at least 137 bits |
| 4,096 | 4,096 bits | at least 1,797 bits |

The computed examples use integer square roots. The proof of balance for this specific irrational slope is written above. The general inequalities are machine checked. The bit lengths in the last column refer to the bound alone.

## Why the proof works

1. **One fixed start.** Equal length-$L$ parity prefixes force the starts to agree modulo $2^L$. Inductively, if two ordered starts differ by $2^k q$, their step-$k$ states differ by $3^{a_k}q$. Matching the next parity forces $q$ even. Thus there is at most one representative in $[1,2^L]$. Existence for any finite binary word follows from [finite_realizer](../formal/Pattern.lean). In particular a prescribed infinite count sequence has a positive start exactly when its finite prefixes have positive starts under a common bound $B$. Compare each longer representative with the length-$B$ one using $B<2^B$. See [bounded_iff](../formal/Windows.lean).

2. **Counting windows.** For each length-$L$ stretch, write its running odd counts for lengths 1 through $L$. Two such lists are pointwise comparable. A switch from one list leading to the other leading would give equal-length interior stretches differing by at least two. Sum each list. The sums vary by at most $L$, and equal sums of comparable lists force identical lists. Hence at most $L+1$ different windows occur. See [balance_limit](../formal/Balance.lean).

3. **Forcing repetition.** From $2(x_{t+1}+1)\le3(x_t+1)$ and $3^5<2^8$, every state up to time $5m$ is below $2^{5m-1}$ under the seed bound. Take $L=5m-1$ and start windows at $0,\ldots,5m$. Two agree, so their states coincide. This proves [forced_repeat](../formal/Balance.lean).

4. **Identifying the cycle.** Use the first repeated endpoint. The following cycle of length $p$ has distinct phases, and the available balanced prefix covers two turns starting at the cycle entry. If $p\ge3$, two phases agree through $k=p-2$ decisions by the same counting argument. Write their ordered states as $x,y=x+2^k q$. They have the same total odd count $a$ over a cycle. Their last two decisions have equal weights. In $4T^2(z)=3^r z+c$, the possible corrections at each weight $r=0,1,2$ are respectively $\{0\},\{1,2\},\{5\}$. Subtracting the two return equations gives $(2^p-3^a)q\le1$. Positivity and the orbit identity give $2^p\ge3^a$. Reduction modulo 8 gives $2^p-3^a\ge2$ since powers of 3 are 1 or 3 modulo 8. Thus $q=0$, contradicting distinct phases. Periods 1 and 2 leave only the loop through 1 and 2. See [Cycles](../formal/Cycles.lean).

5. **Midpoint estimate.** Under the no-crossing assumption, repetition by $J$ would force a hit by $J$ as above. Use $L=J-1$ to force a state $x_i>2^{J-1}$ by time $J$. The remaining $J-i$ steps contain at least $a_{J-i}-1$ odd inputs. The orbit identity then gives $3x_J\ge x_i$. In $2^J x_J=3^{a_J}n+C_J$, every odd step contributes at most $1/3$ to $C_J/3^{a_J}$ before crossing. Multiplying the midpoint bound through gives [measured_lower](../formal/Finish.lean).

## Mismatches must accumulate

Compare an orbit to **any** balanced word of the same length. A mismatch is a different parity at the same time index. Insertions, deletions and differences between the running counts are separate questions.

For $m$ as above, split the trajectory into $k$ consecutive pieces of lengths $10m,40m,160m,\ldots$. Their total length is

$$
H_k=10m(4^k-1)/3.
$$

If the orbit avoids 1 through time $H_k$, it disagrees with every balanced comparison word in **at least $k$ positions**. At the end of the first piece the state is below $2^{8m-1}$ by the same growth bound. Thus we can restart with $4m$. Each piece must contain a mismatch or the finite test would force a hit. See [distance_bound](../formal/Distance.lean), whose second input is a positive or zero integer representative. Every finite comparison word can use a positive representative by [finite_realizer](../formal/Pattern.lean).

For a start below 128 take $m=4$. Avoiding 1 through 840 steps forces at least three mismatches, one in each of the disjoint pieces of lengths 40, 160 and 640. This is a logarithmic lower bound. It permits a vanishing fraction of mismatches and gives no upper bound on the time to reach 1.

## A failed extension and the next case

**Allowing a difference of two breaks the midpoint inequality.** Take $n=27$ and $J=11$. The 22 inputs read

`OOEOOOOOEOEOOEOOOEOOOO`

Their maximum difference is two. The unit stays below or equal to 1 through time 11. Yet $a_{11}=8$ and the required inequality would say $2{,}097{,}152<583{,}929$. This refutes the relaxed estimate. The orbit itself reaches 1.

A tractable next family lets each block be **OOOE** or **OOEO** independently. Both choices avoid crossing within the block when started at unit 1, and each multiplies the current unit by $16/27$. At every time $t$, $4a_t-3t$ lies between $-1$ and $3$. Subtracting two endpoint errors gives a discrepancy of at most one from $3s/4$ on any length-$s$ interval. Equal-length intervals can therefore differ by at most two.

For the state $x$ at a block boundary the exact update is

$$
16x' = 27x + c,\qquad c\in\{19,23\}.
$$

These choices require $x\equiv7,11\pmod{16}$ respectively. Each residue also suffices, by the four decisions of the representatives 7 and 11 and the prefix lifting law. Consequently only one choice can work at a given state. The [script](examples.py) enumerates all 4,096 twelve-block words, with minimum positive start 24,794,102,427 across those words. Whether any single positive integer continues indefinitely in this family is unresolved by this work. A proof excluding that family alone would still leave other trajectories.

## Evidence and attribution

William C. Houze's preprint [Sharp Exit Bounds for the Critical Sturmian Parity Word](https://aixiv.online/pdf/2611.00363) gives the balanced-cycle classification in Theorem 5 and sharper results for the single critical slope. Its discussion of Terras, Dubickas and De Jesús puts the residue and window methods in context. This installment gives its own Lean proof and treats finite balanced prefixes without fixing a slope. No priority claim is made. For earlier work on the 2-adic interpretation see [López and Stoll](https://math.colgate.edu/~integers/j13/j13.pdf).

The five modules added here are Windows, Balance, Cycles, Finish and Distance. The 13 earlier modules are included for reproducibility. The [audit](audit.txt) records named declarations, including supporting lemmas. It checks each module with Lean 4.8.0 at trust level zero, allowing only propext, Classical.choice and Quot.sound. The written examples and two-choice investigation are separate computations.

To replay, use a clean, built Mathlib checkout at commit b5eba595428809e96f3ed113bc7ba776c5f801ac with its pinned toolchain. From that checkout run `lake env python -B /path/to/Collatz-IV/audit.py`. To reproduce the data, run `python -B examples.py` from this folder with Python 3.10 or later. The script compares regenerated values with the saved file. Large integers in the examples are stored as decimal strings.

The sweep considers seeds 1 through 65,536 and even prefix lengths from 4 through 40. It stops checking balance for a seed once a shorter prefix fails. Of 128,120 balanced seed-length pairs, 25,875 qualified for the midpoint inequalities. Ten met the small-seed hit criterion at the tested multiples of ten. No qualifying test failed. The general conclusions rest on the Lean proofs.
