# XXII · Can a large rise and a long wait coexist?

Trevor Ponto's Hollow Purple program. Analysis by Codex and Dave. **Open.**
Phase XXI showed why local synchronization can miss a single bad edge.
Here the exact odd increment controls how much inverse weight a failure must accumulate.
The key target for divergence is a gap in a set of peaks. Even infinitely many exceptional peaks can be compatible with such gaps.

## The test

Use the shortcut map $T(u)=u/2$ for even inputs and $(3u+1)/2$ otherwise.
For $x\ge3$ let

$$m_0=\left\lceil\sqrt{(2x+2)/3}\right\rceil,\qquad
L(x)=\max(3,\lceil(2m_0-1)/3\rceil).$$

For each path $y_k\to\cdots\to y_0=x$ of length $0\le k\le x$
inside $[L(x),x]$, count its squared slope $w_k^2=9^{a_k}/4^k$,
where $a_k$ counts odd inputs. Sum over all lengths and paths to get $H(x)$.
Include the empty path and allow repeats. Call $9H(x)\ge4x$ an alarm.
It is live at deadline $D(x)$ when none of the next $D(x)$ steps from $x$ falls below $L(x)$.

**Escape theorem.** If any orbit diverges, then for **every sufficiently large integer** $m$,
the interval

$$I_m=[m^2,(3m^2-2)/2]$$

contains an alarm that stays live forever. Thus arbitrarily large empty intervals of this form for any finite deadline rule out divergence.

**Cycle theorem.** Let $n$ be the minimum of a nontrivial cycle.
Either $I_n$ contains a permanently live alarm or the maximum $x<n^2$ is an alarm whose entire future stays in $[L(x),x]$.

## Proof

Read one path backwards, using $w_i$ for the slope of its final $i$ steps, $w_0=1$.
The shortcut rule gives

$$2w_i y_i=2w_{i+1}y_{i+1}+[y_{i+1}\text{ odd}]w_i.$$

With $S_j=\sum_{i<j}w_i$ and $Q_j=\sum_{i<j}w_i^2$, telescoping and summing $(3w_i-2)^2\ge0$ give

$$2x\le 2w_j y_j+S_j,\qquad 12S_j\le9Q_j+4j.$$

* For a record reached in $d\le x$ steps from $y_d^2\le x$, either $3S_d\ge2x$ and $9Q_d\ge4x$, or $3w_d y_d>2x$ and $9w_d^2>4x$.
* For a cycle maximum unwind $d=x$ steps, repeating as needed. For every $i<x$, $2x-S_x\le2xw_i$. Summing gives $2x\le3S_x$ and $9Q_x\ge4x$.

Every suffix counted here is included in $H$ if the path stays in the band.

An unbounded positive integer orbit cannot repeat, hence eventually leaves every finite set.
Choose $m$ larger than its start and take the **last** value $a<m$ before it stays above or at $m$. Then $2m\le3a+1$.
From $a$ take the first crossing $x\ge m^2$. Its predecessor is at most $m^2-1$, giving $2x+2\le3m^2$.
Thus $m_0\le m$, $a\ge L(x)$ (the orbit avoids 1 and 2), and $a^2\le x$.
All values through the crossing are distinct and at most $x$, so $d<x$. The record bound applies and the future stays at least $m$.

On a nontrivial cycle, if the maximum reaches $n^2$, start at $n$ and use the first crossing in one lap with $m=n$. The same inequalities hold, including $2n\le3n+1$.
Otherwise $x<n^2$ implies $m_0\le n$, so the whole cycle lies in the band. Apply the cycle bound.
Every bounded orbit eventually cycles, completing the split.

## Removing the shallow terms

On the single witnessing path, terms with $w_i\le1/4$ cost at most $(x+1)/16\le x/12$.
For each fixed odd count $a$, the lengths are distinct and at least $a$.
Their total is at most $(4/3)(9/4)^a$. Thus counts through $A$ cost strictly less than $(12/5)(9/4)^A$.
Remove counts with $108(9/4)^a\le5x$ for a cost strictly below $x/9$.
The residual sum over all paths must therefore **exceed** $x/4$ on a witness.
Its terms lie in the strip

$$108(9/4)^a>5x,\qquad 1/4<3^a/2^k\le x/L(x).$$

The upper inequality follows from the positive affine correction.
For each $a$ only logarithmically many lengths remain. There can still be many compatible paths.

A separate all-branches bound is useful for comparison. Before the first reversed odd input, the allowed total block lengths $g\ge1$ satisfy $2^g x=1\bmod 3$, forcing one parity or no solution. The sum of $9/4^g$ is at most $12/5$.
All-even tails cost at most $4/3$. Hence the maximum mass with at most $A$ odds satisfies $B_0\le4/3$, $B_{A+1}\le4/3+(12/5)B_A$, giving $B_A<(16/7)(12/5)^A$.
The sharper single-path cutoff above exploits that only one witness is needed.

## What to prove next

1. **Escape.** Use $D(x)=4\,\mathrm{bitlength}(x)$ as a falsifiable first choice. Let $N(X)$ count live alarms through $X$. It suffices to show $\liminf N(X)/\log X < 1/\log(3/2)$ (natural logs). Indeed choose $m_{j+1}=\lceil\sqrt{3/2}\,m_j\rceil$. The intervals are disjoint and $\log m_j^2=j\log(3/2)+O(1)$ by the geometric series for rounding errors. Divergence forces at least one per interval. A single thin subsequence suffices.
2. **Mechanism.** On a shell $X\le x<2X$, sum the residual weight only where the future survives. Each joint alarm spends more than $X/4$. Use the joint count in step 1 (the witness passes both tests). For each inverse word write $2^kx=3^ay+c$ and for a future word write $2^j z=3^b x+e$. Retain the integer quotient in the first equation when imposing the second. The past fixes a class modulo $3^a$, the future one modulo $2^j$. Once the product exceeds the shell width, charging one rounding error per word pair loses the whole estimate. Group words by the actual compatible quotient and bound occupied classes. First target a bound below $X/4$ on shells covering infinitely many full $I_m$. No such estimate is established here.
3. **Cycles need their own argument.** For narrow cycles additionally discard peaks that exceed $x$ in the forward test. For wide cycles retain the minimum $n$ and the first crossing. Require the return word to close at that same $n$. For a lap of length $p$ with $b$ odd inputs and correction $c$, enforce $(2^p-3^b)n=c$ together with every intermediate lower bound. A gap at unrelated scales cannot exclude an isolated cycle. A bound on all live alarms beyond a certified cutoff would handle both cases.

Stop increasing the scan if it only shifts the last exception. The unresolved work is to control joint occupancy and exact returns.

## Reproduction and limits

Run `python -B check.py`. The [pilot](results.txt) enumerates every possible launch through a million, collecting a prefix only when its endpoint is the running maximum and its length is admissible. Running maxima increase weakly and running minima decrease weakly, so leaving the permitted band is permanent for that prefix. An independently implemented inverse recurrence checks $H$ through 5,000. Decisions use integers or exact fractions. Rounded ratios are display only.

There were 34 alarms, all passing the residual test. Nine survived four steps per binary digit. Only 107 survived eight. All dropped below the floor within 68 steps. Before the forward test the alarms covered 729 of 814 complete test intervals, falling to 57 at factor four. These overlapping intervals are not independent samples. The deadlines are exploratory. No asymptotic estimate follows.

[Lean](../formal/PeakBarrier.lean) checks the telescoping and square inequalities, both path bounds under explicit hypotheses, crossing arithmetic and the scalar recurrence step. The map-to-path construction, shell and cycle arguments, counting and code correctness remain written or experimental. [Audit](audit.txt) covers six declarations. From the [pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/22-peak/audit.py`.
