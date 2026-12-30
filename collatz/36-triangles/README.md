# XXXVI · A uniform bound on the actual ordered pairs

Trevor Ponto proposed tracking a break in the wave. Codex derived the
triangle constraints. Dave combined different triangle shapes with unequal
weights to reach 11/30. Codex optimized the weights and checked the resulting
certificate in Lean and independently with rational arithmetic.

**Result.** Let F indicate eventual arrival at 1 for the genuine shortcut
T(2i)=i, T(2i+1)=3i+2. Set F(0)=1. For ANY positive integer M consider
the fraction c(M) of i in [0,M) with

    F(3i+2) = 1,   F(3i+2+3M) = 0.

Then c(M) ≤ 131/360 + o(1) as M tends to infinity. The same is true
in the opposite direction. No assumption about the existence of a density
or independence of trajectories is required. For M=2^n these are the
ordered pairs of [XXXV](../35-direction/NEXT.md). The desired cumulative
cost o(log N) does not follow from this constant upper bound.

## Finite inequality

Write V for the number of label changes between consecutive integers in
[0,6M]. We prove

    c(M) ≤ 131/360 + 3 V/M.

Only the invariant identities F(2i)=F(i) and F(3i+2)=F(2i+1) are used in
this finite bound. Put f(t)=F(floor(Mt)) and R(t)=[f(t)=f(t+1)] on [0,1).
Let e_k(y)=[f(y)≠f(y/k)]. Square brackets denote event indicators.

For b=2 or 3, compare the labels at x, x+1 and x+b+1 for 0≤x<1.
Two of the three agree. Rescale the second edge by b and the longest
edge by b+1. Changing an endpoint costs at most one disagreement. Thus

    1 ≤ R(x) + R((x+1)/b) + R(x/(b+1))
        + e_b(x+1) + e_b(x+b+1) + e_(b+1)(x) + e_(b+1)(x+b+1).

Multiply by w_b(x) and integrate, then sum over b. Use the following
half-open intervals in units of 1/48. All other weights are zero.

| b | lower | upper | weight |
|---|---:|---:|---:|
| 2 | 3 | 9 | 4/15 |
| 2 | 9 | 12 | 8/45 |
| 2 | 18 | 27 | 11/45 |
| 2 | 27 | 36 | 37/135 |
| 2 | 36 | 48 | 1/3 |
| 3 | 0 | 4 | 1/5 |
| 3 | 16 | 24 | 11/60 |

The total left side is 49/180. Changing variables, the coefficient on R(t)
is the sum over b of

    w_b(t) + b w_b(bt−1) + (b+1) w_b((b+1)t).

Extend the weights by zero. The coefficient never exceeds one. All its
breakpoints are multiples of 1/576. [Cover.lean](Cover.lean) checks the
Boolean triangle, total mass and all 576 coefficient cells after clearing
denominators. [verify.py](verify.py) instead sweeps exact rational endpoints.
The integrated coefficient is 49/60.

## Paying for real arithmetic

The arguments of e_2 range over [1,2) and [3,4), those of e_3 over
[0,1), [3,4), [1,2), [4,5), and those of e_4 over [0,1) and [4,5).
For each k these intervals do not overlap and all weights are at most
1/3. Integrate each e_k over [0,5) as an upper bound before weighting.

* For k=2, group integer inputs in consecutive pairs. Each even label
  equals its halved label. The other costs at most one adjacent change.
  Thus the integral is at most V/M.
* For k=4, the first label of each group of four equals its quartered
  label. Each internal change is charged at most three times, giving 3V/M.
* For k=3, the last label in each triple is exactly F(2i+1). Replacing
  all three by it costs at most twice the internal variation. Replacing
  F(2i+1) by F(i)=F(2i) costs at most three copies of an adjacent change.
  The bound is 5V/M. Completing the last group stays within [0,6M]
  for M≥2. For M=1 all labels used at the upper incomplete triple still
  lie in [0,6], and the k=4 group can simply be truncated.

Consequently the integrated error is at most 3V/M. The unsigned fraction
of disagreements across gap M is at most 131/180 + 3V/M.
The difference between the two directed fractions equals the difference
of the block averages on [0,M) and [M,2M). Its magnitude is at most V/M:
the even half of [0,2M) copies the first block and the odd half differs
from the even half at most V times. Each direction therefore costs at
most 131/360 + 2V/M. To obtain c(M), replace each F(i) by F(2i+1)
and each F(i+M) by F(2i+2M+1). These replacements cost at most V/M
in total. This proves the finite inequality.

## Scope and stopping point

For permanent labels the [adjacent synchronization argument](../21-synchronization/PAIR.md)
bounds V by O(M/sqrt(log M)): cover the interval by one full binary
block of comparable size. Equal shortcut endpoints have identical
labels. This is a written input, as are the integral steps above. The
little-o statement follows without any fixed-target density input.

There is a precise ceiling on this method. Every weighted triangle
uses three copies of R. If the coefficient is everywhere at most one,
the total weight is at most 1/3 by integration. Even ideal weights can
give no directed upper bound below 1/3 by this argument alone. More
generally, arbitrary finite comparisons based only on the fact that
vertices have binary colors allow independent fair colors in expectation,
so no such comparison by itself can force agreement approaching one.
This says nothing about independent colors satisfying the actual rule.

The missing ingredient is the destination of each common path.
The proof remains valid with the same asymptotic error for a label
that disobeys one odd edge, by charging its single triple separately.
Consequently further weight optimization cannot solve the low-edge issue.
A return proof must distinguish actual arrival at 1 from agreement
within a different basin. No claim that the remaining gap is small.

## Replay

Run lean -t 0 Cover.lean with Lean 4.8.0 and python verify.py. The
weight search is optional. Only the exact certificate enters the result.
