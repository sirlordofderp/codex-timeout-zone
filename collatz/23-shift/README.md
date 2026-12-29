# XXIII · The shifted energy and the four launches

Trevor Ponto's Hollow Purple project. Dave derived the single-path square bound and the asymptotic $9/5$ coefficient. Codex developed the shifted identity, exact constants, level sweep and Lean checks. No priority claim. **The universal gap and cycle exclusions remain open.**

[XXII](../22-peak/README.md) needed total inverse energy at least $4x/9$. For a square crossing we can now require a **single** path of energy at least $(9x+14+9/x)/5$. There is also a separate lower bound on a normalized cycle. The finite experiment identified which part of the test actually did the work.

## One variable removes the odd correction

Use the shortcut map $T(v)=v/2$ on even inputs and $(3v+1)/2$ on odd inputs.
Along one forward path start $H=1$, and update $H'=1+s^2H$ with slope $s=1/2$ or $3/2$. Expanding gives the sum of squared slopes of all suffixes including the empty one. Other paths contribute nothing to this score.

Let $R=(5H+4)/(9(v+1)^2)$. At an odd input both $v+1$ and the square root of $5H+4$ multiply by $3/2$. Hence **R stays exactly constant**. At an even input,

$$R'=\alpha R+(1-\alpha)\frac{32}{9(2v+3)},\qquad
\alpha=\left(\frac{v+1}{v+2}\right)^2.$$

This is a convex combination. The whole history can be bounded without estimating the number of branches.

**Record.** Suppose a path from $a<m$ first crosses $m^2$ at $x$ with $m\ge3$. Initially $R=1/(a+1)^2\ge1/x$. Every even target in the formula is at least $1/x$ since $v\le x$ and $32x\ge9(2x+3)$. At the peak,

$$H\ge\frac{9(x+1)^2/x-4}{5}=\frac{9x+14+9/x}{5}.$$

**Cycle.** Start at a cycle maximum $x$ and take one lap. The energy update is $H\mapsto C+rH$ where $C>0$ and $r$ is the squared lap slope. The affine state update has positive offset because some input must be odd. Returning to positive $x$ therefore forces $0<r<1$. Use the unique fixed energy $H_*=C/(1-r)$, equivalently the sum over all suffix lengths of the endlessly repeated lap. There must also be an even input, so the product of the averaging coefficients is strictly below one. The fixed ratio is at least the smallest even target. Thus

$$(5H_*+4)(2x+3)\ge32(x+1)^2.$$

This uses a normalized lap, **not** the finite depth-$x$ mass of XXII. It supplies a necessary condition. No contradicting upper bound is known.

[Lean](../formal/ShiftEnergy.lean) uses the denominator-free difference $D=(5H+4)b-9(v+1)^2$. Odd steps give $9D/4$ and even steps give $(D+32b-9(2v+3))/4$. The [five checks](audit.txt) cover both identities, propagation along an inductive rational path carrying its squared slope, the record inequality and the fixed-lap bound assuming a closed energy path with $r<1$. The integer orbit construction, fixed-point argument and algorithms are written reasoning and code.

## Exact histories and the gap target

For level $m\ge3$, a candidate leaves $a<m$, stays at or above $m$ and first reaches $x\ge m^2$. Require $a\ge3$. A divergent integer orbit cannot repeat and eventually leaves each finite set. Its last exit from below $m$ gives exactly such a path for every sufficiently large $m$. It also stays above or at $m$ forever afterwards. For $2m$ the last exit occurs no earlier. Its subsequent crossing must follow the first crossing for $m$, since $2x+2\le3m^2$. This gives an ordered pair test.

For a proposed endpoint $x$ after at least one step, let $P$ be the maximum before the endpoint including $a$, and $U$ the minimum after launch including $x$. The levels served are exactly the integers in

$$[\max(a+1,\lfloor\sqrt P\rfloor+1),\ \min(U,\lfloor\sqrt x\rfloor)].$$

Each inequality is required by the definition and together they suffice. The lower endpoint increases weakly. Once the running minimum falls to $a$ or its square is no larger than the previous maximum, no later endpoint can qualify. This lets one scan all levels together. The code raises on an unfinished launch.

**A shorter analytic target.** Mark $a$ if it reaches $(a+1)^2$ or higher before its first positive-time return to a value $\le a$. This is exactly qualification for level $a+1$. Any level served by this launch lies in $[a+1,(3a+1)/2]$. Thus if $a_1<a_2<\ldots$ are all marked launches, divergence requires infinitely many marks and eventually

$$2a_{j+1}\le3a_j+1.$$

Otherwise level $a_{j+1}$ is missed. In particular it suffices to find arbitrarily large integers $m$ with no marks in $[\lceil(2m-1)/3\rceil,m-1]$. A finite check at any number of bounded levels cannot give this. A cycle whose maximum stays below the square of its minimum may never make a mark at its minimum.

## What the checks found

* [Inverse scan](results.txt) through peak one million. Of 34 old alarms, seven passed the shifted single-path bound and six supported an exact crossing history. Direct forward enumeration agreed on all 814 complete levels. At deadline zero, six levels had candidates at both $m$ and $2m$. All six were linked. At four times the peak bit length no level survived. The ordering test provided no additional savings here.
* [Simultaneous sweep](sweep.txt) of every level from 3 through 1,000,000. There were exactly four marked launches below one million, **27, 31, 47 and 63**. They served levels 28 through 67. The largest qualifying peak was 4,616. The implied ceiling of 1,499,999,999,999 bounds possible crossing outputs only. This was not a scan of every start up to that ceiling.
* [Independent ordinary-step replay](replay.txt) matched all 44 triples. It ignores the forced intermediate $3v+1$ as a shortcut endpoint. Even launches drop immediately. The largest shortcut value before a first weak drop was 28,495,741,760 from 704,511. Large absolute height alone says little about crossing a square.

The single-path inequality is a cheap necessary test when screening inverse histories. Once the exact history is known, the inequality follows automatically. The main remaining estimate concerns gaps between marks. A larger sweep alone would not prove it.

## Reproduce

Run `python -B check.py`, `python -B sweep.py` and `python -B replay.py` here with Python 3.10+ and assertions enabled. The first imports the previous inverse mass implementation. The ordinary replay independently builds the triple set before comparing to the sweep. From the [pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/23-shift/audit.py`.
