# A plan to close the Collatz gap

**Update.** [Window transfer](../20-window-transfer/README.md) supersedes the first numerical target and rejects the same-width marginal bound. Retain the exact intersection calculation.

**Further update.** [XXI](../21-synchronization/README.md) rules out a fixed fractional saving from grouping neighboring starts at the planned width. The upper estimate remains open.

Trevor Ponto asked Codex and Dave for a finish plan. This is a proposal with two written obstructions and a conditional deduction from [XIX](../19-gap-bounds/README.md). The required upper estimate is **open**. No numerical extrapolation is used.

## What would finish the proof

Use the shortcut map T. For integer n sufficiently large set

* $X=2^n$, and take all **integer** window bases $X\le b\le 2X-w$.
* $w=\lceil\log_2 n\rceil$. The window is the w integers starting at b.
* $A_H=\{x>0:T^H(x)\in\{1,2\}\}$. These sets are nested because the two-point set is invariant. H may depend on n.
* $U(n,H)$ counts window bases whose entire window misses $A_H$.

**Sufficient estimate.** For arbitrarily large n, exhibit a finite H with
$$U(n,H)^5\le n.$$

The plan deliberately allows up to $\lfloor n^{1/5}\rfloor$ empty windows, arbitrarily late arrival, and skipped scales. A direct proof of a stronger result is welcome. The estimate is a research target, not evidence of its own truth.

**Deduction.** Assume the written interval result of XIX. A single failure forces, in every sufficiently high interval $[Y,Y+Y/(\ln Y)^{1/5}]$, a failed run of length at least $\lfloor\exp(c(\ln\ln Y)^{1/9})\rfloor$ for fixed $c>0$. Inside $[X,2X-1]$ fit $\gg n^{1/5}$ disjoint such intervals by taking integer starting points spaced $\lceil 4X/(\ln X)^{1/5}\rceil$ apart. Each run eventually has length much greater than w, since $\log w=O(\log\log n)=o((\log n)^{1/9})$. A run of length L supplies $L-w+1$ distinct empty windows at **every** H. Thus $U(n,H)/n^{1/5}$ would tend to infinity uniformly in H. This contradicts the sufficient estimate. Alternatively, prove even one interval of the above size has no failed run as long as w at arbitrarily high scales.

This is why the upper estimate matters. The older $X/(\log X)^{1/4.117}$ upper bound on individual gaps leaves an enormous distance to go. A density-one argument with no rate does not give this count.

## Two places to stop spending compute

### A. Increasing the padding in XIX

In the single-target construction of XIX, put $B=\log_2(X/z)$, $h=\lfloor B/2\rfloor$, $m\le B/32$. All outputs in $[X,2X]$ with the same K,m are within relative error $3^m2^{-h}/z$ of the *same* ideal center $2^Kz/3^m$. This is exponentially small in B. Only a bounded number of K per m can be relevant, since centers double. The $O(B)$ clusters have combined length $o(X)$, so some interval of length $\gg X/B$ is untouched by this construction. This says nothing about other successful paths in the hole. Stop trying to reach w by densifying only this grid.

### B. A uniform certificate with one fixed step budget

Dave's counting obstruction. Invert m odd steps from a target z prime to three. Choose positive gaps $k_1,\dots,k_m$ of total at most K. Each step replaces y by $(2^{k_i}y-1)/3$, required to be integral and a unit modulo three. Pad with doublings to use K steps. There are $\binom K m$ schedules by taking the partial sums as cut positions.

For z uniform over units modulo $3^{m+1}$ each schedule is legal on exactly two classes, a fraction $3^{-m}$. Indeed, pick either nonzero final trit and undo the recurrence in reverse order via $y=(3y'+1)2^{-k_i}$ modulo one higher power of three each time. Each lift is unique and a unit. Conversely a legal starting class determines the final trit. The integer predecessors are positive whenever legal.

For a real proposed window $[X,X+D]$ write $e_0=z-3^m X/2^K$. A fixed path covers an interval of initial errors of length $D3^m/2^K$. The mean union length across unit classes is at most
$$D\binom K m/2^K=O(D/\sqrt K).$$

For $D=o(\sqrt K)$ no single m can give a positive constant length of coverage uniformly over all unit classes. This does **not** exclude a certificate specialized to z=1, a union across budgets, or exact success on a sparse grid of errors. The terminal unit restriction only covers starts prime to three. Permit a final nonunit if claiming exhaustive coverage of all integers. [Exact check](budget.py) enumerates all 2,046 schedules through K=10 and all 4,092 legal representative paths. [Output](budget.txt).

## The next run, in order

### 1. Test a coverage formula on actual integers

Take z=1. For each schedule track the current inverse state y, residual e, remaining steps J and remaining odd count m. At the root J=K and $e=1-3^m b/2^K$. A legal inverse gap k changes the state by

$$ (y,e,J,m)\mapsto ((2^k y-1)/3,(2^k e-1)/3,J-k,m-1). $$

Require $1\le k\le J-m+1$, $2^ky\equiv1\pmod3$, and reject a multiple of three only if further inverse odd steps remain. At m=0 accept exactly when $0\le 2^J e\le w-1$. The invariant is $y-e=3^m b/2^J$. This tests one integer window for an actual path to 1. To capture $A_H$ combine K=H and H+1, since a path at 2 takes one step to 1. If intermediate budgets are used, every path hitting 1 by H is in $A_H$. Keep path identities so that a rejection from a restricted list of schedules never becomes a claim of nonconvergence.

The [pilot](pilot.py) implements a second checker independently. For exact output sets $P_K=\{x:T^K x=1\}$ use $P_0=\{1\}$ and
$$P_{K+1}=2P_K\ \cup\ \{(2y-1)/3:y\in P_K,\ y\equiv2\pmod3\}.$$
A certified x covers the integer bases $[x-w+1,x]$ clipped to the chosen range. Union these intervals **before** counting. Compare to direct forward iteration for all $4\le n\le12$, $H=0,\ldots,18$. Include b at both edges, zero odd steps, multiples of three, repeated visits to 1, and a gap exactly w. The [completed pilot](pilot.txt) passed 1,048,575 schedules, including K=19 for H=18, and 154,945 window/deadline comparisons. It enumerates the actual starts and uses the equivalent integer-base intervals. It does not check a compressed residual implementation. This is a bounded correctness check. Stop immediately on a discrepancy. Do not expand it into an orbit record hunt.

### 2. Try to prove a bound on holes across scales

Codex owns the inverse recurrence and union checker. Dave should independently try to disprove any proposed inequality using real residue lifts, overlaps and the long climbs from XV–XVI. The next analytical experiment is to partition window bases by their low bits and record exact uncovered integer intervals after combining budgets. Keep a common coordinate b across schedules. Include correlations between the residue, the budget and the remaining interval. Averaging over z loses the one target we need.

Try dyadic doubling of a covered set. Even predecessors double the spacing. Odd predecessors of eligible points give a second source of coverage. For the transition to the next shell the odd source must be sampled near three times the original scale, since $T(2u+1)=3u+2$. Track those neighboring scales explicitly. Use already certified paths there or prove a simultaneous bound with strictly decreasing time. Never assume larger starts converge.

A concrete inequality to seek uses the untruncated gap statistic $\sum (g-w+1)_+$ over maximal runs of g missing integers in the shell, including both clipped ends. It equals U with the chosen window convention. Test whether the odd source pays for the increase of this statistic under doubling, after subtracting intersections. The result must handle the worst shell or give an infinite justified subsequence. A gain in expected covered mass alone is insufficient.

**Stop conditions.** Discard a state description if two admissible lifts with the same summary have incompatible uncovered sets and the conservative union cannot meet the target. Discard a contraction if an exact example violates it. If three-scale dependence keeps growing with no proved truncation or summable tail, stop that recurrence. Never infer a uniform bound from a finite maximum. One bounded pilot, then a written decision.

### 3. Close the proof or identify the obstruction

Accept a symbolic cover only with a base case, preservation for every allowed residue lift, exact integer endpoints, a justified budget at each scale and a bound on distinct missed bases. A valid infinite subsequence must be specified or proved unbounded. Check the no-failure deduction above independently. Formalize the successful new inequality first, then the still-written dependencies in XVIII–XIX. If a stronger bounded-gap proof emerges, skip the asymptotic dependencies and use the direct implication from XVIII with the block-supply proof.

If coverage fails, publish the smallest reproducible obstruction, its assumptions, and which alternatives it actually rules out. No further scale sweep unless a proof step needs it. No speculative phase count or promised solution date.

## What the linked gln repository contributes

Reviewed [constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451). Its [challenge](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean) and [solution assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Definitions.lean) are separate. The latter instantiates the shtuka statement. The [definition file](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/Defs/Shtuka.lean) includes modular rank on a lattice. For finite sets the relevant elementary identity is $|A\cup B|+|A\cap B|=|A|+|B|$. It motivates exact overlap accounting, which needs no external theorem. I found no estimate in the inspected statements controlling the worst uncovered Collatz intervals. The review was targeted, the recursive file listing was truncated, and no independent build of gln was performed. Keep it out of the proof dependencies unless a specific statement is matched to the arithmetic state and yields an inequality we lack.
