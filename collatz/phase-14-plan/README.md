# Phase XIV plan · A smaller start before a crossing

Trevor Ponto proposed chaining inverse branches and retaining the reciprocal scale. Codex prepared this plan and written calculation after [the five-hour scan](../13-loop-verifier/README.md). The two goals in [Checklist.lean](../formal/Checklist.lean) remain open. This note gives an exact family and a proposed test, with no new Lean or priority claim.

## Decision

Pause larger scans. Our range of 10,259,603,128,319 served as a local replay benchmark. [Barina's published computation](https://doi.org/10.1007/s11227-025-07337-0) already reaches $2^{71}$. Work on escape first. Preserve the separate cycle obligation.

Use the shortcut map $T$, and write $P_t(n)=3^{a_t(n)}/2^t$, the reciprocal of the moving unit. Say a positive start stays above the threshold if $P_t(n)\ge1$ at every time. [Chapter V](../05-hollow-purple/README.md) explains why an escaping orbit would supply such a start after a restart. Choose the **least** such start $n$ if one exists. This minimum need not be the least counterexample to Collatz.

## Transfer lemma · written argument

Suppose $T^i(n)=T^j(y)$ with $0<y<n$. Assume $P_h(y)\ge1$ through time $j$ and $P_j(y)\ge P_i(n)$. For every $s\ge0$, the two paths use identical parity decisions after meeting. Thus

$$
P_{j+s}(y)=P_j(y)\frac{P_{i+s}(n)}{P_i(n)}\ge1.
$$

This contradicts minimality. For the separate least positive failure to reach 1, any such meeting with a smaller start suffices, even without the scale conditions.

**One-step consequence.** Every state $x=T^i(n)$ congruent to 2 modulo 3 must satisfy $2x\ge3n+1$. Otherwise the odd predecessor $y=(2x-1)/3$ is positive and smaller than $n$. The affine correction is nonnegative, so $nP_i(n)\le x$. Integrality gives $2x\le3n$, whence $P_i(n)\le3/2=P_1(y)$. The transfer applies. This is a restriction on a least start, with no assumption that every orbit revisits this interval.

## A family surviving the earlier filters

For every integer $k\ge0$,

$$
T^{11}(2048k+231)=2187k+248=T(1458k+165).
$$

The left path reads OOOEOOOEOEE. At $k=0$ its successive values are 347, 521, 782, 391, 587, 881, 1322, 661, 992, 496, 248. After $h$ decisions the coefficient of $k$ is $2^{11-h}3^{a_h}$, even before the last decision. Thus the same decisions work on every lift. The smallest positive-time prefix multiplier is $2187/2048>1$. The right start is strictly smaller and its multiplier is $3/2$. Every member is therefore excluded as either kind of least start.

For $k=9r$ the left start is $87\bmod144$ and $n+1=8(2304r+29)$. The odd factor times 27 is 3 modulo 4. These pass both [earlier waiting filters](../10-endpoint-checklist/README.md). This makes no assertion that every member occurs as a deadline minimum or that this meeting by itself proves convergence.

## Work order and stopping tests

1. Formalize the transfer lemma, the one-step consequence and the family in Lean. Test the equality case $2x=3n+1$ at $i=1$ for odd $n$. It yields the original start and cannot eliminate it.
2. For each forward prefix, compare inverse paths of at most 12 steps, retaining exact residues, prefix inequalities and correction terms. Require the same endpoint and a strictly smaller positive start. Count newly removed residue classes after the older filters. Reject any witness that compares only the endpoint multipliers while missing an earlier crossing on the alternate path.
3. Look for a rule that works for arbitrarily long prefixes of one fixed start. In particular, test the obstruction where the path leaves the one-step interval forever. A fixed-depth search can only provide examples. If all new eliminations require a bounded return, stop extending that search and report the surviving case.
4. For repeating paths, test smaller-start mergers along the transient prefix and the entire cycle of a least failure. A merger below the cycle minimum alone is insufficient when that minimum exceeds the least failure. Keep this separate from the escape reduction.

A complete argument has to rule out every surviving escape and every nontrivial cycle. The immediate deliverable is a checked transfer lemma and an explicit account of where it stops.
