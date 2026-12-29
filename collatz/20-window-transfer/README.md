# XX · How many windows must stay empty?

Trevor Ponto's Collatz project. Dave found the counterexamples and same-deadline argument. Codex reproduced the controls, developed the counting proof with Dave and formalized the local lemmas.

**Decision.** Retire the same-width contraction from the [finish plan](../finish-plan/README.md). Keep exact intersections. We have a much weaker sufficient upper bound than the one originally targeted, but we have not proved that upper bound. Collatz remains open.

## 1. The direct inequality fails

Write T for the shortcut map and mark a start late if $T^H(x)>2$. The set $\{1,2\}$ is invariant. For $X=2^n$ define two lists indexed by $X\le u<2X$:

* E records whether u is late at H.
* O records whether $3u+2$ is late at H.

The child list of late starts on $[2X,4X)$ at $H+1$ is exactly their interleaving, since $T(2u)=u$ and $T(2u+1)=3u+2$. Count all-late windows by base, including overlaps.

| n | H | width | all-late E windows | all-late O windows | child bases with all slots late |
|---:|---:|---:|---:|---:|---|
| 5 | 43 | 3 | 0 | 0 | 107, 108, 124 |
| 12 | 115 | 4 | 0 | 0 | 12386, 12387, 12699, 14268, 14779 |

In both cases the width is the one prescribed at both scales. At base 107 the three source entry times into the loop are 62, 70, 70. At 12386 they are all 118. This rules out any uniform zero-preserving bound from just these two same-width counts. It does not rule out an eventual inequality at larger scales. These starts eventually converge.

For even width $2r$, write $E_r(u)$ for the indicator that r consecutive E slots starting at u are late, and similarly for O. The exact contributions for bases $2u,2u+1$ are respectively
$$ E_r(u)O_r(u), \qquad O_r(u)E_r(u+1). $$
For odd width $2r+1$, extend the first factor in each product by one slot. Use only bases inside the shell. Thus correlation at **half** the width matters. It can be exact: for $u=4q+2$, both $T^2(u)$ and $T^2(3u+2)$ equal $3q+2$. At $n=13,H=171$, E has one late slot and O has eight, with one shared slot. This is 1,024 times the overlap predicted by multiplying the two marginal fractions.

## 2. A transfer inequality that holds at every deadline

Let $D(H,Y)$ count positive starts at most Y late at H. Let $U(n,H)$ count all-late windows of width $w=\lceil\log_2 n\rceil$ wholly inside $[2^n,2^{n+1})$.

**Written bound.** For each fixed $0<\eta<1$, all sufficiently large n, and every nonnegative integer H, put $Y=2^{n-\lceil n^\eta\rceil}$. Then
$$ D(H,Y)\ \le\ 5n^2 U(n,H). $$

This part does not require a permanent failure or any density theorem.

**Preserving the deadline.** Write each late start $x\le Y$ as $2^\ell d$ with d odd, and put $z=T(d)$. Then $3\nmid z$, $z\le2Y$, and x reaches z in $\ell+1$ steps. Any $b>4x$ reaching z at time j does so no earlier than $\ell+1$. Otherwise $b\le2^jz\le2^\ell(2d)=2x$, since each step retains at least half the value. If $H<\ell+1$, even repeated halving cannot get b into the loop by H. Otherwise b at time $H+j-(\ell+1)$ equals x at H, so b is late at H as well. [Lean](../formal/WindowTransfer.lean) checks this implication in `late_transfer`.

**Uniform routing.** Take the [XIX block certificate](../19-gap-bounds/BLOCKS.md) of width w with time $t=O((\ln(2w))^9)$, common odd count a and terminal constant c. At base $b=r+2^t q$ every slot reaches $c+3^a q$ at time t. Here $a\le t$, $3\nmid c$, $0<r<2^t$ and $c<3^t$. In particular $t=o(\ln n)$ and $P=2\cdot3^{a-1}=n^{o(1)}$.

Apply [XIX §3](../19-gap-bounds/README.md) at midpoint $W=3X/2$ to the varying target z. To check uniformity explicitly, set
$$ V=c+3^a(W-r)/2^t,\qquad B=\log_2(V/z). $$
Since $1\le z\le2Y$, we have $n^\eta-O(t+1)\le B\le n+O(t+1)$ uniformly, hence $P\le B^{1/100}$ eventually. The XIX construction gives $y=c+3^a q$ reaching z in K steps. Its grid error in logarithmic scale is $O(P(B/P^2)^{-1/4.117})$, independent of the phase. Its relative rounding error against the ideal center is at most $3^m2^{-h}/z$ with $h>B/2-P$ and $m\le B/(24P)$. Both go to zero uniformly. Also $K=B+m\log_2 3+o(1)$, so $j=t+K\le 2n$ for large n. Thus $y/V\to1$ uniformly, $q\ge0$ and $b/W\to1$. The full block lies in the shell above $4x$ and is late at the original H.

**Multiplicity.** Choose one such b,j for each x. For fixed b,j the target is uniquely $T^j(b)$, so d is determined by $3d+1=2z$. Only $\ell$ remains. There are at most $(2n+1)(n+1)\le5n^2$ possible pairs of time and valuation for large n. This proves the count without assuming distinct routed blocks are disjoint.

## 3. What would suffice now?

Suppose a positive start never reaches 1. Strip powers of two, take an odd step and strip powers of two again. This supplies an odd failing target prime to three. Every ordinary predecessor of that target also fails. The shortcut only suppresses the even value after an odd step, so the two maps agree on convergence.

[Lech Mazur's fixed-target predecessor theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) gives a constant $c_*>0$ for this fixed target. For all large Y, $D(H,Y)\ge c_*Y$ at **every** H. No uniform-in-target constant or deadline from that theorem is needed. Hence for every fixed $0<\eta<1$,
$$ U(n,H)\ \ge\ \frac{c_*}{5n^2}\,2^{n-\lceil n^\eta\rceil} $$
for all large n and all H. This is a count of bases, not a positive fraction of the shell.

**Sufficient upper estimate.** At arbitrarily large n it suffices to find any finite H with
$$ U(n,H)\le 2^{n-\sqrt n}. $$
Take $\eta=1/3$ in the lower bound. The ratio of the required lower bound to this proposed upper bound tends to infinity. More generally any fixed power $n^\delta$ for $0<\delta<1$ in place of the square root works by choosing $\eta<\delta$.

**Independent fallback.** Using only [Krasikov and Lagarias (2003)](https://arxiv.org/pdf/math/0205002), which gives at least $Y^{0.84}$ predecessors for the fixed target, the same proof makes $U(n,H)\le2^{0.83n}$ sufficient on arbitrarily large scales. Both deductions depend on the written XIX estimates. Neither is an observed upper bound.

## 4. What to test next

The synchronized component is an obstruction to treating the two masks as independent. A width-$2r$ certificate with even base makes the two aligned r-slot masks identical after the first step on the whole corresponding family of bases. A viable estimate has to pay for those bases explicitly. For the square-root target a trivial count of one residue class modulo $2^t$ costs about $2^{n-t}$, already too much when $t=o(\ln n)$. The outstanding question is how to certify enough common endpoints **on these classes**, without assuming their convergence. Further sweeps over the same two marginal counts cannot fix their loss of information.

Run `python -B windows.py` for the [two counterexamples and overlap controls](windows.txt). From the [pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/audit.py`. The local replay builds MovingUnit, Escape and WindowTransfer from source. The five new checks cover the size estimate, time monotonicity, two meeting lemmas and the shared source. The asymptotic count and density deductions are written proofs. I checked the published density statement and its conventions, without replaying its separate build.
