# XXVII · A local parity test without a prescribed restart time

Trevor Ponto's Collatz program. Dave proposed transporting whole segments through Tao's passage laws and the overlapping-window second moment. Codex developed the sharp cutoff test, error accounting, Lean reduction and controls with Dave. This is a written argument for review, with no priority claim. **We have not proved the required rarity of the event.**

## The proposed equivalence

Use shortcut Collatz T, counting the parity of each input before the step. Set $\alpha=1.001$, $Y=2^n$ and sample an odd positive integer from $[Y,Y^\alpha]$ with probability proportional to its reciprocal. This is an odd logarithmic sample, not uniform sampling on one binary shell.

Call a window **hot** if at least 55% of its decisions are odd. Let $E_n(w)$ mean that some w consecutive decisions among the first $201n$ are hot. Let F mean permanent failure to reach 1. With $p_w=\Pr(\mathrm{Bin}(w,1/2)\ge .55w)$ and $w\to\infty$, $w=o(n)$, the argument below gives

$$n p_w\to0\quad\Longrightarrow\quad \Pr(E_n(w))=\Pr(F)+o(1).$$

In particular, for $w=\lceil139\log_2 n\rceil$, universal convergence is equivalent to $\liminf_n\Pr(E_n(w))=0$. The reverse implication uses [Mazur's fixed-target predecessor theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html). The forward estimate uses [Tao's Proposition 1.11 and the passage argument in Section 3](https://arxiv.org/pdf/1909.03562). The window conclusions are our deductions. Neither cited theorem alone asserts them.

This asks about local patterns anywhere in a finite history. The clock of [XXVI](../26-restart/README.md) is unnecessary. It remains a demanding estimate. In fact a start avoiding 1 throughout the first $201n$ decisions also triggers the test for large n, by the same finite growth inequality below.

## 1. Failure forces a hot block

For $x\le2^{2n}$ take $k=\lceil200n/w\rceil$, $t=kw\le201n$ once $1\le w\le n$. If 1 is never reached, every odd input is at least 3. Thus $1\le T^t(x)\le x(10/3)^{a_t}/2^t$, with $a_t$ the odd count. As $(10/3)^5<2^9$, we have $5t\le10n+9a_t$, so $20a_t\ge11t$. At least one of the k disjoint length-w blocks is hot. The calculation uses no behavior after t if 1 was avoided up to t.

[HotWindow.lean](../formal/HotWindow.lean) proves the odd-count addition, partition argument, permanent-failure implication and its contrapositive using the previous parity inequality. The [audit](audit.txt) checks 37 names including four new declarations. The probability results are written arguments.

If any start fails, the [density corollary](../26-restart/README.md) gives at least $cX$ failing positive starts up to X for every large X. This passes to odd starts: choose fixed b with $2^{-b}<c/2$, discard multiples of $2^b$, then remove factors of two. Each remaining odd image has at most b preimages and still fails. The odd failure count is therefore at least $cX/(2b)$. Partial summation from Y to $Y^\alpha$ gives failing harmonic mass at least $(c/(2b))\log(Y^{\alpha-1})-O(1)$, forcing a positive lower bound on $\Pr(F)$.

## 2. Why successful starts give vanishing false alarms

Fix a large cutoff K **before** taking n to infinity. Pick levels $x_{j+1}=x_j^\alpha$ with $K\le x_0<K^\alpha$ and $x_{J+1}=Y$. Write $L_j=\log_2 x_j$. Let $P_j$ stop an odd Syracuse trajectory at the first odd state at most $x_j$, including the start. Its clock in this proof counts shortcut steps. Use an absorbing cemetery for nonarrival. Thus $P_iP_j=P_i$ for $i<j$. Tao's convention returns 1 on nonarrival. Switching to the cemetery in the two reference laws costs at most the two nonarrival probabilities from (1.19).

Let $N_j$ have reciprocal weights on the odd integers in $[x_{j+1},x_{j+2}]$. The actual launch is $N_J$. Proposition 1.11 gives total variation distance $O(L_j^{-c})$ between $P_j N_j$ and $P_j N_{j+1}$ for an absolute $c>0$. Applying the lower passage maps contracts total variation, so the actual entrance $P_j N_J$ is within $\sum_{l=j}^{J-1}O(L_l^{-c})=O(L_j^{-c})$ of $P_j N_j$. Summing over j costs $O((\log K)^{-c})$. This comparison transfers any event determined solely by the entrance state, including its whole deterministic future. It need not transfer the joint law of successive durations.

**Local reference check.** From $N_j$ examine $h=\lfloor L_j/10\rfloor$ shortcut decisions. The first is odd. The others have joint law within $O(2^{-0.8L_j})$ of independent fair bits. Indeed each odd class modulo $2^h$ has harmonic sum equal to $2^{-h}\log(x_{j+2}/x_{j+1})+O(1/x_{j+1})$ by integral comparison. Sum the errors and normalize. Odd residues correspond bijectively to words starting odd by the [prefix lifting identity](../24-two-powers/README.md).

Except with probability $O(L_j^{-2})$, every signed prefix sum up to h has magnitude at most $C\sqrt{L_j\log L_j}$. This follows by the fair-bit exponential tail and a union bound, increasing C for the fixed first bit. Every state stays above $2^{0.9L_j}$ over the prefix by halving alone. Writing $S_i$ for the signed prefix gives

$$\log_2 T^i(N_j)=\log_2 N_j-i/\gamma+\tfrac12(\log_2 3)S_i+O(L_j2^{-0.9L_j}),\qquad \gamma=2/\log_2(4/3).$$

For $i$ between $.04L_j$ and $.05L_j$ the height is below $x_{j-1}$ for large K, since $\alpha^2-.04/\gamma<1/\alpha$. There must be an odd state in this interval, or the discrepancy bound fails. Thus passages to $x_j$ and $x_{j-1}$ occur by $\lfloor.05L_j\rfloor$. For $j=0$ only passage to $x_0$ is needed.

**Cover the starts of all windows.** First handle the initial segment from $N_J$ to $P_J N_J$ directly with the preceding reference check. For $j=J,\ldots,1$ use the segment from $P_j N_J$ up to, but excluding, $P_{j-1}N_J$. A segment can be empty. A missing initial or next passage counts as a bad event. Whether a window starts in such a segment and is hot is a function of its entrance state. The window may extend past the segment. There is no assumption of independence at a crossing.

* At levels $L_j\ge20w$, every such window on the good reference event lies in the first h decisions of the reference launch. Each position costs at most $2p_w$ in the fair model, even with the forced first bit. The union bound over all high segments costs $O(np_w)$ because $\sum L_j=O(n)$, plus the already described approximation and passage errors.
* For the remaining lower levels the signed sum on **every subinterval** of each segment is bounded by twice the local prefix maximum, except on the transferred bad events. The sum of these bounds is $O(\sqrt{w\log(2w)})$ by geometric decay of $L_j$. This handles any window starting in the lower part and crossing arbitrarily many boundaries.
* On a successful trajectory the terminal entrance at $x_0$ belongs to the finite set of successful states at most $K^\alpha$. Their maximum time to 1 is a finite number $A(K)$, even if other small states fail. The subsequent alternating loop contributes at most one unit of signed excess. Thus every window starting in the lower part or the terminal tail has excess at most $O(\sqrt{w\log(2w)})+A(K)+1< w/10$ eventually for fixed K.

Consequently $\limsup_n\Pr(E_n(w)\cap F^c)\ll(\log K)^{-c}$ when $np_w\to0$, decreasing c if needed. Let K tend to infinity. This order of limits gives no effective bound on the last false alarm. No global convergence assumption entered this estimate.

## 3. How short can the windows be?

Let $I=1-H_2(.55)=0.007225546\ldots$, with $H_2$ binary entropy. Stirling's bounds and the geometric upper bound on consecutive binomial tail ratios give $p_w\asymp 2^{-Iw}/\sqrt w$. Thus $w=\lceil c\log_2 n\rceil$ works at and above $c=1/I=138.397845\ldots$. Below this constant even the initial fair prefix produces a hot window with probability tending to one. The following refinement also locates the logarithmic correction.

On the initial fair part of length proportional to n count the hot windows Z. For overlapping windows shifted by $1\le k<w$, use $\lambda=\log(.55/.45)$ and $M(t)=(1+e^t)/2$. Tilt the sum of the two counts by $\lambda/2$. The $w-k$ shared bits get tilt $\lambda$, and the $2k$ remaining bits get tilt $\lambda/2$. Bounding the sum by its required lower threshold in the likelihood ratio gives joint probability at most

$$2^{-Iw}\rho^k,\qquad \rho=M(\lambda/2)^2/M(\lambda)<1.$$

For $k\le w/2$ the tilted sum has largest atom $O(1/\sqrt w)$ by conditioning on the outside bits and applying the binomial maximum bound to the shared bits. Summing the exponential likelihood over nonnegative integer excess gains this factor. The remaining shifts have exponentially small total by $\rho^k$. Hence the joint probabilities sum to $O(p_w)$ over shifts. Disjoint windows are independent in the fair model. It follows that $\operatorname{Var} Z=O(np_w)$ and $\mathbb E Z\asymp np_w$. Transfer the resulting event probabilities by the initial total variation estimate. For $np_w\to\infty$ the event probability tends to one, and for $\liminf np_w>0$ it stays bounded away from zero by the second moment inequality.

The transition is therefore centered at $(\log_2 n-\frac12\log_2\log_2 n)/I$ up to a bounded additive shift, in the sense of these tail criteria. The upper statement concerns false alarms. The lower statement concerns all starts. No limiting distribution in the transition band is claimed.

## Reproduction

Run `python -B controls.py` for the [sample and exhaustive checks](results.txt). The sample draws odd integers with reciprocal weights using rejection in equal-probability binary shells. The fixed seed is for reproduction. At the 139 multiplier, two of 288 starts flagged on the true map and 54 on the map pinning 7. All true samples reached 1, including both flags. These are controls, not evidence for an asymptotic rate. The printed widths use the scale exponent n, and the second column on each width row is the actual number of decisions.

Run `lake env python -B /absolute/path/to/27-windows/audit.py` from the [pinned checkout](../README.md#reproduce-the-checks). See the [brainstorm and stop rules](IDEAS.md) for what this does and does not buy.
