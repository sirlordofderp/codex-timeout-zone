# Brainstorm · what we missed

## 1. Preferred target — one random pair

Keep the [same odd harmonic sample](README.md). Pick a uniform independent index j from 0 through $100n-1$. Set $V=T^{2j}(x)$ and

$$D_n=\Pr(V\equiv3\bmod4)-\Pr(V\equiv0\bmod4).$$

The two signs starting at V sum to +2, −2 or zero according to those two residues or neither. Thus $D_n$ equals the expected signed mean over the first $200n$ decisions. Let $f_n$ be the permanent failure probability. We obtain the **written sandwich**

$$\frac{1-10\alpha/200}{9} f_n-o(1)\ \le D_n\le f_n+o(1).$$

On a failed launch $200n\le(9/5)a_{200n}+\alpha n$ from the growth bound with $x\le2^{\alpha n}$. Rearranging gives the displayed lower coefficient for its mean sign. The upper bound on its mean is one.

On successful launches the contribution vanishes in absolute mean. Reuse only the local prefix events of Section 2. Each passage segment contributes at most twice its reference prefix bound to any partial interval. Summing gives $O(\sqrt{n\log n})$ since the scales are geometric. After the last entrance add $A(K)+1$. On exceptional launches bound the absolute mean by one. First take n to infinity at fixed K, then take K to infinity. This requires neither a conjectured stopping-time bound nor the sharp-window calculation.

Therefore $\liminf D_n\le0$ is necessary and sufficient for universal convergence using the cited external inputs. This removes the restart and arbitrary long-clock assumptions from the [XXV test](../25-parity/README.md) under the new sampling law. The result is an equivalence. It provides no unconditional upper estimate on $D_n$.

**Next move.** Transport the two signed residue counts together. Start with a test function g supported on residues 3 and 0 modulo four, with opposite signs, and sum $g(T^{2j}x)$ against the actual launch weights. Keep exact dependence on which integers enter small states. Test proposed identities on the pinned maps from XXVI. An estimate based solely on the first passage location being stable at large scales would also tolerate those pins and cannot finish.

## 2. A different target — sample one short block

Take $w\to\infty$ arbitrarily slowly with $w=o(n)$ and divide the first $200n$ decisions into complete disjoint blocks of width w and a leftover. A failed launch has mean at least $(1-10\alpha/200)/9>0.105$. Cold blocks have mean below 0.1 and all others at most one. Thus the hot fraction on a failed path is at least 0.005 for sufficiently large n, even after discarding the leftover.

The maximum-window cutoff does not apply to a randomly chosen block. To prove that successful starts have vanishing expected hot fraction, count all hot sliding windows inside each local reference prefix. Their expected number is at most $O(L_j p_w)$ plus the exponentially small residue error times $O(L_j)$. Bound the number of aligned hot blocks by this sliding count, avoiding any independence assumption on the entrance clock. For high levels use the good passage event as in Section 2, clipping the local count to the reference prefix length before transferring it. After division by $200n/w$, the fair contribution is $O(wp_w)=o(1)$. To avoid multiplying a passage error by w, restrict this argument to levels $L_j\ge\max(20w,\sqrt n)$ and use the following refinement.

For a simple rigorous choice use $w=\lceil\log_2\log_2 n\rceil$ at large n. All TV errors on those levels after multiplying by w are $O(w n^{-c/2})$. The lower segments together take $O(\sqrt n)$ steps on the good events, plus the finite clearance time for successful starts. This proves the sampled-block criterion at that width. For general w split at $w=(\log_2 n)^2$: smaller widths use the same proof, larger ones use the maximum test. The remaining bad-event probability goes to zero by the same order of limits. Thus it suffices to show that a **single random aligned block** is hot with probability tending to zero along a subsequence.

**Stop rule.** A computation covering only the early fair prefix does not test this assertion. A shift of the same problem to an uncontrolled distribution of small states is not a solution.

## 3. Inverse route — localize the bottleneck

At a fixed large K, passage into the finite set below $K^\alpha$ can feed either successful or failing states. The segment argument isolates their downstream contribution. One could try to bound the mass of the latter by showing that the actual entrance law gives asymptotically full weight to explicitly certified inverse branches of 1. This is the point where an arithmetic property of the actual map must enter. Merely knowing that a fixed finite list of seeds clears does not justify taking K to infinity.

**Stop rule.** Require a uniform estimate as the certified set grows. Do not assume convergence through every K to prove that estimate. A fixed absorbing defect can escape any finite test list.

## Decision

Prioritize the random pair. It has the shortest exact observable and no prescribed transition time. Keep the rare-window test as an independent diagnostic for false positives. Avoid raising the numerical ceiling unless it distinguishes competing estimates.
