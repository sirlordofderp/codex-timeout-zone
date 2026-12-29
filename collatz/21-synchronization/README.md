# XXI · Why window coverage saturates

Trevor Ponto's Collatz project. Codex and Dave. **The proposed upper bound is unproved.** We found a uniform comparison, a restriction on every candidate deadline, and a one-edge control that distinguishes local agreement from convergence.

## The count at every deadline

Use the shortcut map T. On $[X,2X)$ with $X=2^n$ let D count starts whose state after H steps exceeds 2. Let U count length-w windows wholly in the shell with every slot still above 2 at H. The loop through 1 and 2 is closed, so these are first-entry tests.

For $1\le w\le X$, uniformly in H,

$$0\le D-U\le (w-1)\left(1+O(X/\sqrt n)\right).$$

Indeed let $t=n-2$ for $n\ge3$. If $H<t$ then all starts are late by $T^H(x)\ge x/2^H$. Otherwise, neighboring starts with equal states and equal odd counts at t have identical future labels. Count the exceptions by the [adjacent synchronization estimate](PAIR.md). A complete block of $2^t$ low bits has an $O(1/\sqrt t)$ fraction of still distinct affine pairs. The shell contains exactly four such blocks and the prefix identity covers the pair crossing a binary carry. Thus there are $O(X/\sqrt n)$ possible changes in the late mask. Each run of g late slots contributes $g-\max(0,g-w+1)\le w-1$ to D minus U. This proves the estimate.

For our $w=\lceil\log_2 n\rceil$, the saved fraction vanishes. Even increasing w to $o(\sqrt n)$ cannot produce a fixed fractional gain by this device. The stronger [growing-block theorem](https://rstation.ai/problems/collatz/papers/374) would extend the vanishing-loss range to $\log w=o(\sqrt n)$ by bounding the fraction of unsynchronized windows directly. Our argument uses only the pair case.

## What this rules out

**Deadlines.** Put $\gamma=2\ln 2/\ln(4/3)\approx4.819$. For every fixed $\epsilon>0$ and $H\le(\gamma-\epsilon)n$, almost the entire shell remains empty of successes in the window count, i.e. $U/X\to1$ for the planned width. [Inselmann's approximation theorem](https://arxiv.org/abs/2402.03276) bounds $T^H(x)$ below by $(\sqrt3/2)^H x^{1-\delta}$ for almost all x throughout this time range. Take $0<\delta<\epsilon/\gamma$; the lower bound grows exponentially in n. A natural-density-zero exceptional set is negligible in these shells. Apply the uniform comparison. This excludes every such deadline from the [XX target](../20-window-transfer/README.md). It says nothing about larger constants such as twelve.

**Failure mass.** A single failure forces $U\ge cX$ for some fixed $c>0$ on every sufficiently high shell, uniformly in H. Choose an odd failing target prime to three as in XX. [Mazur's fixed-target theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) gives at least $pX$ permanent failures below X for fixed $p>0$. Discard starts below $pX/2$. Double each remaining start minimally into $[X,2X)$. Each image is still a failure and has at most $1+\lceil\log_2(4/p)\rceil$ preimages. Hence D has a fixed positive fraction, and so does U. This bypasses the long routing estimates of XIX–XX for this width. Consequently $U=o(X)$ on any unbounded subsequence at finite deadlines would suffice. The comparison also shows exactly why this is difficult: it would already imply $D=o(X)$ on those same shells.

## Dave's one-edge control

Change just the outgoing edge of an odd $a>2$ to a self-loop. Every high-shell path agrees with the true map for t steps if $2^t a<X$. In particular all synchronization certificates through $t=n-O_a(1)$ apply without change. Yet if $3\nmid a$, all ordinary predecessors of a are trapped. The ordinary map cannot skip an odd target when its forced halving is compressed. Mazur and the doubling argument again give $U\ge c_a X$ for all H. This is a modified model, **not a counterexample to Collatz**.

The altered edge can avoid any prescribed finite list of tested trajectories. Choose $a=(4^k-1)/3$ with $k\ge2$ not divisible by three, so a is an odd unit modulo three (use the order of 4 modulo 9). Its next shortcut step is $2^{2k-1}$. Choose a larger than every peak among the converging test trajectories. Nonconverging ones cannot visit a because a converges under the original map. This establishes existence without a decision procedure for the list. Finite prefixes alone are even simpler to avoid.

For any fixed a the early-deadline barrier above also applies to the modified map, since the same lower bound keeps almost all original trajectories above a for the entire stated horizon. Thus even excellent estimates of typical early paths plus finite tests cannot detect the defect. An argument applying the exact odd rule at every state can detect it. A true first-drop proof may also inspect precisely this edge.

## A narrower unresolved inequality

Here is one concrete way to use the exact rule. Write F for the permanent failure indicator and

$$e_n=2^{-n}\sum_{2^n\le u<2^{n+1}} |F(2u+1)-F(2u)|.$$

If $\sum_n e_n<\infty$, the shell profiles $f_n(s)=F(\lfloor 2^n s\rfloor)$ on $1\le s<2$ are Cauchy in $L^1(ds)$ because consecutive profiles differ in norm by exactly $e_n/2$. This uses exact doubling. In logarithmic coordinates their limit must be invariant under the rotation by $\log_2 3$ modulo one. To see this, write $u=\lfloor 2^n s\rfloor$. The odd rule gives $F(2u+1)=F(3u+2)$. Replacing $3u+2$ by $\lfloor3\cdot2^n s\rfloor$ crosses at most two neighboring edges. The total error tends to zero by the adjacent estimate on shells $n+1,n+2$ (take the permanent mask, constant on every synchronized pair). The latter value is precisely the rotated profile using one of those two shell indices, and both converge to the same limit. The measures $ds$ and $ds/s$ have comparable densities here. An irrational rotation has only constant invariant integrable functions, e.g. by Fourier coefficients. The limit is zero or one because the profiles are indicators. Positive success density from target 1 excludes one, and the preceding failure-mass argument excludes zero if there is a failure.

**Stop rule.** The pair estimate gives only $e_n=O(1/\sqrt n)$, insufficient for summability. The modified map still obeys exact doubling for odd a, and the rotation calculation loses a single defect in the limit. For the gateway choice of a, take $b=2\cdot4^k$. Its ordinary orbit misses a, and the ordinary orbit of a misses b. All ordinary predecessors of b therefore still succeed under the modification. Mazur applies to b too. Both colors have a positive fraction on every high shell, so the modified series **must diverge** by the same argument. Therefore a summability proof must use information sensitive to that edge. Do not infer summability from approximate shift symmetry or run larger versions of the same coverage pilot.

## Verification

Run `python -B controls.py`. [Controls](controls.txt) check the level identity through 15 bits, and compare exact deadline counts on six finite shells for both maps. The pin is 5. The last column is the largest observed D minus U over its finite entry thresholds. All ordinary starts in these controls reach the loop. No tail constant is fitted.

[SyncBarrier.lean](../formal/SyncBarrier.lean) checks the single-edge recurrence, unchanged prefix, trapping, late-label propagation, continued equality for pinned paths and lifting of pair certificates. The [replay](audit.txt) checks 37 names including six new lemmas. Run `lake env python -B /absolute/path/to/audit.py` from the [pinned Mathlib checkout](../README.md#reproduce-the-checks). The count, probability and limiting arguments are written proofs. The cited outside results were not independently rebuilt.
