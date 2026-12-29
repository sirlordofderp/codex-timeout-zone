# XXVI · Restarting the parity test at the critical time

Trevor Ponto's Collatz program. Codex analysis, controls and Lean proofs. **Conditional reduction.** The signed average after the restart has not been bounded as required. There is no claim of a solution or of priority.

## Main result

Write $T$ for shortcut Collatz, $X=2^n$, $\gamma=2\log 2/\log(4/3)\approx4.819$, $R=\lfloor\gamma n\rfloor$. For odd inputs use sign +1, for even inputs −1. Define

$$J_n(r,w)=\frac{1}{Xw}\sum_{x=1}^X\sum_{i=0}^{w-1}(-1)^{1+T^{r+i}(x)}.$$

The [previous target](../25-parity/README.md) asked for cancellation over arbitrarily many blocks. Here **one block of length n starting at R suffices**. More precisely, using the two cited inputs:

* $J_n(R-n,n)\to0$.
* If any positive start fails, there is a fixed $\delta>0$ such that $J_n(R,n)\ge\delta$ for every sufficiently large n. The same holds for any fixed width $\lceil\epsilon n\rceil$ after R with $\epsilon>0$.
* Thus $\liminf J_n(R,n)\le0$ would prove convergence for every positive start. The first bullet does not imply this. The pinned maps below separate them.

The fixed schedule can require more than mere eventual convergence. A small signed average here also forces a small average fraction of this block outside the loop. No upper bound on convergence time has been assumed.

## Exact finite inequality

For a positive state y use $\Phi(1)=2$ and $\Phi(y)=y^{10}$ for $y>1$. With $b=[y>2]$ and $p=[y\text{ odd}]$,

$$2^{9+b}\Phi(Ty)\le 2^{18p}\Phi(y).$$

It is equality at 1 and 2 and at even inputs above 2. For odds at least 3 use $(3+1/y)^{10}\le(10/3)^{10}<2^{18}$. The special weight at 1 prevents any charge for repeated visits to the terminal loop.

Let B be the mean bit length of the X states at time r. Let U be the fraction of the $Xw$ input slots of this window above 2. Multiplication along each path and summation of binary logarithms give

$$\frac{\#\{\text{permanent failures up to }X\}}{X}\le U\le9J_n(r,w)+10B/w,\qquad J_n(r,w)\le U+1/w.$$

For the last inequality the part inside the loop alternates and has excess at most one. In particular the post-restart estimate cannot be obtained just by rearranging a time-to-convergence assumption.

## Why the cost vanishes

[Inselmann, Theorems 1.1 and 1.6](https://arxiv.org/pdf/2402.03276) give typical height control and parity discrepancy through $\lfloor\gamma\log_2 x\rfloor$ for shortcut Collatz. Here is the conversion to one common clock. For any fixed small $\eta>0$, discard $x<X^{1-\eta}$ and the exceptional density-zero set for tolerance $\eta$. At the individual cutoff the height is at most a constant times $X^\eta$. The remaining delay to R is at most $\gamma\eta n+1$. Each step grows by at most two. Thus the bit length at R is at most $(1+\gamma)\eta n+O(1)$. Even discarded starts cost at most $n+1+R$ bits. Letting $\eta$ tend to zero gives $B_n=B(R)=o(n)$. Likewise the theorem's uniform parity discrepancy plus at most $\gamma\eta n+1$ extra decisions gives signed prefix sums $o(n)$ in mean absolute value through R. Subtract the two endpoints to obtain the first bullet.

[Mazur's fixed-target source and nonconvergence corollary](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) imply that a single failure forces a positive lower density c of failures. Take cutoff $2^n+1$ in the strict count and choose a positive integer D with $1/D\le c$. This gives RawDensity in [Restart.lean](../formal/Restart.lean). Together with $B_n=o(n)$ the inequality gives $\liminf J_n(R,n)\ge c/9$ in the failure case.

The finite bound also allows a sublinear width $w=1+\lfloor\sqrt{n B_n}\rfloor$: then $w=o(n)$ and $B_n/w=o(1)$. This width depends on the entry distribution. The required cancellation at that width is unproved.

## Fourier calculation and reduction in resolution

Set $F_i(s)=X^{-1}\sum_{x=1}^X e^{2\pi i sT^i(x)}$. Then $J_n(R,w)=-w^{-1}\sum_{i=R}^{R+w-1} F_i(1/2)$. The direct [recurrence](../25-parity/README.md) introduces increasingly fine dyadic frequencies. We can truncate the **entry distribution** with a proved asymptotically vanishing error.

Choose $d=1+\lfloor\sqrt{nB_n}\rfloor$ and $M=2^d$. Replace each entry state y by $1+((y-1)\bmod M)$ and then follow the actual positive-integer map for w steps, without further truncation. At most a fraction $B_n/d$ of entries changes, so the signed average changes by at most $2B_n/d=o(1)$, uniformly in w. The replacement is not repeated at each step.

Let g be the w-step average sign on representatives $1,\ldots,M$. With $\widehat g(l)=M^{-1}\sum_{y=1}^M g(y)e^{-2\pi i ly/M}$, finite Fourier inversion gives

$$J_n(R,w)=\sum_{l=0}^{M-1}\widehat g(l)F_R(l/M)+E,\qquad |E|\le2B_n/d.$$

Hence only $2^{o(n)}$ frequencies at the boundary suffice, even for the full n-step window. This does not supply an efficient computation of $F_R$ or bound the correlations. The sign of the weighted sum matters. Replacing the weights by uniform ones would silently assume away concentration on particular small states.

## Why fixed-depth recurrence tests can miss a failure

For any fixed even $d\ge2$, take $a=2^{d+1}-1$ and change only $T(a)$ to a. The true successor is $a+2^d$. At every frequency $s=l/2^d$ the altered evolution satisfies **exactly the same one-step Fourier formula** on its own input distribution, because the extra term is

$$\Pr(Y=a)\big(e^{2\pi i sa}-e^{2\pi i s(a+2^d)}\big)=0.$$

The difference is visible at $s=1/2^{d+1}$. The two paths starting at a agree on their first $d+1$ parity decisions, then disagree. This is one map per depth. The formula at coarse frequencies still calls finer input frequencies. It does not follow that their Fourier values stay identical.

The altered map retains the pre-critical asymptotic and $B_n=o(n)$. Indeed, for any small fixed $\lambda>0$, typical starts cannot hit a before $R-\lambda n$: in the lower estimate of Theorem 1.1 restrict to $x\ge X^{1-\eta}$ and choose $2\eta<\lambda/\gamma$. The lower bound then grows at least as $2^{(\lambda/\gamma-2\eta)n}$ up to that time. At most $\lambda n+O(1)$ signs change before R for typical starts, and a trapped endpoint has fixed size. Let $\lambda$ decrease to zero.

Yet $3\nmid a$, so the original predecessors of a have positive lower density by Mazur. They all fail in the modified map. The local potential inequality still holds at a since it is odd and fixed. The post-critical signed average is therefore bounded away from zero. This defeats any argument using only the pre-critical estimates, the potential inequality and the recurrence restricted to a fixed number of low bits.

## What remains and how to check it

The exact remaining sufficient target is a nonpositive lower limit for the real Fourier sum above at $w=n$. The issue is how the distribution arriving at R weights the later parity of each actual integer. Any proposed estimate must explain where the pinned-map argument ceases to apply. A numerical sign at one scale is insufficient.

[Lean replay](audit.txt) checks 44 names, including eleven new declarations. It covers the potential inequality, trajectory and aggregate implications, ordinary versus shortcut convergence, and the conditional finish from RawDensity, LowEntry and ShortBalance. The published density and height theorems are external mathematical inputs. Their asymptotic conversions, Fourier argument and pin obstruction are written proofs. The source releases use different Lean environments. The [source check](source_check.txt) verifies both Mazur archive hashes, CRCs and presence of the named corollary. It does not run their Lean build.

Run `python -B controls.py` for the [integer controls](results.txt), `python -B source_check.py` with curl and network access to verify the releases, and `lake env python -B /absolute/path/to/26-restart/audit.py` in the [pinned 4.8 checkout](../README.md#reproduce-the-checks). The controls use $4^R\le4^n3^R$ to locate R without floating point. At n=18 the original signed total after R is −100,686 versus +748,614 with 7 pinned. The projection changed 42,622 of 262,144 original entries. Its finite error bound here is loose.
