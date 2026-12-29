# How many bits does synchronization cost?

Dave's argument with constants and checks by Codex. This is a written proof. We use freely chosen low bits, never control bits of a fixed input. All logarithms are natural unless marked otherwise.

**Claim.** The [consecutive construction](../18-consecutive/README.md) admits a common shortcut time $t=O((\log(2L))^9)$ for L slots. All slots have equal odd count at the meeting. This is an existence bound on a constructed block, not a stopping-time estimate for arbitrary starts.

## Small initial population

At depth t, with chosen low bits $0\le r<2^t$, write the current forms uniquely as

$$ 3^a(q+r/2^t)+b. $$

Initially the offsets b are $0,\ldots,L-1$. To ensure a positive base and a unit endpoint first use the three bits giving $r=4$ at $t=3$ as in XVIII, including for a single slot. The first slot then has odd count one. Once two forms coincide keep a single representative. All descendants of that first slot have positive odd count, so the final common constant is a unit modulo 3.

For an independent uniform next bit each form has a fair parity p conditional on the past, since its slope is odd. Its new offset is $(3^p b+p)/2$. This follows by substituting $q=2q'+\text{bit}$. Offsets stay nonnegative. Parities need not be independent across forms.

Write m for the number of distinct forms and $S=\sum\sqrt b$ over them. At each exponent offsets differ by nonzero integers. At most 1024 per exponent have $b<1024$. Thus

$$m\le1024(t+1)+S/32,\qquad
\mathbb E[S'\mid\text{past}]\le\lambda S+m/(2\sqrt2),\qquad
\lambda=(1+\sqrt3)/(2\sqrt2)<0.966.$$

The second estimate uses subadditivity of the square root and allows mergers. Hence the expectation is at most $0.978 S+363(t+1)$. At $t_0=\lceil100\log(2L)\rceil+3$ some choice gives $S\le17000(t_0+1)$ by summing the geometric series. Indeed the first three bits give $S\le 2L\sqrt L$ and $0.978^{t_0-3}2L^{3/2}\le1$.

Fix $\sqrt M=50000(t_0+1)$. At this point $m\le1556(t_0+1)$ and all offsets are at most M. We restore this offset bound after every forced merge.

## Cost of a forced merge

Let R be the difference between the largest and smallest exponents. When $m>1$ two neighboring exponents in sorted order differ by $k\le R/(m-1)$. For their forms H (higher) and B (lower) the signed integer $D=3^k B-H$ satisfies $|D|\le3^k M$.

At a current positive gap j put $v=v_2(3^j-1)$, where $v_2$ counts factors of two. If D is odd, choose H even, immediately reducing j by one and changing D to $(D+3^{j-1})/2$. For even D use the following choices before that reduction.

* If $2^{v+1}$ does not divide D, halve both forms until D is odd, at most v times.
* Otherwise choose both odd once, changing D to $(3D+3^j-1)/2$, whose valuation is exactly $v-1$. Halve both $v-1$ times. This includes D=0.

The cost through the reduction is at most $1+v$. For odd j, $v=1$. For $j=2i$, $v=3+v_2(i)$ by repeated difference of squares starting at 9. Summing over $1\le j\le k$ gives at most $3.5k$ bits because $\sum_{i\le n}v_2(i)=\sum_{r\ge1}\lfloor n/2^r\rfloor\le n$.

Across one reduction the new absolute difference is at most $\alpha_j|D|+3^j$, with $\alpha_j=3/4$ for odd j and $1/2$ for even j. In the both-odd case the coefficient is $3/2^{v+1}$, and otherwise it is at most $1/2$. Since the product from 1 to j is at most $2(\sqrt{3/8})^j$, unfolding this recurrence gives an equal-exponent gap

$$ d\le 12(M+1)(3\sqrt{3/8})^k. $$

Indeed the additive terms are bounded by $\sum_{j=1}^k 2\cdot3^j(\sqrt{3/8})^{j-1}$, a geometric sum.

For even d halve both. For odd $d\ge3$ choose the sign with $v=v_2(3d\pm1)\ge2$. For plus make the smaller form even, for minus make it odd. Keep the higher-exponent descendant even until the exponents agree again. The new gap is $(\operatorname{oddpart}(3d\pm1)\mp1)/2$ at cost $v+1$ bits. For $v=2$, $d\ge5$ and the gap is at most $d/2$ (it is at most $3d/8+1/2$). For $v\ge3$ its ratio to d is at most

$$ 3/2^{v+1}+3/(2(2^v-1))\le 2^{-(v+2)/4}.$$

Here $3d\ge2^v-1$ and the inequality holds at 3 with the left side at least halving on every increment. For d=1 use plus and merge in three bits. Thus this stage costs at most $4\log_2(\max(1,d))+4$. In total the forced length s satisfies

$$s\le7.1 k + O(\log(M+1)),$$

since $3.5+4\log_2(3\sqrt{3/8})<7.1$.

## Reset the offsets without losing control of the exponent range

After s forced steps every surviving offset satisfies $b+1\le(3/2)^s(M+1)$. Append $h=10s+\lceil100\log(2m)\rceil$ independent fair bits, keeping the pre-merge m as an upper bound. For the sum of square roots the conditional expectation after these bits is at most

$$ m\left[\lambda^h(3/2)^{s/2}\sqrt{M+1}+11\right] < 0.45\sqrt M. $$

Indeed $\lambda^{10}\sqrt{3/2}<1$, $\lambda^{100\log(2m)}<(2m)^{-3.4}$, and $11m/\sqrt M\le11\cdot1556/50000$. Markov's inequality bounds the chance that any offset exceeds M by 0.45.

For each individual slot the number of odd steps in this reset has the binomial law with parameters h and 1/2, since every next parity is conditionally fair. For $u=s/40+100\log(2m)$ the probability any representative deviates by more than u from $h/2$ is at most $2m\exp(-2u^2/h)$ by the fair-coin tail bound and a union bound. This is below 0.4 for $m\ge2$: writing $w=\log(2m)$, one has $h\le10s+101w$ and $2(s/40+100w)^2\ge1.9w(10s+101w)$ by completing the square. Thus a reset meeting both requirements exists.

The new exponent range is at most $R+s+2u$. Charge a running budget starting at $t_0$ by adding $1.05s+200\log(2m)$ each round. It dominates R, and total elapsed bits are at most 11 times the budget. Each round multiplies the previous budget by at most $1+7.5/(m-1)$ and adds $O(\log(M+1))$, since $1.05\cdot7.1<7.5$. The number of forms strictly decreases. With initial count $m_0=O(t_0)$ the product of these factors is at most $\exp(7.5\sum_{i=1}^{m_0-1}1/i)=O(t_0^{7.5})$. Even charging every additive term the full product gives $O(t_0^{8.5}\log(t_0+1))=O(t_0^9)$, as claimed.
