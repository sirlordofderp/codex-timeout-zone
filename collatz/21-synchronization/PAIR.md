# Adjacent synchronization by local time

This is a self-contained written argument for the upper bound needed here. The rate was already available. See [Sharp synchronization tails for growing blocks of Collatz trajectories](https://rstation.ai/problems/collatz/papers/374), especially §§1 and 7 and the earlier work credited there. We only need the pair case. No novelty claim.

Choose the low t bits of r independently and fairly. After t steps the starts $r+2^t q$ and $r+1+2^t q$ give two affine forms by the [prefix identity](../formal/MovingUnit.lean). Synchronization means identical forms, equivalently equal endpoints and equal odd counts. Let $\tau$ be the first synchronization. We prove
$$\Pr(\tau>N)=O(1/\sqrt N).$$

## Count jumps rather than elapsed steps

Write the forms as $3^{a_i}(q+r/2^t)+b_i$ with initial offsets 0,1. As in [XIX](../19-gap-bounds/BLOCKS.md), conditional on the past each parity p is fair and its offset becomes $(3^p b_i+p)/2$. The parities either agree for both choices of the next bit or disagree for both. The signed difference K of odd counts thus holds or jumps equally likely by +1 and −1. After synchronization K stays zero.

For a fixed horizon N let $Z$ be the expected number of live times $t<N$ with $K_t=0$. Let $J_j$ be the expected number of jumps from j before N. Conditioning one step at a time gives

$$J_j=\mathbb E|K_N-j|-|j|\le\mathbb E|K_N|=J_0\le Z.$$

At any other level the two possible changes in absolute distance cancel. This is the level identity checked on the finite probability tree in [controls.py](controls.py).

For $k=|j|>0$, write the higher and lower forms as H and B and put $D=3^kB-H$. This is an integer independent of q. Odd D forces a jump. For even D, choosing both even or both odd sends D to $D/2$ or $(3D+3^k-1)/2$. Put $v=v_2(3^k-1)$. Here $v=1$ for odd k and $v=3+v_2(k/2)$ otherwise by repeated difference of squares.

## Uniform holding cost in aggregate

For even D, if its valuation is below v, either choice reduces the valuation by one. If above v (including D=0), both odd resets it to $v-1$ with probability one half. At valuation v, both even reduces it to $v-1$ with probability one half. The expected time to get below v is thus at most two, regardless of the starting valuation. Including the final jump, the expected episode costs at most $v+2$. The sum of v over $1\le k\le R$ is $O(R)$ by counting multiples of each power of two. Every nonzero level has at most one more visit episode than departures. Thus the expected number of live times before N in $|K_t|\le R$ is $O(R(1+Z))$ for $R\ge1$. The expected sum of $r_0^{|K_t|}$ over all live times before N is at most $C_{r_0}(1+Z)$ for any fixed $0<r_0<1$, by summing the weighted episode costs.

## Bound the zero visits without assuming a mixing time

At live times use $V_t=0.99^{|K_t|}(\sqrt{b_1}+\sqrt{b_2})$ and set it to zero after merger. With $\lambda=(1+\sqrt3)/(2\sqrt2)<0.966$,

$$\mathbb E[V_{t+1}\mid\text{past}]\le (\lambda/0.99)V_t + 0.99^{|K_t|}\mathbf 1_{t<\tau}.$$

The additive term uses $1/(\sqrt2\cdot0.99)<1$. Sum the drift inequality and the preceding occupation estimate to get $\mathbb E\sum_{t<N}V_t\le C(1+Z)$ with C independent of N.

At level zero the offsets differ by an integer. Choose a fixed M with $C/\sqrt M<1/2$. The expected number of live zero times with either offset above M is at most $(1+Z)/2$. At all remaining live zero times the positive integer gap is at most M. There is a fixed s such that from each such state some choice of at most s bits merges the pair. For an even gap halve both. For an odd gap d make the smaller form even, then force the higher-exponent form even until the counts agree. The gap becomes $(\operatorname{oddpart}(3d+1)-1)/2<d$, as proved in [XVIII](../18-consecutive/README.md). Only finitely many gaps are involved.

The conditional probability of merger within s further steps is at least $2^{-s}$. Summing over good visits costs at most $s\,2^s$ in expectation because along any path at most s live times lie within s steps before its first merger. This counts even mergers after N. Hence $Z\le(1+Z)/2+s\,2^s$, uniformly in N.

## Tail

The chance of reaching $|K|\ge R$ by N is at most $\mathbb E|K_N|/R=O(1/R)$ by the maximal inequality for the nonnegative submartingale $|K|$. If still live through N without exiting, all N times were in the strip, with probability $O(R/N)$ by the occupation bound. Choose $R=\lceil\sqrt N\rceil$. This proof gives no useful small numerical constant.
