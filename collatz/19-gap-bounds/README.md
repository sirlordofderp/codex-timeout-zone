# XIX · Upper and lower bounds on gaps

Trevor Ponto's power-of-two and block questions. Codex developed the inverse construction and scale estimates. Dave developed the quantitative synchronization argument, checked and combined here by Codex. No priority claim.

Let T halve even inputs and send odd inputs to $(3x+1)/2$. Call a positive start successful if it reaches 1. Let $G(X)$ be the longest run of consecutive unsuccessful starts up to X, zero if there are none.

**Written results.** For large X,

$$ G(X) \ll X/(\log X)^{1/4.117}. $$

If even one start fails, there is a constant $c>0$ such that for all sufficiently large X,

$$ G(X) \ge \lfloor\exp(c(\log\log X)^{1/9})\rfloor. $$

In fact every interval $[X,X+X/(\log X)^{1/5}]$ eventually contains a run of successful starts of this latter length. Under failure it also contains a run of failures of that length. Thresholds can depend on the fixed target. This does not prove bounded gaps. The upper and lower estimates are compatible.

These are bounds on all intervals at large scales, with no hypothesis of positive density or any third-party Collatz estimate. They use a published Diophantine bound, the [XVIII construction](../18-consecutive/README.md), and the [quantitative block argument](BLOCKS.md). Only the inverse estimate below was formalized in this chapter.

## 1. A finite approximation with a certified trajectory

Fix any positive target z prime to 3. For nonnegative integers $K,m,h$ with $K\ge h+4m$, there exists a positive x satisfying

$$ T^K(x)=z,\qquad 0\le 2^K z/3^m-x\le2^{K-h}. $$

[Lean theorem gap_witness](../formal/GapChart.lean) checks this statement. Begin at $2^h z$. Repeat m times, replacing y by $(2^k y-1)/3$ with $1\le k\le4$ chosen by [the mod-9 table](../formal/RowGate.lean) to keep the result integral and prime to 3. Each replacement takes k shortcut steps to undo. If the chosen exponents sum to s, pad at the end by multiplying by $2^{K-h-s}$. For any positive choices of k producing integer predecessors the same error calculation works, provided $K\ge h+s$. Indeed, for partial sums $s_i$ the exact error divided by $2^{K-h}$ is

$$ \sum_{i=1}^m 2^{-s_i}3^{-(m-i+1)} < 1. $$

This also explains why a large initial h is useful even when we are free to add more halvings later.

## 2. Hitting every sufficiently high scale

Write $\beta=\log_2 3$, $\rho=4.117$. By [Theorem 2.1 in *The Furstenberg set and its random version*](https://ems.press/content/serial-article-files/47663#page=11), $\|n/\beta\|\gg n^{-\rho}$, where the bars denote distance to the nearest integer. The same bound holds for $\|n\beta\|$ by taking the nearest integer to $n\beta$ and dividing the error by $\beta$.

The points $i\beta$ modulo 1 for $0\le i<Q$ come within $O(Q^{-1/\rho})$ of every point. Indeed, take the last continued-fraction denominator $q\le Q$ and its successor $q'>Q$. The convergent inequality $\|q\beta\|<1/q'$ gives $q\gg Q^{1/\rho}$. The first q points are each within $1/q'$ of their respective points on a permuted grid of spacing $1/q$.

For a desired real scale Y take $B=\log_2(Y/z)$, $h=\lfloor B/2\rfloor$, and $0\le m\le B/32$. The grid gives an integer K with

$$ |K-m\beta-B|\ll B^{-1/\rho}. $$

There is room for the construction since $K\ge B-O(1)$ and $h+4m\le5B/8$. The relative error from the integer construction is at most $3^m2^{-h}/z$ relative to the ideal value, exponentially small in B. Thus a start reaching z is within $O_z(Y/(\log Y)^{1/\rho})$ of Y. For z=1, apply this at the midpoint of any run of failures up to X. Its half-length cannot exceed that bound plus one, which proves the first estimate, absorbing bounded midpoints into the constant.

## 3. Force a whole block into a short interval

Take a length-L certificate from [BLOCKS.md](BLOCKS.md), with parameters $r,t,a,c_0$ such that $0<r<2^t$, $a\ge1$, $3\nmid c_0$, and

$$ T^t(r+2^t q+i)=c_0+3^a q\quad(0\le i<L). $$

Here $a\le t=O((\log(2L))^9)$ and $c_0<3^t$ since $T^t(r)+1\le(3/2)^t(r+1)$. We want a start y reaching z near Y **in the class** $c_0\bmod 3^a$.

Set $P=2\cdot3^{a-1}$ and $D=3P$. Choose h a multiple of P just below or equal to $B/2$. At each inverse step from u select $1\le k\le D$ satisfying

$$2^k u\equiv 3c_0+1\pmod{3^{a+1}}.$$

This is possible because 2 generates the units modulo each power of 3. For completeness, $4^{3^j}-1$ is divisible by exactly $3^{j+1}$ by induction on cubing, and 2 has order two modulo 3. Thus its order modulo $3^a$ is P. All intermediate predecessors are positive and congruent to $c_0$ modulo $3^a$. After the first step each chosen k has the same residue modulo P, because u now has fixed residue. Restrict $m=1+Pi\le B/(8D)$. Then $h+s_m$ has a fixed residue b modulo P, independent of i. Restrict K to this same residue, so final padding preserves the desired class.

For $P\le B^{1/100}$ and B large there are $\asymp B/P^2$ choices of i. Apply the grid estimate to $(b-B-\beta)/P-i\beta$ modulo one to get

$$ |K-m\beta-B|\ll P(B/P^2)^{-1/\rho}=o(B^{-1/5}). $$

The time used before padding is at most $5B/8$. The relative integer error is again exponentially small because $h>B/2-P$ and $m\le B/(8D)$. Consequently $y=Y(1+o(B^{-1/5}))$ uniformly in this range for fixed z.

Finally let $L=\lfloor\exp(c(\log\log X)^{1/9})\rfloor$ and let W be the midpoint of the claimed short interval. Set $Y=c_0+3^a(W-r)/2^t$. Choose c sufficiently small that $t=O(\log\log X)$ with coefficient small enough for $P\le B^{1/100}$, since $B\sim\log_2 X$. Then $y>c_0$, and $q=(y-c_0)/3^a$ is integral. The block base differs from W by $o(X/(\log X)^{1/5})$, and its length is negligible on this scale. Every member reaches z.

Take z=1 for successes. If a failure exists, an odd step on its trajectory supplies a failing z prime to 3. This gives failure blocks as well. Applying the interval conclusion with X replaced by X/2 and slightly decreasing c yields the stated lower bound up to X.

## Checks and limits

Run `python -B gap.py` for [integer controls](gap.txt). The reported relative gaps are between constructed successful points in $[2^B,2^{B+1}]$, including the endpoints. They upper-bound possible gaps there and do not measure an actual failure. The three-slot controls count intermediate points in this shell, before conversion to block bases. Zero points at B=128 reflects the small restricted sample. The asymptotic theorem has no claimed numerical onset.

From [the pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/audit.py`. The [local audit](audit.txt) reused six compiled prerequisites with matching source bytes and checked 63 names including four new ones at trust level zero. The logarithmic mesh, modular extension, quantitative synchronization and asymptotic conclusions are written arguments. No bounded absolute gap or universal convergence proof is claimed.
