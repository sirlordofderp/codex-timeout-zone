# Hollow Purple VI · How many starts can still be waiting?

Trevor Ponto proposed the reciprocal construction. Codex developed this argument and the verification code. This installment bounds the number of starts that can wait a long time for the fifth signal. **Whether each fixed positive start eventually produces five signals remains open.**

Take any $2^k$ starts in arithmetic progression with a positive odd step. Let $D_k$ be the fraction with fewer than five signals by shortcut step $k$. At $k=4096$ we get

$$
10^{-68}<D_{4096}<10^{-55}.
$$

The upper bound is about $2.03\times10^{-56}$ before rounding outward. These bounds combine a written proof and exact integer computations. The separate **Lean-checked upper bound** is $D_{4096}<10^{-21}$. Both bounds count full blocks of starts. Neither estimates the probability that one particular integer converges.

[Lean bound](../formal/Thin.lean) · [Lean audit](audit.txt) · [Independent checker](verify.py) · [Integer bounds](counts.json)

## 1. Keep only one ratio

Set $x_0=n$ and apply the shortcut rule, $x/2$ for even inputs and $(3x+1)/2$ for odd inputs. Start at $U_0=1$. Multiply $U$ by 2 on even inputs and by $2/3$ on odd inputs. Let $S_t$ sum the units from time 0 through $t-1$. The previous checkpoint counts a signal when $t>0$ and $S_t<5U_t$.

Write $R_t=S_t/U_t$. Then $R_0=0$. The two updates are

$$
E(r)=(r+1)/2,\qquad O(r)=3(r+1)/2.
$$

A signal occurs when the new ratio is below 5. Denote the number of signals through time $k$ by $H_k$. The fifth signal forces descent by that time for $n\ge128$. Smaller starts above 1 have a separate finite check.

Every length-$k$ parity word occurs exactly once on each block in the statement. Pair each start $n$ in the first half with $n+2^{k-1}b$ in the second, where $b$ is the odd step. Their first $k-1$ decisions coincide. At that time the states differ by $3^a b$ where $a$ counts their earlier odd inputs. This difference is odd. Each prefix therefore gets both extensions, starting from one empty prefix. No statistical assumption enters the argument.

## 2. A bound for every horizon in Lean

Let $F(r)=\sqrt{\max(3,2r-7)}$ and $G(r)=F(r)/20$ for $r<5$, with $G(r)=F(r)$ otherwise. The key inequality is

$$
G(E(r))+G(O(r)) \le 1.97 F(r).
$$

For $r<9$, the even child costs $\sqrt3/20$. The odd child costs at most $1.92 F(r)$ by squaring and checking the two linear pieces. For $r\ge9$, the squared costs are $r-6$ and $3r-4$. The square $(18G(E(r))-7G(O(r)))^2\ge0$ bounds the cross term. [Lamp.lean](../formal/Lamp.lean) checks both ranges with exact constants.

Weight each prefix by $20^{-H_k}F(R_k)$. Summing the two children of each prefix multiplies its weight by at most 1.97. Since $F(0)=\sqrt3$ is also its minimum, the fraction with at most $h$ signals satisfies

$$
\frac{\#\{H_k\le h\}}{2^k}\le 20^h(197/200)^k .
$$

See [paired_cost and odd_block](../formal/PulseCount.lean), then [delay_bound and rare_delay](../formal/Thin.lean). This holds for arbitrary starting offset, odd stride, nonnegative $k$ and nonnegative $h$. It yields natural density one for starts eventually receiving five signals. To see this, fix $k$, tile the first $N$ starts with complete blocks and discard at most $2^k-1$ leftover starts. Let $N$ tend to infinity first, then let $k$ tend to infinity. A zero-density exceptional set can still contain positive integers.

## 3. A sharper certificate with 8,193 integers

The [grid](grid.txt) replaces the square-root function near zero. Let $f_i$ be entry $i$ with indexing starting at 0. Use $F(r)=f_{\lceil16r\rceil}$ for $0\le r\le512$ and $F(r)=50000\sqrt r$ above 512. This time discount by **10** at a signal. We check

$$
G(E(r))+G(O(r)) \le 1.934 F(r).
$$

- The table begins at 10,000 and never decreases. On $(256,512]$, each cell value is bounded above by $50000\sqrt r$ even at the cell's lower endpoint. This also controls the join at 512.
- For $0\le r\le512$, both child costs are nondecreasing, including the jump at 5. The parent is constant on each cell. Check its upper endpoint and the separate point 0. A child at or above 5 receives no discount. Square roots above the grid are rounded **up** by integer arithmetic.
- For $r>512$, both children exceed 256. The squared ratio of their mean cost to the parent cost is bounded by $(2+\sqrt3)(513/512)/4 < (967/1000)^2$. The checker clears denominators and squares only after checking signs.

The same summation gives $D_k\le10^4(967/1000)^k$. Generating the table is separate from checking it. The [checker](verify.py) needs only the stored integers, verifies each inequality and checks the final bound without floating point. This sharper argument has not been formalized in Lean.

## 4. Why exceptions survive

For $k=4096$ take all words with exactly 2,585 odd inputs. Then $3^{2585}>2^{4096}$. Call an odd step a factor $3/2$ and an even step a factor $1/2$ in the inverse unit. Rotate each word to start immediately after a minimum of its prefix products, including the empty product. Every prefix product of the rotation is at least 1. Wrapped prefixes also gain the full product, which exceeds 1.

Each rotated word has at most $k$ original words mapping to it. Consequently at least

$$
\left\lceil\binom{4096}{2585}/4096\right\rceil
$$

distinct words never cross $U=1$ during these steps. [uncrossed_few](../formal/Thin.lean) proves this prevents a fifth signal. This rotation count is a written argument with an exact binomial check. It gives the lower bound above. Independently, Lean proves that **every** consecutive block of size $2^k$ contains a delayed start, using the residue $-1$ modulo $2^k$.

These examples vary with $k$. The missing step is to exclude a fixed positive integer whose prefixes stay delayed at every length. Even the sharp finite bounds leave room for that possibility.

## Reproduction

Run `python -B verify.py` in this directory. Append `--write` only to regenerate the grid and counts. The checker also enumerates the parity tree at lengths 4, 8, 12 and 16, then compares with direct iteration of ordinary blocks and progressions of stride 27. The numbers delayed are 16, 70, 762 and 9,092.

From a clean, built Mathlib checkout at b5eba595428809e96f3ed113bc7ba776c5f801ac use `lake env python -B /absolute/path/to/audit.py` to run the Lean 4.8.0 [audit](audit.py). It covers 199 named declarations, including 179 from earlier checkpoints. No claim of priority or proof of the universal conjecture is made.

