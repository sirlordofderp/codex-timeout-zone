# XXIX · Why large-scale passage data cannot bound the late residue

Trevor Ponto's Collatz project. Dave found the certified seed and the long-run routing obstruction. Codex combined the two extremes into maps differing at one input and formalized the seed arithmetic. This is a written proof for review. The two comparison maps are constructed controls, not counterexamples to Collatz.

## Direct attempt

Keep the [XXVIII launch law and late statistic](../28-ternary/README.md). Write $\alpha=1.001$. We tried to bound the probability of observing 8 modulo 9 by transporting launches to their first small odd state and then using congruences. Here is the bound that method actually supplies.

For each large B take an odd reciprocal-weighted reference launch in $[B^\alpha,B^{\alpha^2}]$. Let $\nu_B$ be the law of its first odd state at most B, including a cemetery on nonarrival. Let $C_B$ be any subset of those states with genuine finite certificates to 1. Then for sufficiently large K,

$$\limsup_{n\to\infty} P_n\le \sup_{K\le B<K^\alpha}(1-\nu_B(C_B))+O((\log K)^{-c}).$$

Indeed choose the bottom threshold B of [XXVII](../27-windows/README.md) in that interval. The total variation loss is bounded by the sum of the local passage errors from [Tao, Proposition 1.11](https://arxiv.org/pdf/1909.03562). The [XXVIII timing estimate](../28-ternary/README.md) gets there before the first observation with the same order of error and a linear time margin. For fixed K only finitely many certified states occur, so their maximum clearance time fits inside the margin eventually. Charge every other outcome one.

This does not get an arbitrarily small bound. Enlarging K reduces the error term while requiring control of a new entrance distribution. Certifying a single finite range gives no estimate as K grows. Iterating the large-scale comparisons a second time cannot supply the missing terminal behavior, as the following obstruction demonstrates.

## Separation theorem

Given any fixed binary and ternary depths D and E, any finite initial range to preserve and any $\epsilon>0$, there are two maps L and H on the positive integers with these properties.

* They agree with shortcut Collatz T on every even state, on the prescribed initial range and outside a finite set. They never exceed T pointwise. Every output agrees with T modulo $2^D3^E$.
* At every sufficiently large threshold, the complete odd first-passage histories of both maps and T coincide for every launch, including nonarrival. The threshold may depend on the construction.
* L and H differ at exactly **one** input z. The original orbit of z provably reaches 1.
* For the same late sampling rule, $\limsup P_n(L)\le\epsilon$ and $\liminf P_n(H)\ge1-\epsilon$.

Thus there is no upper constant strictly below one uniform over maps having only those eventual passage data, upper growth constraints and fixed dyadic and ternary output congruences. This does not address a proof using exact affine equality at every odd state, or data down to a prescribed small threshold.

## Proof

**1. A certified switch.** Increase D if needed to put the switch above the prescribed range. Take $d=D+1$, $e=E+2$, $M=2^{d-1}3^e$. Find $h$ with $3^{d+e}\mid 2^h+1$. Start with h equal to one and triple it repeatedly: when $u\equiv-1\bmod3$, the factor $u^2-u+1$ in $u^3+1$ is divisible by three. Set

$$z=2^d(2^h+1)/3^d-1.$$

Then $2M\mid z+1$. The first d decisions are odd since $T(v)+1=3(v+1)/2$ on an odd step, giving $T^d(z)=2^h$. It subsequently halves to 1. In particular z is 8 modulo 9. For any $a\equiv-1\bmod 2M$, $T(a)=a+(a+1)/2\equiv z\bmod M$.

**2. Two destinations.** Choose A above every state on the certified trajectory of z and above the preserved range. Choose K very large after fixing A, d and e. Redirect every $a\in(A,K^\alpha]$ satisfying $2M\mid a+1$ to z in both maps. L otherwise follows T. H also sends z to itself. All modified inputs are odd and every edit lowers the output. In L the certified trajectory stays intact. In H every time at and after entry into z contributes a hit. First passage to any odd state at or below a threshold at least $K^\alpha$ stops before a changed edge could be taken. In particular we have preserved the whole stopped path, not just the terminal marginal.

**3. Almost all launches encounter a redirection or the switch in time.** Work entirely with the original law up to the first edit. Put $B\in[K,K^\alpha)$ as above and $b=\log_2 B$. Under the local reference law the first $\lfloor.1b\rfloor$ decisions are within exponentially small total variation of a forced odd decision followed by fair independent bits. The [XXVII prefix argument](../27-windows/README.md) gives simultaneous log heights

$$\log_2 T^i(y)=\log_2 y-i/\gamma+O(\sqrt{b\log b}),\qquad \gamma=2/\log_2(4/3),$$

except with probability $O(b^{-2})$. The first odd entrance below or at B occurs by $.05b$ decisions. Throughout the interval $[.06b,.09b]$ heights are at most B, since $\alpha^2-.06/\gamma<1$. They exceed A for sufficiently large K, by halving alone.

Use disjoint blocks of length $d+e$ in that deterministic interval. The probability that none is entirely odd is at most

$$(1-2^{-(d+e)})^{\lfloor .02b/(d+e)\rfloor}+O(2^{-.8b}),$$

which vanishes for fixed d,e. An all-odd block from u forces $2^{d+e}\mid u+1$ by the same shifted identity, or by induction on the block length. At offset e its state a satisfies $a+1=3^e(u+1)/2^e$, divisible by $2M$. This is a redirection site.

The event we transfer is **from the first entrance state, the original orbit visits a redirection site within $\lfloor.1b\rfloor$ further steps**. This is a deterministic property of that state. No independence after the stopping time is required. Its probability under the actual launch law differs from the reference probability by $O((\log K)^{-c})$. Nonarrival is charged as an error. The actual entrance time is at most $\gamma\alpha n+O(\sqrt{n\log n})$ outside the same order of error. Since $\gamma\alpha<6$, the spare time before $6n$ covers the extra local segment, the redirection and the fixed clearance time of z for fixed K.

If a common redirection occurred earlier, the two destinations were already determined. If z was reached first, the true path stays below A thereafter, so it could not later visit the specified redirection site. On the high-probability event L is therefore in the 1–2 loop and H at z during every sampled position. Taking K sufficiently large and then letting n grow proves the separation.

## Decision and verification

Retire large-threshold transport plus fixed binary and ternary congruences as a standalone upper-bound strategy. The unresolved term is the actual mass entering certified branches. A loop argument must also deal with nonrepeating escape. No numerical scan was used.

[PinSeed.lean](../formal/PinSeed.lean) checks five arithmetic lemmas: divisibility lifting, halving powers, existence of a converging switch, the hidden congruence and the midpoint divisibility implication. The probability argument and construction of L and H are written mathematics. [Replay](audit.txt) covers 31 declarations including dependencies. Run `lake env python -B /absolute/path/to/29-obstruction/audit.py` from the [pinned checkout](../README.md#reproduce-the-checks).
