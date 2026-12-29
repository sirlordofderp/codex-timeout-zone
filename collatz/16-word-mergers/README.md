# XVI · Meeting a smaller start after the first halving

Trevor Ponto's inverse-tree question, developed and checked by Codex and teammates.

**Result.** Even if the first halving is immediately followed by another odd step, an entire family of paths meets a start below one quarter of the original. The [Phase XV obstruction](../phase-15-plan/RESULTS.md) ends at the first halving. Extending it indiscriminately fails.

Use E for halving an even number and O for sending an odd number to $(3x+1)/2$. For example, start with 27 odd steps and follow EOEEEEEO. Another start takes 25 odd steps and follows EOEOOOEE. These paths meet.

| Start | Steps to meeting |
|---:|---:|
| 224233632623412757135359 | 35 |
| 56058408155853189283839 | 33 |

The smaller start is $y=(n-3)/4$. Induction can use any such meeting because the two trajectories have identical futures. The [reduction](../formal/Deadline.lean) still requires a meeting for every start above one.

## The rule and the infinite family

Write $n=2^b q-1$ with $q$ positive and odd. After $b$ odd steps the shifted state (value plus one) is $3^b q$. For the next $h$ letters $W$, let $a$ count odd steps. Compute $U(W)$ from zero. At position $j$, starting at zero, add $2^j$ for E or triple the accumulator for O. The endpoint $z$ satisfies

$$2^h(z+1)=3^{b+a}q+U(W).$$

Indeed, O scales the shifted state by $3/2$ and E adds one to it before dividing by two. Conversely, the integer endpoint identity forces the correct first parity modulo two. Remove that step and repeat. This guards against accidentally using an impossible branch.

If a word $V$ of the same length has the same $U$ and $g$ more odd steps, with $0<g<b$, start instead at

$$y=2^{b-g}q-1.$$

After $b-g$ odd steps and $V$, the right side is identical. The [Lean proof](../formal/WordMerge.lean) gives this implication in `suffix_meeting`. In particular, for every $k$ from zero onward use

```text
W = EOO EEEE O^k     EO
V = EOOO E   O^(k+2) EE
```

Both lengths are $k+9$. Both biases are $387·3^k+384·2^k$. The odd counts are $k+3$ and $k+5$. Thus for $b≥3$ the times are $b+k+9$ and $b+k+7$. Lean checks the identities and the conditional meeting in `word_identity` and `two_less`.

**Realization (written).** For each fixed $b,k$, choose $q$ congruent to $-U(W)·(3^{b+a})^{-1}$ modulo $2^h$. It is odd because W starts with E. One may simultaneously impose $q≡(2^b)^{-1}$ modulo $3^{27}$ by the Chinese remainder theorem. Infinitely many positive choices therefore give actual starts divisible by $3^{27}$. Taking $b≥h$ ensures the meeting fits within twelve times the bit length, since $n≥2^b-1$.

## How much can this rule catch?

**Written classification.** Fix $H≥1$, $b≥2H$, and $3∤q$. Fix a forward endpoint after $1≤h≤H$ letters following the initial odd run. Compare with starts $y=2^c r-1$ with odd positive $r$, at the end of their own initial odd run plus $0≤h'≤H$ letters $V$. Require at least $H$ total odd steps on that side, i.e. $c+a'≥H$ where $a'$ counts O in V.

In this class a smaller start exists **if and only if** the same bias at length $h$ admits a larger odd count.

1. Scale both endpoint equations to denominator $2^H$ and reduce modulo $3^H$. The residues are $2^{H-h}U(W)$ and $2^{H-h'}U(V)$. Each is strictly below $3^H$ by the Lean bound $U(W)<3^h$ and its analogue. So they agree as integers.
2. W begins with E, giving odd bias. The empty V has zero bias and cannot work. Otherwise V also begins with E because its initial odd run is maximal. Comparing powers of two forces $h=h'$ and equal biases. Lean's `forced_bias` handles the equal-length case with $b,c≥h$.
3. Cancellation yields $3^{b+a}q=3^{c+a'}r$. Set $g=a'-a$. Since $3∤q$, we get $r=3^δ q$ with $δ=b-g-c≥0$. Hence

$$(y+1)/(n+1)=2^{-g}(3/2)^δ.$$

A smaller start requires $g>0$. Conversely choose $δ=0$ as in the rule. Then $c=b-g≥H$. The largest gain minimizes the start within this class.

**Remaining obstruction.** For $W=EO^s R$, with $m$ letters in R and $2^m≤(3/2)^s$, no higher odd count works. Divide the bias by $3^a$. The initial E contributes one. Each later E at $j$ contributes at most $2^j/3^s$. Summing gives

$$U(W)/3^a ≤ 1+2(2/3)^s(2^m-1)<3.$$

A competing word with another odd step would already contribute at least three from its initial E alone. This excludes the entire window up to that bound. Other meetings remain possible. The next target is a meeting using **fewer than H odd steps on the competing side**, or a forward endpoint beyond the window.

## Reproduction

Run `python -B words.py` with Python 3.9+ and compare with [gains.json](gains.json). The script enumerates every length-h word starting with E and independently maximizes the odd count by removing the final E (subtract $2^{h-1}$) or O (divide by three when exact). For every winning EO pattern it constructs a start by both congruences and checks every parity and both endpoints.

| Length | EO patterns | No gain | Gain 2 | Gain 4 | Gain 6 |
|---:|---:|---:|---:|---:|---:|
| 8 | 64 | 63 | 1 | 0 | 0 |
| 12 | 1,024 | 958 | 66 | 0 | 0 |
| 16 | 16,384 | 14,830 | 1,523 | 31 | 0 |
| 18 | 65,536 | 58,469 | 6,807 | 256 | 4 |

The 7,067 wins at length 18 count patterns starting EO. They give no estimate for coverage of all integers. Run `python -B multi_controls.py` for separate inverse-tree controls and examples.

From a clean built Mathlib checkout at commit `b5eba595428809e96f3ed113bc7ba776c5f801ac`, run `lake env python /absolute/path/to/audit.py` for a fresh project replay. The recorded [audit](audit.txt) reuses seven existing compiled prerequisites with matching source bytes. It rebuilds the remaining modules with Lean 4.8.0 at trust level zero. Nine checks belong to WordMerge, including helpers. The classification, realization argument and obstruction above are written proofs. The universal deadline and Collatz remain open here.
