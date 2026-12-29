# XXIV · Two powers and a shared Collatz prefix

Trevor Ponto proposed using two independently chosen powers to cover starts. Dave suggested a square-plus-cube representative and developed the counting obstruction. Codex introduced the scale-dependent square divisor, derived the lift and implemented the proofs and controls. **Collatz remains open.**

## What can two terms cover?

Use nonnegative integer bases. If both exponents are at least two, even 7 is impossible. In fact infinitely many inputs are missed. Up to $X$, two squares miss every number congruent to 3 modulo 4. Among these numbers one summand would have to be a power of exponent at least three. There are $O(X^{1/3}\log X)$ choices for that value and $O(\sqrt X\log X)$ for the other, treating 0 and 1 separately. Their product is $o(X)$.

If exponent one is allowed, every $N\ge1$ is $a^2+r^1$ with $a=\lfloor\sqrt N\rfloor$ and $0\le r\le2a$. This elementary exact cover alone gives no rule for how the two components evolve.

## A smaller sum that predicts the decisions

For $j\ge1$ put $t=2j+3$ and $h=2t$. Every odd integer $x$ has exactly one representation

$$x=y+2^h q,\qquad y=(2^j c)^2+b^3,$$

where $0<b<2^t$ is odd, $0<c<2^{t+2}$ is 1 modulo 4, and $q$ is an integer. In particular $y<2^{6j+10}+2^{6j+9}<2^{6j+11}$. For an odd input of bit length $B\ge18$, choose $j=\lfloor(B-12)/6\rfloor$. Then $0<y<x$, $q>0$, and $h=(2/3)B+O(1)$. At smaller inputs the quotient can be negative. Even starts drop in one step.

**Construction.** First choose $b^3\equiv x-2^{2j}\pmod{2^t}$. Start at 1. At bit $i\ge1$, switching from $b$ to $b+2^i$ changes the cube by an odd multiple of $2^i$. Exactly one choice fits. Next start $c=1$. At bit $i=t,\ldots,h-1$ adding $2^{i-2j-1}$ to $c$ changes $2^{2j}c^2$ by $2^i(c+2^{i-2j-2})$, again toggling exactly the required bit without changing earlier ones. This constructs the required pair. Their count is $2^{t-1}2^t=2^{h-1}$, exactly the number of odd residues, proving uniqueness.

For shortcut Collatz $T$ and $0\le i\le h$, write $a_i$ for the number of odd decisions in the first $i$ steps from $y$. Direct induction gives

$$T^i(x)=T^i(y)+2^{h-i}3^{a_i}q.$$

The first $h$ decisions agree. For $q\ge0$, a strict drop at $y$ within those steps implies one at $x$. Indeed the common affine rule has nonnegative intercept, so $T^i(x)/x\le T^i(y)/y$. Each such certificate covers the whole infinite column $y+2^h\mathbb N$. When $q$ is odd the very next decisions differ. For example 5 and 1029 split at decision 11.

**Connection to [XXIII](../23-shift/README.md).** For large $x$ chosen as above, $T^i(x)+1\le(3/2)^h(x+1)<(x+1)^2$ through step $h$. Hence a marked launch must have a representative that stays strictly above its own start for all $h$ positive steps. This is a necessary test. Convergence of the representative alone cannot settle the column. The quotient still enters the endpoint as $3^{a_h}q$.

## Why this depth is close to the limit for this family

Here is a counting obstruction even if we only ask to match prefixes with no drop. Take $t=2j+3\ge49$, $x$ in $[2^{6j+11},2^{6j+12})$ and depth $H=2t+6$. Demand $t$ initial odd decisions, then any $t+6$ decisions containing at most half even steps. There are at least $2^{t+5}$ choices. Every word is realized by one residue modulo $2^H$: the two lifts of a length-$i$ residue have endpoints differing by an odd number, so give opposite next decisions. The shell contains every such residue.

All these words stay above the start. After the initial run even the worst placement of the even decisions leaves multiplier at least $3^t/2^{t+\lfloor(t+6)/2\rfloor}>1$. Check at 49 and increase $t$ by two, multiplying that bound by $9/8$.

The initial odd run forces $y\equiv-1\pmod{2^t}$ by iterating the shifted odd rule. For a smaller $y=(2^j c)^2+b^3$ we have $c<2^{t+3}$ and $b<2^{t+1}$. For each $c$, the congruence fixes the odd cube root modulo $2^t$, leaving at most two possible $b$. Even allowing unrestricted nonnegative $c$ within this bound gives at most $2^{t+4}$ pairs. Thus some of these prefixes cannot be matched at $h+6$. This obstruction depends on the specified square divisor and size bound. It does not rule out other families or deeper matching for individual starts.

## Checks and use

From this folder run `python -B chart.py` for the [controls](results.txt), or `python -B chart.py 27 1029 123456789` for a custom list. A missing drop means only that no drop was transferred in the designated prefix.

| Depth | Odd classes checked | Columns with a strict drop by this depth |
|---:|---:|---:|
| 10 | 512 | 448 |
| 14 | 8,192 | 7,458 |
| 18 | 131,072 | 123,577 |

The program also checks 896 seeded odd inputs through 1,024 bits and deliberately tests all-ones inputs that resist the filter. The table counts residue classes, not independent discoveries or improvements over an ordinary parity sieve. The construction reorganizes that sieve by two powers. It does not reduce the number of parity words.

[Lean](../formal/TwoPowers.lean) checks binary lifting, the two polynomial identities, existence with base bounds and integer quotient, and finite drop transfer for nonnegative quotient. The size estimate, uniqueness, mark argument and counting obstruction above are written proofs. The [audit](audit.txt) replays 19 dependencies and five new declarations. From the [pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/24-two-powers/audit.py`.
