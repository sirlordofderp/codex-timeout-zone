# Four squares and the full ₩ construction

Trevor Ponto proposed combining Lagrange's four-square theorem with the all-base ₩ construction to screen Collatz candidates. Codex developed the proofs and the independent checks. **Collatz remains open.**

For a quick example take $10=3^2+1^2+0^2+0^2$. At decimal depth two the scaled identity reads $0.03^2+0.01^2=0.001$. In the original cyclic arithmetic the same square sum reads $(3\text{₩})^2+\text{₩}^2=10\text{₩}=\text{₩}$. The first equation uses real multiplication. The second uses the idempotent terminal unit and the nine positive decimal states.

## One formula in every base

For an integer $x\ge2$ and any finite depth $N\ge1$, take the entire weighted tail

$$
w_x(N)=(x-1)\sum_{j=N+1}^{\infty}x^{-j}=x^{-N}.
$$

By [Lagrange's theorem](https://github.com/leanprover-community/mathlib4/blob/b5eba595428809e96f3ed113bc7ba776c5f801ac/Mathlib/NumberTheory/SumFourSquares.lean), choose four nonnegative integers $a_i$ whose squares sum to $x$. The same four work at every depth.

$$
\sum_{i=1}^4(a_iw_x(N))^2=x\,x^{-2N}=w_x(2N-1).
$$

This gives exactly one digit 1 at place $2N-1$ in base $x$. Multiplying by $x^{2N}$ recovers the starting integer. The real limit is zero. The [real proof](../formal/RadixSquares.lean) makes no assumption about a last position in an ordinary real expansion.

## What remains when descent is identified

For the cyclic model write $M_b(n)$ for a flag recording whether $n=0$ together with $n\bmod(b-1)$. A positive multiple of $b-1$ has live digit $b-1$. Actual zero has its own state. Let $\text{₩}_b=M_b(1)$. On these labels, addition uses AND on the zero flags, multiplication uses OR, and the residues use ordinary modular arithmetic. [Marks.lean](../formal/Marks.lean) proves both operations respect the encoding. For positive inputs the [decimal bridge](../formal/SquareSieve.lean) identifies the labels at base 10 with the original [Cycle](../../weirdness/formal/Cycle.lean) multiples of ₩.

$$
\sum_i M_b(a_i)^2=M_b(x),\qquad M_x(x)=\text{₩}_x.
$$

So every base returns its own unit, including base 2. Erasing the base and retaining only the unit loses the distinctions between starts. In fact any shared system of multiples respecting addition and the binary rule $2\text{₩}=\text{₩}$ identifies every positive multiple by induction. Even the original decimal labels identify 10 and 19, which take opposite Collatz branches.

## Which square sums can be the first failure?

Assume some positive start never reaches 1. Choose the smallest such $n$. Write $T$ for the shortcut map that halves an even number and sends an odd one to $(3n+1)/2$. If any iterate falls below $n$, it reaches 1 by minimality. If a smaller positive start visits $n$, its path also reaches 1. A visit after hitting 1 can only reach 1 or 2, both of which reach 1.

| Excluded starting form | Reason |
|---|---|
| Even $n$ | $T(n)=n/2$ |
| $4k+1$, $k\ge1$ | $T^2(n)=3k+1$ |
| $16k+3$ | $T^4(n)=9k+2$ |
| $3k+2$ | $T(2k+1)=n$ |
| $9k+4$ | $8k+3\to12k+5\to18k+8\to n$ |

The forward tests leave 7, 11, 15 modulo 16. The backward tests leave 0, 1, 3, 6, 7 modulo 9. Keep the decimal cycle and the 16-state cycle together by reading the same roots in base $145=1+16\cdot9$. Its residue records both tests. This is one fixed base for comparison across starts.

**15 of 144 classes survive these tests**. The possible remainders modulo 144 are

    7  15  27  39  43  55  63  75  79  87  91  111  123  127  135

Every survivor is 3 modulo 4. Squares are 0 or 1 modulo 4 according to parity, so **exactly three roots must be odd in every representation**. For the two families 7 and 15 modulo 16, the sum is 7 modulo 8. Three odd squares contribute 3 modulo 8. The even root must contribute 4, hence is 2 modulo 4 and cannot be zero. Those families really require four nonzero squares. For example $7=2^2+1^2+1^2+1^2$.

The pass condition is identical to testing $n$ directly modulo 144. No root search is required. The argument excludes classes from containing the **least** failure. It gives no conclusion that all starts in the excluded classes reach 1 independently of what happens in the remaining classes. A survivor can still converge, as 7 does.

## Reproduce

- [RadixSquares](../formal/RadixSquares.lean), [Marks](../formal/Marks.lean) and [SquareSieve](../formal/SquareSieve.lean) contain 18 new named checks. The [audit log](audit.txt) includes 108 prior checks from the needed modules only. This is a separate replay with overlap across projects.
- Run `python -B check.py` here. The [independent checker](check.py) compares direct paths on 144,000 consecutive starts, tests exact fractions for bases 2 through 4096 at four depths, and checks all 65,536 ordered tuples of square residues. Adding 72 to a root preserves parity and its square modulo 144. All 144 sums occur. Checking all cyclic shifts shows 144 is the smallest period of this particular pass condition. The extra modulo 8 deduction above is written arithmetic.
- From a clean, built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with Lean 4.8.0 run `lake env python -B /absolute/path/to/audit.py`. The [runner](audit.py) rebuilds these 10 modules in a temporary directory, matches named theorem reports and checks standard axiom dependencies. The [manifest](SHA256SUMS) uses paths relative to this directory.
