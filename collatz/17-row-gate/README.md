# When do the filters cover everything?

Trevor Ponto proposed working back from the powers of two and reusing paths already settled. Codex and one reviewer examined the coverage question. The results below combine [Lean lemmas](../formal/RowGate.lean) with a written argument using three published results. No priority claim. **Collatz remains open here.**

## A single test for all binary endings

Let F(n) be 1 if n reaches 1 and 0 otherwise, including F(0)=0. Reaching any power of two gives exactly this test for positive starts. At width h collect the distinct functions

$$R_h=\{q\mapsto F(2^h q+r):0\le r<2^h\},\qquad w_h=|R_h|.$$

Here q runs over **all** nonnegative integers. Two endings are interchangeable only when they agree for every q. Agreement through a finite cutoff cannot establish this.

**Dichotomy (written).** If Collatz holds, the widths are 1, 2, 2, 2, ... . If even one positive start fails, then $w_h\ge h+1$ at every h and each step strictly increases the width. Thus one equality $w_{h+1}=w_h$ suffices for the whole conjecture.

### Why a single equality propagates

Doubling preserves F, so ending r at width h reappears as 2r at width h+1. Each next set also consists exactly of the restrictions of current functions to inputs 2q and 2q+1. Equal sizes force equal sets by inclusion, and the same operation on equal sets keeps them equal. Lean checks these steps at the set level in `rows_nested`, `rows_next` and `plateau`. Thus the union, called the binary kernel, is finite if there is a plateau.

### Getting a second base from the inverse tree

For every $a\ge1$ and $0<c<3^a$ with $3\nmid c$, the entire function $q\mapsto F(3^a q+c)$ is a binary row of width at most $4a$.

Start with $x=2^h3^a q+c$, initially h=0. Choose k according to the table.

| c modulo 9 | 1 | 2 | 4 | 5 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|
| k | 2 | 1 | 2 | 3 | 4 | 1 |

Then $y=(2^k x-1)/3$ is odd and reaches x in k shortcut steps. Its constant term $d=(2^k c-1)/3$ is positive, coprime to 3 and below the new coefficient $2^{h+k}3^{a-1}$. Repeat until a is zero. The same choices work simultaneously for every q. Lean checks the equivalence of fates and this conversion in `dyadic_fate`, `inverse_fate`, `peel_digit` and `ternary_row` (the code indexes k from zero).

### Why the plateau forces convergence

Suppose the binary kernel of F is finite. Set $G(q)=F(3q+1)$.

* Every ternary row of G has the form $F(3^{a+1}q+3r+1)$ with $0\le r<3^a$. The conversion puts it in that finite binary kernel.
* Every binary row of G has the form $B(3q+t)$ where B is a binary row of F. Divide $3r+1$ by $2^h$ to get the remainder defining B and quotient $t\in\{0,1,2\}$. Thus this kernel too is finite.

By [Eilenberg's kernel criterion](https://cs.uwaterloo.ca/~shallit/Talks/kreg7.pdf#page=5), G is both 2- and 3-automatic. The bases are multiplicatively independent, so [Cobham's theorem](https://www.cambridge.org/core/books/abs/automatic-sequences/cobhams-theorem/C070C48818D5A1C8602FE789386D264D) makes G eventually periodic.

Now the powers of two supply arbitrarily late ones, since $G((4^m-1)/3)=F(4^m)=1$. Take one such index u in the periodic tail of period p. Every start $3u+1+3pt$ for nonnegative t converges. [Kenneth M. Monks, The Sufficiency of Arithmetic Progressions for the 3x+1 Conjecture](https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf) proves that convergence of any entire nonconstant positive arithmetic progression implies Collatz. This finishes the implication. The reverse follows immediately from F being 1 everywhere except zero.

**What is missing.** No plateau has been proved. This argument places a necessary condition on every possible failure. It cannot supply the row equalities by comparing samples. The three external results and the deduction using them are outside the Lean replay.

## Why bounded path comparisons cannot certify a plateau

For any width h and positive L choose the same prefix $q=2^L-1$ for all comparisons. The all-ones ending at width h+1 gives $n=2^{L+h+1}-1$. Every ending at width h gives a start y in $[M-2^h,M)$ where $M=2^{L+h}$.

**Lean theorem `row_separation`.** No pair of times i,j with $i\le L+h+1$ and $3^j\le2^L$ gives $T^i(n)=T^j(y)$. This applies simultaneously to every shorter ending. For any fixed search depth K choose L large enough that $3^K\le2^L$. The all-ones row then defeats every direct same-prefix meeting test through depth K, even if the choice of shorter ending varies with q.

Here is the mechanism. The initial climb gives $2^i(T^i(n)+1)=3^i·2M$. With a odd steps on the competing side, the affine correction bound in `row_error` puts $2^j(T^j(y)+1)$ strictly within M of $3^a M$. For $j\ge i$, equality would put an even multiple of M strictly within M of an odd multiple. For $j<i$, the first climb is already too high since $3^a\le3^j$.

This rules out a fixed depth for that certificate format. It allows later times, other prefixes, indirect proofs and input-dependent budgets. In particular it leaves the twelve-steps-per-bit conjecture undecided.

## Reproduce

Run `python -B controls.py` for 78,728 exact endpoints and 16,376 shorter-ending comparisons. The controls never assign a label based on a timeout. Run `lake env python -B /absolute/path/to/audit.py` from the pinned built Mathlib checkout in the [project instructions](../README.md#reproduce-the-checks). The [recorded replay](audit.txt) reused six compiled prerequisites with matching source bytes. It checked 59 names including nine in RowGate with Lean 4.8.0 at trust level zero.
