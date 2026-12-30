# A sparse set meeting every component

All integers here are positive. Define a=177/500, b=46/25 and

    Lf(x) = a f(2x) + [x mod 3 = 2] b f((2x−1)/3).
    H_j = L^j 1,   k(x) = floor(log base 3 of x).
    w(x) = 1024 / (x ceil(1024 sqrt(x))).
    A(x) = w(x) sum_{j=0}^{k(x)} H_j(x).

Omit the second term entirely outside its stated residue. These are
auxiliary weights. They do not count actual visits or assume convergence.

### Complete periods and tails

H_j has period 3^j. In a period at the next level the even argument
visits each residue three times, and the odd argument visits each once:
at x=3i+2 it equals 2i+1. Thus H_j has mean λ^j where
λ=a+b/3=1451/1500<1. On [3^k,3^(k+1)) every j≤k fits exactly.
Since w(x)≤x^(−3/2), the A mass there is at most

    2 · 3^(−k/2) / (1−λ).

In particular for real Y≥1 a bound on the A mass at integers x≥Y is

    B(Y)=2 · 3^(−floor(log₃ Y)/2) / ((1−λ)(1−1/sqrt(3))).

### A local residual

Write r(x)=A(x)−A(2x)−[x mod 3 = 2] A((2x−1)/3).
For x≥1024, w(2x)≤a w(x) and w((2x−1)/3)≤b w(x) when applicable.
Indeed the ratio w(y)/w(x) is at most (x/y)^(3/2)(1+1/32768).
Squaring at the worst ratios 1/2 and 3072/2047 proves both comparisons.
The predecessor depths are at most k(x)+1. Applying L to the sum
through depth k+1 and cancelling common terms gives

    r(x) ≥ w(x) [1−H_(k+1)(x)−H_(k+2)(x)].

Thus nonpositive r requires the last two layers to sum to at least 1.
On the kth shell count the exceptional points by summing those two
nonnegative functions over full covering periods. The count is at most

    (3λ)^(k+1) + (3λ)^(k+2).

Summing geometrically gives O(X^α) through X for α=log₃(3λ)<1, including
a fixed initial exception. This is an upper bound, not a fitted exponent.

### Pool all odd steps before one halving

For a start v follow T through its initial chain of odd inputs to the
first even value 2u, then halve once. Set G(v)=u. The chain is finite
because each odd step removes one factor of 2 from v+1. Every such G
edge is a finite T path. Conversely an odd T edge has both endpoints in
one cell and an even edge is itself a G edge. The components agree.

The exact cell of u consists of

    C(u) = {2^j (2u+1)/3^j − 1 : 0≤j≤v₃(2u+1)}.

Indeed each odd inverse step takes x+1 to 2(x+1)/3, so there are exactly
that many available steps. Summing r over the cell cancels every internal
odd edge. Put W(u)=A(2u). The result is

    R(u) = W(u) − sum_{v in C(u)} W(v).

Both terms are absolutely summable since the cells partition all positive
integers. On every component they have equal total by reindexing.
A nonempty component therefore contains u with R(u)≤0. Each such cell
contains an x with r(x)≤0. For u≤X all its members are at most 2X,
and different cells cannot reuse the same witness. This proves the
claimed bound on Q.

### Unlisted demands

If u>N then v in C(u) satisfies v+1≥(2u+1)^(log₃ 2). Thus for
Y=max(1,(2N+1)^(log₃ 2)−1), the total of W(v) over all these cells
is at most B(Y). The extra margin at u>N costs at most B(N)/16 for
N≥1. The combined demand tail tends to zero. For the finite prefix,
the exact rational weights require only integer square roots.
