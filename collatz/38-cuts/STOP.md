# Stopped paths and the sparse test

A separate choice of map and weights for [the same cut theorem](README.md).
Use the shortcut T and positive integers. These paths are accounting
devices. We do not impose a time limit on the underlying trajectory.

## Rational weights without a transfer approximation

Launch mass 4^(−y) from each y. Stop at the first positive step below y
or at step n(y)=max(1,floor(log₂ y)), whichever comes first. Let L(y)
be that length and z(y) the endpoint. Define W(x) by adding 4^(−y)
for every visit to x before the stop, including time zero and excluding
the endpoint. Multiplicities matter. Then

    R(x) = W(x) − sum_{T(v)=x} W(v)
         = 4^(−x) − sum_{z(y)=x} 4^(−y).

This is telescoping along each path. The total W is at most the sum
of y·4^(−y). Only y≤x can contribute to W(x). Only y≤2x can end at x,
since the previous state is at least y and every step retains at least
half its input. These are finite exact calculations.

All y>x together have weight only 4^(−x)/3. Thus R(x)≤0 if and only if
there is a launch y≤x ending at x. Equivalently Q is exactly the set of
endpoints of launches with no strict drop through their entire test.
The endpoint test can use y≤x. Every component meets Q, also directly
since its least member cannot drop below itself.

A visited x satisfies x≤2^n(y) y≤y² for y≥2. The only counted visit for
y=1 is at 1. Therefore for k≥1, l=floor(sqrt(k)),

    H(k) ≤ sum_{y>l} y·4^(−y) = 4^(−l)(l/3 + 4/9).

This makes the shell error in the main theorem decay faster than every
inverse power of r. The root-access term M(r) remains separate.

## Counting all no-drop launches

Put p=log(2)/log(3) and h=−p log₂ p−(1−p) log₂(1−p), approximately
0.949956. Up to X the number of vertices of Q is

    O(X^h / (log X)^(3/2)).

This counts possible witnesses. It does not imply convergence by density.
In particular even a single exceptional component is not excluded.

**Prefix restriction.** In [2^n,2^(n+1)) every length-n shortcut parity
word occurs once. Two starts first differing at bit j have identical
first j decisions and their states then differ by an odd multiple of
the difference divided by 2^j, hence have opposite next parities.
For a no-drop launch let a_j be the odd count through j steps.
All odd multiplication factors are at most (3+2^(−n))/2. Thus

    2^j ≤ (3+2^(−n))^a_j,     S_j := a_j−pj ≥ −1.

The latter follows from log(1+u)≤u and j≤n. This restriction applies
at every prefix, not just the endpoint.

**A centered walk estimate.** For independent Bernoulli(p) digits let
S_j be as above. For either S or −S, the chance of remaining above
or equal to −b for l steps is at most C(b+1)/sqrt(l) for b≥0.
Here is a proof. For b≥sqrt(l) it is immediate. Otherwise stop on
first exit from [−b,sqrt(l)) or at l. Write Z for the stopped position
and τ for the stopped time. Independence and centering give E Z=0 and
E Z²=p(1−p) E τ by summing the conditional increments for at most l
steps. Since −(b+1)≤Z≤sqrt(l)+1, multiplying the distances to these
two bounds gives E Z²≤(b+1)(sqrt(l)+1). The upper exit probability
is at most (b+1)/(sqrt(l)+b+1) by E Z=0. Survival requires an upper
exit or τ=l. Combine these bounds and use Pr(τ=l)≤E τ/l.

**Pay for both ends.** Split n≥6 positions into three consecutive
blocks of lengths comparable to n. Fix an attainable endpoint S_n=d≥−1.
The first block must stay above −1. In the last block read the increments
backward with reversed signs. All partial sums S_(n−j)−S_n must stay
above −(d+1). These two necessary events are independent because d is
fixed as a number, without conditioning the walk. Their joint probability
is at most C(d+2)/n. Given both outside blocks, the middle block has to
supply exactly one count. Its largest binomial atom is O(1/sqrt(n))
by the binomial ratio test and Stirling's formula at the mode. Hence
the probability of survival AND endpoint d is O((d+2)/n^(3/2)).

**Convert to a word count.** Each such word has probability
2^(−nh) (p/(1−p))^d. The attainable d values are spaced one apart.
Since p>1/2, summing (d+2)((1−p)/p)^d for d≥−1 costs a bounded factor.
This gives O(2^(nh)/n^(3/2)) words per shell. Sum geometrically over
shells up to X. Each endpoint x≤X has at least one such launch y≤x,
and one launch has just one endpoint. This proves the claim.

## What actually remains

The new Q has a simple first-drop interpretation. The least member of
a nonroot component survives by definition, so counting Q alone cannot
remove it. For an induction within Q one must link every q>1 in Q
to 1 or a smaller member of Q. An arbitrary smaller integer will not
automatically work. Conversely, such a link is sufficient since every
component meets Q. The fast decay above bounds the transport accounting
error, not the distance to the root. No novelty claim is made for the
counting estimate.
