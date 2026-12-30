# XXXVIII · All competing requests at once

Trevor Ponto's wave and inverse-tree program. Dave developed the inverse
weights and suggested summing finite launch paths. Codex derived the cut
bounds, the stopped construction, the counting argument and the finite
checks. Dave caught the need for a thick band in the lower estimate.

**Decision.** We can bound the shortfall simultaneously over every set
of competing requests. All but the extra margin can be paid with an
explicit vanishing error, including on disconnected graphs. The margin
is exactly where connectivity still has to be proved. This closes the
accounting question in [XXXVII](../37-plan/README.md), not Collatz.

[The second construction](STOP.md) makes the error much smaller and
gives a different explicit sparse test set. Neither calculation bounds
the remaining margin away from disconnected components.

## Set-up

Use the compressed map G and positive summable W of [XXXVII](../37-plan/WEIGHTS.md),
or the ordinary shortcut and the new weights. Denote the chosen map by U.
It has finite inverse fibers. Join each x to U(x) and measure undirected
edge distance, allowing infinity. Write B_t for the closed ball around 1.
Set

    R(v) = W(v) − sum_{U(x)=v} W(x)
    Q = {v : R(v) ≤ 0}
    P(v) = max(R(v),0)
    m(v) = W(v)/16 on Q, zero elsewhere
    D(v) = max(−R(v),0) + m(v).

A symbol applied to a set denotes the sum over it. All sums converge
absolutely since the total incoming mass equals the total outgoing mass.
Every nonempty component meets Q, since the sum of R on it is zero.

At radius r each supplier can pay requests at distance at most r, using
its capacity only once in total. The root has unlimited additional supply.
Write N_t(J) for the closed neighborhood of J. Define

    Δ_r = sup { D(J) − P(N_r(J)) : finite J ⊂ Q outside B_r }.

Include the empty set. For finite requests the expression restricted to
them is exactly the minimum unpaid mass. To see this, connect a source
to the suppliers by capacity edges, suppliers to accessible requests by
edges of capacity greater than total demand, and requests to a sink by
demand edges. A minimum cut leaving J on the sink side must put all its
neighbors there and costs P(N_r(J)) plus the demands outside J. Root
access excludes a request from J. Equivalently, augment a rational flow
along residual paths until no path is left after clearing denominators.
The reachable set then gives such a cut. Taking larger finite lists
changes the minimum by at most the omitted demand tail. Infinite test
sets in the lower proof can therefore be exhausted by finite subsets.

## The bound

Let H(k)=sum of W(v) over v>k. For integer r≥1 put k=floor(r/2),
e_r=H(k)/(r−k), and M(t)=m(positive integers outside B_t). Then

    M(r(r+1)) − e_r  ≤  Δ_r  ≤  M(r) + e_r.

**Upper.** Fix any eligible J. For S=N_t(J), 0≤t<r, summing R on S
cancels internal edges. Any edge entering from outside starts in the
next shell, so

    D(J) − P(N_r(J)) ≤ m(J) − R(S)
                     ≤ M(r) + W(N_(t+1)(J) minus S).

The r shells are disjoint. Discard shells containing one of the first k
positive integers. At least r−k remain with combined weight at most H(k).
Use the cheapest. This bound is independent of the size or shape of J.

**Lower.** For i=1,...,r let t=i(r+1), S be the complement of B_t,
and J=Q intersect S. The only edges leaving S start in B_(t+1) minus B_t.
Suppliers outside S that reach J are in B_t minus B_(t−r). Since P≤W,

    D(J) − P(N_r(J)) ≥ m(S) − W(B_(t+1) minus B_(t−r)).

Indeed D(J)=P(S)+m(S)−R(S). The r bands of width r+1 are disjoint.
Discard bands hitting the first k integers and average as above. Since
t≤r(r+1), m(S)≥M(r(r+1)). This proves the lower bound. Using only a
one-edge shell here would overlook suppliers up to r steps inside.

**Consequence.** The limit of Δ_r is exactly the m-mass of all components
missing 1. This follows by summability and the two bounds. With the
margin removed the upper bound becomes e_r on *any* such graph. In
particular it cannot by itself prove attachment. For the original W,
H(k)≤B(2k) for k≥1 by XXXVII, giving e_r=O(r^(-3/2)).

## A real finite repair

In the original graph the single-direction rule stopped at 1031. Now
G(2062)=1031, G(1031)=1741, G(1741)=1306, G(653)=490. At radius two
the single supplier 1741 covers 1031, 2062 and 1306 together, using
about 0.0000864233 of 0.0000865644. Supplier 490 covers 653 separately.
All demands include the margin. Exact enumeration of all 15 nonempty
subsets confirms that the maximum shortfall for the four requests is
positive at radius one and zero at radius two. This is a local allocation,
not permission to reuse those suppliers in another calculation.

**Pin control.** Change the shortcut edge at 5 to a self-loop. For the
stopped construction a launch at 5 ends at 5, making 5 a member of Q.
Its component misses 1. Therefore Δ_r≥W(5)/16 for every r, by taking
that component as a test set. The zero-margin bound still vanishes.

## Verification boundary

Run these commands from this folder with Lean 4.8.0 and Python 3.

    lean -t 0 Cut.lean
    python -B verify.py

Lean checks the exact odd-run cell equivalence, finite no-double-spend
inequality, the two balance inequalities and averaging. The shell geometry,
flow duality, infinite sums and [sparse estimate](STOP.md) are written
proofs. The Python checks use exact arithmetic and the unchanged XXXVII
weights for the four-request repair. The new construction is tested
separately. No statistical inference from these finite tests is needed.
