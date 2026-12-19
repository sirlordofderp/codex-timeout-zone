# What ₩ measures

Trevor Ponto proposed the minimum and false descent requirements. Codex analysis of the ₩-02 arithmetic, December 18, 2026. Written proofs plus finite regression checks. No claim of priority.

## 1. The whole two-component arithmetic has an ordinary real model

Write the earlier normal form as (r,b), with r a finite nonnegative real and b either 0 or 1. The order compares r first, then b. Associate to it the set

- R(r,0) = [r,∞)
- R(r,1) = (r,∞).

Order these nonempty upper rays by reverse inclusion. Use all pairwise sums for addition and all pairwise products for multiplication. Read a ray as a lower bound on a possible quantity. A smaller set makes a stronger guarantee.

**Representation theorem.** This correspondence is an order and semiring isomorphism from the ₩-02 normal forms onto the nonempty upper subsets of the nonnegative reals. It concerns the generated arithmetic, excluding extra digit labels and arbitrary hyperreal cuts.

**Proof.** Every nonempty upper set has a finite infimum r. Every point greater than r is in the set by upward closure. Membership of r supplies the unique remaining bit. Reverse inclusion agrees exactly with the stated order.

Sums and products are upper sets. Increase one summand to realize any larger sum. For a product with a positive factor hold that factor fixed and increase the other. If both factors are zero, both sets are the entire nonnegative half-line and all products are available. Approaching both endpoints from above proves the infima are r+s and rs. A sum reaches its endpoint exactly when both endpoints are included. For positive r and s the same holds for products. At rs = 0 a product reaches zero exactly when at least one set contains zero. Hence the two open-endpoint bits for inputs (r,b) and (s,c) are

- addition — b OR c
- multiplication — (r>0 AND c) OR (s>0 AND b) OR (b AND c).

These are precisely the prior laws. The identities are [0,∞) and [1,∞). Distributivity also follows directly. For a·b + a′·c take m = min(a,a′) in the common factor set. The sum is at least m·(b+c), hence in the upper product set. The converse uses the same multiplier twice. ∎

**The decimal test.** Under reverse inclusion, the greatest lower bound of [10⁻ⁿ,∞) for positive integers n is their union, exactly (0,∞). This is ₩. It is the least element strictly above [0,∞), since every other nonempty upper set except [0,∞) excludes zero. Every individual positive real gets smaller when divided by ten. The set of all their quotients is again precisely (0,∞), since any y>0 comes from 10y. This explains false descent without a rounding threshold. The infimum in the ordinary real line remains zero.

**Consequences.** ₩+₩ = ₩² = ₩. Additive cancellation would force ₩ = 0. Any additive map into a group sends ₩ to zero, so adjoining ordinary additive inverses while preserving this addition loses the distinction. The embedded nonnegative integers keep their ordinary sums and products. In any ordered field a proposed least positive w fails because 0 < w/2 < w. Even a strictly order-preserving multiplication by positive elements would imply w² < w for 0 < w < 1. The semiring does not satisfy that requirement. The construction gives no change to integer arithmetic, no new ordinary real decimal place and no argument about the continuum hypothesis. The two copies of each real endpoint still have continuum cardinality.

## 2. When the one-bit calculation is exact

Suppose X is a nonempty set of feasible simultaneous measurements in [0,∞)ᵈ for finite d. For each coordinate i keep only its infimum aᵢ and an open bit indicating that no feasible point attains aᵢ. Write a for this vector of lower endpoints and J for the indices whose infima are attained individually.

Evaluate expressions made with nonnegative finite constants, variables, addition and multiplication using the two laws above. Constants have bit zero. The desired answer is the infimum of the expression over X and whether it is unattained. This summary does not assert that every larger output is possible.

**Exactness criterion.** The calculation gives both answers correctly for every such expression, including repeated variables, if and only if both conditions hold.

1. Feasible points approach a arbitrarily closely in every coordinate at once, that is, a belongs to the closure of X.
2. Some one point of X attains aᵢ for every i in J simultaneously.

**Necessity.** Test the sum of all coordinates. Its predicted infimum is the sum of aᵢ. If the true infimum agrees, points with total excess below any ε>0 have each coordinate excess below ε. Now test the sum over J. Its predicted endpoint is included. Attaining it forces each term to attain its own minimum, since all excesses are nonnegative. The empty sum is zero.

**Sufficiency.** The numerical result for f is f(a). Monotonicity makes it a lower bound and continuity with condition 1 makes it sharp. Choose a witness p from condition 2. Inductively, every included endpoint is attained at p and every excluded endpoint is missed throughout X. This holds for leaves. A sum reaches its bound only if both summands do. A product with positive lower bound requires both minima. A product with zero lower bound requires one zero factor, and any factor able to reach zero does so at p by induction. These are exactly the bit rules above. ∎

Thus just two linear expressions suffice to characterize correctness for the entire expression class. The criterion does not give a cheap way to test feasibility for arbitrary X. Independent interval inputs satisfy both conditions. For a finite X the test reduces to whether the coordinatewise minimum belongs to X.

| Feasible measurements | What fails |
|---|---|
| (t,1+t) and (1+t,t) for t>0 | Neither coordinate attains zero. Condition 2 is vacuous. The predicted infimum of x+y is zero but the true infimum is 1. |
| (0,1), (1,0) and all (t,t) for t>0 | The origin is approached. Both individual zeros are attained. Their sum never reaches zero. Only condition 2 fails. |
| All (t,t) for t>0 | Both conditions hold despite perfect dependence. The rules correctly certify x²>0 with no positive uniform lower bound. |

**Concrete use.** If x>0 is the only input guarantee, 1+x² is strictly greater than 1, even though values approach 1. If x≥0 replaces it, 1 becomes possible. A numeric infimum alone cannot distinguish these cases. At least two states at the same endpoint are necessary, and this bit suffices under the theorem. This can answer whether a threshold is attainable without carrying a symbolic positive margin. No speed advantage over standard interval methods has been demonstrated.

## 3. Evidence and prior work

Open and closed endpoint arithmetic already exists. See [ubounds, definition 5.7.1](https://www.uiam.sk/assets/fileAccess.php?id=1865&type=1#page=119) and [strict bounds in timed systems](https://uppaal.org/texts/bl-report96.pdf#page=40). [Dinis and van den Berg on external numbers](https://logicandanalysis.org/index.php/jla/article/download/308/124) give a different nonstandard setting with additive magnitudes. A symmetric uncertainty group and a one-sided strict lower bound have different meanings. The exact ray correspondence above is the strongest reason to be cautious about novelty. The two-test criterion is a candidate for further literature review in interval analysis and optimization.

Run **python check.py** with assertions enabled. It enumerates every nonempty subset of {0,1,2}² and every expression of depth at most two on x, y, 0, 1, 2 using + and ×. The oracle directly evaluates each expression at every feasible point. See results.txt. Finite supports never have open infima. The separate 384 rational checks sample open and closed inputs, and the infinite cases rest on the written arguments. Endpoint.lean checks the Boolean product cases, propagation of gap flags through arbitrary expressions, and the shared witness argument given a pointwise least gap pattern. The numerical interpretation, ray isomorphism, closure argument and full criterion remain written proofs. Run lean +leanprover/lean4:v4.36.0 Endpoint.lean. The three axiom reports in lean.txt use at most propext. See Repositories.md for the search boundaries.


