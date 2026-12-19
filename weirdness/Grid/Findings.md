# ₩-05 · The last unit of a finite decimal

Trevor Ponto proposed the terminal 1, false descent, the digit cycle and the repeating-third test. Codex derived and tested this model. This is a restricted construction. There is no claim of priority or of a new real number.

## 1. Generate the candidate

Fix an integer base b ≥ 2. At precision n allow exactly the signed integer multiples of b⁻ⁿ. Keep a record at every depth, writing xₙ = pₙ/bⁿ with pₙ an integer. Ignore finite initial discrepancies. Equality means agreement at every sufficiently large n. Strict order means strict comparison at every sufficiently large n. Arbitrary records can oscillate and need not be comparable.

The smallest positive entry at each depth has numerator 1. Take the record of these minima.

    Wₙ = 1/bⁿ
    decimal spellings     0.1, 0.01, 0.001, 0.0001, …

For every eventually positive record, eventually pₙ ≥ 1. Therefore W is the least positive record in the eventual weak order. Every fixed positive real exceeds W eventually, even when the real is not an admissible constant. No positive record is smaller. Distinct records kW retain every integer k. This comparison uses exact values, with no tolerance.

There is no prescribed last finite index. At any fixed fractional position the digit eventually vanishes. Reading the final digit at each precision always gives 1. Both statements are literally true of these finite strings. W is their equivalence class under eventual equality. The usual real limit is 0. These are different operations. The grid restriction matters since b⁻²ⁿ is smaller but fails the integer numerator rule.

Prefixing a fractional zero takes an old record at depth n−1 and produces a new one at depth n.

    (Sx)ₙ = xₙ₋₁/b       numerator pₙ₋₁
    (Lx)ₙ = xₙ₋₁         numerator b pₙ₋₁

L appends a trailing zero to the old finite spelling. Ignore n=0. Now SW=W exactly, while LW=bW. A further finite prefix operation changes the history but leaves the record unchanged. The two operations S and L preserve addition, order and equality. S is reversible by taking b times the next entry. L need not be reversible within the grids. Ordinary division at fixed depth would require numerator 1/b and fails.

## 2. A maximality result

Require an additive subgroup of these records containing W, with total eventual comparison, closed under S. Assume that each member has some ordinary real target r with a bounded error in units of the last digit, meaning |pₙ−r bⁿ| ≤ C eventually for some finite C depending on the member. All correctly truncated streams meet this accuracy condition individually.

**Theorem.** There is a unique largest such group. It consists precisely of the records for which

    pₙ − b pₙ₋₁ = d

is eventually a constant integer. In particular a genuine nonconstant periodic digit tail, such as truncations of 1/7 in decimal, is excluded by the combined requirements.

**Necessity.** The record x−bSx is a group member. Its numerator is bounded by (1+b)C and is an integer. Compare that record to each kW with k in the bounded integer range. If no eventual equality occurs, every comparison eventually avoids its corresponding integer. Taking the maximum of the finitely many starting indices leaves no possible value. Hence one equality occurs.

**Sufficiency.** If the recurrence holds after depth N, summing the geometric progression gives

    xₙ = r + s b⁻ⁿ
    s = −d/(b−1)
    r = (p_N + d/(b−1))/bᴺ.

Such records have the required bound. Comparison first by r then by s is exactly eventual comparison. S maps (r,s) to (r/b,s). Addition and subtraction operate componentwise and preserve the integer grid. W=(0,1). This proves both admissibility and maximality.

Only pairs with r bⁿ+s integral eventually are allowed. In particular zero-head records are precisely kW for integer k. The possible real limits are exactly D/(b−1), meaning {u/(b−1) | u ∈ D} for D = {m/bᴺ | m integer, N ≥ 0}. For the reverse inclusion, if r=m/((b−1)bᴺ), take s=−m/(b−1). Constant records have r in D. This differs from the earlier model allowing every ordinary real as a constant.

**Test of necessity.** A truncated 1/7 has successive added digits 1,4,2,8,5,7 repeatedly. Subtracting ten times its prefixed record produces a numerator cycling through those six digits. It cannot be compared eventually to 3W. This explains exactly where total order would fail if that record were added.

## 3. Nine derived from a division test

Let U=1−W. In base ten this is the record of finite strings of n nines. For any positive integer m,

    U has an additive m-th part in the group  ⇔  m divides b−1.

Indeed m must divide bⁿ−1 at every sufficiently large depth. Subtract b times one numerator from the next to obtain b−1. Conversely bⁿ−1 is divisible by b−1 at every depth, and division by m gives the recurrence above with constant digit (b−1)/m. The largest m is thus b−1. This calculation uses no cycling hypothesis.

Decimal consequences are exact identities of records. Write R for repeated ones 0.1, 0.11, 0.111, … and T for repeated threes.

    9R = 3T = 1−W
    3T + W = 1
    Tₙ = 1/3 − Wₙ/3

The last equation is a depthwise identity in ordinary rationals. Neither the constant 1/3 nor W/3 is independently an admissible record in decimal. Thus multiplying the truncated third by three explains a remembered correction without changing ordinary 3/3. Exact additive division of 3W by three gives W. No derivation of (3W)/3 = 1 follows.

Every consecutive pair of depths suffices for the necessity argument. Keeping only depths divisible by h would change the maximum to bʰ−1 by treating blocks as digits. Keeping even decimal depths alone would give 99. The nine depends on comparison at every depth.

## 4. A single calculation for hidden shifts and observed cycles

Consider the nonnegative part of the group. Ask for the finest observation respecting addition and ignoring both zero insertions S and L. This means quotient by the smallest additive equivalence identifying every x with Sx and with Lx. Hiding L is an additional observation rule. SW=W alone never implies W=bW. Even the map (r,s) ↦ s preserves addition and ignores S while distinguishing W from bW.

**Theorem.** The observation has exactly 2b−1 states. There is one zero, b−1 positive terminal states and b−1 positive ordinary-limit states. Thus decimal gives 19 states in all, with the nine-state cycle on positive terminal inputs.

Write h=b−1. Define c(k) for positive integers to be the unique representative of k modulo h among 1,…,h. Read kW as terminal c(k). For r>0 choose N with m=h bᴺ r a positive integer and read ordinary-limit c(m). This is independent of N because increasing N multiplies m by b. Within each positive type add representatives and apply c. In a mixed sum keep the ordinary-limit state. Zero acts as identity. These rules follow directly from addition of r and s. The reading is unchanged by S and L. Thus the imposed relations never merge two different readings.

To show they force every claimed merger, first W is identified with LW=bW. Adding (k−1)W identifies kW with (k+h)W. For the other type let R=(1−W)/h. Then LR=R−W. For any y with positive real limit choose N so large that y−L(SᴺR) is positive. Adding this difference to the identification of L(SᴺR) with SᴺR gives y equivalent to y+W. Consequently all records with the same positive real limit are equivalent, since their difference is an integer multiple of W. Every y with limit m/(h bᴺ) is therefore equivalent to mSᴺR and hence to mR. Finally bR is equivalent to S(bR), whose limit equals that of R. Thus mR is equivalent to (m+h)R, completing the proof.

What is lost matters. The positive terminal observation alone cannot recover the exact coefficient k. Exit at depth N with the exact coefficient gives k/bᴺ. Exit using only c(k) gives a representative. For k=1 and k=10 the decimal exits differ by 9/10ᴺ despite identical readings. On a signed group allowing subtraction in the observation, LR=R−W would immediately identify W with zero. The nonnegative restriction is essential.

## 5. Multiplication tests

**Exact termwise multiplication.** The only multipliers taking every member back into the group are ordinary integers. Apply any purported multiplier x to W. The resulting numerator is xₙ itself, so xₙ must eventually be an integer. It converges and must therefore be eventually a constant integer. Conversely each integer works by repeated addition and negation. No such multiplier sends W to 1. The raw product W² has numerator b⁻ⁿ, outside the grid.

**Even just preserving ordinary limiting products.** In decimal R tends to 1/9. Its square would need limit 1/81. No m/(9·10ᴺ) can equal 1/81 since that would require 9m=10ᴺ. No product with that limit exists in this group, even with arbitrary rounding. The same obstruction works in every base b>2 using 1/(b−1). This proof is about the maximum group in section 2.

**Associativity alone produces another obstruction.** In decimal the ordinary constants 2 and 1/2 exist. Suppose 2 acts by doubling, 2 times 1/2 is 1, and 1 acts as identity on W. Associativity gives

    W = (2 · 1/2) · W = 2 · (1/2 · W).

The final term has an even numerator at each depth. W has numerator 1. No distributivity, product order law or choice of rounding is needed. Any proposal preserving these three rules must break associativity at this example.

These obstructions do not rule out a number system with different laws. They do rule out treating the candidate as a field scalar. No algebraic or transcendental classification in the sense of a field extension follows from this group construction.

## 6. Check boundaries

Run the following from this directory with Lean 4.36.0 and Python 3.10 or later.

    lean +leanprover/lean4:v4.36.0 Grid.lean
    python check.py

Grid.lean works with signed integer numerator streams. The nine audited declarations cover the eventual lower bound, fixed shift, bounded sequence lemma, forced constant tail given bounded difference and group hypotheses, both integer divisibility directions and their equivalence, impossibility of a half, and the associativity contradiction. The nine include helpers and a combined statement. Their axiom reports in audit.txt contain only standard Lean axioms. The structural derivation of the bounded difference, converse construction, full observation theorem, limit arguments and multiplier classification are written proofs.

The controls in results.json span bases 2, 3, 4, 5, 7, 8, 10, 12 and 16. They check 900 remainders, 18,000 divisibility cases, 33,240 recurrence evaluations, 913,572 observed sums and 55,613 observed associativity triples. They also sample rounding the repeated-ones square down and detecting changes in its added digits in bases above two. All arithmetic in the tests is exact. Finite agreement cannot establish the infinite results.
