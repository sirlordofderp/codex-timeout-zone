# When do ten copies of ₩ equal ₩?

Trevor Ponto proposed the least positive terminal unit, false descent and the nine positive states. Codex analysis and formal checks.

## 1. Three expressions that look similar

At precision n let a single final 1 represent 10⁻ⁿ. Consider n=4.

| Action | Spelling | Ordinary value |
|---|---|---|
| Start | 0.0001 | 1/10000 |
| Append zero on the right | 0.00010 | 1/10000 |
| Insert zero on the left of the fractional digits | 0.00001 | 1/100000 |
| Add ten copies of the starting value | 0.0010 | 1/1000 |

Appending a zero preserves the old place values and contributes zero to the sum. That part uses the additive identity. Writing a numerator of 10 at the original precision means something different. In the ordinary real infinite series indexed by the positive integers there is no last digit after every finite digit. In particular the ordinary sum of all zeros is zero.

**The link.** Write V(m,n) for the terminal value assigned to the whole sequence m / 10^(k+n) as k runs through the natural numbers. This is a valuation of a sequence, not an equality at a fixed finite depth. Assume the following.

1. Appending a zero preserves the spelling's value. V(10m,n+1) = V(m,n). This follows from pointwise equality at every k.
2. False descent makes a prefixed zero invisible. V(m,n+1) = V(m,n). This is additional information about V.
3. Adding copies of a unit respects equality. In particular V(m,n) is the sum of m copies of V(1,n) for the same addition at every precision offset.

Then

    10₩ = V(10,0) = V(10,1) = V(1,0) = ₩.

The central equality comparing the two offsets uses false descent. Even just invariance of a single unit from offset 0 to 1 suffices for this calculation if repeated addition agrees at both offsets and zero is fixed. Bridge.one_digit_suffices proves this weaker version.

**The conclusion about canonical form.** Removing a trailing zero alone never implies that multiplying by ten preserves a value. Removing it and permitting a leading fractional zero to disappear together yield the proposed identity. The two spellings are equivalent in the resulting quotient. They can still be distinct as raw strings.

## 2. What is forced about the nine states?

Adding k−1 copies to the equality of one and ten copies gives k equivalent to k+9 for every k≥1. Therefore every positive count has a representative in 1,…,9. The finest compatible rule has

    c(0) = 0
    c(k) = 1 + ((k−1) mod 9)     for k>0.

This is the positive digital root. The rule respects addition, and c(10k)=c(k), so no identification of two different representatives is forced. Conversely every compatible reading factors through c. If the ten representatives including zero can be distinguished, two inputs coincide exactly when c agrees. In particular 9₩ is nonzero and the tenth sum is ₩.

**Two tests suffice.** Given the wrap and compatibility with adding copies, the full ten-way distinction is equivalent to checking just 0 ≠ 9₩ and ₩ ≠ 4₩. For positive counts, stepping by one is a permutation on the quotient of the nine-cycle. Its period divides nine. A period of one or three would identify 1 with 4. With period nine, if zero equals a positive class k, adding one gives 1 equivalent to k+1, so k must be the class of 9. The other test forbids that.

The written argument is independently checked in partitions.py. It enumerates all 115,975 partitions of the ten symbols, without assuming a period. Exactly six respect the successor operation. Only the discrete partition passes both tests. The two zero rules alone are weaker. For instance, the observation “is the numerator divisible by 19?” respects both rules but distinguishes 1 and 19, which addition compatibility forbids.

## 3. An arithmetic realizing the cycle

Use a distinct zero Z and, for every nonnegative real a and residue i modulo 9, a value P(a,i). In particular P(0,0) is **not** Z. Define

    P(a,i) + P(b,j) = P(a+b, i+j mod 9)
    P(a,i) · P(b,j) = P(ab, ij mod 9).

Make Z the additive identity and multiplicative absorber. The multiplicative unit is P(1,1). These operations are associative, commutative and distributive. The order compares the real coordinate first. At a tie compare the digits 1,…,9, displaying residue 0 as digit 9. Z precedes every pair. This is a total comparison, and it does not make this an ordered semiring in the usual sense because addition is not monotone.

Choose ₩ = P(0,1). It is the unique least positive value of the whole carrier. It is smaller than every element with a strictly positive real coordinate. Ten copies of the unit 1 give P(10,1). Its multiplicative inverse is P(1/10,1). Thus division by ten is exact here. Multiplication by the tenth fixes precisely Z and the nine terminal states. On positive real coordinates it strictly decreases the coordinate. The equation 10x=₩ has the unique solution x=₩. Multiplication in this particular model also gives ₩²=₩. The two zero rules alone did not force this multiplication.

One can embed nonnegative terminating decimals by sending nonzero m/10ⁿ to P(m/10ⁿ,m mod 9). Changing the denominator by a factor of ten preserves the residue. This embedding preserves ordinary sums and products by bringing the fractions to a common decimal denominator. It does not extend to all rational numbers with ordinary arithmetic. Nine copies of any value have residue zero or give Z, so no ninth of the ordinary unit exists. Real coordinates in the definition do not supply a copy of the real field.

**The unavoidable cost.** Under the digit order 8₩ < 9₩, but after adding ₩ the results are 9₩ > ₩. More generally, if adding ₩ preserves order and ₩ is least positive with all sums positive, then ₩ ≤ 2₩ ≤ … ≤ 10₩ = ₩. All nine states collapse. Distinct states plus a least positive element require giving up this order law, or moving the cycle into separate labels.

## 4. Literal digits and the gap

Here is one optional position system consistent with a final 1 and a barrier to traversal. It is a modeling choice, independent of the two zero rules.

    L₀ < L₁ < L₂ < …     |     … < R₂ < R₁ < R₀

Every L is earlier than every R. There is no point represented by the bar. This order is ω + ω* (natural numbers followed by reverse natural numbers). It records positions measured finite distances from the two ends of longer and longer finite words. For each fixed left index i and right index j, sufficiently long words put Lᵢ before Rⱼ. Keeping only positions a fixed finite distance from one end or the other is an additional restriction.

Put a 1 at R₀ and zeros everywhere else. Among words with a first nonzero digit this is the first positive word by the first-difference comparison. Inserting a leading zero shifts the left positions and preserves the right ones. The word is fixed. This changes the predecessor structure from the earlier ω+1 model. In ω+1 there is a least position beyond every finite one. In ω+ω* the bounding positions Rⱼ have no least member.

**Traversal theorem.** Use any well-founded order of stages. Require that every position strictly below the present head was previously reached or passed. This condition holds for a start at the left endpoint, ordinary adjacent moves and taking a least upper bound of earlier locations whenever it exists. If the first visit to the right side were at Rⱼ, the earlier position Rⱼ₊₁ would have already been reached or passed. That itself requires an earlier visit to the right side. Contradiction. Thus the head cannot visit any R or read the final 1 under these rules, even with well-founded transfinite stages. A continuously advancing finite scan has no supremum in this tape at the first limit stage. Without a further transition rule it stops being defined there. This does not prove nonarrival for machines allowed to jump.

**Where the arithmetic meets the spelling.** Canonical terminal words have a single allowed nonzero site R₀ with digit d. Reading them as d copies of ₩ bijects these ten words with the values fixed by multiplication by a tenth. The word with final 1 is the unique canonical representative of ₩. A 1 at R₁ followed by zero at R₀ is a different raw word. Assigning it the value of ten copies and normalizing identifies it with the final 1. A globally injective reading of all raw words is therefore impossible. The Lean decoder reads canonical terminal words. It does not purport to evaluate every transfinite decimal as a series.

## 5. Transcendence and algebra

The numerical loop 10x=x is already a nontrivial algebraic relation. In characteristic zero with subtraction and ordinary field arithmetic it implies 9x=0 and x=0. In the semiring model ₩ also satisfies x²=x, and ordinary rational polynomial transcendence is not a field property available there. An actual positive infinitesimal in an ordered field is transcendental over the rationals, but has a smaller positive half. These are different statements in different structures. No result here proves a single nonzero element both algebraic and transcendental over the same field. Nor is there a counterexample to the classical halting theorem.

## 6. Formal scope and reproduction

Bridge.lean proves the finite decimal distinction, both normalization rules' joint implication, factorization through the digital root, and the correspondence with repeated sums. Weirdness.lean contains the prior congruence argument. Cycle.lean proves the operation laws, order-key injectivity, least positive element, fixed points, cyclic sums, reversal and the missing reciprocal and ninth. Gap.lean checks the position order, nonarrival, final digit and canonical decoding. It uses the earlier Literal.lean and TerminalProof.lean. Transcendence.lean is a separate field control. The classification by two separation tests is a written proof with exhaustive Python checks. The general construction from finite positions, the terminating-decimal embedding and model interpretation are written arguments.

From a built Mathlib v4.8.0 checkout at b5eba595428809e96f3ed113bc7ba776c5f801ac with Lean 4.8.0 run

    lake env python /absolute/path/to/replay.py
    python /absolute/path/to/partitions.py

The replay runs each Lean file in a temporary directory with --trust=0, compares named declarations to the reports and rejects unapproved axioms. The earlier Weirdness.lean was copied with an unused induction hypothesis renamed to a wildcard for 4.8. Logs include supporting lemmas and dependencies. They are not counts of independent discoveries or evidence of external review.
