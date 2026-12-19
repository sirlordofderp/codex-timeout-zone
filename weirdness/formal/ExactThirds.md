# Exact thirds without a chosen decimal depth

Trevor Ponto proposed a common terminal correction for powers of three. Codex derived this uniqueness test inside the existing Cycle.N arithmetic.

## Start with an unknown correction

Choose a value e and a sequence X₀, X₁, X₂, … satisfying

    e / 10 = e
    X₀ + e = 1
    3 Xₙ₊₁ = Xₙ   for every n ≥ 0.

Here division by ten is multiplication by the existing inverse of ten. Three copies means repeated addition. No floor, rounding, decimal sequence, chosen precision or limit occurs in these conditions. The problem statement does not prescribe e or the residues of Xₙ.

**Theorem.** In Cycle.N this system has exactly one solution. The correction is ₩ and Xₙ is P(3⁻ⁿ,0). In particular

    (3ⁿ copies of Xₙ) + ₩ = 1   for all n ≥ 0.

These Xₙ are exact shares of X₀. They are not multiplicative inverses of 3ⁿ for n positive.

## Explanation

A nonzero value P(r,j) carries a nonnegative real coordinate r and a residue j modulo nine. The external zero is separate. On pairs, addition and multiplication are componentwise. The unit is P(1,1). The cyclic digits 1 through 9 are P(0,1) through P(0,0), in that order. In particular ₩ = P(0,1). This arithmetic already incorporates the nine-state rule.

A fixed point of division by ten is either external zero or has real coordinate zero. To complete 1 the real coordinate of X₀ must therefore be 1. After one split its residue is three times the residue of X₁, so it can be 0, 3 or 6. The complementary residues for e are 1, 7 and 4. All three work at that depth.

After two splits X₀ is nine copies of X₂. Nine times any residue is zero modulo nine. The only possible correction is now P(0,1), since external zero leaves the residue unchanged. The base X₀ is P(1,0).

The same two-step argument applies at every level of an infinite chain. Every Xₙ must have residue zero. On values with residue zero and on external zero, tripling is injective. Thus the base forces all subsequent shares. Direct substitution verifies existence. When there are only two splits, the correction and base are determined but the last shares need not be unique.

## Scope and cost

In ordinary rational arithmetic 3ⁿ·(1/3ⁿ) = 1 exactly. Truncation discards a remainder, and its size can be calculated precisely. This theorem changes the number system and what is split. The recovered X₀ is different from the multiplicative unit, even though both have ordinary coordinate 1. In the cycle order X₀ compares above the unit. Adding ₩ wraps it down to 1. The correction is therefore not an ordinary small positive shortfall.

The proof selects ₩ among fixed candidates within a given arithmetic. It does not derive the nine-state arithmetic from real analysis, establish a new real constant, or remove the cost of printing infinitely many decimal digits.

## Reproduce

Use Lean 4.8.0 and the built Mathlib checkout at b5eba595428809e96f3ed113bc7ba776c5f801ac. From that checkout run lake env python /absolute/path/to/replay.py. The script uses clean temporary copies and --trust=0. ExactThirds.lean contains the new statements, especially one_step_options, two_splits_suffice, unique_solution, multiply_back and corrected. Cycle.lean supplies the underlying arithmetic. Logs include helpers and earlier declarations.

