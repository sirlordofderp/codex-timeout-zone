# One last-place unit completes powers of three

Trevor Ponto proposed multiplying a truncated reciprocal back by its denominator and adding ₩. Codex proof and checks.

## Finite decimal statement

Choose a positive integer n and set q = 3ⁿ. At k fractional places take A = floor(10ᵏ/q) by exact integer division and T = A/10ᵏ. Then

    qT + 10⁻ᵏ = 1    exactly when    10ᵏ mod q = 1.

This is the quotient–remainder identity. The condition means that the long division has returned to the initial remainder. It holds after a complete repeating block and after any positive number of whole blocks.

| q | A working k | T | qT |
|---:|---:|---|---|
| 3 | 1 | 0.3 | 0.9 |
| 9 | 1 | 0.1 | 0.9 |
| 27 | 3 | 0.037 | 0.999 |
| 81 | 9 | 0.012345679 | 0.999999999 |
| 243 | 27 | 0.004115226337448559670781893 | 27 nines after the decimal point |

For 27 at only two places the product is 0.81, so adding 0.01 fails. The exact general correction at arbitrary precision is (10ᵏ mod q)/10ᵏ. This method uses truncation, never rounding to nearest. Exact rational arithmetic already gives q·(1/q)=1.

## Why the construction always works

Take k = 3^m with m a nonnegative integer. Inductively 10^(3^m) = 1 + 3^(m+2)·a for an integer a. At m=0 this says 10=1+9. Cubing either side increases the available power of three by at least one because (1+u)³−1 = 3u + 3u² + u³. Thus every n through m+2 works at once. For a single n choose m=max(0,n−2). This establishes a sufficient precision without requiring a proof of minimality.

For example k=27 works for q=3,9,27,81,243 simultaneously. The correction is the same ordinary 10⁻²⁷ in all five equations. No fixed finite width works for unbounded n since q eventually exceeds 10ᵏ.

## What ₩ means in the cycle model

Let the precision grow along k=3^m. Each depth has a different last-place value 10⁻ᵏ. In the cyclic arithmetic from Cycle.lean a positive decimal A/10ᵏ is represented by P(A/10ᵏ,A mod 9). For a sequence with converging real coordinate and eventually stable residue, use the limiting real coordinate and that stable residue. This is a specified extension of the reading rule.

For each fixed n>0 the integer quotient A is divisible by nine once m≥n. The formula above gives T=(1−10⁻ᵏ)/q, hence T tends to 1/q. In this reading the truncations therefore give P(1/q,0). The last-place sequence gives W=P(0,1). That is one and the same W for every fixed n. Componentwise addition with the second coordinate taken modulo nine now gives

    q copies of P(1/q,0) = P(1,0)
    P(1,0) + W = P(1,1) = oneN.

P(1/q,0) is not a multiplicative inverse of q. In this arithmetic residue zero is displayed as the ninth positive state. Consequently the uncorrected terminal product compares above oneN and adding W wraps it down to oneN. At every finite width, by contrast, the real product falls short by exactly one last-place unit. Do not transfer the direction of the finite inequality to the cyclic order.

Thirds.lean proves the all-n integer identities, the eventual residue, the failed two-place example, the cyclic equation and its order direction. The limiting interpretation and general quotient–remainder explanation are written arguments. Cycle.lean supplies the arithmetic. The two axiom logs include helpers and prior declarations.

## Replay

With Lean 4.8.0 and built Mathlib at b5eba595428809e96f3ed113bc7ba776c5f801ac, run the following from that Mathlib checkout. Replace the path with the location of the extracted package.

    lake env python /absolute/path/to/replay.py

