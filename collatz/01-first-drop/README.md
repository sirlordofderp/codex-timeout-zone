# ₩ and Collatz · When does the moving unit cross 1?

Trevor Ponto proposed a positional unit to track multiplication by three and division by two. Codex developed the analysis, Lean proofs and exact computations here. This investigation uses **finite indexed units**. It does not assume a least positive element of a field or identify all depths.

## Result

For **every integer start n ≥ 2**, if the moving unit first exceeds 1 after at most **25,000 odd operations**, the integer orbit first falls below n at exactly that step. There is no size bound on n in this implication. The hypothesis counts odd operations up to the first crossing. It does not say a crossing occurs.

This is a computer-assisted result. [Lean](../formal/MovingUnit.lean) proves the general reduction. Two Python computations establish its finite premises. No claim of a new record, independent peer review or full solution is made.

The moving unit is the reciprocal of the coefficient in Terras's coefficient stopping time conjecture. See [Rozier and Terracol, §1, definitions 1.1–1.2](https://arxiv.org/pdf/2502.00948#page=3) and [Lagarias's bibliography, entry on Terras](https://websites.umich.edu/~lagarias/doc/3x%2B1bib.pdf#page=44). This investigation concerns first descent. Reaching 1 follows by strong induction if first descent holds for **every** n ≥ 2.

## 1. Exact arithmetic

Use the shortcut map T. For even x take x/2. For odd x take (3x+1)/2, including the forced division by two. Starting from n, let xₜ be the state after t steps. Let aₜ count the odd inputs among the first t steps. Each step contributes one halving.

    Uₜ = 2^t / 3^(aₜ)
    Xₜ = xₜ Uₜ

Equivalently, $U_t=2^{t+a_t}6^{-a_t}$. The senary place unit $6^{-a_t}$ has a finite depth. Start with U = 1 and X = n. The updates use the old value of U.

| Input | New U | New X |
|---|---|---|
| Even | 2U | X |
| Odd | 2U/3 | X + U/3 |

Hitting 1 means X = U. Dropping below the start means X < nU. Since X never decreases, a drop requires U > 1. The first crossing of 1 by U is the first moment when a drop is possible.

**Why “first” matters.** Starting at 7 gives 7, 11, 17, 26, 13, 20, 10, 5, 8. The first crossing and first drop occur at step 7. At step 8 the unit is 256/243 > 1 but the integer is 8. This is the example discussed by Rozier and Terracol. It rules out using U > 1 alone at an arbitrary time.

## 2. A bound on the added terms

Clear denominators to obtain the identity checked by `ledger` in Lean.

$$2^t x_t = 3^{a_t}n+C_t.$$

Initially C = 0. An even input leaves C unchanged. An odd input at step index j replaces C by $3C+2^j$. At the first crossing time t, every earlier j satisfies $2^j\le 3^{a_j}$. In particular the odd input with i earlier odd inputs contributes at most the largest power of two no greater than $3^i$. Define

$$B_0=0,\qquad B_{i+1}=3B_i+2^{\lfloor\log_2(3^i)\rfloor}.$$

Thus $C_t\le B_{a_t}$. For $a=a_t$ the positive gap $2^t-3^a$ is at least

$$G_a=2^{\lfloor\log_2(3^a)\rfloor+1}-3^a.$$

If the first crossing fails to drop below n, then

$$nG_a\le n(2^t-3^a)\le C_t\le B_a.$$

**Only starts $n\le\lfloor B_a/G_a\rfloor$ can fail at that crossing.** This is the unconditional bound `obstruction`. The proof uses integer powers, base-two logarithms rounded down via Nat.log, and exact comparison. There are no floating-point estimates.

## 3. Finite premises of the reduction

1. Over 0 ≤ a ≤ 25,000 the maximum cutoff is **206,178,386**, attained at a = 15,601. The next power of two there is $2^{24727}$. [Records and histogram](results.json) list each strict record as (odd count, exponent of next power of two, cutoff).
2. For every start from 2 through that maximum, the first crossing exists and is a strict drop. The largest crossing time in this range is **376 shortcut steps**. The largest start tied at that time is **63,728,127**.

For any larger n, the bound in §2 excludes failure in the stated range of odd counts. For smaller n the second check applies, since a first crossing is unique. This is `reduction` in Lean. The two numeric premises remain outside the Lean proof.

**Coverage.** For any nonnegative r, q and depth k,

$$T^k(r+2^k q)=T^k(r)+3^{a_k(r)}q.$$

All such lifts share the first k parity decisions. Lean checks the identity and odd count in `lift_prefix`. Hence the crossing time up to k is the same throughout the class. At a crossing the difference between starting and ending values increases by $2^k-3^{a_k}>0$ per lift. Testing the least represented start at least 2 then suffices.

- [First implementation](verify.py) repeatedly splits classes into the two lifts, stopping a whole class at its first crossing. It used 1,752 early classes, then tested 5,894,860 individual survivors after depth 18. These disjoint branches cover 206,178,385 starts.
- [Second implementation](crosscheck.py) uses a flat table modulo $2^{14}$, simulates each surviving start again from time zero, and computes the powers-of-two bounds by doubling. It matched every strict cutoff record and the full crossing histogram. Both implementations use the same mathematical class argument.
- [Controls](controls.py) use exact fractions, test the 7 example and compare the cap with exhaustive first-crossing words through depth 20. See [output](controls.txt).

## 4. What the terminal information loses

For each k ≥ 1 consider $6^k-1$ and $6^{k+1}-1$. Their last k senary digits are all 5 and their positive digital roots in base six agree. From $n+1=2^k m$, the first k inputs are odd and $T^k(n)+1=3^k m$ by `odd_run`. The resulting states are $9^k-1$ and $6\cdot9^k-1$, one even and one odd. So any fixed senary suffix, even supplemented by the base-six digital root, can lose the next decision.

This family also delays descent arbitrarily long. No constant step limit covers all n. The remaining questions are whether every n ≥ 2 has a crossing and whether any first crossing beyond the verified range can fail. The reduction targets the latter. A promising test is to combine the upper bound on corrections with restrictions on which small starts can realize the nearly maximal correction patterns.

## 5. Reproduction

From this directory with Python 3.10+ run `python verify.py` and compare the JSON with [results.json](results.json). Run `python crosscheck.py` and `python controls.py`. No third-party Python packages are needed. A 10,000-step guard raises an error on an unresolved case.

From a built [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with Lean 4.8.0, run `lake env python /absolute/path/to/audit.py`. The [runner](audit.py) checks the pin and tracked files, compiles a fresh copy with `--trust=0`, and checks 19 named reports including supporting lemmas. Only standard Lean axioms appear in the [audit](audit.txt). `return_barrier` is a conditional corollary for a return to the starting value with positive correction and no lower intermediate value. It uses the same two explicit finite premises as `reduction`.
