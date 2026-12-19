# Can the last digit be proved to be 1?

Trevor Ponto proposed the terminal 1 and false descent requirements. Codex supplied the mathematical analysis and Lean checks. This audit separates three mathematical structures. Results proved in one cannot be substituted into another without a map that preserves the relevant operations.

## Verdict

There is an exact theorem about the string 0.000…01 **when the position immediately after all finite positions is admitted**. There is also a precise obstruction to achieving all the proposed properties simultaneously. A positive least element and conventional field transcendence cannot coexist in one ordered field.

| Interpretation | Does it keep the terminal 1 distinct from 2? | Is there a least positive element? | Meaning of a decimal shift |
|---|---|---|---|
| Ordinary real decimal | No last position | No | Division by ten |
| Earlier limit and positivity model | No | Yes | Division by ten fixes the extra value |
| Decimal positions of order type ω+1 with the ordered group below | Yes | Yes | An additive map, different from division by ten |
| An ordered field admitting positive infinitesimals | Depends on the chosen representation | No | Division by ten strictly decreases any positive element |

The field statement concerns ordinary algebraic transcendence. No field containing a positive number w can make w its least positive number and keep its ordered field laws.

## 1. Correction to the previous claim

The previous proof is preserved in TerminalProof.lean. Its result called terminal_digit bounds a real number by the weights of earlier places. It does not recover a last digit. The semantic value of a sequence there is its limit together with eventual positivity.

Let dₙ = 10⁻ⁿ. Both dₙ and 2dₙ have value (0,true). Their interleaving has that value as well. The alternating sequence has no stable last nonzero digit. No function on those semantic values can return terminal 1 for d and terminal 2 for 2d. The earlier theorem about a minimum remains valid within its model. Identifying the model's value uniquely with the literal final 1 would be an error.

Lean checks this with Literal.collapse, no_decoder and alternating. The stronger result Won.forced already implies that every allowed even/odd-invariant observation must merge these examples.

## 2. The position theorem

Let I be any linearly ordered set of fractional positions. Allow all functions from I to digits 0 through 9, ordered by the first differing digit when it exists. A word is positive when a first nonzero position exists. Here “first positive” means positive and equal to or earlier than every positive word. This formulation also covers index orders where some word pairs lack a first difference.

**Theorem.** A first positive word exists exactly when I has a last position. That word is zero everywhere except for the digit 1 at the last position.

If x is first positive and its first nonzero position is i, any later position j would support a strictly smaller positive word consisting of a lone 1 at j. Hence i is last. At the last position any digit above 1 would still permit a smaller positive word. Conversely a terminal unit is earlier than any word first positive at an earlier position, and no smaller positive digit exists at its own position.

In ordinary decimals the positions are the natural numbers. There is no last position, and a word zero at every natural index is the zero word. In the ordinary real order, a nonnegative number bounded above by every 10⁻ⁿ is zero.

For the extended model take I to be the natural numbers followed by one greatest point ω. Position n starts at n=0 with the tenths place. Every nonzero word then has a first nonzero digit. The unique first positive word W has all finite positions zero and W(ω)=1. This proof forces the digit after the position has been supplied. It does not derive a new position inside the natural numbers.

Lean checks include Literal.characterization, no_nat_last, no_last_digit_nat, real_zero and exact_word.

## 3. Precisely what the finite strings recover

Use a finite fractional word of length n+1 consisting of n zeros and a final d. Read it in two ways.

1. At a fixed position i from the left, record its digit as n grows.
2. At position n, the last digit of the current spelling, record its digit as n grows.

Every fixed position eventually reads zero. The second reading is always d. These conditions determine a unique extended word. In particular the following statements about an arbitrary extended decimal x are equivalent.

- It is obtained by those two readings from the finite strings ending in 1.
- It is the first positive word in this order.
- It has the numerical value (0,1) in the ordered group below.
- It is exactly W.

This is a uniqueness theorem for a specified representation of finite strings. Right-hand access is extra information. Reading all finite positions alone cannot distinguish any of the ten terminal digits. Appending a trailing zero to a finite spelling changes the last-position observation even though the ordinary real number is unchanged. For example 0.1 and 0.10 are numerically equal in ordinary arithmetic. This construction starts with spellings of specified lengths.

Inserting a zero at the front of the fractional digits moves each finite position one place to the right and leaves ω fixed. The fixed words are precisely the ten terminal words, including the zero word. False descent by itself cannot select 1.

Lean checks include Literal.left_and_final, literal_target, full_characterization, unique_representative and fixed_iff.

## 4. An initially surprising change from 1 to 9

There are three different answers to the greatest-lower-bound question, depending on the domain.

- In the real numbers the infimum of the ordinary weights is zero.
- In the extended ten-digit word order the infimum of the lone finite 1s is **0.000…09**.
- In the ordered additive group below those weights have no greatest lower bound.

For the word claim every terminal digit is smaller than every lone finite 1. Any word with a positive finite digit fails to be a lower bound by comparison with a lone 1 at the next position. The lower bounds are exactly the ten terminal words. Their largest ends in 9. In contrast, the least positive word ends in 1. This is an order calculation about spellings, before equating duplicate real expansions.

More generally, even without multiplication or addition, a candidate that lies strictly above W and below every ordinary weight prevents W from being their greatest lower bound. Thus a distinct terminal 2 already refutes the proposed identification of the literal minimum with this infimum.

Lean checks include Literal.all_lower, nine_glb, tail_collision and not_infimum.

## 5. Exact numerical realization and its limits

Use the lexicographically ordered additive group G = ℝ × ℤ. Addition is componentwise. Compare the real parts first and use the integer parts to resolve ties. A word x has value

    N(x) = ( Σ over n≥0 of x(n)·10⁻⁽ⁿ⁺¹⁾ , x(ω) ).

Every digit is nonnegative and bounded by 9, so the series converges and vanishes exactly when all ordinary digits vanish. Real numbers enter as (r,0). The terminal digit is retained as an integer. Distinct terminal words have distinct values. Ordinary duplicate real decimal spellings can still collide elsewhere. The valuation is not a strict order embedding on all raw words.

Now W has value ε=(0,1). For every positive element (r,k) of G, either r>0 or r=0 and k≥1. Thus ε is least over the whole group. For every positive real r, ε<(r,0). The decimal shift has the exact rule

    S(r,k) = (r/10,k).

It preserves addition, commutes with inserting a leading fractional zero in the representation, divides embedded reals by ten and fixes ε. But ε+ε>ε. No element doubled or added ten times equals ε. There is no distributive product on G with even the restricted conditions that 1 acts normally on ε and addition distributes when multiplying by ε. Otherwise (1/2+1/2)·ε would supply the impossible half.

The shift cannot be both a literal fixed-point operation and ordinary exact division by ten with distinct ordered terminal multiples. If u(k) denotes k copies and u is nondecreasing, u(10)=u(1) implies u(1)=u(2). This uses no field axiom.

The infimum fails here for another exact reason. If a is a lower bound for all embedded weights then a+ε is a larger lower bound. Compare both summands to the next smaller weight. Twice that smaller weight still lies below the original one.

Lean checks include Literal.scalar_least, below_real, two_distinct, insert_value, shift_number, no_half, no_tenth, no_unital_product, ordinary_tenth_collision and number_no_inf.

## 6. What transcendence actually implies

Work separately in a linearly ordered field K. Suppose 0<w<q for **every** positive rational q. Then w is transcendental over ℚ.

To see why, suppose a nonzero rational polynomial vanishes at w. Remove its largest power of X, which does not change vanishing at nonzero w. The remaining equation has the form

    a + w Q(w) = 0,     a ≠ 0 rational.

Since w<1, the absolute value of Q(w) has a positive rational upper bound B, for example 1 plus the sum of the absolute coefficients. But w<|a|/B forces |w Q(w)|<|a|. The equation is impossible. Lean proves the result using Horner induction on Mathlib rational polynomials and its standard Transcendental predicate.

The same hypotheses imply 0<w/2<w, and w/2 is another positive infinitesimal. Hence no such w is the minimum in K. Applying both conclusions to the same w is essential.

### A factorization with two transcendental factors

Transcendence over the rationals means that no nonzero rational polynomial vanishes at the element. It does not prohibit a product decomposition. In fact every such w factors as

    w = (1−w) · (w/(1−w)).

Both factors are strictly between w and 1. The first is transcendental because otherwise subtracting it from 1 would make w algebraic. The second is positive and smaller than 2w because w<1/2. It is therefore another infinitesimal and transcendental. Neither factor is a trivial unit factor equal to 1. In the technical ring-theoretic sense all nonzero field elements are units.

The true restriction is that two algebraic factors cannot multiply to a transcendental element. The same holds for any finite number of algebraic factors by induction. These are field conclusions. The expression w/(1−w) is not an operation supplied by G.

Lean checks include SmallField.transcendence, smaller, no_algebraic_product, product_obstruction and factors. The field results are conditional on the presence of such an element. They do not assert that a positive infinitesimal belongs to the real field.

### Schanuel check

OpenAI's [manuscript source](https://github.com/openai/math/blob/main/preprints/Schanuels-conjecture-December-11-2026/build/main.tex) bears the date December 9, 2026. Its [release history](https://github.com/openai/math/blob/main/history.md#december-12-2026) lists the transcendence family under December 12. The [independent verification record hosted at MIT](https://math.mit.edu/~drew/schanuel/) reports passing checks for the complex statement. That theorem concerns algebraic independence involving complex exponentials. None of the proofs here use it or assume an exponential function. This audit did not replay OpenAI's proof.

## Reproduction

Use Lean 4.8.0 and an existing built Mathlib checkout at revision b5eba595428809e96f3ed113bc7ba776c5f801ac. From that checkout run the command below with Python 3.10 or newer. The script uses a fresh temporary directory and the search paths supplied by Lake.

    lake env python /absolute/path/to/replay.py

TerminalProof.lean is the unchanged earlier proof. Literal.lean imports it to audit the earlier claim. Transcendence.lean is independent. Logs are audits/TerminalProof.txt, audits/Literal.txt and audits/Transcendence.txt. The audits/strict.txt replay records checks with --trust=0 and source hashes. The runner compares declaration names and axiom logs against the stored reports and permits only propext, Classical.choice and Quot.sound. The counts include supporting lemmas. The replay uses Lean itself, not an independent proof assistant. An audit of the formal statements does not certify that a chosen mathematical model is the only possible interpretation of the notation.
