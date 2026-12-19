# A least positive terminal value from finite decimal readings

Trevor Ponto formulated the target and the false descent test. Codex supplied this construction, arguments and Lean checks. This is a conditional classification. No priority claim is made.

## What is proved

For each n take the ordinary number dₙ = 10⁻ⁿ, starting at n = 0 for convenience. Ignore the first term when spelling the fractional decimals. Every step strictly decreases the value, every fixed fractional position eventually reads zero, and the final digit of every finite spelling is 1.

The problem is to decide when two entire streams of finite readings are the same number. The following assumptions do not mention a minimum, an extra digit position or the desired equation ₩/10 = ₩.

* **Allowed inputs.** A stream is a real sequence with a finite limit, eventually nonnegative, and either eventually zero or eventually strictly positive. There is no restriction on the speed of convergence. The domain includes all nonnegative constants. Every reference to a value below concerns an admitted stream.
* **Even and odd readings agree.** For every allowed stream x, reading only x₀,x₂,x₄,… gives the same value as reading only x₁,x₃,x₅,…. This is an extra modeling assumption about precision. It is stronger than adding a zero to a single particular decimal.
* **Faithful constants.** Distinct nonnegative real constants have distinct values.
* **Translation by one.** Equal values stay equal when 1 is added to every entry of both inputs.

**Dichotomy.** Exactly two equality rules are possible. If d equals zero, equality is ordinary equality of limits. If d differs from zero, equality requires the same limit and the same eventual positivity. There is exactly one extra value in the second case. This is a statement about equality on streams, independent of how someone names the resulting classes. It does not assert that a universe containing unrelated extra objects is impossible.

## Why these are the only choices

Take streams f and g with equal limits and the same eventual positivity. Interleave them.

    f₀, g₀, f₁, g₁, f₂, g₂, …

The combined stream is allowed. Its even and odd readings are the original inputs, so f and g must agree in value. In particular every eventually positive stream tending to zero represents the same candidate ₩. This applies even to sequences that drop far faster than 10⁻ⁿ.

For the converse, suppose two inputs have equal values. Add 1 to both. Each translated stream has a positive limit and therefore has the same value as its constant limit by interleaving. Faithful constants force the original limits to coincide. The only remaining question is whether the two kinds of zero-limit input are identified. Each eventually zero input agrees with the zero constant. Each eventually positive input tending to zero agrees with d. This proves the dichotomy.

Both alternatives exist. The ordinary limit satisfies the three laws. For the other, define

    V(f) = (lim f, whether f is eventually strictly positive).

The exact image is (0,false), (0,true), and (r,true) for all ordinary r>0. All three laws hold. Use componentwise order, with false below true. It is total on this image. Equivalently, take the usual order on constants and preserve comparisons that hold at all sufficiently late steps. This forces the same order since d lies eventually below every positive constant and always above zero, and their three values are distinct.

## The exact positive minimum

Let 0 = (0,false) and ₩ = V(d) = (0,true). Every other nonzero value has a strictly positive first coordinate. Consequently

    0 < ₩ < r   for every ordinary positive real r,
    0 < x  implies  ₩ ≤ x   throughout this system.

This is internal minimality over the entire image. It also identifies ₩ without specifying a precision cutoff. For each n let Dₙ be the constant stream whose value is 10⁻ⁿ. The greatest lower bound of all V(Dₙ) in the new order is ₩. A lower bound must have first coordinate at most zero by ordinary real convergence, and its positivity component cannot exceed true. The greatest lower bound in the ordinary reals is still zero. In the order topology of the new system V(Dₙ) converges to ₩, since every neighborhood of ₩ contains all sufficiently small strictly positive ordinary constants.

## Arithmetic and the price

Termwise addition and multiplication descend to exact operations on classes. Calculate the ordinary limit as usual. For addition take logical OR of the eventual positivity flags. For multiplication take AND. These rules follow from eventual nonnegativity and stability of the flags. The commutative semiring identities follow termwise, since the domain is closed under both operations and the rules respect equality. The unit is the constant 1.

| Test | Consequence |
|---|---|
| Strict finite descent | 0 < dₙ₊₁ < dₙ |
| False descent | V(n ↦ dₙ₊₁) = ₩ |
| Exact tenth | 10x = ₩ if and only if x = ₩ |
| Positive ordinary scaling | r₀ · ₩ = ₩ for every ordinary r₀ > 0 |
| Further powers | ₩² = ₩ |
| Addition | ₩ + ₩ = ₩ |
| Ordinary positive offset | r₀ + ₩ = r₀ |
| Reciprocal | No admitted x satisfies x₩ = 1 |

This differs from the earlier open-ray model, where r₀+₩ could differ from r₀. It also differs from retaining a terminal integer coefficient, where 2₩ was distinct. The class of finite strings of n nines equals the constant 1, even though the termwise difference from 1 is d. Hence subtracting after identifying streams is ill-defined. Additive cancellation would force ₩=0.

The object is unequal to every ordinary constant, including every nonnegative rational. Calling it transcendental in the usual field sense is unjustified. It satisfies a polynomial identity, and no ordered field can have a least positive element because w/2 would be smaller. The notation 0.000…01 names the **stream class**, with the 1 at a moving final digit. The final 1 is not observable from the class alone. A terminal 2 gives the same class. An ordinary infinite decimal indexed by the positive integers has no position after all those indices.

## Adversarial checks on the assumptions

**False descent alone is weaker.** As a countermodel to deriving this theorem just from shift invariance, retain the ordinary limit, eventual positivity and whether the series of terms converges. All three data survive deleting the first reading. Faithful constants and translation by one hold. The records 10⁻ⁿ and 1/(n+1) both approach zero positively, but their series have different convergence behavior. Interleaving them violates the even/odd rule for this observer. This countermodel concerns the three stated assumptions and is not offered as a full arithmetic.

**The input boundary matters.** Interleaving d with the zero sequence still gives an ordinary convergent stream. If that stream is also admitted under the same even/odd rule, ₩ equals zero. More generally, allowing all convergent nonnegative streams with this rule forces the ordinary limit by interleaving any two with matching limit. Thus the zero-versus-positive distinction carries real mathematical cost.

**An absolute claim needs a specified class.** One can adjoin another point strictly between 0 and ₩ by enlarging the arithmetic. For example take two extra positive elements u < ₩ below every positive real. For sums involving them use the larger operand, treating zero as identity. For products of two extra elements use the smaller, with positive reals acting as identity on these elements and zero absorbing. Keep ordinary real arithmetic on ordinary inputs. Multiplication distributes since multiplying by an extra element preserves maxima and sends every positive ordinary real to that element. Ordinary positive multiplication preserves the order and fixes both extra elements. Thus even these semiring identities alone do not protect the minimum under all extensions. The extra element cannot be the value of any stream under the proved classification when ₩ still denotes V(d).

## Lean evidence

TerminalProof.lean uses Lean 4.8.0 with Mathlib v4.8.0, revision b5eba595428809e96f3ed113bc7ba776c5f801ac. Run lake env lean /absolute/path/to/TerminalProof.lean from that Mathlib checkout. The axiom log is audits/TerminalProof.txt. Supporting declarations are included in the count.

- Reads, image, eval, value_faithful and value_plus_one specify and realize the model.
- merge, forced, invariance, finest, recover and dichotomy prove the equality classification.
- genuine, separated, min_value, decimal_place and greatest_lower establish the positive minimum and decimal infimum via the pair order.
- add, mul, shift, strict, terminal_digit, idempotent, scale, absorbed, tenth and no_inverse check the arithmetic or the underlying sequence facts.
- no_cancel, no_alternation and no_field_minimum check the stated obstructions.

The Lean statements operate on streams, values and equations. The packaging as an ordered semiring, the topology discussion, the series countermodel and the two-element enlargement are written arguments. No assertion about physical existence or unique philosophical interpretation follows.
