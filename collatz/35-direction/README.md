# XXXV · How much of Collatz can a disconnected wave imitate?

Trevor Ponto's wave problem. Dave proposed the record statistic and binary
coding construction. Codex developed the signed-integer version, arithmetic
constraints, directional estimates, controls and Lean rigidity proof.

**Outcome.** Both directions of the proposed estimate can fail simultaneously
at their critical order in a single comparison system. This rules out deriving
the estimate from the properties listed below alone. It says nothing against
the conjecture for the genuine map.

## The comparison theorem (written)

Use the shortcut T(x)=x/2 for even x and (3x+1)/2 for odd x, also on signed
integers. Fix any positive integers D and K. There exists one map U of the
nonnegative integers with all the following properties at once.

* Zero is fixed. Positive starts stay positive. All even steps are exact.
  The 1–2 cycle is unchanged. There is a second basin ending in a fixed point.
* The odd branch is a bijection onto the positive numbers congruent to 2 mod 3.
  Thus even the exact number of predecessors at every vertex agrees with T.
* U(x) and T(x) agree modulo 2^D times 3^K for every x. One can preserve
  any prescribed finite collection of trajectories already known to reach 1.
* Low binary digits transform just as independently as needed for the periodic
  counting proof. For fixed r and t, varying q modulo 2^b makes
  U^t(r+2^t q) run through every residue modulo 2^b exactly once.
  This is a permutation statement. It does not assert affine equality.
* For F indicating arrival at 1, with F(0)=1, each of the two fractions
  of pairs (r,r+2^n), 0 ≤ r < 2^n, labeled (1,0) and (0,1) is Θ(1/n)
  at every sufficiently large n. Both basins have positive lower density.

D and K are chosen before constructing U. The same U works at every scale
n for those fixed choices. U need not have the true order or size of odd
outputs. The proof below does not use a density theorem.

## 1. A signed supply of representatives

Let S consist of zero and all signed integers reaching 1 or −1 under T.
It is closed both forward and under taking any integral predecessor.
Its positive members reach 1, and its negative members reach −1.
Multiplication by two preserves membership in both directions.

For any m≥1, odd residue r modulo 2^m, residue c modulo 3^K and chosen
sign, infinitely many z in S of that sign have those residues.
Choose a positive w with both residues. Write y=T^m(w) and let a count
the odd decisions. The first step is odd so 3 does not divide y. An odd
step gives a unit modulo 3 and halving preserves units. The affine lift

    T^m(w+2^m q) = y + 3^a q

holds even for negative integral q by following the same parity decisions.
Choose arbitrarily large j with ±2^j ≡ y modulo 3^(a+K), using the chosen
sign. This is possible since 2 generates the units modulo each power of 3.
Indeed 4−1 has valuation one at 3 and cubing a number congruent to 1
modulo 3 increases that valuation of its difference from 1 by exactly one
by the binomial formula. Hence the order of 2 modulo 3^s is 2·3^(s−1).
Take q=(±2^j−y)/3^a. It is divisible by 3^K. Then z=w+2^m q has the
desired residues, belongs to S and has the required sign for large j.

## 2. Encoding an infinite graph

Build a bijection H from nonnegative integers to S preserving all binary
prefix lengths (least significant digit first), H(2x)=2H(x), H(0)=0,
and H(x) ≡ x modulo 2^(D+1) times 3^K. We describe the odd inputs.
The even extension automatically preserves binary prefix lengths, since
different powers of two dividing inputs are preserved and common powers
can be removed before comparing odd parts.

For a binary word w let g(w)=1 if the maximum number of zeros enclosed
between successive ones is even, and 0 otherwise. The default maximum
is zero. Adding zeros before the first one or after the last does not change g.

Start at a fixed width L≥D+1 large enough to include 1 and every vertex
on the prescribed finite paths to 1. Assign their odd parts to themselves.
Assign every other odd x below 2^L a representative by section 1 matching
its L low bits and ternary residue. These initial assignments are exceptional.

At width m, all odd inputs below 2^m are assigned, using every odd output
prefix of width m once. Each new odd x in [2^m,2^(m+1)) is sent to the
unused child of the prefix used by x−2^m. Normally choose the sign given
by g on this child word of length l=m+1 (one means positive). Prescribe
another l zero digits and use section 1 with binary width 2l and the
ternary residue of x. Thus the sign label agrees with g at every width
from l through 2l. The two children rule preserves all prefix lengths.

To guarantee surjectivity enumerate the odd members of S (for example
by dovetailing finite witnesses of arrival). Treat one missing target z
at a time. Wait until its next digit is the unused child. If no such
stage came, the same assigned image would agree with z at every width,
contrary to z being missing. At that stage let x be the new applicant
for this child. Reserve a future input X=x+2^(m+1)j with j>0 chosen so
X ≡ z modulo 3^K. In the subtree keep X paired with z until X is assigned.
Explicitly, at each width l through the bit length of X, the applicant
X mod 2^l must get the output prefix z mod 2^l. At the first reserved
width this applicant is new. Whenever it is still new and below X, give
it the next output bit opposite to z's if the next input bit of X is 1,
and equal otherwise. If the applicant stays unchanged across several
widths, prescribe this whole finite string at assignment, stopping at
the next 1 of X. Section 1 permits this. At that 1 the new sibling gets
the z prefix as required. Finally give X the exact output z.
At most one assignment per width is exceptional. All other branches
use the ordinary rule. Each reservation finishes in finite time.

Define U=H⁻¹ T H. Its odd outputs are exactly the stated residue class
because the signed odd preimage of y is (2y−1)/3 precisely for y ≡ 2
modulo 3, and H preserves this residue. The congruence follows because
T loses at most one binary digit and division by 2 preserves congruences
modulo odd numbers. The stated permutation property follows since H
takes any residue cylinder bijectively onto the corresponding prefix
classes at all deeper finite levels, T^t has odd affine multiplier on
such a cylinder after removing t bits, and H⁻¹ permutes the resulting
residues. In particular H fixes 1, and H⁻¹(−1) gives the other cycle.

## 3. Exact order in each direction

For x uniform below 2^n compare F(x) to g on the first n bits of H(x).
There are O_L(n²) exceptional assignments counting their even lifts,
including zero. Ordinary odd parts of length below n/2 have at most
O(n·2^(n/2)) lifts in total. For every remaining x the sign agrees
with g because the odd part length l has 2l≥n and leading zeros do
not affect the statistic. The fraction in error is exponentially small.
This count also controls the upper half of a block at twice the size.

In a pair r,r+2^n the two output words are siblings. The new bit for
the smaller r need not be random. Instead take uniform X below 2^(n+1)
and set r=X mod 2^n. The first n output digits W are uniform and the
next output bit B is fair and independent of W. Hence the directed
probability comparing g(W) to g(WB) is half the corresponding fraction
for actual pairs, up to exponentially small error. This uses that
F(r) is the very same label when X=r.

Here are the record estimates. Put k=ceil(log₂ n)+4 or +5. An interior
word 1 followed by k zeros and 1 has probability 2^(−k−2) at each
position. Conditional on this, the probability of another disjoint
block of k zeros is at most n·2^(−k). Overlaps with the chosen run
are blocked by its enclosing ones. Summing disjoint unique-maximum
events gives constant positive mass for either parity. To prove a
directed change, put a final 1 followed by k zeros at the end of W,
and require B=1. In the independent prefix before that suffix require
a unique enclosed run of k−1 zeros and no other block of k−1 zeros,
including any trailing run. The same bound with k−1 gives constant
conditional probability. Thus the previous maximum was k−1 and changes
to k, at cost Ω(1/n) for each direction by choosing the parity of k.

For the upper bound a change requires a new completed maximum k≥1
at the last bit. A random word of length s has probability at most
C exp(−c s/2^k) of having no enclosed k-run. Indeed in each independent
chunk of length 8·2^k the count of 10^k1 (k zero digits) has expectation
bounded above and below by positive constants. Its second moment is
bounded since two overlapping occurrences are either incompatible
or share one endpoint, in which case their joint probability is twice
the product. Cauchy-Schwarz gives a positive chance in each chunk.
For k≤n/2 multiply this avoidance bound on the first n−k−1 bits by
the suffix probability 2^(−k−2) and sum. The result is O(1/n) since
the terms after multiplying by n are bounded by C u exp(−c' u)
at dyadic values u=n/2^k. Larger k have exponentially small total.
This proves both directed estimates.

## 4. What the genuine rule adds

[Rigid.lean](Rigid.lean) proves that injectivity of the odd branch,
its output residue modulo 3, exact even steps and the one-sided bound
U(2i+1) ≤ 3i+2 already force U=T. Indeed the odd output ranks are
distinct nonnegative integers p(i)≤i, forcing p(i)=i in order.
The constructed U differs from T because its odd fixed point cannot
occur for T. It must overshoot the bound somewhere.

The same proof cannot turn an arbitrary invariant of T into an altered
map meeting that bound. Rigidity identifies the map but does not prove
connectivity. The open task is to use the ordered odd outputs in a
quantitative estimate for the true labels. See [the next test](NEXT.md).

## Verification boundaries

Run lean -t 0 Rigid.lean under Lean 4.8.0 and python check.py.
The two rigidity lemmas are Lean checked. The rest is a written proof.
The Python control checks signed lifts and compares a recurrence against
direct enumeration of record changes. Its printed probabilities are for
the record statistic, not an orbit simulation or a test of Collatz.
