# XXX · Can the number line detect a break in the wave?

Trevor Ponto proposed comparing the wave with the structure generating the integers.
Codex derived the arguments below. We use the ordinary, unaccelerated map on positive integers.
A blue edge links 2n to n. A red edge links odd n to 3n+1. Drawn crossings do not join vertices.

## What a break would look like

Give every vertex a label f(n) unchanged along each edge. For instance let b(n) be 1 if n
ever reaches 1 (including time zero), and 0 otherwise. This definition does not assume
that we can compute b. Since 1 goes to 4 and back via 2, even its outgoing edge preserves b.
A separate component exists exactly when b takes both values.

**Theorem.** If f is eventually periodic along the increasing number line, f is constant.
Equivalently, for a nonconstant invariant, any two distinct positive starts admit a common
nonnegative offset at which their labels differ. This concerns spatial shifts, not time shifts.

1. A tail period p works everywhere. Double n and n+p repeatedly until both lie in the tail.
   Their difference is a multiple of p and doubling preserves labels.
2. Take the least positive period p. If p is even, doubling shows p/2 is a period.
   Hence p is odd. We may now use f(3n+1)=f(n) even for even n by applying the odd rule
   to n+p and removing the shifts. This extends an equality of labels only.
3. If 3 divides p, applying that equality at n and n+p/3 makes p/3 a period.
   Thus 6 is invertible modulo p.
4. The two orders of doubling and applying the affine rule give
   f(6n+1)=f(n)=f(6n+2). Every residue occurs as 6n+1, so every pair of neighbors agrees.

[Wave.lean](Wave.lean) proves the period reduction by strong induction, tail extension,
distinct tails and the control below. From this directory run `lean Wave.lean` with the
parent's Lean 4.8.0 pin. All four axiom checks use only propext, Classical.choice and Quot.sound.
The following consequences are written arguments.

## A linear target

Form the infinite matrix H(i,j)=b(1+i+j) for nonnegative i,j. Rank means the dimension
of the row span over the rationals. **The only possibilities are 1 and infinity.**

Indeed, if the row space has finite dimension d, there are d coordinate evaluations
separating its vectors. Choose one coordinate nonzero on a surviving vector and restrict
to its kernel, repeating until the remaining space is zero. The binary rows therefore
have at most 2^d different patterns on these coordinates and hence at most 2^d distinct
rows. Two tails coincide, forcing b constant, necessarily 1. Conversely all ones has rank 1.
Thus a counterexample forces nonsingular finite minors of arbitrarily large size, with
no claim about leading minors. A finite state machine reading repeated unit increments
would also force two identical tails. This does not cover machines reading binary digits.

**Research target.** Bound the ranks of all finite windows uniformly using the edge
equations alone. One cannot assume finite rank just because each branch has a small matrix.
For orientation, the [Lang development](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Motives/AbelianVarieties/Shtukas/LangTheorem/Main.lean)
uses a structured system with lattice and place hypotheses in theoremE. We have no
construction verifying its hypotheses and identifying its dimension bound with this
shift space. The matrix criterion is an equivalence, not an independent rank bound.

## Why the integer domain matters

Change only the odd rule to 3n+5. Scaling x to 5x intertwines both branches exactly
and preserves parity. This gives an isomorphism onto the multiples of five. Over
positive rationals the scaling is bijective for the two affine formulas considered
separately. On positive integers the missing points matter. Divisibility by five is
preserved in both directions along every edge. Thus 5 and 1 cannot meet, even though
the scaled copy contains the expected 5 → 20 → 10 → 5 cycle. The control label has
period five. In step 4 the two orders now differ by five, which explains the failure.

## A second test for the over and under drawing

Lift each directed edge x → C(x) to (x,k) → (C(x),k+1) for all integer k.
The distance by undirected edges between (x,0) and (x,3) is exactly 2t+3,
where t is the first time x enters {1,2,4}, or infinity if it never enters.

A shortest walk cannot take a backward step followed by a forward step, since
the latter must undo the former. It therefore takes r+3 steps forward and r back,
requiring C^(r+3)(x)=C^r(x). Conversely each such equality gives a walk.
A positive three-step return has exactly one odd step, since odd steps cannot
be consecutive even cyclically and three halvings strictly decrease. Starting
at the odd member u gives 4u=3u+1, hence u=1. This proves the distance formula.
Simply lifting the arcs therefore cannot shorten a direct orbit certificate.
