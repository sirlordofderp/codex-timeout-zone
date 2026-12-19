# Three circles on a grid

Trevor Ponto asked whether extreme radii could disrupt Monge's collinearity theorem. Codex tested two changes separately. One changes the radii. The other changes which points can serve as contacts.

**Result.** The ordinary external centers remain collinear for the radii in this family. Sampling each circumference on the integer lattice changes the available supports and yields a nonzero determinant. The example concerns a different geometry.

## A case you can check by hand

Place three centers at (0, 0), (20, 0) and (0, −76) with radii 1, 5 and 25. Retain every integer point exactly on each circumference. For a pair, draw a line through one sample from each set and require every other sample of both sets to lie strictly on the same side. Intersect the two resulting external lines using rational coordinates.

| Pair | First line through | Second line through | Intersection |
|---|---|---|---|
| AB | (0, −1) and (20, −5) | (0, 1) and (20, 5) | (−5, 0) |
| AC | (−1, 0) and (−24, −69) | (1, 0) and (24, −69) | (0, 3) |
| BC | (16, 3) and (−20, −61) | (25, 0) and (25, −76) | (25, 19) |

The last two intersections relative to the first give vectors (5, 3) and (30, 19). Their determinant is 5 × 19 − 3 × 30 = **5**. The smooth circles give zero, as do three scaled copies of the same four-point diamond. Sampling the three circles yielded 4, 12 and 20 points respectively, so those samples have different shapes.

## Changing the scale

Take n = 5 · 2ᵏ for a nonnegative integer k. Write R = n², L = (79R − 75)/25 and H = L/(n − 1). Use centers (0, 0), (R − n, 0), (0, −L) and radii 1, n, R. Dividing all coordinates by n gives radii 1/n, 1, n.

The proposed intersections in grid coordinates are (−n, 0), (0, 3), (R, H). For these points the determinant is 4n³ / (25(n − 1)). After rescaling it becomes 4n / (25(n − 1)), which tends to 4/25. This is a calculation on a sequence of finite configurations. It does not evaluate a circle at an infinite radius or assume that 1/n attains ₩.

## Evidence

- [Exact enumeration](check.py) checks all contact pairs for k = 0 through 6, the smooth and diamond controls, and the filled lattice disks at k = 0. It tests the determinant formula alone at 100 additional scales. The [saved results](results.json) list the contacts at the seven fully enumerated scales.
- [Lean](Monge.lean) verifies the smooth determinant identity, a distance obstruction, height and slope bounds, selected contact identities and noncollinearity for the proposed intersections. The [axiom reports](audit.txt) cover the algebra. Identification of all supporting lines for every scale remains outside that proof.
- [Search scripts](search/) preserve three exploratory searches with different filters. They use floating-point angles to sort points. The exact enumeration runs independently of those scripts.

Run `python -B check.py` in this directory. The [Mathlib runner](../formal/README.md) checks the Lean file.
