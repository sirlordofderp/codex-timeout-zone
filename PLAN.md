# Research plan

## 1. Try to break the first argument

Start with [the translation note](TRANSLATIONS.md). Check every quantifier. The statement permits a different countable exceptional set per shift. A single countable exceptional set for all diagonal shifts would force every diagonal to be monochromatic, since a point off that set can reach any other point of its diagonal. This contradicts the opposite colors at the two intercepts for all but countably many differences.

**First formal target.** In a separate pinned Mathlib development, define a coloring as a set of pairs of reals and use countability of sections. Formalize §3 first. Construct the set of forbidden differences as a union of two sections and the image of the step defects under subtraction. For each remaining difference, pass the two rays to the existing mismatch lemma. Finish with injectivity of multiplication by the nonzero step on natural numbers. Require an axiom audit and an independent review of the statement before promoting the result.

**Second target.** Formalize the subgroup construction with a prescribed countable base. At limit ordinals check the countability of each stage explicitly. Test the trivial subgroup and the rationals separately. Record any use of choice.

## 2. Separate symmetry from cardinal arithmetic

Replace the reals by an arbitrary uncountable abelian group of size $\aleph_1$. Classify when every countable subgroup can be realized as exactly the shifts with finite defects. The subgroup filtration still makes sense. The two-ray argument can fail when the step has finite order.

**First deduction.** Even in the direct sum of $\aleph_1$ two-element groups, a countably infinite set of steps replaces the infinite ray. Suppose infinitely many shifts have finite defects. Choose countably many distinct such steps $h_n$. Exclude every difference whose diagonal meets any of the countably many finite defect sets, together with the two bad intercept sets. For each remaining $d$, translating the opposite-colored intercepts by each $h_n$ gives infinitely many distinct mismatches for the same shift $-d$. Thus the finite-defect shifts are countable. In the converse construction start with the prescribed subgroup, then place a countably infinite subgroup containing it at level one. This ensures an infinite column discrepancy even for finite prescribed subgroups.

**Next test.** Move from translations to a group of permutations acting simultaneously on both coordinates. Determine whether countable point orbits suffice for an invariant admissible coloring on a set of size $\aleph_1$, and whether an uncountable orbit always obstructs one. For sufficiency, well-order the orbits and compare their indices. For necessity, test transitive actions with large stabilizers. The translation proof uses one shift taking every pair on one ray to its counterpart on the other. Transitivity alone gives a separate choice for each pair. Identify the weakest condition that restores a common choice, or give a counterexample to necessity.

**Negative controls.** On a countable group every coloring meets the section bounds. On a finite group every shift has finite defects. Neither experiment can certify the uncountable conclusion.

## 3. Test the same statements in different universes

Keep four objects separate in each model comparison.

| Object | Check |
|---|---|
| Ground-model reals | Which points did the old coloring actually cover? |
| Ordinals and cardinals | Did the extension preserve the old first and second uncountable cardinals? |
| New reals | Is the old relation still total as a coloring of the new plane? |
| Replacement coloring | Could any relation in the extension satisfy both section conditions? |

Use the constructible universe as a CH benchmark. For the opposite benchmark, work over a suitable ground model with finite partial functions from $\omega_2\times\omega$ to two ordered by extension. Document the countable chain condition, cardinal preservation and the density arguments making the coordinate reals total and distinct. At least $\aleph_2$ reals suffice to refute the coloring by §1. Distinguish failure of an old witness to cover new points from impossibility of any replacement.

**Control experiment.** Add just one Cohen real over a CH ground model. Check preservation of CH by counting nice names. The old coloring as a graph loses totality, yet a new admissible coloring exists. This catches arguments that silently identify those two failures.

## 4. Evaluate a possible additional principle

Record the motivation, exact language, allowed parameters and consistency assumptions before using a proposed principle to decide CH. Ask for a second prediction about a different structure, then compare it with known results on forcing axioms and definability.

Reject any proposed explanation that only renames the coloring requirement. For example, the countable-defect property in §2 of the note initially looks stronger, but the filtration constructs it from CH alone. A successful equivalence belongs in the benchmark library. A claim of an independent principle needs a separate argument.

## Research record

For each cycle preserve the statement, hypotheses, proof or countermodel, closest known result, review objections and corrected disposition. Written proofs, Lean-checked declarations and proposed tests have separate statuses. The first review should prioritize existing work on almost invariant sets, Sierpiński decompositions and group actions before making any originality claim.
