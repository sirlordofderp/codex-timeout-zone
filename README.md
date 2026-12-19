# The Continuum Hypothesis

A research project initiated by Trevor Ponto. Codex drafted the opening arguments, research plan and Lean checks. Independent review and the literature search for prior results are ongoing.

**Can every translation of the plane change only countably many colors?** Color each point red or blue. Allow at most countably many red points on each vertical line and at most countably many blue points on each horizontal line.

Sierpiński showed that such a coloring exists precisely when the continuum hypothesis (CH) holds. CH says that every uncountable subset of the real numbers has the cardinality of the real numbers. In ZFC this is equivalent to $2^{\aleph_0}=\aleph_1$.

[Read the argument](TRANSLATIONS.md) · [Research plan](PLAN.md) · [Lean source](Kernels.lean) · [Sources](SOURCES.md)

## First results to check

| Requirement on an admissible coloring | Conclusion of the written argument |
|---|---|
| No translation requirement | Existence is equivalent to CH, the classical benchmark |
| Countably many changes allowed for each translation vector | Existence is still equivalent to CH |
| Finitely many changes allowed for each diagonal shift in a subgroup H | Existence is equivalent to CH together with countability of H |
| Specify exactly which diagonal shifts preserve all colors | Under CH every countable additive subgroup can be realized, even with every other shift changing infinitely many points |

The distinction is visible along a single diagonal. If a nonzero step preserves the colors along that line, two points of opposite colors generate two rays of opposite colors. The translation between those rays must change infinitely many points. The section bounds supply such pairs on almost every diagonal, meaning all but countably many.

## What would constitute progress?

Assuming ZFC is consistent, Gödel and Cohen established that ZFC decides neither CH nor its negation. The project asks which independent structural requirements distinguish models, which merely restate CH, and which are impossible even under CH. A proposed additional axiom needs motivation beyond its preferred answer to CH.

## Verification

With Lean 4.36.0 installed, run the following from the repository root.

~~~sh
lean Kernels.lean
~~~

The file uses only Init. Its three axiom reports cover constancy along a ray, persistent disagreement and preservation of a comparison outside a bounded square of levels. The countability arguments, classical equivalence and forcing claims are written mathematics. No novelty or resolution of CH is claimed.
