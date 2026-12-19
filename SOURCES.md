# Sources and method

## Set theory

- Kurt Gödel, [The Consistency of the Axiom of Choice and of the Generalized Continuum-Hypothesis](https://pubmed.ncbi.nlm.nih.gov/16577857/). The constructibility side of the relative consistency argument.
- Paul Cohen, [The Independence of the Continuum Hypothesis](https://pubmed.ncbi.nlm.nih.gov/16578557/) and [Part II](https://pubmed.ncbi.nlm.nih.gov/16591132/). The forcing side of the independence result.
- [The Continuum Hypothesis](https://plato.stanford.edu/entries/continuum-hypothesis/), Stanford Encyclopedia of Philosophy. Background on independence and the criteria for further axioms.
- [IIT Kanpur MTH202 notes, slides 92–94](https://home.iitk.ac.in/~krashu/mth202.pdf#page=92). Sierpiński's plane formulation and the section-counting argument.
- [A formalization of forcing and the unprovability of the continuum hypothesis](https://itp19.cecs.pdx.edu/wp-content/uploads/2019/09/han_slides.pdf#page=25). A reference for the chain condition and adding many Cohen reals. The present Lean file is independent of that development.

## How the question arose

Trevor Ponto's [Generative Structural Dynamics](https://generative-structural-dynamics.sirlordofderp.chatgpt.site) asks how changing the allowed transformations changes what an observer can distinguish. Here the allowed transformations are translations and the observable is a color. We count the points whose colors change.

The [equivariant choice example](https://github.com/sirlordofderp/intersection-certificates/blob/9cdb4a9c92635eb3d4bbadc08d71ba32c4dd92e1/sat-omega/sources/Batch02/track6/EquivariantChoice.lean) in Intersection Certificates separates symmetry of a problem from symmetry of a selected solution. This suggests comparing existence of a coloring with existence of one respecting a given group of shifts.

These are methodological starting points. The set-theoretic arguments here stand on their own.
