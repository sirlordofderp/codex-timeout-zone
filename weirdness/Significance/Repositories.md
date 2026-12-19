# Public repository comparison

This was a targeted comparison, not a novelty search across every paper or branch. No downloaded project code was run. Snapshot links below fix the commit. I compared selected module definitions and descriptions with the ₩-02 laws. The broader automated search used case-insensitive terminology in Lean, Markdown, TeX, Isabelle, Metamath, ML and YAML files. It misses equivalent definitions written with other vocabulary, PDFs and external dependencies. The GitHub recursive tree listings for math and formal-papers were truncated, so separate codeload archive streams were used for text scanning. Counts below are files, not results or proofs. Partial rows conservatively exclude the file at the progress marker.

| Public repository | Revision | Text scan |
|---|---|---|
| [openai/math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676) | d8a83e95f278 | 221,722 files, 2,079 with search terms |
| [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) | 6bb031d7ecd6 | 6,506 files, 7 with search terms |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/91839669670238b39ab49b4fecf1d7eac91fc532) | 918396696702 | 2,651 files, 31 with search terms |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) | 6fbdced1be1c | 43,534 files, 818 with search terms |
| [openai/miniF2F](https://github.com/openai/miniF2F/tree/4e433ff5cadff23f9911a2bb5bbab2d351ce5554) | 4e433ff5cadf | 1,306 files, 0 with search terms |

## Closest comparisons

- Google DeepMind's [RealInterval](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumericalAnalysis/IntervalArithmetic/RealInterval.lean) uses closed real intervals. Its [IntervalBox](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumericalAnalysis/IntervalArithmetic/IntervalBox.lean) includes attaining witnesses for affine extrema on closed boxes. [Horner](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/NumericalAnalysis/IntervalArithmetic/Horner.lean) treats polynomial enclosures. The ₩ bit could supplement a closed lower endpoint for a restricted class of inputs. It discards upper bounds and cannot replace general interval arithmetic.
- [Provenance semirings](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Algebra/Semiring/Provenance.lean) study several kinds of idempotence. ₩ is idempotent individually. The whole addition is not, since 1+1=2. [Conway infinitesimals](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/SetTheory/Game/Infinitesimal.lean) live in an additive group, where a nonzero additively idempotent element is impossible.
- OpenAI's [infinitesimal translations](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/AbelianModuli/ReferenceFamily/Intrinsic/InfinitesimalTranslation.lean) concern algebraic geometry and tangent data. The shared word does not identify the arithmetic. MiniF2F is a benchmark of formal exercises.
- In Anthropic's formal-math snapshot the seven matched files all fell under lattices and matched the phrase “least positive”. I found no evidence in those matches of the lower-bound interpretation. Google's formal-conjectures keyword screen likewise gave no positive identification. Absence from a terminology search cannot establish novelty.

## Reproduction

The regex used by the broad scan was

    neutr(?:ix|ices)|external[ _-]?numbers?|least[ _-]?positive|smallest[ _-]?positive|infinitesimal|absorptive[ _-]?semiring|provenance[ _-]?semiring|lexicographic[ _-]?semiring|ordered[ _-]?semiring|semiring[ _-]?orders?|nonarchimedean|nonstandard[ _-]?analysis|hyperreal|supertropical|bipotent|dual[ _-]?numbers?|idempotent[ _-]?semiring|semiring[ _-]?with[ _-]?ghosts|semiring[ _-]?extension|idealization|trivial[ _-]?sq[ _-]?zero|Dinis|van den Berg
