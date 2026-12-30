# XXXII · Plan for universal attachment

Trevor Ponto's target is item 4 of [XXXI](../31-attachment/README.md).
Codex proposes the following attack. The decisive estimate is open.
The interval alone saves no work. Removing the common blue prefix leaves
every integer in the dyadic shell with exponent ceil(H/2).

## Attack the separation between components

Use ordinary C and its shortcut T as in [XXV](../25-parity/README.md).
For each n label the n-bit words x from 0 to 2^n-1 by whether x reaches 1.
Give the dummy vertex 0 label 1. Let I(n,i) be the fraction of words whose
label changes when bit i is toggled, with the low bit numbered zero.

If a positive start fails, a fixed positive failing target coprime to 3
exists. Halve down to an odd start and apply 3x+1. By the
[fixed-target density theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html)
applied separately to this target and 1, both labels have proportions bounded
below by positive constants at all sufficiently large n. Thus the variance
stays positive. The [KKL theorem](https://chinholee.github.io/CS229BR_lecture_notes.pdf#page=56)
forces some bit to have influence at least c log(n)/n, where c can depend
on the failing target. These are external inputs, not new local Lean proofs.

**Sufficient estimate.** Along a common unbounded sequence of n, for every
bit, all but O(1/n) of its pairs have paths meeting at a common positive
vertex, possibly at different times. The constant must be uniform in n and i.
Even o(log(n)/n) suffices. Count the dummy pair as a miss. Meeting certifies
equal labels without knowing the fate of the meeting point. No clock bound
is stipulated. KKL would then contradict failure. Coordinatewise first hits
would attach the entire hyperinteger interval by XXXI, with no time cap.

## Work order and rejection tests

1. Check the precise fixed-target formal statement, map convention and
   density quantifiers. Write the finite implication with a KKL hypothesis
   and prove it in Lean before importing any external theorem.
2. Derive a recurrence for pairs using legal moves on either endpoint.
   For bit i the smaller input is r+2^(i+1)q with 0 ≤ r < 2^i.
   After i shortcut steps the two endpoints differ by 3^a, where a counts
   odd decisions on r. Indeed at each shared decision the gap is halved
   and multiplied by 3 only on odd inputs. The smaller endpoint is
   T^i(r)+2·3^a q by the same calculation. Keep the dependence on r.
   The next decisions now differ. The exceptional dummy pair is excluded.
3. **First test.** For the top bit q=0. Try to bound unmatched pairs
   (T^i(r), T^i(r)+3^a) by exploiting the exact multiplicities of the
   joint values (T^i(r),a). Require a derivation of the first saving
   from the edge equations, independent of any prior attachment assumption.
   Check the low bit separately, where i=0 and no common prefix exists.
   A bound for an average bit cannot control the maximum.
4. Attempt a uniform contraction on the resulting weighted pair families.
   A useful certificate splits a family into met pairs and legally
   transformed residual families, accounting for every multiplicity.
   Target an exceptional proportion at most A/n, or a proved smaller
   order than log(n)/n. A proposal assuming a common prefix makes
   the two endpoints independent fails step 2. A recurrence reproducing
   the same unknown with coefficient one gives no progress. Stop and
   record the obstruction if either happens. Do not increase scan limits.
5. Test every contraction against the [3x+5 control](../30-wave/README.md).
   Divisibility by five changes on every flip out of a multiple of five,
   so each bit has at least 1/5 minus a vanishing error in separated pairs.
   Require the exact step using the +1 rule. Also test the low-edge changes
   in [XXIX](../29-obstruction/README.md) before claiming a general argument.
6. Only after the uniform estimate, compose the density and KKL implications,
   audit the ordinary theorem and apply the coordinatewise argument of XXXI.

**Status.** This is a conditional proof strategy. The pair estimate itself
is as hard in logical scope as the original question, since under convergence
all positive pairs meet. The first research deliverable is a genuine
multiplicity-sensitive contraction or a rigorous obstruction to it.
