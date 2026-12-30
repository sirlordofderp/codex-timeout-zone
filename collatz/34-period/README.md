# XXXIV · Separation at every scale

Trevor Ponto proposed the wave. Codex developed the counting argument and Lean proofs.
This replaces the shared-padding lower bound of [XXXIII](../33-shared/README.md).
The upper bound remains unproved.

## Finite theorem

T halves even inputs and sends odd inputs to (3x+1)/2. Set T(0)=0.
For M=2^n and any natural-valued label F with F(2x)=F(x), define

    E_n = number of 0 ≤ r < M with F(r) ≠ F(r+M)
    d_n = E_n / M
    V_n = fraction of ordered pairs in [0,M)² with different labels
    B_n = number of 0 ≤ x < 2M with F(x) ≠ F(Tx).

Then V_n ≤ n (4 d_(n+1) + B_n/(2M)). In particular, exact invariants
satisfy V_n ≤ 4 n d_(n+1). The exponent n measures spatial resolution.
There is no deadline for convergence.

[Period.lean](Period.lean) proves the cross-multiplied inequalities
defectBound and topBound, plus the periodic inequality periodBound.
Run lean -t 0 Period.lean here on Lean 4.8.0. All three audits use only
propext, Classical.choice and Quot.sound.

Repeat the first M labels periodically as h. Choose x=r+Mq with r,q
independent uniform below M. Then T^n(x)=T^n(r)+a(r)q with a(r) odd,
so conditional on r the final residue is uniform modulo M. The endpoint
labels under h disagree with probability V_n.

For t<n, T^t(x) is uniform modulo 2M. Indeed a uniform input modulo
twice a power of two yields a uniform output modulo that power of two,
by the even branch and the odd affine permutation. The one-step defect
of h depends only on the residue modulo 2M. Charge each endpoint
disagreement to a broken edge. This gives V_n ≤ n B_n(h)/(2M).

Let g indicate h differing from F. Its sum below M is zero, below 2M
is E_n and below 4M is at most 2E_n+E_(n+1) by comparison with the first
half. For inputs below 2M the even outputs lie below M and the odd
outputs are distinct below 4M. The triangle inequality therefore gives
B_n(h) ≤ B_n + 3E_n + E_(n+1). Doubling each disagreed pair shows
E_n ≤ E_(n+1), proving the result.

## Application to attachment (written)

Set F to the indicator of reaching 1, with F(0)=1. This is an exact
invariant. Any failure gives a failing target prime to three by taking
the odd part and applying one ordinary odd step. By [Mazur's fixed-target
theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html)
the predecessors of that target and of 1 separately have positive lower
density. This external input was not rebuilt here. With p_n the fraction
of ones below M, V_n=2p_n(1-p_n) ≥ δ>0 eventually. Failure therefore
forces d_(n+1) ≥ δ/(4n) at every sufficiently large n. A subsequence
with n d_(n+1) tending to zero suffices for [XXXI](../31-attachment/README.md).

Write a_n and b_n for the respective fractions of (1,0) and (0,1) pairs
at gap M. Then d_n=a_n+b_n and a_n-b_n=2(p_n-p_(n+1)).
Signed changes sum to at most two in magnitude over any consecutive block,
even for a disconnected wave. Under failure each direction separately
costs at least δ/8 times the sum of 1/(m-1) over sufficiently late scales
m in the block, minus one. Thus a sublogarithmic cumulative upper bound
in even one direction would suffice. This is still a research target.

## Stress tests (written)

**A single error.** Let G indicate ever visiting 5, including time zero.
This label breaks only the edge out of 5, since 5 goes to 8 then to the
1–2 loop. Predecessors of 5 have label one. Predecessors of 21 have
label zero since 21 goes to 32 then down to 1, and 5 cannot visit 21.
Both targets are prime to three. The same density input and defectBound
give d_(n+1) ≥ δ/(4n) - 1/(8M) for this G with its own δ. An argument
insensitive to one broken odd edge cannot supply the needed upper bound.

**Sharp periodic order.** The factor n in periodBound cannot generally
be replaced by o(n). For n=2^k, k≥4, label x by whether the first n
shortcut parity bits contain a 1 followed by k zeroes. These bits are
uniform on n-bit inputs by the odd multiplier lift, which makes each
successive parity fair given its prefix. This label is periodic modulo
2^n. The occurrence count Z has mean (n-k)/(2n), between 1/4 and 1/2.
Overlapping occurrences are impossible and disjoint ones independent,
so E[Z²] ≤ E[Z]+E[Z]². Cauchy-Schwarz gives occurrence probability at
least 1/5 and the union bound gives at most 1/2. Independent labels
disagree with probability bounded away from zero. One step can change
the label only if a word leaves or enters the window, with combined
probability at most 1/n. This example changes with n. It is not a
single invariant of the infinite graph.

Any further upper-bound argument must exploit more than generic
periodic mixing or signed cancellation. The shared digits of XXXIII
change the inputs, so their meetings alone cannot certify the originals.
