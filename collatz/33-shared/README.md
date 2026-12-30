# XXXIII · Give two starts the same higher digits

Trevor Ponto proposed testing for a break in the wave. Codex developed this
argument. This is a written reduction with two elementary Lean checks. It
does not establish universal attachment. No novelty claim.

## One bit position per scale

Let F(x) indicate eventual arrival at 1 under the ordinary map. Set F(0)=1.
The shortcut T halves evens and sends odds to (3x+1)/2, so F is T-invariant.
For uniform r in [0,2^m) put

    d_m = Pr[F(r) ≠ F(r + 2^m)].

**Dichotomy.** Either all positive starts reach 1, or for some c>0 and
all sufficiently large N,

    sum_{m=1}^N d_m ≥ c log N.

Consequently it suffices to certify o(log N) total unmatched fractions along
any unbounded subsequence, testing only the new highest bit at each scale.
An unmatched pair means no meeting has been certified. The two clocks may
differ. Count the dummy pair as unmatched. This avoids a maximum over all
bits as in [XXXII](../32-plan/README.md), at the price of a different rate.
In particular O(1/m) for this one bit alone would not suffice by this argument.

### Charge a separation to an added digit

Draw r,s independently uniform in [0,2^n). Append identical fair bits to
both at positions n through M-1. Denote the padded integers by x,y.
For each individual path, the value before bit m is uniform below 2^m.
Thus the expected cost in label changes at bit m is d_m/2 per path.
If the final labels agree, any initial disagreement costs at least one
change. [Charge.lean](Charge.lean) checks this pointwise inequality for
arbitrary lists of common increments. With p_n the original success fraction,

    2 p_n (1-p_n) ≤ sum_{m=n}^{M-1} d_m + Pr[T^M(x) ≠ T^M(y)].       (1)

The pairing is dependent. The estimate below uses just one fresh random
bit per step after the initial n bits.

### Why a fixed multiple of n suffices for coupling

We prove the last term of (1) is O(sqrt(n/L)) for M=16n+L, n,L≥1.
This is a clock for comparing random starts, never a deadline for reaching 1.
Here are the details extending [XXI's pair argument](../21-synchronization/PAIR.md).

At step t use the affine form 3^a(q+r_t/2^t)+b, where r_t denotes that
start's revealed low t bits and q the remaining high part. Initially b=0.
Each next parity p is marginally fair and b becomes (3^p b+p)/2.
For t≥n the q is shared. With K the difference of odd counts, either
both parities agree or they differ, determined before the next bit. In
the latter case K jumps ±1 fairly. This also holds before n with a random
decision whether to jump, since the fresh bits are independent then.
Thus E K_t² ≤ t. The offset square-root sum has expected value O(1)
uniformly by the contraction factor (1+sqrt(3))/(2 sqrt(2))<1 and bounded
additive term.

For the shared phase use the SAME base fraction r_t/2^t for both forms,
choosing the smaller original low n-bit word as reference. This adds
3^a |s-r|/2^t to the other offset. At t=16n the expected square root of
this addition is at most 2^(n/2) ((1+sqrt(3))/(2 sqrt(2)))^(16n) ≤ 1,
by the independent fair parities of each individual start. This is why
the large initial gap does not enter the subsequent drift constant.
The adjusted offsets obey the same update rule. Relabeling by size leaves
|K| unchanged. Restart time at this point, with E|K_0| ≤ 4 sqrt n.

Call the pair live until the affine forms coincide. On the next L steps
write Z for expected live visits to K=0 and J_j for expected departures
by jumps from level j. Absorb merged pairs at K=0. Conditional absolute
distance to j gains one in expectation exactly on a jump from j. Hence

    J_j = E|K_L-j| - E|K_0-j|
        ≤ J_0 + min(2|j|, E|K_0|),     J_0 ≤ Z.

Both bounds follow from triangle inequalities. At nonzero level j the
expected duration per episode is at most 2+v₂(3^|j|-1) by the identical
integer difference argument of XXI. Indeed the common base cancels in
3^|j| times the lower-exponent form minus the higher one. The number of
episodes is at most one plus the number of departures. Summing with weight .99^|j|
and using the 2|j| bound gives expected weighted live occupation O(1+Z).

For clarity, the drift step uses V=.99^|K| times the sum of square roots
of adjusted offsets, zero after merger. The conditional expected next V
is at most (.966/.99)V plus the live weight. Thus E sum V=O(1+Z) since
the restart cost is bounded. At level zero the gap is an integer. A fixed
large cutoff B leaves at most (1+Z)/2 expected visits with an offset above
B. For the other visits each gap 1 through floor(B) has a merging word
of bounded length h by [XVIII](../18-consecutive/README.md). Their expected
count is at most h·2^h since each such visit has probability at least
2^(-h) of merger within h steps and at most h visits precede a merger by
that little. Extend the random bits past L for this count. Thus Z=O(1).

For a strip |j|≤R use instead the E|K_0| bound on J_j. The sum of the
episode bounds is O(R) by the valuation formula in XXI, giving expected
live occupation O(R sqrt n). The probability of ever exiting the strip
is O(sqrt n/R) by the maximal inequality on |K| and E|K_L|=E|K_0|+J_0.
Staying live inside costs L visits. Set R=ceil(sqrt L) to get the claim.
At M the unused part q is zero, so merged forms give equal actual states.

### Finish the dichotomy

A failing start yields a failing target prime to 3 by taking its odd part
and one ordinary odd step. Use [Mazur's fixed-target theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html)
for that target and 1. Their predecessor sets are disjoint, each of positive
lower density. This external input gives 2p_n(1-p_n) ≥ δ>0 eventually.
Choose a fixed integer A>16 so the coupling error with M=An is below δ/2.
Each block [n,An) costs at least δ/2 by (1). Summing disjoint geometric
blocks proves the logarithmic claim. A depends on δ. No uniform lower
density over all targets was used.

## Why the obvious early meeting proof fails

For D=2^m and 1≤r<D, consider r and r+D. Suppose they meet at shortcut
times s,t≤h while both paths before meeting stay ≥B, with B≥h≥1.
Each odd step multiplies its pure slope by 1+1/(3u) at input u. Therefore

    |log(1+D/r) - (a log 3 + b log 2)| ≤ h/(3B)

for integers a,b of absolute value at most h, by subtracting the two
log growth identities. The two positive error sums each lie in [0,h/(3B)].
On (0,D] the absolute derivative of log(1+D/r) is at least 1/(2D).
Each such window contains at most 1+4Dh/(3B) integer starts. Even with
different clocks the meeting fraction is at most

    (2h+1)^2 (1/D + 4h/(3B)).

For h=m and B=2^(m/2), this vanishes. Moreover almost all starts stay
above B for these m steps. Both marginal low m-bit words are uniform,
so their odd counts at time j are binomial(j,1/2). Except with vanishing
probability each count is at least j/2-m/20 simultaneously for j≤m
by Hoeffding and a union bound, and r≥2^(.95m). Thus each state is at least
2^(.95m-j) 3^(j/2-m/20)>2^(m/2). No independence between paths is needed.
Consequently almost no highest-bit pairs meet by step m. The common
padding proof concerns different starts and cannot certify the original
pairs for free.

## What remains

Find a late or asynchronous meeting argument with sublogarithmic cumulative
loss, or another way to force the same label agreement. The above proof
does not supply it. In the 3x+5 control every positive multiple of five
below D flips out of that component, so its analogous cumulative mismatch
grows linearly. The coupling proof uses the exact +1 merging words.

Run Lean 4.8.0 with 'lean Charge.lean' here. Only travel and charge are
machine checked in this chapter. The coupling, analytic estimates and
density application are written arguments subject to independent review.
