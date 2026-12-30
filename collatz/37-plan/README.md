# XXXVII · Which groups must attach to 1?

Planning checkpoint for Trevor Ponto's wave and inverse-tree question.
Dave proposed a summable inverse weight and a sparse set of possible
obstructions. Codex chose exact rational bounds, grouped entire odd runs,
tested the local rule and designed the next proof obligation. These are
written arguments with finite controls. No universal attachment proof
or Lean result is claimed here.

## Decision

Keep the exact low edges. Retire triangle optimization and the filter
that pays for each difficult vertex from just its incoming positive
branches. Try a simultaneous allocation across connected groups, with
a separate allowance only at the group containing 1. The test below
covers both cycles and escapes without a bound on hitting times.
It uses neither a density theorem nor a conjectured random walk.

Read [the arithmetic](WEIGHTS.md) for definitions and proof. In brief,
use the shortcut T(x)=x/2 for even x, (3x+1)/2 otherwise. Partition
positive integers into cells C(u) by following odd steps through the first
even state 2u. Write G(x)=u, so that x reaches u. For the explicit positive
summable W, form

    R(u) = W(u) − sum of W(v) over G(v)=u.

Each component has zero total R by absolute convergence. Therefore each
component meets Q={u : R(u)≤0}. Below X the size of Q is O(X^α) with
α=log base 3 of 2.902, about 0.970. Q is decidable by finite arithmetic
without asking whether a trajectory reaches 1. This sparseness by itself
does not establish a single new convergent component. It differs from
a first-drop filter because the test below only needs to handle Q, and
a member can be settled without exhibiting its own path to 1.

## The next proof attempt

At q in Q assign demand D(q)=−R(q)+W(q)/16. At any other v assign
capacity P(v)=R(v). Put D=0 and P=0 respectively outside these domains.
The factor 1/16 is a freely chosen strict margin. Any positive summable
margin on Q works. The root 1 may supply unlimited additional capacity.

**Sufficient target.** For every ε>0 give a finite allocation of these
capacities to demands leaving less than ε total unmet demand, including
the unlisted tail. Every allocation must carry a finite path in the
undirected G graph from its supplier to its recipient. It may split a
demand among suppliers, but the sum spent at each nonroot supplier must
not exceed its capacity. The construction must work for arbitrarily small
ε by a single proved rule. There is no common path length requirement.

**Why it finishes.** In any component missing 1 the sum of P equals
the sum of −R over Q. No supply can cross the component boundary.
Consequently the unmet demand is at least W(q)/16 for any one q in Q
in that component. Such a q exists. Taking ε smaller contradicts the
target, even for a component of density zero. With only the root
component left, all finite G connections imply forward arrival at 1,
since the arrival label is constant on every edge. [XXXI](../31-attachment/README.md)
then yields the hyperinteger result. Conversely if Collatz holds, finite
truncations can be served from the root. The target retains the full
logical difficulty, and its value depends on an independent estimate.

### Work order for the proof run

1. Formalize the finite no-double-spend inequality and the exact cell
   formulas. Use finite subsums to pass to the component inequality.
   Check the algebraic tail bound in WEIGHTS.md. Do not use the pilot
   as a universal premise.
2. At scale N list q≤N in Q. Permit paths through any positive vertices.
   Use T-derived G edges in either direction. For a bounded exploratory
   radius, connect q to each accessible supplier and test the maximum
   payable amount. If a set of demands can reach 1 it is automatically
   payable. Otherwise the obstruction is a set J of demands whose
   combined cost exceeds the capacity of the UNION of its suppliers.
   Counting a shared supplier twice invalidates a proof.
3. Target the **largest positive shortfall over all J**, not the number
   of individual failures. By finite flow and cut duality this maximum,
   including the empty set, equals the minimum unpaid mass on the finite
   problem. Try to bound it by a quantity tending to zero using the exact
   inverse formula 2^j(2u+1)/3^j−1 and the stopping valuation of 2u+1.
   The radius may grow. The analytic target is a uniform bound on ALL
   cuts. Testing one cut, or letting the radius grow until the root is
   found separately for each N, does not supply it.
4. First try routing to nearby positive groups through chains of negative
   ones, allowing both directions. Track collisions of paths by charging
   only distinct suppliers. Require an algebraic inequality on an infinite
   family of cut shapes before larger experiments. The moment a bound
   assumes unrelated groups have independent residues, stop and repair
   that assumption. If a cut stays short, inspect whether a route toward
   1 is forced by its exact odd predecessor ranks.
5. Negative control: pin the edge out of 5 to 5. The root and the new
   loop must stay distinct. Use the uncompressed residual on this control
   or make the pinned state its own cell, since it never hits an even
   state. Also require explicit accounting for 1031 and 2062 below.
   A proof surviving the pin unchanged is invalid.

**Decision point.** If no bound on overlapping cuts emerges, switch to
the ordered odd branch and seek a descent within Q: each q>1 in Q must
connect to 1 or a smaller member of Q. Ordinary induction on q would
suffice. A path to a smaller integer outside Q alone is insufficient for
that induction. Do not enlarge the pilot or return to comparing colors
without a root condition.

## Local rule rejected

For each nonpositive group let a positive supplier flow to the first
nonpositive group on its G orbit, stopping after h steps and spending
its whole capacity there. No supplier is shared. The table counts groups
still at nonpositive balance before adding any strict margin. The final
column counts groups without even one positive immediate supplier.

| q range | h=0 | 1 | 2 | 3 | 4 | blocked |
|---|---:|---:|---:|---:|---:|---:|
| [1024,2048) |108|84|70|62|61|44|
| [4096,8192) |432|289|226|205|200|141|
| [16384,32768) |1582|1036|795|730|724|495|

C(1031)={2062} since 2063 is not divisible by 3. Both R(1031) and
R(2062) are strictly negative. Every upstream supplier reaches 2062
first, so no increase of h under this rule pays 1031. This is a failure
of the allocation, not a failure of Collatz. Run python pilot.py for
exact rational checks. The three separated blocks were chosen to test
the rule cheaply, not to infer an asymptotic frequency.
