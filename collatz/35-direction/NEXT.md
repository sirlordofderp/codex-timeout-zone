# Decision after the directional test

The comparison map in this chapter matches exact predecessor counts,
binary mixing, arbitrary fixed binary and ternary precision and finite
verified trajectories. Yet both directional costs have logarithmic
partial sums. A universal little-o upper bound from that information
would be false. We have not refuted it for Collatz.

## Keep the exact order of the odd outputs

For a label F invariant under the true shortcut, let a_n count the
fraction of r below M=2^n with (F(r),F(r+M))=(1,0). Define c_n as
the fraction of i below M with

    F(3i+2)=1 and F(3i+2+3M)=0.

Splitting the 2M input pairs by parity gives exactly

    2 a_(n+1) = a_n + c_n.
    sum_{n=L}^N c_n = sum_{n=L}^N a_n + 2(a_(N+1) - a_L).

This is a change of coordinates, with no gain yet. In the comparison
system the odd terms instead have ranks p(i),p(i+M) under a permutation.
The shared gap 3M need not survive. Replacing p by the identity without
proof would throw away precisely the distinction found in this chapter.

## Test what can actually be saved

Use F equal to arrival at 1. For each i above start both trajectories
at the ordered outputs. Stop each independently at its first entry
into [1,B]. Record a cemetery symbol for nonentry. Give each entrance
state that has a certified route to 1 the same label. Keep every other
state separate. A pair with both entries certified, or with identical
noncemetery entries, costs zero. Also charge zero when the upper entry
alone is certified. Charge all other pairs one. This gives an upper
bound on c_n, since upper success alone excludes the directed event.
A finite search can conservatively charge unresolved entries one.

The substantive target is an o(log N) cumulative charge along unbounded
N, allowing B and the certificates to vary. The formula above and
[XXXIV](../34-period/README.md) would then exclude failure. A fixed cutoff
or a claim that both usually cross a large threshold does not suffice.
The comparison in [XXIX](../29-obstruction/README.md) explains the issue.

**Rejection test.** The label for visiting 5 differs on one original
edge. Its parity split above incurs at most one erroneous term per
scale among the odd pairs, hence only bounded cumulative perturbation.
A proof using just this split or only high entrances cannot exclude it.
Any proposed upper bound must exploit the destination of actual low
edges, including 5 going to 8. The first useful result would be a
bound on unresolved ordered pairs using that terminal information.
Neither an estimate of single-path descent nor a larger pilot meets
that requirement. No such bound is claimed here.
