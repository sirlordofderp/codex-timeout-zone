# XXXI · Attachment across infinite time

Trevor Ponto proposed allowing both the starting integer and the length of its path
to be infinite. Codex gives the following written argument in the ultrapower model
used in [Terminal One](../../weirdness/TerminalOne/Find-W.md). No Lean replay is claimed.

## What counts as an arc sequence

Fix a nonprincipal ultrafilter U on the positive integers. Hyperintegers are sequences
modulo equality on a set in U. Work with positive starts and nonnegative times.
Use C(n) = n/2 for even n and 3n+1 otherwise. For X = [x_i] and T = [t_i] set

    C^T(X) = [C^(t_i)(x_i)].

This is independent of representatives by intersection of sets in U. Attachment
means equality to 1 for some such T. The whole path has an internal description,
given by the sequence of coordinate paths. There is no prescribed time ceiling.
Undirected internal walks give exactly the same test. At each coordinate the
property of eventually reaching 1 is unchanged along either orientation of
every edge, including the edge out of 1. Hence a walk to 1 supplies a forward
hitting time there. Choose the least such time wherever available and zero elsewhere.

## Explicit infinite odd starts

For any infinite positive H, take X = (4^H - 1)/3. This is the hyperfinite sum
1 + 4 + ... + 4^(H-1), an odd integer. Its first edge goes to 2^(2H).
At every hyperinteger time 1+j with 0 ≤ j ≤ 2H the value is 2^(2H-j).
The first hit is exactly 2H+1. Every ordinary observation sees an infinite value,
yet the final three vertices are 4, 2, 1. Each formula holds coordinatewise.

## One interval suffices

Fix ANY infinite H, for example the class of i ↦ i. The following are equivalent.

1. Every ordinary positive start reaches 1.
2. Every positive hyperinteger is attached.
3. Every X with 2^H ≤ X < 2^(H+1) is attached.
4. Every X in that interval divisible by 2^floor(H/2) is attached.

For 1 ⇒ 2 choose the ordinary first hitting time separately at each coordinate.
The resulting sequence is a hyperinteger even if the times are unbounded.
The next two implications are inclusions.

For 4 ⇒ 1 fix an arbitrary ordinary n ≥ 1 and choose ordinary k with
2^k ≤ n < 2^(k+1). Let X = n·2^(H-k). It is in the interval and H-k ≥ floor(H/2).
Exactly H-k blue steps take X to n. Before then the values are at least 2.
By 4 a hit exists at time T, so T ≥ H-k. The remaining time S = T-(H-k)
satisfies C^S(n) = 1. On a set in U the ordinary coordinate times s_i therefore
satisfy C^(s_i)(n) = 1. This set is nonempty. Even one such coordinate witnesses
ordinary convergence. No standard bound on S was assumed.

The sparse test in 4 has 2^ceil(H/2) candidates, an infinitesimal fraction of
the interval. Its common blue prefix simply removes the factor 2^floor(H/2).
It still encodes every possible ordinary obstruction. Sparsity alone supplies
no convergence proof.

## Why internal paths matter

In the 3n+5 control, start at 5·2^H. Every coordinate path stays divisible
by five, including at every hyperinteger time. It cannot reach 1.
If arbitrary external sequences were allowed, one could follow the real orbit
at all ordinary times and paste in the 1,4,2 cycle at infinite times for the
ordinary map (or the 1,8,4,2 cycle for the control, phased by time modulo four).
Each adjacent pair would pass the local rule because no ordinary time has
an infinite successor. The fabricated control path would hit 1 despite the
[verified divisibility invariant](../30-wave/Wave.lean). Internal paths exclude
this splice while allowing infinite lengths.

The open assertion is item 4. This reduction neither assumes it nor derives it
from the explicit odd family above.
