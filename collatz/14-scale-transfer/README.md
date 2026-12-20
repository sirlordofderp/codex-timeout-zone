# Collatz XIV · A smaller start before a crossing

Trevor Ponto proposed combining inverse branches with the reciprocal scale. Codex derived the arguments, wrote the Lean proofs and implemented the checks. [Original plan](https://github.com/sirlordofderp/codex-timeout-zone/tree/8d93c52b084f76081cc4952d7cca0a5dddf0232b/collatz/phase-14-plan).

**Main theorem.** Suppose $n\ge3^K$ and a smaller positive start meets its trajectory within $K$ shortcut steps on **each** side. A possibly different smaller start reaches that same meeting point with every required prefix and endpoint scale inequality. Thus a simple meeting rules out both kinds of minimum defined below. The bound varies with $n$. This result does not force the meeting to exist.

The depth-12 experiment removes **25.7531%** of the density remaining after the earlier filters and 12 forward decisions. A separate construction survives the depth-27 test for arbitrarily long initial climbs. The escape and cycle problems both remain open. No priority claim is made.

## Why restarting works

Write $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Let $a_t$ count odd inputs in the first $t$ steps and $P_t=3^{a_t}/2^t$ be the reciprocal of the moving unit.

* **LeastAbove** is the least positive start for which every $P_t\ge1$, if one exists. [Chapter V](https://github.com/sirlordofderp/codex-timeout-zone/tree/8d93c52b084f76081cc4952d7cca0a5dddf0232b/collatz/05-hollow-purple) shows how a nonrepeating positive trajectory would supply a start with that property.
* **LeastMiss** is the least positive start failing to reach 1, if one exists. The two minima need not be identified.

Suppose $T^i(n)=T^j(y)$ with $0<y<n$. For LeastMiss, convergence of $y$ settles $n$. For LeastAbove, if all earlier $P_h(y)\ge1$ and $P_j(y)\ge P_i(n)$, identical subsequent decisions give $P_{j+s}(y)\ge P_{i+s}(n)$ at every future time. This contradicts minimality. [Transfer.lean](../formal/Transfer.lean) proves the rule. [Filters.lean](../formal/Filters.lean) checks that the earlier modulo-144 and neighboring-start filters also apply to LeastAbove, including the case where the immediate neighbor starts even.

### The window theorem

[NormalizePath.lean](../formal/NormalizePath.lean) proves the following without a finite convergence assumption. For $t\le K$, use a common denominator to write

$$
2^K T^t(x)=S_t(x)x+E_t(x),\qquad S_t=2^{K-t}3^{a_t},\qquad 0\le E_t<3^K .
$$

The error bound follows by induction from $C_t+2^t\le3^t$ for the ordinary affine correction $C_t$, since $E_t=2^{K-t}C_t$.

1. If $S_j(y)<S_i(n)$ then $S_j(y)+1\le S_i(n)$. The gap contributes at least $n$ to the scaled comparison. As $E_j(y)<3^K\le n$, the two endpoints cannot agree. So the endpoint scale condition holds automatically.
2. If a prefix of $y$ has $P_h(y)<1$, then $S_h(y)+1\le2^K$. The same estimate yields $0<T^h(y)<n$. Restart there. The endpoint is unchanged and the remaining length is strictly shorter.
3. Induction terminates at a positive start below $n$ with no offending prefix. The first step applies again. This proves **normalize_meeting** and **bounded_meeting_ban**.

In particular $3^{27}=7{,}625{,}597{,}484{,}987$. The [previous scan](https://github.com/sirlordofderp/codex-timeout-zone/tree/92a30493bb7daec074e1f17ad837195ea282e7ee/collatz/13-loop-verifier) puts a possible least failure above $10{,}259{,}603{,}128{,}319$. A start that never crosses cannot drop, so that same range applies. The Lean corollary **window_27** takes the numerical lower bound as an explicit hypothesis.

**Example.** The nine decisions OEOOOOEOE take 1,452,777 to 2,068,507. The first two decisions have multiplier $3/4$, disqualifying this path as a direct scale witness. Restarting at 1,089,583 leaves seven decisions with the required inequalities.

## Infinite families and the obstruction

[Merge231.lean](../formal/Merge231.lean) verifies for every $k\ge0$

$$
T^{11}(2048k+231)=2187k+248=T(1458k+165).
$$

None of those first eleven forward prefixes crosses. When $9\mid k$ the larger start passes both earlier filters. This rules out the family as either least start. It does not certify convergence of every member.

[Transfer.lean](../formal/Transfer.lean) also handles arbitrarily many consecutive odd predecessors. For either minimum, every $x=T^i(n)$ satisfies

$$
3^j\mid x+1 \quad\Longrightarrow\quad 2^j(x+1)\ge3^j(n+1).
$$

Otherwise the odd run starting at $2^j(x+1)/3^j-1$ supplies a smaller witness. For $x\equiv2\bmod3$ this gives $2x\ge3n+1$. Equality is possible immediately after the first odd step and gives the original start back.

[ReachLimit.lean](../formal/ReachLimit.lean) supplies three checks on the strategy.

* For odd $x$, $2(T(x)+1)=3(x+1)$. Advancing one odd step while adding one inverse odd step preserves the divisibility and strict violation test exactly. Rechecking those pairs adds no coverage.
* Every $j$-step path from $y$ to $x$ satisfies $2^j(x+1)\le3^j(y+1)$. Consequently, once $2^d(x+1)\ge3^d(n+1)$, no smaller start can reach $x$ in at most $d$ steps. On an escaping orbit this eventually holds for **every fixed** $d$.
* For a repeating path with transient length $t$ and period $p$, every possible forward meeting has a representative before $t+p$. The other path's length remains unrestricted. The control checks all 32,640 pairs $1\le y<n\le256$. Their first common states include 32,131 transient meetings and 509 on the ordinary two-state loop.

### An explicit family that gets past depth 27

[controls.py](controls.py) checks the progression

$$
n=89241795446991486975+1023490369077469249536k,\quad k\ge0.
$$

This is exactly $3^{27}\mid n$ and $2^{27}\mid n+1$. The first 27 inputs are odd. For each of the first 28 states, including time zero, the program explores all inverse paths of lengths 1 through 27. There are 555,043 nodes with multiplicity. Each state is affine in $k$. At each branching decision the slope is still divisible by 3, so the same inverse choices apply throughout the progression. Every inverse result has constant and slope at least those of $n$. Only the 27 retracings have equality at $k=0$.

For any $b\ge27$ select the subfamily satisfying $n+1=2^bq$ with odd $q$ and $3^b q\equiv3\bmod4$. It exists by the Chinese remainder theorem, since this fixes $n$ modulo $2^{b+2}$ independently of $3^{27}\mid n$. These starts also pass the old filters. At each $27\le i\le b$, **run_limit** rules out all smaller starts at inverse depths $j\le i$. The computer check and this argument together give arbitrarily long climbs with no smaller meeting at inverse depth 27. The starting number varies with the length. This says nothing about survival forever by any fixed start.

## Exact experiment and replay

[scan.py](scan.py) fixes $n\ge10{,}259{,}603{,}128{,}320$ and both lengths at most 12. It groups inputs modulo $2^{12}$, rejects a forward crossing and applies the older filters. A crossing in this window also forces descent for these starts by the common-scale estimate. The search then compares two independent constructions of the same residue sets.

1. Grow both possible inverse edges, splitting the progression modulo 3 when required. Replay its parity, coefficients and exact endpoint forward.
2. Enumerate the binary parity words separately. For forward data $(i,A,C)$ and alternate data $(j,B,D)$ the equality is $2^iBy=2^jAn+2^j C-2^iD$. Divisibility by $B$ is sufficient for integral $y$ because the remaining power of two cancels using the integral forward endpoint. The result has the required parity word since odd $B$ fixes $y$ uniquely modulo $2^j$. The sign of $n-y$ is uniform above the floor because the correction difference has magnitude below the floor.

Nested ternary residue classes are counted only once. The weights below have denominator $2\cdot2^{12}3^{12}$. For a binary class where the neighbor test still needs another bit of the odd quotient of $n+1$, exactly half pass, independently of the ternary residue. This also holds when the initial odd run extends past the binary window by conditioning on its exact length. The numbers are **density weights**, not counts of individual starts.

| Stage | Weight |
|---|---:|
| After the modulo-144 and neighbor tests | 302,330,880 |
| After also requiring no crossing through 12 | 106,878,690 |
| Removed by a smaller meeting at inverse depth at most 1 | 12,400,290 |
| Removed at depth at most 6, cumulative | 23,160,330 |
| Removed at depth at most 12, cumulative | 27,524,610 |
| Still unresolved by this combination | 79,354,080 |

The scan replayed 685,261 path witnesses including overlaps. Of these, 457,346 had an offending prefix. The two coverage totals agree at every tested depth, as predicted by the window theorem. The excluded share is $11327/43983$ of the forward survivors.

Run these with Python 3.10 or later and compare against [scan.json](scan.json) and [controls.json](controls.json).

~~~sh
python -B scan.py
python -B controls.py
~~~

From a clean built Mathlib checkout at commit `b5eba595428809e96f3ed113bc7ba776c5f801ac` with Lean 4.8.0, run `lake env python -B /absolute/path/to/audit.py`. The [runner](audit.py) rebuilds with trust level zero. The [audit](audit.txt) covers 32 additions and 149 earlier checks on this dependency path. The Python counts and the 27-step progression enumeration are separate from the Lean proofs. See the [SHA-256 manifest](SHA256SUMS).

## Next decision

Stop increasing a fixed depth. Test variable-length inverse words that include an even step and compare their exact scaled corrections. Start just after the odd run in the family above. A useful argument must handle an unbounded family of lengths and explain how the chosen inverse depth keeps up with the forward state. For repeating paths keep the transient and the complete turn. Neither of the two universal proof obligations has been discharged.
