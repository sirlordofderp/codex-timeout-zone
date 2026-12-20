# Collatz XII · When inverse branches meet

Trevor Ponto proposed combining an inverse tree with the successive filters and reciprocal scales of the Hollow Purple Integer Approach. Codex derived the bounds, formalized the lemmas and built the checks in this chapter. [Original test plan](https://github.com/sirlordofderp/codex-timeout-zone/tree/38765e2d5d65e66dfc8b8c748893d6bdd798a5c4/collatz/phase-12-plan).

**Result.** In this project's checks, a nontrivial primitive cycle needs **at least 4,296 odd inputs**. This finite result uses Python and Lean together. The independent mathematical result is a Lean-checked tenth-power bound that excludes entire families at unbounded periods. Both the general cycle problem and the possibility of escape remain open. No record or priority claim is intended.

Use $T(x)=x/2$ for even $x$ and $(3x+1)/2$ for odd $x$. Take a primitive cycle with minimum $m>1$, period $p$ in shortcut steps and $a$ odd inputs. Set $D=2^p/3^a$. The [cycle extraction](../formal/RingGate.lean) gives a turn with distinct states, even when an initial trajectory has a transient part.

## An inverse-tree restriction for every period

Two different odd inputs can lead to exactly the same next odd state. The simplest pair is $x,4x+1$. A cycle cannot contain both. Under the shortcut map,

$$
T^2(4x+1)=3x+1,\qquad T(3x+1)=T(x).
$$

On periodic states with common period $p$, applying $T^{p-1}$ to an equality of successors gives equality of the states. That would force $3x+1=x$. This observation has a quantitative consequence.

1. All cycle states are coprime to 3. Replace each odd visit $x\equiv5\bmod24$ by its index $y=(x-1)/4$. Leave the others at $y=x$. The replacement gives $y\equiv1\bmod 6$, so only the residues $1,7,11,13,17,19,23$ modulo 24 occur. A collision between changed and unchanged indices would be the forbidden pair. [Sibling.lean](../formal/Sibling.lean) proves injectivity.
2. Number those seven residues in order from 0 to 6, adding seven per complete block of 24. Write $s(y)$ for that number. It satisfies $|24s(y)-7y|\le48$. From $y\le x\le4y+1$, $x\ge m$ and $m\ge2048$, the shifted indices $j=s(y)-\lfloor m/16\rfloor$ are distinct nonnegative integers with $L+10j+9\le3x$, where $L=\lfloor m/2\rfloor$.
3. Sort the actual odd visits $x_0<\cdots<x_{a-1}$. For the first $i+1$ visits, at least one index is at least $i$. Thus $L+10i+9\le3x_i$ even though the replacement may change the order.
4. For $u+9\le v$ we have $u(v+1)^{10}\le(u+10)v^{10}$. Apply this at $u=L+10i$ and $v=3x_i$. Multiplying the inequalities telescopes. Using the [exact product around the turn](../formal/Packing.lean), [Tenth.lean](../formal/Tenth.lean) proves

$$
\boxed{L(2^p)^{10}\le (L+10a)(3^a)^{10}}.
$$

Keep both bounds. The [ninth-power test](../formal/RingGate.lean) gives $D^9\le1+3a/(m-3)$. It can be tighter when $D$ is near 1. In the three planned finite cases it supplies the smaller interval.

### A strict separation for arbitrarily large periods

[PowerSeparation.lean](../formal/PowerSeparation.lean) proves the following statement for **every** $M\ge4$ and integer $b\ge16384$. Put $a=(M-3)(2b)^9$. There is a period $p$ satisfying

$$
b\,3^a\le 2^p<2b\,3^a.
$$

The ninth-power screen at $M$ accepts this pair because $(M-3)D^9<a$. Yet for every $m\ge M$,

$$
\lfloor m/2\rfloor+10a < \lfloor m/2\rfloor b^{10}\le \lfloor m/2\rfloor D^{10}.
$$

This contradicts the tenth-power bound. The theorem separates two necessary tests. It makes no assumption that these pairs come from legal words. It excludes the specified periods, leaving other periods for the same odd counts to be tested.

**Where this stops.** For fixed $M$, the first power of two above $3^a$ gives $1<D<2$. Once $3a\ge511(M-3)$ and $10a\ge1023\lfloor M/2\rfloor$, both inequalities at $M$ accept that choice. This applies even to counts $a=2^j+1$ for large $j$. As a *starting value*, $2^j+1$ drops after two steps for $j\ge2$ by [OddEndpoint.lean](../formal/OddEndpoint.lean). A count in a proposed word has a different role.

## What was actually checked in the intervals

[IntervalCut.lean](../formal/IntervalCut.lean) proves the inclusive upper endpoint

$$
m\le U(a,p)=3+\left\lfloor\frac{3a\,3^{9a}}{2^{9p}-3^{9a}}\right\rfloor.
$$

Lean computes all three endpoints, raises the minimum to 3,207 and excludes 94 odd inputs for all periods without a million-start premise. The other rows use convergence through one million. We replayed the [Chapter IX bridge certificates](https://github.com/sirlordofderp/codex-timeout-zone/tree/38765e2d5d65e66dfc8b8c748893d6bdd798a5c4/collatz/09-filter-chain) and also checked this premise independently by strong induction using ordinary Collatz steps.

| $a$ | $p$ | Inclusive minima | Rejected locally | Certified predecessors | Drops left to verify | Longest first drop |
|---:|---:|---:|---:|---:|---:|---:|
| 94 | 149 | 2,048–3,206 | 1,015 | 0 | 144 | 80 |
| 2,966 | 4,701 | 1,000,001–1,161,959 | 141,714 | 10,123 | 10,122 | 224 |
| 3,631 | 5,755 | 1,000,001–1,500,011 | 437,509 | 31,250 | 31,252 | 224 |

The local conditions are $m\bmod16\in\{7,11,15\}$ and $3\nmid m$. For $m\equiv2\bmod3$ the odd predecessor $(2m-1)/3$ reaches $m$ in one shortcut step. We remove the candidate only if this predecessor has a convergence certificate. The upper endpoint 1,500,011 has predecessor 1,000,007 and stays in the test.

Each remaining start drops strictly below itself. This rules it out as the minimum of its own cycle. The overlapping rows use **31,396 distinct starts**, all resolved with no returns. [drops.zlib](drops.zlib) stores one byte per first-drop time before compression, in increasing order after the stated filters, with shared starts stored once. The verifier rechecks every earlier step and repeats the checks for the shared interval at its own period. A wrong first witness, a short stream and a trailing witness all fail verification.

For $M=1{,}000{,}001$ and $a\le4296$ the ninth bound forces $D<2$, so $p$ must be the bit length of $3^a$. The exact integer sweep leaves only the two large rows through 4,096 and eliminates 4,097–4,295 directly. The next pair $(4296,6809)$ passes both bounds at $M$ and has $U=1{,}876{,}997$. We leave that interval open. The [replay results](checks.json) include the endpoints and counts. The finite sweep is a computational certificate outside the Lean kernel.

## Did matching the ends help?

A prefix of $r$ decisions fixes $m\bmod 2^r$. For a suffix of $s$ decisions with seven odd inputs, starting at $z$ and ending at $m$, the exact identity is $2^s m=3^7z+c$. Start $c$ at zero. On an odd step at zero-based position $i$, replace it by $3c+2^i$. This gives $m\equiv 2^{-s}c\bmod 3^7$. All divisions here are exact integer identities or modular inverses.

With $r=9$ the two large rows have more than seven odd inputs remaining even if all nine prefix steps are odd. Thus every legal word has a disjoint suffix ending its backward scan at the seventh odd input. The product modulus is $512\cdot2187=1{,}119{,}744$. Each class has at most one representative in the interval.

There is a reason the projected suffix test loses. For every odd $y>1$ coprime to 3, choose $e$ from 2 through 7 with $2^ey\equiv4\bmod9$. Those six powers run through all units. Then $z=(2^ey-1)/3$ is odd, greater than $y$ and congruent to 1 modulo 3. Its forward path to $y$ takes $e$ steps and never falls below $y$. Repeat seven times. Thus **every surviving minimum admits a local suffix** of at most 49 steps. The intervening odd and even budgets both fit. We can project onto all unit residues and exhibit a witness for each retained representative. This covers all possible suffix classes without enumerating every word. There is no presumption that this suffix connects to the actual prefix.

| Method | Prefix drops on large rows | Forward steps outside prefix | Peak traced bytes | Search seconds | Replay seconds |
|---|---:|---:|---:|---:|---:|
| Direct | 0 | 373,151 | 2,597,205 | 0.138 | 0.134 |
| 19-bit forward | 26,471 | 66,440 | 7,436,093 | 0.185 | 0.120 |
| 9-bit forward and seven odd backward | 18,881 | 145,921 | 5,643,189 | 0.293 | 0.131 |

All three use the same small direct rehearsal. The forward methods cache 20,200 and 101 distinct prefix nodes respectively. The two-ended run paired 38 prefix classes with 1,458 suffix classes. Of 55,404 pairs, 30,663 were empty and 12,370 already filtered. All 12,371 remaining representatives passed the suffix test. **Keep direct checking for these intervals.** All three produced identical first-drop bytes and a 10,965-byte compressed certificate. [Timings](benchmark.json) are single local runs, excluding the shared base and pair checks. A repeat reversed the first two speeds (0.177 seconds direct and 0.168 forward). Direct checking used the least traced memory both times, and the two-ended test took longest both times. Peak Python allocations were traced in separate runs. Replay times cover decompression and interval verification. The test includes the short cycle at 1, rejection of a doubled turn and reciprocal-plus-one controls.

## Reproduction

Run the following from this chapter with Python 3.10 or later.

~~~sh
python -B verify.py
python -B compare.py
~~~

[verify.py](verify.py) imports no search code. Its ordinary-step base check fails if the budget expires. [compare.py](compare.py) compares the exact witnesses and deterministic counters. Use its `--build` option only to regenerate the local certificate and machine-dependent measurements.

For Lean use a clean, built Mathlib checkout at commit `b5eba595428809e96f3ed113bc7ba776c5f801ac` and Lean 4.8.0. From that checkout run `lake env python -B /absolute/path/to/audit.py`. The [runner](audit.py) rebuilds in a temporary directory with trust level zero. The runner stages PowerSeparation.lean as Separation.lean to reproduce the original standalone audit. The earlier, unrelated module called Separation.lean remains untouched. The [log](audit.txt) records source hashes and permitted axiom dependencies. The 218 checks include 193 earlier results and 25 additions across four files. The [manifest](SHA256SUMS) covers the scripts, results, documentation and formal sources.

**Next question.** Can the inverse restriction constrain which *middle* connects a real prefix to a real suffix? A useful test must reject at least one family that passes both power bounds. Simply projecting longer suffixes has the same obstruction whenever the construction fits the available step and odd counts.
