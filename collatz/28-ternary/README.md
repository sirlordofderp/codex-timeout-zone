# XXVIII · A single ternary residue

Trevor Ponto's Collatz program. Dave proposed separating the late contribution and exploiting the ternary reset. Codex derived the modulus-nine test, its finite guarantee and the obstruction below. No priority claim.

**What remains:** show that the probability below has lower limit zero. The finite implication is Lean checked. The asymptotic deductions use outside results and the written passage argument from [XXVII](../27-windows/README.md).

## A nonnegative test

Let $T$ halve an even input and send an odd input to $(3x+1)/2$. Draw odd x from $[2^n,2^{1.001n}]$ with probability proportional to $1/x$. Independently draw j uniformly from 1 through $100n$. Define

$$P_n=\Pr(T^{6n+2j}(x)\equiv8\pmod9).$$

Let $f_n$ be the failure probability for the same launches. Then

$$\frac{11}{150}f_n\le P_n\le f_n+o(1).$$

In particular, the test needs neither a signed subtraction between residue counts nor an estimate of the exact contribution of the early descent. A late pair in the 1–2 loop cannot trigger it.

## Finite side

Two consecutive odd decisions require $x=4u+3$, giving $T^2(x)=9u+8$. Conversely, the four outputs from $4u+r$ in order of r are $u,3u+1,3u+2,9u+8$. Thus a hit has exactly three disjoint sources:

$$T^2(x)\equiv8\pmod9\quad\Longleftrightarrow\quad
x\equiv3\pmod4\ \text{or}\ x\equiv10\pmod{12}\ \text{or}\ x\equiv32\pmod{36}.$$

For any failing $1\le x\le2^{2n}$, let a count the odd decisions through the first $206n$ steps. Every odd input is at least three, so $2^{206n}\le x(10/3)^a$. Since $(10/3)^5<2^9$, this implies $1020n\le9a$. Allow up to $6n$ odds before the window. Partition the rest into $100n$ pairs. Each contributes at most one odd decision plus its endpoint hit indicator. With V hits, $a\le106n+V$, hence $3V\ge22n$.

[Lean](../formal/TernaryTest.lean) checks the forced reset, pair and accumulated counts, failure implication and contrapositive for arbitrary positive starts under the size cap. In fact, by the written proof the same lower bound applies if the start simply avoids 1 through that horizon. This is an aggregation tool. Checking whether an individual computed path reached 1 directly is simpler.

## Why the successful contribution vanishes

Use the levels, good reference events and cemetery convention of [XXVII §2](../27-windows/README.md#2-why-successful-starts-give-vanishing-false-alarms), based on [Tao, Proposition 1.11](https://arxiv.org/pdf/1909.03562). Here is the extra timing step. A segment from u to v taking s shortcut steps on a good reference prefix at level L satisfies

$$|s-\gamma\log_2(u/v)|\le C\sqrt{L\log L},\qquad\gamma=2/\log_2(4/3).$$

Subtract the two endpoint log-height formulas in that prefix. The error is bounded by twice its maximum signed discrepancy times a constant plus the exponentially small correction. Both endpoints lie in the reference prefix on the good event. This segment property depends only on the entrance state and the next passage, so it transfers with the same total variation losses as in XXVII. The initial segment is under the top reference law directly.

Sum over the geometric levels, losing probability at most $O((\log K)^{-c})$ for fixed large K. The log ratios telescope. Thus the launch enters a state at most $K^{1.001}$ by $\gamma(1.001)n+O(\sqrt{n\log n})$ steps. For successful launches only, the finite additional time to reach 1 is bounded by the maximum over the successful states in that fixed finite set. Since $\gamma(1.001)<6$, all such paths reach the loop before the first observation for sufficiently large n. Send K to infinity after n. This proves the upper inequality without presuming the fate of all small states.

By [Mazur's density corollary](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) and the odd harmonic conversion in XXVII §1, any failure forces $\liminf f_n>0$. Consequently $\liminf P_n=0$ is equivalent to universal convergence under these inputs. The sampling law and the order of limits matter.

## How far can a local residue argument go?

Consider the weaker goal of finding a **single** class modulo m that every arbitrarily long expanding parity prefix must visit, without restricting the starting size relative to the length. The negative fixed point −1 forces that class to be −1 modulo m. The negative cycle $-5\to-7\to-10\to-5$ then forces m to divide 4, 6 or 9. Hence no modulus greater than nine works under this local criterion.

To justify testing those negative models on positive integers, fix a length H and add $m2^H q$ to the model's initial value for a large positive integer q. At time $i\le H$ the added amount is $m2^{H-i}3^{a_i}q$. Thus the decisions and residues agree, and every positive-length prefix has slope above one since the words are all odd or repetitions of odd, odd, even. Take q large enough to ensure an actual rise above the launch at all those times. These witnesses are too large to refute the size-capped theorem. This obstruction only concerns the specified local test.

There is also a control for proposed upper bounds. Given any finite menu of moduli, choose M a common multiple also divisible by 18. Pin $a=2M-1$ to itself. The original output is $3M-1$, so every one-step output congruence in the menu survives. The pinned state is 8 modulo 9 and every original predecessor of a is now trapped. This changes the actual integer map. It does not guarantee the same multi-step residue histories. Any proof using only these one-step congruences, even combined with a non-strict upper growth bound, needs an additional input.

## Next attack and reproduction

The three-source identity gives a concrete stop rule. Proving only that consecutive odd pairs disappear leaves two other sources for the unsigned count. Conversely the first source by itself already forces at least $11/150$ on failed paths by the same counting proof with V replaced by the number of double odds. A proof can target this smaller event directly. It must use arithmetic that detects an omitted edge, or independently justify an input that fails on the pinned maps.

Run `python -B controls.py` for the [controls](results.txt). They exhaust the 36 residue calculation and test 64 pin congruences. The same 288 seeded starts as XXVII produced zero observed visits on ordinary dynamics, while the two altered maps produced positive counts. All ordinary samples had already cleared before the first observation in XXVII, so this is a consistency check with reused data. The millions of time slots are dependent. No confidence interval or universal inference follows.

[Audit](audit.txt) checks 42 declarations including five new ones. From the [pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/28-ternary/audit.py`.
