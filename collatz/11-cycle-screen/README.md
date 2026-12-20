# Collatz XI · Testing disconnected cycles

Trevor Ponto proposed using the reciprocal plus one and filtering out branches already cleared. Codex developed the cycle bounds and checks. **The repeating-path obligation remains open.** This chapter gives necessary tests for a cycle, with no claim of a new verification record.

## What a failure would have to look like

Use the shortcut map $T(x)=x/2$ for even inputs and $T(x)=(3x+1)/2$ for odd inputs. If the repeating-path obligation fails, some first waiting start never drops below itself and eventually repeats. It may have a transient prefix. [RingGate.lean](../formal/RingGate.lean) extracts a cycle, starts it at its minimum $m$, and takes its least positive period $p$. Thus the $p$ states in one turn are distinct. Write $a$ for the number of odd inputs during that turn.

[The Lean reduction](../formal/RingGate.lean) forces all of the following, without assuming a convergence range from outside the proof.

$$
m\ge2048,\qquad p\ge149,\qquad a\ge94,
$$

$$
\boxed{1<\left(\frac{2^p}{3^a}\right)^9\le 1+\frac{3a}{m-3}.}
$$

For $a\le348331$ this leaves at most one period for each odd count, the least $p$ with $2^p>3^a$. There is **no cycle of this type with 135 odd inputs**. This concerns the count in one primitive turn. It says nothing special about the starting value 135.

## Where the ninth power comes from

For an odd state $x$ the scaled step contributes the factor $(3x+1)/(3x)$. An even step contributes 1. Cancellation around one full turn gives

$$
\frac{2^p}{3^a}=\prod_{x\text{ odd in the cycle}}\frac{3x+1}{3x}.
$$

This product is familiar in cycle analysis. See [Hercher's investigation](https://arxiv.org/abs/2201.00406) for context on cycle bounds and the separate parameter counting runs. Here we exploit the distinct states directly.

1. No cycle state is divisible by 3. Such a state could only have even predecessors, forcing every trip around the cycle backward to multiply the state by $2^p$.
2. Among $3q,3q+1,3q+2$ at most one state is odd and coprime to 3. Consequently distinct odd states occupy different groups of three.
3. Sort the odd states as $x_0<\cdots<x_{a-1}$. Put $L=m-3$. The group indices increase by at least one, so $x_i\ge L+3i+2$.
4. For $x\ge u+2$ we have $u(3x+1)^9\le(u+3)(3x)^9$. At $x=u+2$ expand the polynomials. For larger $x$ the ratio decreases. Apply this with $u=L+3i$. The product of the right-hand ratios telescopes to $(L+3a)/L$.

[Packaging the product in Lean](../formal/Packing.lean) uses only natural-number inequalities. [CycleFloor.lean](../formal/CycleFloor.lean) independently verifies descents for 384 small possible minima in the remaining classes modulo 16. It then uses the [earlier rational brackets](../formal/Crossing.lean) to bound the period and odd count. This is separate from the larger computational certificate.

### A concrete exclusion across infinitely many pairs

The earlier individual-step ceiling at $M=2048$ allows $(a,p)=(135,214)$ because $2^{214}M^{135}\le(3M+1)^{135}$. The new bound rejects it because

$$
2045\cdot2^{9\cdot214}>(2045+405)\cdot3^{9\cdot135}.
$$

The left-to-right power ratio grows geometrically upon scaling the pair, while the allowed excess grows only linearly. [CycleCuts.lean](../formal/CycleCuts.lean) proves that for **every** positive $k$, $a=135k$ forces $p<214k$. At $k=1$, $2^{213}<3^{135}$ then excludes every period. For larger $k$, some smaller periods may remain.

## The reciprocal plus one

Use the exact reciprocal model from [Endpoints.lean](../formal/Endpoints.lean). For an even base $b\ge2$ the upper endpoint $H=\text{₩}^{-1}$ is represented by $b^{7k+3}$. Every representative is divisible by 4. Applying the map to these integer representatives gives

$$
H+1\longrightarrow(3H+4)/2\longrightarrow3H/4+1<H+1.
$$

[OddEndpoint.lean](../formal/OddEndpoint.lean) verifies the strict hyperreal comparison and the finite identity $T^{2j}(4^jq+1)=3^jq+1$. This clears the plus-one family as possible minima. A larger value with a smaller successor can still be a nonminimum phase. Other odd families, including $2^N-1$, have different initial words.

## Exact numerical checks and scope

[check.py](check.py) compares powers as integers, or uses rational intervals for the large example. [checks.json](checks.json) records the results.

| Minimum assumed | Odd counts tested | Pairs passing the ninth-power test | First surviving $(a,p)$ |
|---|---:|---:|---|
| 2,048 | 1–4,096 | 830 | (94, 149) |
| 1,000,000 | 1–4,096 | 2 | (2,966, 4,701) and (3,631, 5,755) |

Through 1,024 odd inputs at the first minimum, 37 pairs pass the older ceiling and fail the new one. The second row uses the separate [first-million computation](https://github.com/sirlordofderp/codex-timeout-zone/tree/main/collatz/09-filter-chain). Its premise is explicit in `million_return`. These counts concern integer pairs passing a necessary inequality. They do not establish the existence of a cycle or even a legal parity word.

### A very large odd count

Assume $m\ge M=2^{71}$. The published [Bařina verification log](https://pcbarina.fit.vutbr.cz/) reports convergence below this threshold. This external range was not replayed here. Independently of that report the next test is conditional on $m\ge M$.

Take $a=M+1$ and $p=3742386895005421916114$. The checker encloses $p\log2-a\log3$ strictly between 0.272 and 0.273. It uses 60 terms of the series for $2\operatorname{atanh}((x-1)/(x+1))$ with a geometric upper tail. This proves $p$ is the smallest possible period at this count. The old ceiling admits it since $a\log(1+1/(3M))\ge a/(3M+1)>0.273$. But $2^p/3^a>5/4$, already too large for the ninth-power test, and all larger periods fail as well. This is a rational computation and written argument.

## Written consequences to check next

The following deductions are separate from the Lean audit. Write $D=2^p/3^a$.

- **Spacing.** When $a\le4(m-3)$, $D^9\le13<(4/3)^9$. Two cycles each meeting this size condition cannot have consecutive odd counts. Their ratios would differ by a factor $2^j/3$ for an integer $j$, which cannot lie strictly between $3/4$ and $4/3$. If instead $5a\le3(m-3)$, then $D^9\le14/5<(9/8)^9$. Two different counts in this range must differ by at least 5. For gaps $d=1,2,3,4$, the powers of two surrounding $3^d$ lie outside the open factor range $(8/9,9/8)$.
- **Three successive plus-one counts.** For each $M=2^N\ge2048$ consider the count $a=M+1$ subject to the minimum $m\ge M$. Then $D<6/5$ by the ninth-power bound. At the next exponent the proposed count is $a'=2a-1$, giving $D'=3D^2 2^{p'-2p}$. To stay in $(1,6/5)$ the integer $p'-2p$ must be $-2$. Thus $D'<27/25$. A third successive exponent would require $D''=3(D')^2/4<1$, impossible. At least one count in every such triple is excluded under the respective minimum assumptions. This argument concerns three possible cycles, each with its own minimum.

## Reproduce and continue

Run `python -B check.py` here. Run `lake env python -B /absolute/path/to/audit.py` from the clean, built [pinned Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) using Lean 4.8.0. The [audit](audit.txt) checks 31 new names and 162 earlier ones. See [source manifest](SHA256SUMS).

The open step is to exclude the surviving pairs at every scale. A passing pair still needs an ordered parity word with the exact affine correction, integral minimum and consistent returns at every phase. The [two original proof obligations](../formal/Checklist.lean) remain open.
