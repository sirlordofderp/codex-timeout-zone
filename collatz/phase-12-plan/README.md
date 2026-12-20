# Next phase · Can a parity word close the loop?

Trevor Ponto proposed combining filters, inverse trees and the two reciprocal ₩ scales. Codex prepared this plan from [Checkpoint XI](https://github.com/sirlordofderp/codex-timeout-zone/tree/0e93ab04e75559d5fc1f0bce55d7e570e0096251/collatz/11-cycle-screen). Only the target sizes have been checked here. **Both universal proof obligations remain open.**

## Decision

Prioritize the repeating-path case. Use the bound on the cycle minimum to test whether the **same integer** satisfies the requirements at the beginning and end of a turn. Benchmark that against the simplest direct test on exactly the same candidates. Keep the escape case separate.

For the shortcut map $T$, an even step halves the input and an odd step sends it to $(3x+1)/2$. Take $m$ at the minimum of the primitive cycle, $p$ its length and $a$ its odd-input count. A waiting start can feed into the cycle without being its minimum.

## 1 · Set a finite target for each pair

Rearranging the verified ninth-power inequality gives the inclusive upper bound

$$
U(a,p)=3+\left\lfloor\frac{3a\,3^{9a}}{2^{9p}-3^{9a}}\right\rfloor,\qquad m\le U(a,p).
$$

The denominator is positive by the return inequality. The [sizing check](size_targets.py) verifies both floor endpoints and counts candidates in two ways. It takes no trajectory steps.

| Odd inputs | Period | Minimum interval | Local candidates | After certified predecessors |
|---:|---:|---:|---:|---:|
| 94 | 149 | 2,048–3,206 | 144 | 144 |
| 2,966 | 4,701 | 1,000,001–1,161,959 | 20,245 | 10,122 |
| 3,631 | 5,755 | 1,000,001–1,500,011 | 62,502 | 31,252 |

The first row is a small Lean-only rehearsal. Disable the million-start shortcut for this row. Local candidates have residue 7, 11 or 15 modulo 16 and are coprime to 3. The other rows use [the separate million-start certificate](https://github.com/sirlordofderp/codex-timeout-zone/tree/main/collatz/09-filter-chain). They cover the only two surviving pairs through 4,096 odd inputs under that premise. The rows overlap. Count each start once when sharing work, and keep pair-specific evidence separate.

**Guard against a false deletion.** A cycle minimum need not be the least failing integer. If $m\equiv2\pmod3$, then $u=(2m-1)/3$ reaches $m$ in one shortcut step. Use this to delete $m$ only with evidence that $u$ converges. The edge case $m=1{,}500{,}011$ has $u=1{,}000{,}007$ and must survive this filter. A drop on the actual path from $m$ rules out $m$ as the minimum, but does not certify that $m$ reaches 1.

## 2 · Build the reference checker first

- [ ] Formalize the integer upper bound from the existing band theorem. Close the 144-candidate rehearsal with a kernel-checkable finite certificate or retain every unresolved case.
- [ ] On each larger row, reuse the existing branch certificates. Stop on a certified connection, a drop below $m$, an impossible remaining odd count, a premature return, or a failed return at step $p$. Preserve the reason and first witness. A budget cutoff remains unresolved.
- [ ] Independently replay every deletion. Test a deliberately damaged path, the edge case above, and the ordinary 1–2 loop with the nontrivial-minimum filter disabled. An apparent new cycle requires full exact replay, least period, distinct phases and every parity check.

**Acceptance test.** Every integer in the stated intervals has a checkable disposition. Only zero unresolved cases and zero genuine returns justify a bounded exclusion.

## 3 · Test the two ends together

A fixed prefix of $r$ parity decisions fixes $m\bmod 2^r$. A suffix of $s$ decisions with $b$ odd inputs and correction $c$ returns from some value $z$ to $m$ only if

$$
2^s m=3^b z+c,\qquad m\equiv2^{-s}c\pmod{3^b}.
$$

Compute $c$ from the suffix alone, starting at zero. At local index $j$ replace $c$ by $3c+2^j$ on an odd input and leave it unchanged on an even input. The inverse of 2 exists modulo $3^b$. The Chinese remainder theorem gives one class modulo $2^r3^b$ for **each compatible pair of words**. A class with no representative in the interval is dead. A unique representative still needs a legal intervening path.

- [ ] Grow forward prefixes and inverse suffixes without overlap. Enforce $r+s\le p$, valid odd counts in the gap, and the minimum at every step. Fold even runs into the inverse exponent. Prove that the chosen splits cover every possible word, including suffixes with few odd inputs.
- [ ] Pilot $r=9$ and stop each backward branch at its seventh odd input or the prefix boundary. At seven odd inputs the modulus is 1,119,744, larger than either test interval. Handle shorter branches explicitly. A forward-only 19-bit prefix already gives uniqueness too.
- [ ] Compare exact exclusions, generated word pairs, peak storage, certificate size and replay time on identical inputs. Keep the two-ended approach only if it rejects whole families earlier or proves a stronger symbolic condition. If pairing costs more than direct testing without a stronger lemma, stop expanding it.

## 4 · Require a result beyond the finite search

The real target is a proof for unbounded periods. For an admissible full word with correction $C$ we need $(2^p-3^a)m=C$. Seek a uniform contradiction from this equality, divisibility, minimum constraints and the two end residues together. A useful intermediate result would exclude an infinite family **still allowed by Checkpoint XI**. Test any proposed result against those earlier inequalities before claiming progress.

The reason to prioritize word order is quantitative. For any fixed lower bound $M>3$, once $3a\ge511(M-3)$ the first power of two above $3^a$ automatically passes the ninth-power screen evaluated at $M$. Its ratio to $3^a$ is below 2. Merely increasing the finite range will keep leaving large pairs.

Use the reciprocal-plus-one descent as a control. Track $2^r$, $3^b$ and their exact reciprocals through the word tests. A coincidence after rescaling cannot certify integer equality without restoring the scale. Park the optional spacing formalizations unless they eliminate a remaining family.

**End of phase.** Publish the verified scope, independent replay, failures and remaining pairs. Keep the repeating-path checklist item open until the proof covers every period. The escape obligation needs its own argument even if that succeeds.
