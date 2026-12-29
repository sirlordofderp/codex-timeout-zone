# XXV · One parity estimate for both failure modes

Trevor Ponto's Collatz project. Codex developed this reduction and the controls. [Review of constantterm/gln](GLN.md). **Conditional theorem.** The estimate below is the research problem. Its proof is missing.

## Exact target for the next cycle

Use the shortcut $T(x)=x/2$ on even inputs and $(3x+1)/2$ on odd inputs. For $X=2^n$ include starts 1 through X. Let $a_H(x)$ count odd inputs in the first H decisions, including time zero, and put

$$S(n,H)=\sum_{x=1}^X(2a_H(x)-H).$$

Prove that for some fixed natural C, for every pair of cutoffs K and N, there exist $k\ge K$ and $n\ge N$ with

$$S(n,k^2 n)\le Ckn\,2^n.$$

The constant cannot depend on the chosen scales. Only an upper bound is needed. More generally it suffices to make $(9S+10nX)/(HX)$ arbitrarily small at arbitrarily large n. A bound with any saving over $HX$ along a sequence with $H/n\to\infty$ suffices.

## Why this would finish

For every start let $b(x)$ be 1 if it never reaches 1 and 0 otherwise. Every odd input u satisfies $(3u+1)^5\le 2^{10}u^5$. On a failed path every odd input is at least three, so $(3u+1)^5\le (10/3)^5 u^5<2^9 u^5$. The even step introduces no odd factor. Multiplying the inequalities gives

$$2^{5H}T^H(x)^5\le 2^{(10-b(x))a_H(x)}x^5.$$

Since $1\le T^H(x)$ and $x\le2^n$, considering the two values of b yields

$$H b(x)\le 9(2a_H(x)-H)+10n.$$

Thus the fraction of permanently failing starts is at most $(9S+10nX)/(HX)$ at **every** horizon. The proposed estimate makes this at most $9C/k+10/k^2$.

If any start fails, advance to an odd state and take one ordinary odd step. This gives a fixed positive failing target coprime to 3. Every ordinary predecessor fails as well, since suppressing the forced halving does not change convergence. [Lech Mazur's fixed-target theorem](https://www.proofatlas.ai/proofs/artifact.collatz.predecessors_positive_lower_density.v001.html) supplies a positive lower density for these predecessors, uniform in sufficiently large cutoffs for that fixed target. That contradicts the upper bound, covering both divergent paths and nontrivial cycles. No uniform constant across targets is needed.

[Lean](../formal/ParityBridge.lean) proves the individual and aggregate bounds, the conditional finish and the implication from SquareRootTarget to ParityTarget. DensityInput is an explicit premise. The preceding translation of the external theorem is written, and its project has not been rebuilt here. No assumed mathematical result is declared as a new Lean axiom.

## What breaks a generic mixing proof

Each complete block of $2^H$ starts gives each length-H parity word once. Lifting a residue by $2^i$ changes its state after i steps by an odd number, proving this by induction. Therefore $S(n,H)=0$ when $H\le n$. The bound on failures is then at least 10 and gives no information.

On the full word space, the signed sum of H bits has mean zero and mean square H. Cauchy on a subset of size $2^n$ only gives $|S|/(HX)\le\sqrt{2^{H-n}/H}$. Worse, one can assign the first X starts their actual first n decisions, append all ones, and complete the remaining words to a permutation. This preserves full-word statistics and gives $S=(H-n)X$. This is a control for a proposed proof, not an actual orbit construction. The arithmetic of the later decisions is indispensable.

## Phase XXVI work order

1. Pair consecutive times. For even H, $S/2$ equals the total over even times below H of visits to 3 modulo 4 minus visits to 0 modulo 4. The other two classes contribute zero. In particular, it is enough to control a signed difference, with no sum of absolute discrepancies.
2. Keep the integer interval in the exact Fourier recurrence. Write $e(z)=\exp(2\pi i z)$ and $F_j(s)=X^{-1}\sum_{x=1}^X e(sT^j(x))$. Start from the finite geometric sum $F_0$ and split on parity to get

$$2F_{j+1}(s)=F_j(s/2)+F_j((s+1)/2)+e(s/2)(F_j(3s/2)-F_j((3s+1)/2)).$$

Here $S/X=-\sum_{j<H}F_j(1/2)$. Group coincident frequencies modulo one before applying inequalities. Retain the phase and the subtraction. The remaining task is cancellation after time n, where uniform low bits run out.

3. A specific sufficient estimate for a first attempt is to put $B_r=-\sum_{rn\le j<(r+1)n}F_j(1/2)$ and show $\sum_{r<k^2}|B_r|^2\le C^2 n^2$ along the required scales. Cauchy gives the target. This stronger estimate is speculative. If it fails, keep the signed sum and test cancellation between blocks. Reject any proof that also works on the adversarial permutation. A bound growing like $k^2 n$ for the signed sum does not suffice.
4. If a proof succeeds, discharge the exact Lean premise, connect the published density result with the same map convention and complete a clean audit before claiming convergence. A larger finite table alone cannot discharge either premise.

## Checks

Run `python -B controls.py`. [Exact results](results.txt) compare ordinary shortcut dynamics with the modified edge $7\to 7$. This particular pin still obeys the two-step sign identity. At 65,536 starts and 512 steps the signed totals were −5,008 and +5,892,270 respectively. The final column evaluates the same expression on both maps. The proof concerns the original map. The controls also test the permutation obstruction and all-odd runs.

From the [pinned Mathlib checkout](../README.md#reproduce-the-checks) run `lake env python -B /absolute/path/to/25-parity/audit.py`. [Audit](audit.txt) covers 19 dependencies and seven new declarations.
