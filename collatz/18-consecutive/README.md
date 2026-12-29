# XVIII · Consecutive starts can be synchronized

Trevor Ponto proposed using the power-of-two line and inverse branches. Codex developed this construction after reviewing [the linked papers and repositories](SOURCES.md). No priority claim. **Collatz is still open.**

Use the shortcut map T, with E halving even inputs and O sending odd inputs to $(3x+1)/2$. The odd count records applications of O.

**Written theorem.** For every positive length L there are positive r, t, a, c with $3\nmid c$ such that, simultaneously for every integer $q\ge0$ and $0\le i<L$,

$$T^t(r+2^t q+i)=c+3^a q,$$

with exactly a odd steps. For every positive z coprime to three one can choose q so that the whole block reaches z at a common time. The time and location may depend on z and L.

**Consequence.** Collatz holds if and only if the starts reaching a power of two have bounded gaps. In particular a single failure would force arbitrarily long consecutive runs of failures, despite arbitrarily long consecutive runs of successes. No average-density estimate here bounds the largest gap.

### Three starts on the power-of-two line

For $r=4,t=5,a=2,c=2$ take $q=14$. Each path uses two odd steps by the meeting.

```text
452 → 226 → 113 → 170 →  85 → 128
453 → 680 → 340 → 170 →  85 → 128
454 → 227 → 341 → 512 → 256 → 128
```

Seven more halvings give 1. This example alone gives no bound on where a block starts.

## Constructing the common path

After t low bits have been chosen, write each current value as $3^a q+c$, with its own a and c. Initially these forms are $q+i$. Choosing the next bit b means replacing q by $2q'+b$ in **all** forms, then taking one shortcut step. For a chosen form either parity is available because its coefficient is odd. An odd step increments its exponent. Equal forms remain equal under every continuation.

It suffices to merge two arbitrary forms. Once merged, add the next slot to the common form and repeat. No previous equality is lost.

### 1. Equalize the odd counts

Write H and B for the forms with higher and lower exponents, with difference k positive. The signed quantity $D=3^k B-H$ is independent of q.

* If D is zero, choose H odd. B is also odd. The new difference is $(3^k-1)/2$, which is nonzero, and k is unchanged.
* For nonzero D choose H even. If D is even, B is even and D halves. After finitely many halvings D is odd. Then B is odd, so the exponent gap drops by one.

Repeat until k is zero. This works for negative differences too. Each stage ends by removing an exponent or dividing a fixed nonzero integer down to its odd part.

### 2. Equalize the constants

Now write X for the smaller form and Y for the larger. Their gap d is a positive constant. For even d choose X even and halve both. For odd d choose X even, so Y takes an odd step. In the new pair the larger exponent belongs to the descendant of Y. Its value minus three times the other is

$$D=(3d+1)/2.$$

Keep this higher-exponent form even. While D is even, both halve. When D is odd the other form takes an odd step, restoring equality of exponents. The resulting gap is

$$d'=(\operatorname{oddpart}(3d+1)-1)/2 \le (3d-1)/4 < d.$$

For d=1 this gives zero. Induction on d proves termination. This is a descent on the **gap of two forms under freely chosen common bits**. Those bits are unavailable for an already specified start.

### 3. Ensure positivity and a unit endpoint

For L at least two the first merge starts from q and q+1. The choices above give low bits 0,0,1 in that order, hence r=4 modulo 8, and at least one odd step. At the last odd step the outcome is nonzero modulo 3 and subsequent halvings preserve that property. The common constant c at q=0 is therefore positive and coprime to 3. For L=1 use the first slot of the two-slot construction. This proves the supply premise for all L in writing.

## Routing a block and the universal implication

Solve $2^e z=c+3^a q$ for nonnegative e and q. Modulo 3 one can match either unit by changing exponent parity, starting sufficiently high to make the difference nonnegative. Given a match modulo $3^j$, a power of 2 of the form $1+3^j d$ with $d\equiv1\pmod3$ cycles the next digit through all three choices. Start with 4 for j=1 and cube at each stage. Thus the common endpoint is $2^e z$, and e halvings reach z. Further multiples of a period produce arbitrarily remote copies.

If every length-L block has a start reaching 1, route a block to any z coprime to three. The successful member passes through z, so z also reaches 1 because the shortcut cycle through 1 is closed. Every positive number either halves to an odd number or is odd already. Its next odd-rule output is coprime to three. This covers all starts. The converse takes L=1.

Equivalently, **any set with bounded gaps suffices** if all its members converge. This includes nonperiodic choices of representatives, one from each disjoint interval of a fixed length B, since each interval of length 2B contains a full such block. The unresolved task is proving such coverage for one B, with representatives certified independently of the desired conclusion.

## Verification boundary

[BlockRoute.lean](../formal/BlockRoute.lean) checks six results, including the modular lift, simultaneous routing given a synchronized block, and the implication from a supplied block and bounded gaps to Collatz. The arbitrary-length construction in sections 1–3 is a written proof. The Lean file does **not** establish its supply premise for all lengths or the open gap bound.

Run `python -B blocks.py`. [Recorded output](controls.txt) covers 3,600 pairs of affine forms, including the zero-difference case, and ten block lengths through 512. The largest uses 451 shortcut steps and 207 odd steps. Each block is replayed for q=0,1,17. Six targets per length are checked by modular arithmetic. The script additionally expands paths for exponents below 20,000. Python integers are exact.

Run `lake env python -B /absolute/path/to/audit.py` from the [pinned Mathlib checkout](../README.md#reproduce-the-checks). The [local audit](audit.txt) reused six compiled prerequisites with matching source bytes and checked 56 names including six in BlockRoute with Lean 4.8.0 at trust level zero.
