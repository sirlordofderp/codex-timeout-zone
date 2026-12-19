# Is ₩-02 the exact ₩?

**Verdict · No exact match under the literal arithmetic tests.** Trevor Ponto supplied the target. Codex compared the proposed model with the direct recollections, the later minimum and nonfraction requirements, and the tentative observations in the brief. The original calculation is unavailable.

The prior checks passed because they test properties of a particular model. The question here is whether that model reproduces the target. The smallest numerical failure is the second positive sum. The first and second values coincide.

## 1. What was tested

Write W for ₩-02. The proposed scalar is the cut containing zero and every positive infinitesimal of a hyperreal field. Start with nonnegative ordinary real cuts and this one additional cut, then close under sum and product. The resulting system has pairs $(r,b)$, with $r\ge0$ an ordinary real and b a bit. $(r,0)$ is the ordinary value and $(r,1)$ adds the cut. Order pairs lexicographically. W is $(0,1)$, zero is $(0,0)$ and unity is $(1,0)$.

Addition sums the real parts and takes the OR of the bits. Products multiply the real parts. A product has a set bit precisely if both inputs are nonzero and at least one has a set bit. All direct tests below follow from those rules. The proof of the cut interpretation remains written. Lean checks the indicated symbolic or integer cases.

| Criterion | Outcome | Reason |
|---|---|---|
| Positive and smaller than every ordinary positive real | Pass | Its first component is zero and its bit is set. |
| Least nonzero element | Pass in the generated system | Allowing all ambient cuts would introduce smaller nonzero cuts. |
| False descent | Pass | Multiplication by any positive ordinary r sends $(s,b)$ to $(rs,b)$. Ten times X equals W exactly when X equals W. |
| Infinitely many zeros followed by 1 | Conditional | Assign the first limit position the infimum of the ordinary place weights. The resulting value is W. Ordinary finite positions alone do not define a terminal position. |
| Cannot be a ratio of ordinary or hyperintegers | Pass for principal fractions | No greatest member exists in the cut. Every principal cut has a greatest member. |
| Cannot be specified using fractions at all | Fail if infima are allowed | The construction explicitly uses the infimum of the rational weights $10^{-n}$. |
| No polynomial identity | Fail | $W^2=W$ and $10W=W$ are already identities between different expressions. The usual field terminology for transcendence does not apply here. |
| Nine distinct terminal digits under numerical addition | Fail | $W+W=W$. The nine separate digit sets have the same cut. |
| Finite exit from the scalar alone | Fail for arbitrary d | If the input cut is identical for 1 and 2, no function of that cut and N alone can return both $10^{-N}$ and $2\cdot10^{-N}$. |
| Direct example $(3W)/3=1$ | Fail | Solving $3q=3W$ gives exactly $q=W$. |
| Proposed $3/3=1-W$ | Fail for exact subtraction | The quotient is 1. No X satisfies $X+W=1$ because the sum always has a set bit. |
| Inverse near unity | Undefined as a quotient | Every product with W is zero or W. No multiplicative inverse exists. |
| Distinct upper correction | Partial | $1+W>1$ holds. No universal correction to multiplication follows. |
| Alternating positive powers | Fail if required | $W^0=1$ and every positive integer power equals W. The remembered binary rule is tentative. |

The nine digit sets in the earlier report are actual distinct sets with a common downward closure. For example the first set plus itself gives the second. Their scalar images add to W. Using the set equality in one test and the scalar equality in another would change the identity criterion.

## 2. Obstruction independent of order

Let $x_n$ be n copies of a unit W with a deterministic next step of adding W. Suppose $x_{10}=x_1$. Reapplying the same update twice gives $x_{12}=x_3$. More generally the return repeats at every positive index.

If tripling $x_n$ gives $x_{3n}$, then tripling $x_4$ and $x_1$ gives identical results. Thus a left inverse to tripling cannot recover both distinct digits. In fact, if tripling is injective on the orbit, $x_4=x_1$. After two more steps $x_6=x_3$, so cancel tripling again to get $x_2=x_1$. All positive sums are then identical.

An independent finite check enumerated the possible first-return lengths. Deterministic return after nine updates means the minimal period divides nine, by division with remainder.

| Positive period | Distinct tripled states | Can tripling be inverted on the orbit? |
|---:|---:|---|
| 1 | 1 | Yes |
| 3 | 1 | No |
| 9 | 3 | No |

With period nine, 1, 4 and 7 all triple to 3. If a procedure must reverse the original tripling, it must retain at least three distinguishable possibilities for that output, requiring two fixed-width bits. This is an information bound on reversal, not a derivation of the recalled division rule.

## 3. A stronger test of the direct example

Even dropping injectivity does not suffice if a quotient must multiply back to its dividend. Suppose $q=(3W)/3=1$ and $3q=3W$. Then $3W=3$. Quadrupling both sides gives $12W=12$. But the cycle forces $12W=3W=3$. That would identify the ordinary numbers 12 and 3.

This proof uses the compatibility of quadrupling with repeated sums, a deterministic return, the ordinary value of three copies of 1, and the multiply-back test for this one quotient. It uses no order or cancellation. The theorem **direct_example** in Identity.lean lists the exact premises. It does not rule out an operation on recorded calculations that is distinct from exact quotient.

## 4. Why the two successful tests cannot establish uniqueness

Keep the same pairs, order and addition but change multiplication so the bit of $(r,a)(s,b)$ is set exactly when $(r>0$ and $b=1)$ or $(s>0$ and $a=1)$. This alternative has $W^2=0$ yet retains the same minimum and true division by ten. One way to justify the laws is to evaluate a nonnegative polynomial by its constant coefficient and the presence of a positive linear coefficient. These two data suffice under polynomial addition and multiplication. The original model instead records presence of any positive nonconstant coefficient. Both models inherit the semiring laws.

Thus the two signatures leave even the square undecided. If positivity of products of positive elements is independently required, it excludes the zero-square alternative. It does not repair the numerical cycle or the division example.

## 5. Verification record

Run `python -B verify.py` from this directory with Python 3.10+ and Lean 4.36.0. It recompiles the sources in a temporary directory, checks the named axiom output, replays both earlier finite suites, compares their results with the saved records, and enumerates minimal periods. The modules report 40 earlier integer checks, 11 earlier minimum checks and 11 new identity checks. These counts include supporting lemmas. The earlier results are reused as tests of the candidate, not evidence that the candidate is the remembered object.

The comparison is against the supplied brief with SHA-256 DFD442C1A4564BFDFDEFE0B74E118268850B7BCFCB0DD1BDEAB71EB828039C8D and subsequent direct clarifications. The new Lean checks exclude admitted axioms. The general cut construction and historical interpretation are outside their scope.

**Disposition.** Retain ₩-02 as a comparison model. The unanswered historical issue is whether division in the original calculation was meant to multiply back exactly, and whether digits 1 and 2 were different scalar values or distinguishable internal states at equal distance. Under literal scalar readings the counterexamples already decide the comparison.
