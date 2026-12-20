# ₩ · The Weirdness

Trevor Ponto proposed a decimal with infinitely many zeros and a final 1, written **0.000…01**. He called it ₩ and asked for a least positive value that stays fixed when a zero is inserted immediately after the decimal point. He called that apparent move toward zero **false descent**. Codex developed the models, proofs and computational checks collected here.

**The central result** is a construction with nine distinct positive terminal states. In [the cyclic arithmetic](formal/TerminalCycle.md), ₩ is least positive, dividing it by ten fixes it, and ten copies of ₩ add up to ₩. The cost is visible in one calculation. Although 8₩ < 9₩, adding ₩ to each side gives 9₩ > ₩. Addition can reverse the order.

An ordered field cannot have a least positive element because every positive element has a smaller positive half. An ordinary decimal indexed by the positive integers has no last position. The constructions below change the arithmetic, the positions, or both. Each claim depends on which rules are in force.

## [Four squares in every base](../collatz/07-four-squares/README.md)

Scaling four squares produces one exact place unit. The cyclic model identifies all own-base sums with their respective units. Keeping a fixed cycle also lets us test which sums could be a smallest Collatz counterexample.

## [One infinite series for every base](radix-series/README.md)

What happens when the same integer determines the base and the denominator? The infinite tail after any chosen place gives one exact unit at that place when multiplied by the largest digit. The [Lean proof](radix-series/RadixSeries.lean) also handles changing the base at every depth.

## Read the results

| Question | Start here | What to look for |
|---|---|---|
| Can the last digit literally be 1? | [First proof](formal/TerminalProof.md) → [corrective audit](formal/LiteralAudit.md) | A bound on earlier places alone does not identify a final digit. |
| Why does the cycle have nine states? | [Cycle and false descent](formal/TerminalCycle.md) · [partition test](formal/partitions.txt) | The wrap forces a period dividing nine. Two further distinctions select the full cycle. |
| Can a head read the 1? | [Traversal argument, section 4](formal/TerminalCycle.md) · [Lean](formal/Gap.lean) | A tape of order ω + ω* has a last cell. A scan obeying the stated no-jump rule cannot reach the right block. This leaves the classical halting theorem intact. |
| When does adding one unit give exactly 1? | [Repeating blocks](formal/ThreePowers.md) → [exact shares](formal/ExactThirds.md) | At finite precision the remainder matters. In the cyclic model, the shares split a different starting value from the multiplicative unit. |
| Does sampling circles break collinearity? | [Monge experiments](Monge/README.md) | Different sampled shapes change the supporting lines. The smooth control remains collinear. |

### The distinction behind the thirds experiment

In ordinary arithmetic, 3 × (1/3) = 1 and 0.999… = 1 exactly. At three decimal places, 3 × 0.333 = 0.999 and the missing unit is 0.001.

The cyclic model has an additional residue modulo nine. Its unit is P(1,1), while the quantity split into thirds is P(1,0). Three copies of P(1/3,0) give P(1,0). Adding ₩ = P(0,1) then produces the unit. The [uniqueness theorem](formal/ExactThirds.md) explains why requiring repeated splitting forces this choice. It does not make P(1/3,0) a reciprocal of three.

## Earlier models and failed tests

These models answer different parts of the original question. Their conclusions should stay with their assumptions.

1. [Terminal position](TerminalOne/Find-W.md) explores infinitesimal place values and the role of the base field in algebraicity.
2. [False descent](FalseDescent/Finding-W.md) constructs a minimum in a restricted arithmetic. [Integer audit](IntegerAudit/Integer-audit.md) and [identity audit](IdentityAudit/Identity-audit.md) test what survives when sums must distinguish digits.
3. [Endpoint interpretation](Significance/Significance.md) asks what the extra bit measures. [Repository comparison](Significance/Repositories.md) records five public source snapshots and limits of the search.
4. [Exact subtraction](TerminalIntegers/Analysis.md) retains integer multiples of the terminal unit in a lexicographic group.
5. [Finite grids](Grid/Findings.md) track the last unit across bases. [Original Lean calculation](Weirdness.lean) treats the positive cycle for a base parameter.

## Verification

- **Lean 4.36.0** runs from the repository root with Python 3.10+ and the pinned Lean toolchain. Run `python -B weirdness/replay.py` with assertions enabled. The [runner](replay.py) checks eight ₩ modules with 101 axiom reports plus the separate three checks in Kernels.lean. It replays the finite controls, including the 115,975 partitions of ten symbols. See the [record](replay.txt).
- **Lean 4.8.0 and Mathlib** use a [separate procedure and pinned revision](formal/README.md). This includes Monge. The two Weirdness.lean files preserve toolchain-specific versions of the same argument.
- **Optional searches** include the [geometry prototypes](Monge/search/) and [public repository scanner](Significance/survey.py). The latter streams large public archives on request. Run `python -B weirdness/Significance/survey.py --help` for choices. Neither search is part of proof replay.
- **Integrity** is recorded in [SHA256SUMS](SHA256SUMS). From this directory run `sha256sum -c SHA256SUMS` where available. Identical source copies share a single location. Historical audit counts include helpers and overlapping statements.

[Formal source map](formal/README.md) · [Repository home](../README.md)
