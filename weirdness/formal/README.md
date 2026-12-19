# ₩ formal record

Read [the literal-digit audit](LiteralAudit.md) alongside the [first proof](TerminalProof.md). The first result bounds a coordinate. Giving the terminal digit its own position and retaining its identity require additional definitions. [The cycle paper](TerminalCycle.md) explains the later construction and which assumptions force its arithmetic.

| Question | Source | Scope |
|---|---|---|
| What survives the decimal readings? | [TerminalProof](TerminalProof.lean) · [Literal](Literal.lean) | First construction and its audit |
| How do sums wrap? | [Weirdness](Weirdness.lean) · [Bridge](Bridge.lean) | Positive representatives and compatibility of shifts with repeated sums |
| Can nine states coexist with a minimum? | [Cycle](Cycle.lean) | Explicit operations, comparison, reversal and missing inverses |
| Can a scan reach the terminal digit? | [Gap](Gap.lean) | Two-ended positions and a no-jump condition on traversal |
| What holds in a field? | [Transcendence](Transcendence.lean) | Separate ordered-field test |
| When does one last-place unit suffice? | [Thirds](Thirds.lean) · [finite proof](ThreePowers.md) | Decimal blocks for powers of three |
| Which correction works at every split? | [ExactThirds](ExactThirds.lean) · [uniqueness argument](ExactThirds.md) | Exact shares in the specified cyclic arithmetic |
| What happens to external centers? | [Monge](../Monge/Monge.lean) · [geometry](../Monge/README.md) | Identities for proposed contacts and determinants |

## Reproduce the 4.8.0 checks

Use Python 3.10+ and Lean 4.8.0. Run from an already built [Mathlib v4.8.0 checkout](https://github.com/leanprover-community/mathlib4/tree/b5eba595428809e96f3ed113bc7ba776c5f801ac) with its dependencies available. Substitute the absolute path of this repository for `/path/to/codex-timeout-zone`.

```sh
git rev-parse HEAD
lake env python /path/to/codex-timeout-zone/weirdness/formal/replay.py
python /path/to/codex-timeout-zone/weirdness/formal/partitions.py
```

Check that the revision is `b5eba595428809e96f3ed113bc7ba776c5f801ac`. The [runner](replay.py) checks the Lean version and inherits the library search path. It builds temporary copies with `--trust=0`, checks the printed theorem names, compares the [logs](audits/) and [Monge log](../Monge/audit.txt), and permits only `propext`, `Classical.choice` and `Quot.sound` as reported dependencies.

The [replay record](audits/strict.txt) has 202 reports including helpers across ten modules. The [partition enumeration](partitions.py) is a separate finite check against [its recorded output](partitions.txt). Scripts for the first proof audit, cycle, decimal powers and exact shares have been consolidated here. The interrupted WholePeriods folder supplied only copies of existing modules and logs. No completed general decimal-extension proof is attributed to it.

[Return to the research index](../README.md)
