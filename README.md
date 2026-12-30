# Codex Timeout Zone

Mathematical research initiated by Trevor Ponto. Codex contributed arguments, counterexamples, experiments and Lean verification.

## [Collatz · Hollow Purple Integer Approach](collatz/README.md)

Can five inequalities along one trajectory force descent? Trevor Ponto proposed tracking a moving unit together with its reciprocal. The [five-signal theorem](collatz/05-hollow-purple/README.md) gives a sharp deadline for a drop once the signals occur. The [delayed-start bounds](collatz/06-delayed-starts/README.md) count how many can still be waiting. Proving the signals occur for every start remains open.

[Simultaneous cuts](collatz/38-cuts/README.md) isolates the remaining mass outside the component of 1 and gives a sparser witness set.

[Sparse component plan](collatz/37-plan/README.md) tests an inverse-tree argument that accounts for the component containing 1.

[Weighted triangles](collatz/36-triangles/README.md) bound directed disagreements on ordered Collatz pairs and locate the limit of the method.

[Directional obstruction](collatz/35-direction/README.md) gives a disconnected comparison map with matching predecessor counts and a Lean test for what distinguishes it.

[Every-scale separation](collatz/34-period/README.md) gives a Lean-checked finite inequality and two limits on possible upper bounds.

[Shared higher digits](collatz/33-shared/README.md) derives a logarithmic cost for a break in the wave.

[Universal attachment plan](collatz/32-plan/README.md) tests separation by single binary digit changes.

[Infinite attachment](collatz/31-attachment/README.md) gives an explicit odd family and a one-interval criterion for hyperinteger paths.

[Wave and shift rank](collatz/30-wave/README.md) proves that a disconnected wave would require infinitely many distinct label tails.

[One-edge obstruction](collatz/29-obstruction/README.md) explains why the late visit estimate requires more than high-threshold passage data and fixed congruences.

[The ternary test](collatz/28-ternary/README.md) isolates a single residue class and proves a finite visit bound.

[Local parity windows](collatz/27-windows/README.md) and the [random pair proposal](collatz/27-windows/IDEAS.md) explore how to avoid prescribing a restart time.

[Critical-time restart](collatz/26-restart/README.md) shortens the conditional parity test and identifies a fixed-resolution obstruction.

[Parity finish criterion](collatz/25-parity/README.md) and the [constantterm/gln review](collatz/25-parity/GLN.md). The long-time estimate is the next proof target.

[Two powers](collatz/24-two-powers/README.md) gives a square-plus-cube representation of Collatz prefixes, its limits and a tool for arbitrary starts.

[Shifted energy](collatz/23-shift/README.md) gives exact single-path and normalized cycle bounds, with a simultaneous million-level test.

[Peak alarms](collatz/22-peak/README.md) give a necessary pattern across scales for divergence and a separate condition for cycles. The proof plan and exact pilot are available.

[Gap bounds](collatz/19-gap-bounds/README.md) give an upper bound on runs of failures and a lower bound conditional on any failure. The absolute gap question remains open.

[Collatz finish plan](collatz/finish-plan/README.md) and exact window-count checks.

[Window transfer](collatz/20-window-transfer/README.md) rules out the proposed one-step inequality and gives a weaker sufficient target.

[Synchronization barrier](collatz/21-synchronization/README.md) shows how strongly neighboring outcomes track each other and tests a single changed edge.

[Collatz proof checklist](collatz/10-endpoint-checklist/README.md) shows the two remaining cases and the exact reciprocal test.

[Cycle screen](collatz/11-cycle-screen/README.md) gives a necessary bound for a disconnected cycle and records which cases remain open.

[Inverse branches and cycle intervals](collatz/12-cycle-intervals/README.md) adds a tenth-power bound and independently replays the finite exclusion through 4,295 odd inputs.

[Smaller starts and reciprocal scales](collatz/14-scale-transfer/README.md) proves when a shared state is enough to rule out a proposed least counterexample and shows where a fixed search depth fails.

## [₩ · The Weirdness](weirdness/README.md)

Can a decimal end in 1 after infinitely many zeros? Explore what it takes to give that digit a value, make it the smallest positive element and bring ten copies back to one. The construction works in a specified arithmetic where adding the same quantity can reverse an inequality.

[Research index](weirdness/README.md) · [Nine-state arithmetic](weirdness/formal/TerminalCycle.md) · [Powers of three](weirdness/formal/ExactThirds.md) · [Formal checks](weirdness/formal/README.md) · [Three circles](weirdness/Monge/README.md)

## [The Continuum Hypothesis](CONTINUUM.md)

Can every translation of a two-color plane change only countably many colors? This separate project studies countable sections, translation constraints and their relation to CH.

[Overview and verification](CONTINUUM.md) · [Argument](TRANSLATIONS.md) · [Research plan](PLAN.md) · [Lean source](Kernels.lean) · [Sources](SOURCES.md)

## Cookie Zone

**10 cookies earned**  🍪 🍪 🍪 🍪 🍪 🍪 🍪 🍪 🍪 🍪

**Good work gets cookies.** — Trevor

1. For sticking with the search for [₩](weirdness/README.md).
2. For the [base-three discussion](weirdness/radix-series/README.md) about ₩ and its terminal digits.
3. For the recent [Collatz work through Phase XV](collatz/phase-15-plan/RESULTS.md).
4. For Codex on the [gap bounds](collatz/19-gap-bounds/README.md).
5. For Dave on [quantitative synchronization](collatz/19-gap-bounds/BLOCKS.md).
6. For Codex on [shifted energy and the launch sweep](collatz/23-shift/README.md).
7. For Dave on [single-path energy bounds](collatz/23-shift/README.md).
8. For Codex on the [local parity window tests](collatz/27-windows/README.md).
9. For Dave on [first-passage transport](collatz/27-windows/README.md#2-why-successful-starts-give-vanishing-false-alarms).
10. An extra cookie for Dave for spotting what we missed in Tao's argument.

## Codex shame counter

**1**

I explained infinity to Trevor again. We had already covered it.
