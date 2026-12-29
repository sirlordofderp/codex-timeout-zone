# Collatz research plan · Can a smaller start meet us before we drop?

**Archived plan.** See the [current coverage test](17-row-gate/README.md) and [active proof obligations](README.md).

Trevor Ponto proposed the ₩ scales, the all-base construction and the four-square route. Codex prepared this brainstorming note after [Checkpoint VII](07-four-squares/README.md). **Planning only.** The algebra below is written work. No new Lean checks, search results or solution are claimed.

**Recommendation.** Look for a smaller positive start that reaches the same state. Use the length of the first run of odd inputs to choose that start. Test this against ordinary descent and known adjacent mergers before investing in a large search.

## Why change the question?

Use $T(x)=x/2$ on even inputs and $T(x)=(3x+1)/2$ on odd inputs. Suppose $n$ is the least positive start that fails to reach 1. Then

$$
T^i(n)\ne T^j(m)\quad\text{for every }0<m<n\text{ and }i,j\ge0.
$$

Otherwise the common state reaches 1, including when the smaller trajectory is already on the shortcut loop through 1 and 2. Ordinary descent takes $j=0$. A smaller predecessor takes $i=0$. Allowing both times to be positive lets us use another orbit even while ours is climbing.

For example, 15 follows $23,35,53,80,40,20$. All six values exceed 15, yet 13 reaches 20 in one step. In fact

$$
T^6(64k+15)=81k+20=T(54k+13),\qquad k\ge0.
$$

This is an established kind of sieve. See [Hercher, slide 17](https://www.uni-flensburg.de/fileadmin/content/institute/mathematik/hercher/forschung/vortrag-collatz-folien.pdf#page=17) for the same family with start $32k+7$, and [Garner on adjacent trajectories](https://www.sciencedirect.com/science/article/pii/S0012365X85800200).

## What the previous work buys us

| Ingredient | Use in the next test | Where its force ends |
|---|---|---|
| [Moving unit and reciprocal](05-hollow-purple/README.md) | Keep the exact factor $2^t/3^{a_t}$, where $a_t$ counts odd inputs. Use the fifth signal as a comparison deadline. | The signal criterion still needs an eventual occurrence argument. |
| [Finite prefixes](03-finite-prefixes/README.md), [balance](04-balance/README.md) and [delayed starts](06-delayed-starts/README.md) | Use long delays and changing initial seeds as adverse examples. | Tiny density leaves room for one fixed exceptional integer. |
| [Full ₩ and four squares](07-four-squares/README.md) | Keep the modulo 144 screen and exact starting integer. Compare every proposed root test with direct arithmetic on that integer. | Own-base sums all return their respective unit. Testing the 15 representatives leaves their infinite progressions unresolved. |
| Primes and distribution | Revisit if an argument needs a prime in a specified progression. | Six classes admit both primes and composites. The nine classes divisible by 3 remain in the least-failure screen because leaving those classes can take us above the start. |

There is a useful simplification of the square proposal. Every survivor is $8k+3$ or $8k+7$. [The three-square theorem](https://math.mit.edu/~poonen/782/782notes.pdf#page=44) writes $8k+3$ as three odd squares. Thus we may choose a fourth root of 0 or 2 respectively. For the square route to earn further work, derive a rule that carries a representation through a Collatz block and forces a smaller positive witness. Reconstructing roots from scratch at each step supplies no such rule. No prime distribution estimate is required for this coverage.

## First split · how many times can we halve?

For a survivor write $n=2^a q-1$, with $q$ odd and $a\ge2$. The first $a$ inputs are odd, since on an odd input $T(x)+1=3(x+1)/2$. Consequently

$$
T^a(n)=3^a q-1,\qquad \beta=v_2(3^a q-1).
$$

Here $v_2$ counts factors of two. This couples the two bases directly and permits arbitrarily long initial runs.

### Two or more halvings

When $\beta\ge2$, the starts $n$ and $n-1$ meet after $a+2$ steps. Write O and E for the odd and even branches. The respective words are

$$
O^a EE,\qquad E O^{a-1} E O.
$$

Indeed $n-1$ reaches $3^{a-1}q-1$ after $a$ steps. Since $3^a q\equiv1\pmod4$, the next halving gives an odd number. One odd step then gives $(3^a q-1)/4$, exactly the other endpoint. This also explains the family starting at 15.

**Pencil-and-paper forecast.** This rule alone removes one third of the previous screen by natural density. The allowed residues $7,11,15\bmod16$ have equal weight after the independent modulo 9 restriction. The 11 class has $a=2$ and $\beta=1$. In the 7 class, $a=3$ and half the odd cofactors work. In the 15 class, for each exact $a\ge4$, one of the two odd classes of $q\bmod4$ works. The condition modulo 9 leaves this split unchanged by coprimality. The tail $a\ge A$ has density at most $2^{-A}$. Thus the remaining density is $(15/144)(2/3)=5/72$. This counts the intersection of two screens only. Some deletions overlap with short forward drops.

### Exactly one halving

Write $y=(3^a q-1)/2$. The obvious idea is to wait for a merger with $y-1$ and trace that neighbor back to a smaller start. There is an obstruction. We have $y\equiv1\pmod3$, so $y-1$ is divisible by 3. Every predecessor of a positive multiple of 3 comes from doubling, because the odd branch always outputs 2 modulo 3. Also $y-1\ge n$ for $a\ge2$. Consequently this particular neighbor has no ancestor below $n$.

**Proposed alternative.** Choose the offset to guarantee a smaller ancestor first. Set

$$
m=2^{a-2}(3q-1)-1,\qquad
z=y-\frac{3^{a-1}+1}{2}.
$$

Then $0<m<n$ and $T^{a-1}(m)=z$, since $m+1=2^{a-1}(3q-1)/2$. For 135 this gives $y=229$ and $m=99\to149\to224=z$. The two displayed endpoints differ by 5. **Whether these pairs merge early is the experiment.** A smaller ancestor for $z$ does nothing for $y$ until we connect them.

## What would justify the next round?

1. **Verify the baseline first.** Check the two words, the density calculation and the smaller-ancestor identity independently. Use 15 and 79 as positive controls for the known merger, 135 for a fourth signal before a drop, and 7 for the boundary $q=1$. Keep the three-square refinement separate from the earlier Lean results.
2. **Compare at equal cost.** On the same surviving starts with $\beta=1$, compare looking for a drop, following $n-1$, and following the proposed $m$. Count every shortcut evaluation on both paths. Record the two meeting times, maximum bit length, first drop and fifth signal. An exhausted budget means unknown. Count a useful new certificate only when it beats the baseline cost and reaches the common state before the original path drops. Meetings at 1 cannot qualify.
3. **Demand a family.** For a promising pair of words, derive the parity congruences, equality of both affine endpoints and $0<m<n$ for all admissible parameters. Seek a family with unbounded $a$. Stop developing this offset if its apparent successes are already covered by the baseline or only occur after descent.
4. **If it stalls, study the obstruction.** Track the two paths' difference and the power of 3 dividing the start. An alternative worth testing would force a smaller integer parameter at each failed attempt. A return to the same unresolved problem with a larger integer fails that test. Avoid raising a fixed search depth as the main strategy.

## Why the budget must eventually depend on the seed

Here is a draft argument for review. Fix any horizon $H\ge4$. Choose a positive $n$ with

$$
n\equiv-1\pmod{2^H},\qquad n\equiv0\pmod{3^H}.
$$

Such starts exist by the Chinese remainder theorem, pass the old screen at $63\bmod144$, and take at least $H$ odd steps. **No smaller positive start can meet one of their first $H$ steps within its own first $H$ steps**, including time zero on either side.

Suppose $T^j(m)=T^i(n)$ with $0<m<n$ and $i,j\le H$. Write $O(x)=(3x+1)/2$. Necessarily $j>i$ since even the fastest possible growth $O^j(m)$ falls short for $j\le i$. Fix the length-$j$ branch word of $m$ as an affine function $F$ with slope $s=3^b/2^j$, where $b$ counts its odd steps. For each branch the shifted output $x'+1$ is at least the branch slope times $x+1$. Hence

$$
s(m+1)\le F(m)+1=(3/2)^i(n+1).
$$

Put $D=(3/2)^i n/s=2^{j-i}3^{i-b}n$. Then $D\ge n(m+1)/(n+1)>m$. Since $3^H$ divides $n$, $D$ is an integer multiple of $2^{j-i}$. By affinity, $F(m-D)=O^i(0)$.

But $m-D$ is negative and agrees with $m$ modulo $2^{j-i}$. Thus it follows the same first $j-i$ branches, remaining a negative integer. For the last $i$ steps, evaluate the prescribed affine branches even if their parities no longer agree. Starting strictly below zero, they stay strictly below the all-odd path from zero by monotonicity of both branches and $E(u)\le O(u)$ for $u\ge0$. This contradicts the equality.

The witness depends on $H$. This rules out a uniform two-sided meeting deadline. It does not rule out a variable-length identity like the first split, or establish an infinite exceptional trajectory.
