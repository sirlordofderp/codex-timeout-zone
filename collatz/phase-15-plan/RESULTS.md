# XV · How far can the inverse tree follow an initial climb?

Trevor Ponto proposed the inverse-tree strategy and the reciprocal-plus-one family. Codex developed this argument and its checks. [Original plan and deadline](https://github.com/sirlordofderp/codex-timeout-zone/tree/19687f92654df3f36df8c1d65cc874885fb80e12/collatz/phase-15-plan).

**Decision.** Keep the variable-length construction. Retire the attempt to get complete coverage by targeting only the initial climb and its first halving. The proof below gives a quantitative obstruction to that strategy. The proposed twelve-steps-per-bit bound and Collatz both remain open.

Use $T(n)=n/2$ on even inputs and $(3n+1)/2$ on odd inputs. A meeting means $T^i(n)=T^j(y)$ with $0<y<n$. By strong induction any finite meeting for every $n>1$ suffices. [Deadline.lean](../formal/Deadline.lean) proves this implication through the ordinary, unshortened Collatz statement. The universal premise is missing.

## A variable-length meeting · Lean checked

Take $n=3^s d$ odd and positive. Suppose

$$
4^{s+1}d+2=3^{s+5}q.
$$

Set $y=2^{s+5}q-1$. Then $0<y<n$ and

$$
\boxed{T^{3s+8}(y)=T(n)},\qquad 3s+8\le12(\lfloor\log_2 n\rfloor+1).
$$

The path starts with $s+5$ odd inputs, giving $4^{s+1}d+1$. Each odd-even pair turns $4u+1$ into $3u+1$. After $s+1$ pairs, the value is $3n+1$, and one even step finishes. The length is unbounded as $s$ grows. This is a merger while the larger start is still rising.

**Intersection with the hard family.** For every $s,b\ge27$, take $d$ satisfying

$$
d\equiv -2(4^{s+1})^{-1}\pmod{3^{s+5}},\qquad
3^sd+1\equiv 2^b(3^{b+1}\bmod4)\pmod{2^{b+2}}.
$$

Both are single residue conditions with coprime moduli, so there are infinitely many positive solutions. The first forces $d\equiv1\bmod3$. The second gives exactly $b$ odd inputs followed by exactly one even input. This meets the [XIV obstruction](https://github.com/sirlordofderp/codex-timeout-zone/tree/f6b17646e239f80ed490a1a61a739b6920e78212/collatz/14-scale-transfer). For $s=b=27$, one example has

~~~text
n = 3169892445974111183492318457675907071
y =   69427274556104485354257761792163839
~~~

The earlier depth-27 comparison misses this meeting. The construction uses 89 steps from $y$ and one from $n$. This gives an upper bound on the meeting time.

[AnchorLift.lean](../formal/AnchorLift.lean) generalizes the construction. Whenever $T^t(c)=1$ with exactly $s+1$ odd inputs, $c+2^t d$ reaches $1+3^{s+1}d$ in $t$ steps. If $c+2^t d+1=3^r q$ and $1<2^r q\le n$, an initial odd run gives the smaller start. Conversely, a smaller start reaching $1+3^{s+1}d$ must use more than $s+1$ odd inputs. These results motivate allowing **all** backward words in the following test.

## A limit on this approach · written proof

Fix $s,b\ge27$ and an inverse budget $R\ge1$. Vary positive $d$ with $3\nmid d$ and the binary condition above, so $n=3^sd$ has its first $b$ inputs odd. For all $d\ge3^R$, at least **13/32 of the unit residue classes of $d$ modulo $3^R$** are free of every smaller meeting with $0\le i\le b+1$ and $0\le j\le R$. This lower bound concerns the proportion of unit classes which are entirely free of such meetings. The binary condition is independent by the Chinese remainder theorem.

The quantifiers matter. For each chosen $R$ there are infinitely many such $d$. We have no single $d$ that avoids all budgets. In particular $d\ge3^R$ does **not** permit taking $R$ equal to twelve times the bit length of $n$.

### 1. Locate the first shared state

Write $x_i=T^i(n)=(3/2)^i(n+1)-1$ for $0\le i\le b$. These states climb. Also $x_{b+1}=x_b/2>n$ and $x_{b+1}\equiv1\bmod3$. Its only parent is $x_b$. The state $n$ has only iterated doublings as ancestors since $3\mid n$.

Choose the earliest forward meeting. Thus $1\le i\le b$ and the alternative reaches $2x_i$, since the odd parent of $x_i$ is the preceding forward state. Reverse the alternative route starting at $2x_i$. Its remaining length is less than $R$. Each reverse step takes $z$ to $2z$ or, when allowed, $(2z-1)/3$.

### 2. The first $s+i$ inverse odd steps force a small set of forms

Write the current value as $Bn+v$. Initially $B=2(3/2)^i$ and $v=B-2$. After $t$ reverse steps, of which $a$ are odd inverses,

$$
B=2^{t-i+1}3^{i-a}.
$$

The constant $v$ follows the same affine inverse operations. Until $a=s+i$ we have $0<v<B$, as follows.

* For the first $i-1$ reverse steps, even the smaller transformation $(2v-1)/3$ at each step bounds $v$ from below. It sends $v+1$ to $2(v+1)/3$, so $v$ is at least $2-(2/3)^{i-1}$ throughout that segment. At $t=i-1$, $Bn$ is integral, hence $v$ is integral as well.
* If $i\ge2$, the very first inverse must double since $2x_i\equiv1\bmod3$. This raises the lower bound at $t=i-1$ to $8-3(2/3)^{i-2}\ge5$.
* Thereafter $Bn=2^{t-i+1}3^{s+i-a}d$ stays integral through the indicated odd count. The integer $v$ stays positive because an integral odd inverse of a positive integer has positive value. Each inverse preserves $v<B$.

The path cannot reach below $n$ before this count. Before $i-1$ steps $B\ge3$ and subsequently $B>v\ge1$. At the first time $a=s+i$, let $e=t-a$ count the even inverses. The resulting value is

$$
z=2^{s+e+1}d+c,\qquad B=2^{s+e+1}/3^s,\qquad 0<c<B.
$$

Here $c=v$ is odd because the last inverse was odd and $Bn$ is even. **All possible $i$ now share the same list of pairs $(e,c)$.** We can count each pair once, even if multiple paths produce it.

One exception merits a sharper estimate. If $c=1$, forwarding this constant for $t-i+1$ steps gives its value at reverse time $i-1$. Those are legitimate integer steps, since the constant remained integral and the inverse operations enforce parity. The orbit of 1 only visits 1 and 2. The bound of 5 rules out $i\ge2$. For $i=1$ the constant returns to 1 with $s+1$ odd inputs, so $t=2(s+1)$ and $B=4(4/3)^s$.

### 3. Count all ways to get smaller from each form

Suppose $h$ more reverse steps, including $r$ odd inverses, give $0<y<n$. Then $2^h z=3^r y+C$ with $0\le C<3^h$ by the standard affine recurrence. Necessarily $2^h B<3^r$. Indeed equality is impossible by parity after multiplying by $3^s$. If the left side is larger, the gap times $n$ is at least $d\ge3^R\ge3^h$, too large for $C$.

Stop the reverse word at the first such strict contraction. Its congruence $2^h z\equiv C\bmod 3^r$ selects just one class of $d$ modulo $3^r$, since the coefficient of $d$ in $z$ is a power of two. This costs at most $3^{-r}$ of all residues modulo $3^R$. Dropping parity and other feasibility tests can only enlarge this bound.

Summing over the first contractions costs at most $B^{-2}$. To see this, start with coefficient $B$ and unit weight. Doubling changes the coefficient to $2B$ without changing weight. The odd inverse changes it to $2B/3$ and divides weight by 3. The child bounds add to the parent bound,

$$
(2B)^{-2}+\tfrac13(2B/3)^{-2}=B^{-2}.
$$

At a contraction the cost 1 in local units is at most $B^{-2}$ for the current coefficient $B<1$. [InverseWeight.lean](../formal/InverseWeight.lean) checks this finite-depth recurrence. The identification with the union of congruences here is a written argument.

### 4. Sum over the forms

For $c=1$ the cost is at most $1/16$. For each odd $c\ge3$ the possible $B>c$ double with each increase of $e$, so summing over $e$ costs at most $4/(3c^2)$. Since $1/c^2<1/(c^2-1)$ and $1/(c^2-1)=(1/(c-1)-1/(c+1))/2$, the sum over odd $c\ge3$ of $1/c^2$ is below $1/4$. The total cost is at most $1/16+1/3=19/48$. Conditioning on $3\nmid d$ costs a factor of at most $3/2$, leaving at least $1-19/32=13/32$ uncovered.

For example, take $R=b$ with fixed $s=27$. For every $b\ge27$ the construction supplies inputs for which **even a backward budget growing with the climb length** cannot force a meeting by the first halving. This is the reason to leave that restricted target.

## Tests and boundaries

The one [adversarial batch](hunt.py) selected 107 distinct starts above 65,536. There were 34 constructed climbs, 13 selected for first-descent delay, and 60 small-factor starts. All 107 dropped directly by the proposed deadline. None triggered reverse search. The [witness file](meetings.json) records the group, start and triple $(i,j,y)$ for each. This sample is biased by design and does not test the hardest inverse branch exhaustively. [Algebra controls](controls.py) separately check 90 constructed mergers, the weight recurrence at four rational coefficients and small instances of the constant calculation. These checks do not certify the entire written argument.

~~~sh
python -B hunt.py
python -B controls.py
~~~

Default mode checks the published witnesses with ordinary steps and forced halvings. The optional search mode overwrites the witness file. The [Lean runner](audit.py) uses Lean 4.8.0 and a clean, built Mathlib checkout at `b5eba595428809e96f3ed113bc7ba776c5f801ac`. From there use `lake env python -B /absolute/path/to/audit.py` for a full replay. The [recorded run](audit.txt) uses seven cached prerequisites and rebuilds the affected dependency chain plus the 12 new named checks with trust level zero. Check [hashes](SHA256SUMS) relative to this directory.

**What remains.** The inverse construction gives strict decrease on a subfamily. It gives no decreasing parameter for the complement. We therefore stop this branch under the plan's stopping rule. A broader proof would need to control later forward states, or reach beyond the inverse budget treated here. Neither the pilot nor this obstruction decides the twelve-steps-per-bit conjecture.
