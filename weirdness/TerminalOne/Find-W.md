# Finding ₩

Trevor Ponto proposed a positive number written as a decimal point, infinitely many zeros and a final 1. Codex prepared this construction and its verification. The question here concerns equality of numbers throughout.

**Answer.** A literal terminal 1 with positive infinitesimal weight is possible in an extended decimal system. There is a natural pair of ordered fields in which this number has degree exactly two over the smaller field. If “algebraic number” retains its conventional meaning of algebraic over the rationals, no such number exists. The obstruction applies to every ordered field containing the rationals.

## 1. Start with a coarser scale

For every positive integer n let $s_n=100^{-n}$. Consider all sequences $f(s_n)$ for real rational functions $f$ in one variable. Ignore a finite number of initial entries, so an initial pole causes no difficulty. Identify sequences only when they agree from some point onward. Define addition and multiplication termwise. Call this system $K$.

A nonzero polynomial has finitely many roots. Thus a nonzero rational function is eventually defined and nonzero on these distinct inputs, and its reciprocal belongs to the same system. Its sign near zero from the right is the sign of the ratio of the first nonzero coefficients of numerator and denominator, in increasing degree. Consequently eventual comparison totally orders this field. This argument applies to the specified rational functions. Arbitrary sequences could oscillate and would spoil the argument.

Constants embed the real numbers. Write $s$ for the class of $(s_n)$. The evaluation map identifies $K$ with $\mathbb R(s)$, with $s$ transcendental over the reals.

Now take the positive square root termwise.

$$\boxed{₩=\sqrt{s}=[(10^{-n})_{n\ge1}]}$$

Use the same field construction at the inputs $10^{-n}$ to obtain $L$. It contains $K$ via the substitution $s=₩^2$. Since the denominators are positive, the root is positive. In any ordered field the positive square root is unique when it exists.

**Proper degree two.** If $₩=P(s)/Q(s)$ for nonzero real polynomials, then $P(s)^2=sQ(s)^2$. By injectivity this holds as a polynomial identity. The lowest nonzero powers would have exponents $2i$ and $1+2j$. Impossible. So $X^2-s$ is irreducible over $K$, and $[L:K]=2$. This is a proper algebraic extension. Its base already contains an infinitesimal. Starting only with ordinary real or rational constants cannot accomplish this.

## 2. Where the last digit is

At step n, take the terminating spelling with n fractional places. It has exactly n−1 zeros followed by a 1. Fix any finite place k. For every n greater than k, the digit at k is zero. At the **moving last place**, the digit is 1 for every n. Indeed the scaled integer parts satisfy

$$\lfloor 10^k 10^{-n}\rfloor=0\quad (0\le k<n),\qquad
\lfloor 10^n 10^{-n}\rfloor=1.$$

After that place the remainder is exactly zero. At any fixed finite depth the remaining raw value is still ₩. The sequence construction preserves that value because equality requires eventual exact equality. Convergence to the same real limit is a different test.

There are two precise ways to read the proposed spelling. They differ in the positions before the last one.

**A literal ordinal string.** Use the ordered positions $1,2,3,\dots,\omega$. Give finite place k weight $10^{-k}$ and the final place weight $₩$ in $L$. For a finite-position stream with ordinary real value x and terminal digit d define its value to be $x+d₩$. Choose canonical ordinary expansions. This evaluation is injective. A nonzero real difference dominates any difference between two terminal contributions, and equal real parts leave exactly the terminal difference. In particular the string $0.000\ldots01$ with the 1 at $\omega$ has value ₩. This directly realizes a first position after all finite ones. The string format displays part of the field. Sums such as $10₩$ require more notation because there is no preceding position $\omega-1$ to carry into.

**A decimal with ordinary local carries.** If retaining a predecessor at every occupied place matters, work in a nonprincipal ultrapower of the reals, assuming the usual choice principles of ZFC. Put $H=[(n)]$. For each ordinary k the indices with $n>k$ are cofinite, so $H>k$. The map from $L$ to this ultrapower is an ordered field embedding because nonzero elements have a strict eventual sign. There the same number is $10^{-H}$. It has a terminating hyperfinite decimal with zeros at every $1\le J<H$ and a 1 at H. Apply the displayed integer-part calculation coordinatewise at $J=[(j_n)]$ on the indices with $1\le j_n<n$. It works even for infinite J. Here H has an immediate predecessor. H is **not** the first infinite ordinal. The main ordered field and degree proof do not require an ultrafilter.

Neither reading uses an ordinary decimal with only natural-number positions. All finite digits zero would then force the ordinary real zero.

## 3. Size, motion and what determines the value

For every ordinary real $r>0$, choose an ordinary positive integer m with $1/m<r$. Whenever $n\ge m$, $10^n>m$. Hence $0<₩<1/m<r$ in $L$. In particular $₩\ne0$. Its reciprocal is larger than every ordinary real. The inequalities $0<₩^2<₩/10<₩$ rule out a smallest positive value.

If a shift literally divides the value by ten, it moves ₩ to a strictly smaller number. In the hyperfinite spelling its digit moves from H to H+1. Prefixing a zero on the ordinal string preserves the pattern, because $1+\omega=\omega$. Consequently ordinal prefixing cannot also be division by ten on this value. Imposing both would give $9₩=0$.

The bare spelling cannot choose a unique scale. For instance $10^{-H}$ and $10^{-(H+1)}$ have the same standard digits, both have a final 1, and their ratio is exactly ten. Fixing the position H, or fixing the coarse scale s and asking for its positive square root, removes the ambiguity. Even the ordered field $\mathbb R(₩)$ alone cannot pick it out over the reals. Substitution $₩\mapsto ₩/10$ gives an order-preserving automorphism fixing all reals, with inverse substitution $₩\mapsto10₩$.

## 4. Why the ordinary algebraic version is impossible

Suppose x in an ordered extension is positive and smaller than every positive rational. Let P be any nonzero rational polynomial. Remove its largest common power of X. This preserves a possible root at x, leaving $a_0+a_1X+\cdots+a_dX^d$ with $a_0\ne0$. Set $B=\sum_{i=1}^d |a_i|$. Since $x<1$,

$$\left|\sum_{i=1}^d a_i x^i\right|\le Bx<|a_0|.$$

The last inequality follows from $x<|a_0|/(B+1)$. The remaining terms cannot cancel the constant term. This proof also applies to real coefficients for an infinitesimal smaller than every positive real. No choice of unusual digit positions evades this ordered-field argument.

A second proof for our particular ₩ is computational. Clear rational coefficients to integers. If $a\ne0$ leads a degree-d polynomial P, then $10^{nd}P(10^{-n})$ equals a plus a multiple of $10^n$. For $n\ge |a|$, $10^n>|a|$, so it cannot vanish. Thus no single nonzero ordinary polynomial works eventually. Although each finite sample is rational, the denominators vary with n.

## 5. Verification boundary

Run `lean TerminalOne.lean` in this directory with Lean 4.36.0. The six checked statements cover the scaled integer parts, denominator growth, decimal shift, square identity, the integer divisibility obstruction and the parity contradiction. The field construction, its order, the interpretation of infinite positions and the general polynomial argument above are written proofs. No claim of historical reconstruction or originality is made.

The construction works in ordinary ZFC without choosing a value of the continuum. The gap between finite places and an added position concerns order type. It supplies no decision of the continuum hypothesis.

## 6. Connection to the original repeating decimal

For a positive infinite hyperinteger H, let R be the decimal with exactly H threes, then stop. The finite geometric sum identity holds coordinatewise, so

$$3R=1-10^{-H},\qquad 1-3R=₩.$$

Here the digit 1 of the remainder sits in exactly the last place used by R. The ordinary real 1/3 has no such cutoff. This distinction supplies a direct test of the interpretation.

For related work on extended digits and this remainder see [Bair et al., on Benardete and decimal notation, p. 6](https://www.exeter.ac.uk/research/groups/education/pmej/pome33/Bair%20et%20al%20Analyzing%20Benardetes%20Comment%20on%20Decimal%20Notation.pdf#page=6) and [Katz and Katz on Lightstone expansions](https://arxiv.org/abs/0811.0164).
