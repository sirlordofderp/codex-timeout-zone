# ₩ · Let the denominator choose the base

Trevor Ponto proposed using the same integer $x$ in the denominator $x^n$ and in the positional numeral system. Codex formalized the geometric series and the reciprocal calculation in Lean. All infinite sums below are real sums.

## One rule for every integer base $x\ge2$

The $n$th term, $1/x^n$, is a single 1 at fractional place $n$. Summing from $n=1$ fills every fractional position with a 1.

$$
\sum_{n=1}^{\infty}x^{-n}=(0.\overline{1})_x=\frac{1}{x-1}.
$$

To isolate one position, use the **entire infinite tail** after any finite position $N$.

$$
\boxed{(x-1)\sum_{n=N+1}^{\infty}x^{-n}=x^{-N}}
$$

This follows by factoring $x^{-N}$ out of the sum and using the first identity. Multiplying the tail by $x-1$ fills positions after $N$ with the largest digit. Their exact total is one unit at position $N$.

| Base | Infinite series of ones | Weighted tail after position 3 | Value |
|---|---|---|---|
| 2 | 1 | $0.000111\ldots_2=0.001_2$ | $1/8$ |
| 3 | $1/2$ | $0.000222\ldots_3=0.001_3$ | $1/27$ |
| 4 | $1/3$ | $0.000333\ldots_4=0.001_4$ | $1/64$ |
| 5 | $1/4$ | $0.000444\ldots_5=0.001_5$ | $1/125$ |
| 10 | $1/9$ | $0.000999\ldots_{10}=0.001_{10}$ | $1/1000$ |

## What survives at infinity

The weighted tail goes to zero as $N$ grows, even if the base changes at every depth. Indeed $0<x_N^{-N}\le2^{-N}$ for every sequence of integer bases $x_N\ge2$.

Measuring that same tail **in units of its own place** gives exactly 1 at every depth. More generally, multiplying by any natural number $a$ before restoring the scale gives

$$
x^N\left[a(x-1)\sum_{n=N+1}^{\infty}x^{-n}\right]=a.
$$

This recovers the number exactly. The order of operations matters. Scaling happens before taking the limit. The unscaled real limit is zero and there is no last natural-number position. A positive terminal value would require additional rules outside the real series.

## Verification

[Lean source](RadixSeries.lean) · [Audit](audit.txt) · [Runner](audit.py)

The user-facing index starts at 1. Lean sums over natural numbers starting at 0 and shifts the exponent by one. See `ones_has_sum`, `weighted_tail`, `any_base_limit`, `all_numerators` and `scaled_tail_limit`. The 18 named checks include helper facts. From a clean built Mathlib checkout at b5eba595428809e96f3ed113bc7ba776c5f801ac, run `lake env python -B /absolute/path/to/audit.py` with the pinned Lean 4.8.0 toolchain.

