import Init

/- Trevor Ponto's terminal decimal question. Finite arithmetic behind
   the ordered sequence construction, checked separately by Codex. -/
namespace TerminalOne

/-- Denominator of the decimal whose sole 1 is in position n. -/
def scale (n : Nat) := 10 ^ n

/-- With common denominator 10^n, the numerator ends in 1 and
    is smaller than the weight of every earlier place. -/
theorem sole_digit (n k : Nat) (hk : k < n) :
    scale n / scale n = 1 ∧ scale k / scale n = 0 := by
  constructor
  · exact Nat.div_self (by unfold scale; exact Nat.pow_pos (by decide))
  · exact Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

/-- For every fixed denominator m, ultimately 1/10^n < 1/m
    for positive m, written after clearing the denominators. -/
theorem small (m n : Nat) (hm : m ≤ n) : m < scale n :=
  Nat.lt_of_le_of_lt hm (Nat.lt_pow_self (by decide))

theorem shift (n : Nat) : scale (n+1) = scale n * 10 := by
  exact Nat.pow_succ 10 n

theorem square (n : Nat) : scale n * scale n = 100 ^ n := by
  exact (Nat.mul_pow 10 10 n).symm

/-- For coefficients in descending order this is the numerator
    after multiplying P(1/B) by B^degree. -/
def cleared (B : Int) : List Int → Int
  | [] => 0
  | a :: tail => a + B * cleared B tail

/-- Any fixed nonzero leading coefficient obstructs a zero at 1/10^n
    for every n greater than or equal to its absolute value. -/
theorem no_root (a : Int) (tail : List Int) (ha : a ≠ 0)
    (n : Nat) (hn : a.natAbs ≤ n) : cleared (scale n) (a :: tail) ≠ 0 := by
  intro h
  change a + (scale n : Int) * cleared (scale n) tail = 0 at h
  have dvd : (scale n : Int) ∣ a := by
    apply (Int.dvd_add_left (Int.dvd_mul_right (scale n : Int) (cleared (scale n) tail))).mp
    rw [h]
    exact Int.dvd_zero _
  exact ha (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (small _ _ hn))

/-- The two possible leading exponents in P(s)^2 = s Q(s)^2
    have different parity. -/
theorem order_parity (i j : Nat) : i+i ≠ 1+j+j := by omega

end TerminalOne
#print axioms TerminalOne.sole_digit
#print axioms TerminalOne.small
#print axioms TerminalOne.shift
#print axioms TerminalOne.square
#print axioms TerminalOne.no_root
#print axioms TerminalOne.order_parity
