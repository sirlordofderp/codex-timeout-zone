import AnchorLift

namespace MovingUnit

/- p/q is the current leading coefficient. At its first strict
   contraction, count that cylinder once and do not extend it. -/
def firstWeight : ℕ → ℕ → ℕ → ℚ
  | 0, p, q => if p < q then 1 else 0
  | h+1, p, q => if p < q then 1 else
      firstWeight h (2*p) q + firstWeight h (2*p) (3*q) / 3

theorem weight_square (h p q : ℕ) :
    (p:ℚ)^2 * firstWeight h p q ≤ (q:ℚ)^2 := by
  induction h generalizing p q with
  | zero =>
    rw [firstWeight]
    split
    · rename_i lt
      rw [mul_one]
      exact_mod_cast Nat.pow_le_pow_left lt.le 2
    · rw [mul_zero]; exact sq_nonneg _
  | succ h ih =>
    rw [firstWeight]
    split
    · rename_i lt
      rw [mul_one]
      exact_mod_cast Nat.pow_le_pow_left lt.le 2
    · have left := ih (2*p) q
      have right := ih (2*p) (3*q)
      push_cast at left right
      linarith only [left, right]

theorem weight_anchor (h p q c : ℕ) (bound : q*c ≤ p) :
    (q:ℚ)^2 * (c:ℚ)^2 * firstWeight h p q ≤ (q:ℚ)^2 := by
  have b : (q:ℚ)^2 * (c:ℚ)^2 ≤ (p:ℚ)^2 := by
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left bound 2
  have nn (d x y : ℕ) : 0 ≤ firstWeight d x y := by
    induction d generalizing x y with
    | zero => rw [firstWeight]; split <;> norm_num
    | succ d ih =>
      rw [firstWeight]
      split
      · norm_num
      · exact add_nonneg (ih _ _) (div_nonneg (ih _ _) (by norm_num))
  exact (mul_le_mul_of_nonneg_right b (nn _ _ _)).trans (weight_square _ _ _)
end MovingUnit

#print axioms MovingUnit.weight_square
#print axioms MovingUnit.weight_anchor
