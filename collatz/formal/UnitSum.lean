import Reciprocal

noncomputable section
namespace MovingUnit
open Finset

def unitAt (n t : ℕ) : ℝ := 2^t / 3^odds n t
def scaled (n t : ℕ) : ℝ := unitAt n t * (orbit n t : ℝ)

theorem scaled_step (n t : ℕ) :
    scaled n (t+1) = scaled n t + if orbit n t % 2 = 0 then 0 else unitAt n t / 3 := by
  unfold scaled unitAt
  rw [orbit, odds, pow_succ]
  by_cases h : orbit n t % 2 = 0
  · rw [if_pos h, if_pos h, add_zero]
    have e : 2 * (step (orbit n t) : ℝ) = orbit n t := by exact_mod_cast step_even h
    rw [← e]
    ring
  · rw [if_neg h, if_neg h, pow_succ]
    have e : 2 * (step (orbit n t) : ℝ) = 3*(orbit n t : ℝ) + 1 := by
      exact_mod_cast step_odd h
    rw [show (step (orbit n t) : ℝ) = (3*(orbit n t : ℝ)+1)/2 by linarith]
    ring

theorem scaled_nonneg (n t : ℕ) : 0 ≤ scaled n t := by
  unfold scaled unitAt
  positivity

theorem undo_scale {n : ℕ} (pos : 0 < n) (t : ℕ) :
    scaled n t * reciprocal n t = unitAt n t := by
  have ne : (orbit n t : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast stays_positive pos t)
  unfold reciprocal scaled
  field_simp

theorem scaled_product_bound {n : ℕ} (pos : 0 < n) (t : ℕ) :
    scaled n t ≤ (n : ℝ) * Real.exp ((∑ j ∈ range t, reciprocal n j)/3) := by
  induction t with
  | zero => simp [scaled, unitAt, odds, orbit]
  | succ t ih =>
    rw [sum_range_succ, add_div, Real.exp_add, ← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (scaled_nonneg n t))
    rw [mul_add, mul_one, ← mul_div_assoc, undo_scale pos, scaled_step]
    have z : 0 < unitAt n t := by unfold unitAt; positivity
    split <;> linarith

theorem scaled_ceiling {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n))
    (t : ℕ) : scaled n t ≤ (n : ℝ) * Real.exp 480 := by
  have b := reciprocal_bound inj (range t) 0 (fun i _ => stays_positive pos i)
  rw [pow_zero, mul_one] at b
  exact (scaled_product_bound pos t).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _))

theorem unit_summable {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n)) :
    Summable (unitAt n) := by
  apply Summable.of_nonneg_of_le _ _ ((reciprocal_summable pos inj).mul_left
    ((n:ℝ) * Real.exp 480))
  · intro i
    unfold unitAt
    positivity
  · intro i
    rw [← undo_scale pos i]
    exact mul_le_mul_of_nonneg_right (scaled_ceiling pos inj i)
      (by unfold reciprocal; positivity)

theorem no_cross_unit_limit {n : ℕ} (pos : 0 < n) (low : ∀ t, 2^t ≤ 3^odds n t) :
    Filter.Tendsto (unitAt n) Filter.atTop (nhds 0) :=
  (unit_summable pos (no_cross_injective pos low)).tendsto_atTop_zero

end MovingUnit

#print axioms MovingUnit.scaled_step
#print axioms MovingUnit.scaled_nonneg
#print axioms MovingUnit.undo_scale
#print axioms MovingUnit.scaled_product_bound
#print axioms MovingUnit.scaled_ceiling
#print axioms MovingUnit.unit_summable
#print axioms MovingUnit.no_cross_unit_limit
