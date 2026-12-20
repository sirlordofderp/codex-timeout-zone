import Pattern
import Mathlib.Analysis.PSeries

noncomputable section
namespace MovingUnit

def synthetic (t : ℕ) : ℝ := 2^t / 3^schedule t

theorem power129 (x : ℝ) (hp : 0 ≤ x) :
    (x ^ ((129:ℝ)/128))^128 = x^129 := by
  rw [← Real.rpow_mul_natCast hp, show (129:ℝ)/128 * ((128:ℕ):ℝ) = ((129:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem schedule_upper (t : ℕ) :
    synthetic t ≤ ((4:ℝ)^((129:ℝ)/128)) * (1 / |(t:ℝ)+4|^((129:ℝ)/128)) := by
  have pos : (0:ℝ) < (t:ℝ)+4 := by positivity
  rw [abs_of_pos pos, ← mul_div_assoc, mul_one, synthetic]
  apply (div_le_div_iff (by positivity) (by positivity)).mpr
  by_contra! bad
  have strict := pow_lt_pow_left bad (by positivity) (n := 128) (by decide)
  rw [mul_pow, mul_pow, power129 _ (by norm_num), power129 _ pos.le, mul_comm ((4:ℝ)^129)] at strict
  have h := (sandwich t).1
  unfold target level at h
  apply (not_lt_of_ge _ strict)
  exact_mod_cast h

theorem synthetic_summable : Summable synthetic := by
  apply Summable.of_nonneg_of_le _ schedule_upper
    (((Real.summable_one_div_nat_add_rpow 4 ((129:ℝ)/128)).mpr
      (by norm_num)).mul_left ((4:ℝ)^((129:ℝ)/128)))
  intro i
  unfold synthetic
  positivity

end MovingUnit

#print axioms MovingUnit.power129
#print axioms MovingUnit.schedule_upper
#print axioms MovingUnit.synthetic_summable
