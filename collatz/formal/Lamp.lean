import Threshold

/- Hollow Purple Integer Approach. Finite parity-tree argument.
   Trevor Ponto proposed the reciprocal construction. Proof by Codex. -/
noncomputable section
namespace MovingUnit
open Real

def energy (r : ℝ) := √(max 3 (2*r-7))
def cost (r : ℝ) := (if r < 5 then (1:ℝ)/20 else 1) * energy r

theorem energy_square (r : ℝ) : energy r ^ 2 = max 3 (2*r-7) :=
  Real.sq_sqrt (le_max_of_le_left (by norm_num))

theorem energy_floor (r : ℝ) : √3 ≤ energy r :=
  Real.sqrt_le_sqrt (le_max_left _ _)

theorem short_cost {r : ℝ} (h : r < 5) : cost r = √3 / 20 := by
  unfold cost energy
  rw [if_pos h, max_eq_left (by linarith)]
  ring

theorem high_cost {r : ℝ} (h : 5 ≤ r) : cost r ^ 2 = 2*r-7 := by
  unfold cost
  rw [if_neg (not_lt.mpr h),one_mul,energy_square,max_eq_right (by linarith)]

theorem energy_compare {x y : ℝ} (sq : x^2 ≤ y^2) (pos : 0 ≤ y) : x ≤ y := by
  by_contra! h
  nlinarith only [sq,mul_pos (sub_pos.mpr h) (show 0 < x+y by linarith)]

theorem pair_energy (r : ℝ) :
    cost ((r+1)/2) + cost (3*(r+1)/2) ≤ (197/100) * energy r := by
  have s := energy_square r
  have f := energy_floor r
  have p : 0 ≤ energy r := (Real.sqrt_nonneg _).trans f
  have g : 0 ≤ √(3:ℝ) := Real.sqrt_nonneg _
  by_cases h : r < 9
  · rw [short_cost (by linarith : (r+1)/2 < 5)]
    have upper : cost (3*(r+1)/2) ≤ 192/100 * energy r := by
      by_cases small : 3*(r+1)/2 < 5
      · rw [short_cost small]
        linarith
      have eq := high_cost (le_of_not_gt small)
      have v : 3 ≤ energy r ^ 2 := s.symm ▸ le_max_left _ _
      have w : 2*r-7 ≤ energy r ^ 2 := s.symm ▸ le_max_right _ _
      apply energy_compare _ (by positivity)
      nlinarith only [eq,v,w]
    linarith
  · have l := high_cost (show 5 ≤ (r+1)/2 by linarith)
    have u := high_cost (show 5 ≤ 3*(r+1)/2 by linarith)
    rw [max_eq_right (by linarith)] at s
    apply energy_compare _ (by positivity)
    nlinarith only [l,u,s,le_of_not_gt h,
      sq_nonneg (18*cost ((r+1)/2) - 7*cost (3*(r+1)/2))]

end MovingUnit

#print axioms MovingUnit.energy_square
#print axioms MovingUnit.energy_floor
#print axioms MovingUnit.short_cost
#print axioms MovingUnit.high_cost
#print axioms MovingUnit.energy_compare
#print axioms MovingUnit.pair_energy
