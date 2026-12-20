import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Trevor Ponto proposed using x as both the radix and the denominator base.
   Codex formalization. All sums in this file have real values. -/
noncomputable section
namespace MovingUnit
open Filter Finset

def place (x N : ℕ) : ℝ := (1 / (x:ℝ))^N

def ones (x N : ℕ) : ℝ := ∑ j ∈ range N, place x (j+1)

def rest (x N : ℕ) : ℝ := ∑' j : ℕ, place x (N+1+j)

theorem radix_gt {x : ℕ} (h : 2 ≤ x) : (1:ℝ) < x := by
  exact_mod_cast (show 1 < x by omega)

theorem place_fraction (x N : ℕ) : place x N = 1 / (x:ℝ)^N := by
  simp only [place,div_pow,one_pow]

theorem ratio_lt {x : ℕ} (h : 2 ≤ x) : 1 / (x:ℝ) < 1 := by
  have e := radix_gt h
  rw [div_lt_iff (by linarith : 0 < (x:ℝ)), one_mul]
  exact e

theorem place_positive {x : ℕ} (h : 2 ≤ x) (N : ℕ) : 0 < place x N := by
  unfold place
  positivity

theorem place_down {x : ℕ} (h : 2 ≤ x) (N : ℕ) : place x (N+1) < place x N := by
  have e := mul_lt_mul_of_pos_left (ratio_lt h) (place_positive h N)
  simpa only [place,pow_succ,mul_one] using e

theorem reciprocal_scale {x : ℕ} (h : 2 ≤ x) (N : ℕ) :
    (x:ℝ)^N * place x N = 1 := by
  rw [place_fraction]
  field_simp

theorem tail_has_sum {x : ℕ} (h : 2 ≤ x) (N : ℕ) :
    HasSum (fun j : ℕ => place x (N+1+j)) (place x N / ((x:ℝ)-1)) := by
  have g := (hasSum_geometric_of_lt_one (by positivity) (ratio_lt h)).mul_left
    (place x (N+1))
  have e : place x (N+1) * (1-1/(x:ℝ))⁻¹ = place x N / ((x:ℝ)-1) := by
    have nz : (x:ℝ)-1 ≠ 0 := by linarith [radix_gt h]
    rw [show 1-1/(x:ℝ) = ((x:ℝ)-1)/x by field_simp]
    unfold place
    rw [pow_succ]
    field_simp
    ring
  rw [e] at g
  exact g.congr_fun (fun j => by simp only [place,pow_add])

theorem ones_has_sum {x : ℕ} (h : 2 ≤ x) :
    HasSum (fun j : ℕ => place x (j+1)) (1 / ((x:ℝ)-1)) := by
  have t := tail_has_sum h 0
  rw [show place x 0 = 1 by simp [place]] at t
  exact t.congr_fun (fun j => by rw [zero_add,Nat.add_comm])

theorem all_ones {x : ℕ} (h : 2 ≤ x) :
    (∑' j : ℕ, place x (j+1)) = 1 / ((x:ℝ)-1) := (ones_has_sum h).tsum_eq

theorem weighted_tail {x : ℕ} (h : 2 ≤ x) (N : ℕ) :
    ((x:ℝ)-1) * rest x N = place x N := by
  have nz : (x:ℝ)-1 ≠ 0 := by linarith [radix_gt h]
  unfold rest
  rw [(tail_has_sum h N).tsum_eq]
  field_simp

theorem finite_series {x : ℕ} (h : 2 ≤ x) (N : ℕ) :
    ((x:ℝ)-1) * ones x N + place x N = 1 := by
  induction N with
  | zero => simp [place, ones]
  | succ N ih =>
    have shift : (x:ℝ) * place x (N+1) = place x N := by
      unfold place
      rw [pow_succ]
      field_simp
      ring
    have e : ones x (N+1) = ones x N + place x (N+1) := sum_range_succ _ _
    rw [e]
    nlinarith only [ih,shift]

theorem place_zero_limit {x : ℕ} (h : 2 ≤ x) :
    Tendsto (place x) atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (ratio_lt h)

theorem recovered_one {x : ℕ} (h : 2 ≤ x) (N : ℕ) :
    (x:ℝ)^N * (1 - ((x:ℝ)-1) * ones x N) = 1 := by
  rw [show 1 - ((x:ℝ)-1) * ones x N = place x N by linarith [finite_series h N]]
  exact reciprocal_scale h N

theorem weighted_full {x : ℕ} (h : 2 ≤ x) :
    HasSum (fun j : ℕ => ((x:ℝ)-1)*place x (j+1)) 1 := by
  have nz : (x:ℝ)-1 ≠ 0 := by linarith [radix_gt h]
  have s := (ones_has_sum h).mul_left ((x:ℝ)-1)
  rwa [show ((x:ℝ)-1)*(1/((x:ℝ)-1)) = 1 by field_simp] at s

theorem any_base_limit (b : ℕ → ℕ) (valid : ∀ N, 2 ≤ b N) :
    Tendsto (fun N => place (b N) N) atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (place_zero_limit (x:=2) (by decide))
  · exact fun N => (place_positive (valid N) N).le
  · intro N
    change place (b N) N ≤ place 2 N
    rw [place_fraction,place_fraction]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left (by positivity) (by exact_mod_cast valid N) _

theorem all_numerators {x : ℕ} (h : 2 ≤ x) (a N : ℕ) :
    (x:ℝ)^N * ((a:ℝ)*(((x:ℝ)-1)*rest x N)) = (a:ℝ) := by
  rw [weighted_tail h, mul_left_comm,reciprocal_scale h,mul_one]

theorem no_last_positive (b : ℕ → ℕ) (valid : ∀ N, 2 ≤ b N) (v : ℝ)
    (limit : Tendsto (fun N => place (b N) N) atTop (nhds v)) : v = 0 :=
  tendsto_nhds_unique limit (any_base_limit b valid)

theorem scaled_tail_limit (b : ℕ → ℕ) (valid : ∀ N, 2 ≤ b N) :
    Tendsto (fun N => (b N:ℝ)^N * (((b N:ℝ)-1)*rest (b N) N)) atTop (nhds 1) := by
  have e : (fun N => (b N:ℝ)^N * (((b N:ℝ)-1)*rest (b N) N)) = fun _ : ℕ => (1:ℝ) := by
    funext N
    rw [weighted_tail (valid N),reciprocal_scale (valid N)]
  rw [e]
  exact tendsto_const_nhds

end MovingUnit

#print axioms MovingUnit.radix_gt
#print axioms MovingUnit.place_fraction
#print axioms MovingUnit.ratio_lt
#print axioms MovingUnit.place_positive
#print axioms MovingUnit.place_down
#print axioms MovingUnit.reciprocal_scale
#print axioms MovingUnit.tail_has_sum
#print axioms MovingUnit.ones_has_sum
#print axioms MovingUnit.all_ones
#print axioms MovingUnit.weighted_tail
#print axioms MovingUnit.finite_series
#print axioms MovingUnit.place_zero_limit
#print axioms MovingUnit.recovered_one
#print axioms MovingUnit.weighted_full
#print axioms MovingUnit.any_base_limit
#print axioms MovingUnit.all_numerators
#print axioms MovingUnit.no_last_positive
#print axioms MovingUnit.scaled_tail_limit
