import Visits
import Frontier
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace MovingUnit
open Finset

def reciprocal (n i : ℕ) : ℝ := 1 / (orbit n i : ℝ)

theorem shell {n : ℕ} (inj : Function.Injective (orbit n))
    (m : ℕ) (S : Finset ℕ)
    (lower : ∀ i ∈ S, 32^m ≤ orbit n i)
    (upper : ∀ i ∈ S, orbit n i < 32^(m+1)) :
    ∑ i ∈ S, reciprocal n i ≤ 90 * ((15:ℝ)/16)^m := by
  have c : (S.card : ℝ) ≤ 3 * 30^(m+1) := by exact_mod_cast visit_bound inj _ S upper
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ)/32^m := by
      refine sum_le_sum ?_
      intro i hi
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast lower i hi
    _ = S.card * ((1:ℝ)/32^m) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 3 * 30^(m+1) * ((1:ℝ)/32^m) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by
      rw [show (15:ℝ)/16 = 30/32 by norm_num, div_pow, pow_succ]
      ring

theorem shells {n : ℕ} (inj : Function.Injective (orbit n))
    (k m : ℕ) (S : Finset ℕ)
    (lower : ∀ i ∈ S, 32^m ≤ orbit n i)
    (upper : ∀ i ∈ S, orbit n i < 32^(m+k)) :
    ∑ i ∈ S, reciprocal n i ≤ 1440 * ((15:ℝ)/16)^m := by
  induction k generalizing m S with
  | zero =>
    have empty : S = ∅ := eq_empty_iff_forall_not_mem.mpr fun i hi =>
      (not_lt_of_ge (lower i hi)) (upper i hi)
    rw [empty, sum_empty]
    positivity
  | succ k ih =>
    let p := fun i => orbit n i < 32^(m+1)
    have a := shell inj m (S.filter p)
      (fun i hi => lower _ (mem_filter.mp hi).1) (fun i hi => (mem_filter.mp hi).2)
    have b := ih (m+1) (S.filter (fun i => ¬p i))
      (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
      (fun i hi => by
        rw [show m+1+k = m+(k+1) by omega]
        exact upper _ (mem_filter.mp hi).1)
    rw [← sum_filter_add_sum_filter_not S p]
    have both := add_le_add a b
    rw [pow_succ ((15:ℝ)/16) m] at both
    linarith only [both]

theorem reciprocal_bound {n : ℕ} (inj : Function.Injective (orbit n))
    (S : Finset ℕ) (m : ℕ) (lower : ∀ i ∈ S, 32^m ≤ orbit n i) :
    ∑ i ∈ S, reciprocal n i ≤ 1440 * ((15:ℝ)/16)^m := by
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h, sum_empty]
    positivity
  obtain ⟨x, _, hx⟩ := exists_max_image S (orbit n) h
  apply shells inj (orbit n x) m S lower
  intro i hi
  exact lt_of_le_of_lt ((hx i hi).trans (Nat.le_add_left _ m))
    (Nat.lt_pow_self (by decide : 1 < 32) _)

theorem reciprocal_summable {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n)) :
    Summable (reciprocal n) := by
  apply summable_of_sum_le (c := (1440:ℝ))
  · intro i
    change 0 ≤ 1 / (orbit n i : ℝ)
    positivity
  · intro S
    have h := reciprocal_bound inj S 0 (fun i _ => stays_positive pos i)
    simpa using h

end MovingUnit

#print axioms MovingUnit.shell
#print axioms MovingUnit.shells
#print axioms MovingUnit.reciprocal_bound
#print axioms MovingUnit.reciprocal_summable
