import Signals

noncomputable section
namespace MovingUnit
open Finset

def Chain (n i T : ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => ∃ j ≥ i, j ≤ T ∧ Pulse n j ∧ Chain n (j+1) T k

def Ceiling (n T : ℕ) := ∀ t ≤ T, Pulse n t → unitAt n t ≤ 101/100

theorem floor_ceiling {n T : ℕ} (big : 128 ≤ n) (floor : ∀ i ≤ T, n ≤ orbit n i) :
    Ceiling n T := by
  intro t ht h
  have u : (n:ℝ) ≤ orbit n t := by exact_mod_cast floor t ht
  have b : (128:ℝ) ≤ n := by exact_mod_cast big
  have e := mass_identity n t
  unfold Pulse at h
  by_contra! hi
  nlinarith only [e,h,hi,b,mul_le_mul_of_nonneg_right u (unit_pos n t).le,
    mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr hi.le)]

theorem next_unit (n t : ℕ) : unitAt n (t+1) =
    if orbit n t % 2 = 0 then 2 * unitAt n t else 2 * unitAt n t / 3 := by
  unfold unitAt
  rw [odds,pow_succ]
  split
  · ring
  · rw [pow_succ]; ring

theorem mass_next (n t : ℕ) : past n (t+1) = past n t + unitAt n t :=
  sum_range_succ _ _

theorem spaced {n t T : ℕ} (cap : Ceiling n T) (room : t+1 ≤ T) (hi : (57:ℝ)/20 ≤ past n t)
    (h : Pulse n t) : ¬ Pulse n (t+1) := by
  intro g
  have a := cap t (by omega) h
  have b := cap _ room g
  have e := next_unit n t
  unfold Pulse at h g
  rw [mass_next] at g
  split at e <;> linarith

theorem late_cost {n i k T : ℕ} (cap : Ceiling n T) (hi : (57:ℝ)/20 ≤ past n i)
    (ch : Chain n i T (k+1)) : past n i * (4/3)^k < 101/20 := by
  induction k generalizing i with
  | zero =>
    obtain ⟨j,hj,room,g,_⟩ := ch
    have h := cap _ room g
    unfold Pulse at g
    rw [pow_zero,mul_one]
    linarith [past_mono n hj]
  | succ k ih =>
    obtain ⟨j,hj,room,g,more⟩ := ch
    obtain ⟨s,hs,st,v,tail⟩ := more
    have sep := spaced cap (by omega : j+1 ≤ T) (hi.trans (past_mono n hj)) g
    have two : j+2 ≤ s := by
      have ne : s ≠ j+1 := by rintro rfl; contradiction
      omega
    have l := ih (i:=j+2) (hi.trans (past_mono n (by omega))) ⟨s,two,st,v,tail⟩
    have a : past n i * (4/3) ≤ past n (j+2) := by
      have e := next_unit n j
      unfold Pulse at g
      rw [mass_next, mass_next]
      have u := past_mono n hj
      split at e <;> linarith
    rw [pow_succ, mul_comm ((4/3:ℝ)^k), ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (by positivity)) l

end MovingUnit

#print axioms MovingUnit.floor_ceiling
#print axioms MovingUnit.next_unit
#print axioms MovingUnit.mass_next
#print axioms MovingUnit.spaced
#print axioms MovingUnit.late_cost
