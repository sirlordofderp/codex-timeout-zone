import Purple

noncomputable section
namespace MovingUnit
open Finset Filter

def inverseUnit (n t : ℕ) : ℝ := (unitAt n t)⁻¹
def past (n t : ℕ) : ℝ := ∑ i ∈ range t, unitAt n i

theorem unit_pos (n t : ℕ) : 0 < unitAt n t := by unfold unitAt; positivity

theorem reciprocal_pair (n t : ℕ) : unitAt n t * inverseUnit n t = 1 :=
  mul_inv_cancel (unit_pos n t).ne'

theorem mass_identity (n t : ℕ) :
    (4*(orbit n t : ℝ)+1) * unitAt n t = 4*(n : ℝ)+1 + past n t := by
  induction t with
  | zero => simp [past,unitAt,orbit,odds]
  | succ t ih =>
    have z := scaled_step n t
    unfold scaled at z
    have u : unitAt n (t+1) =
        if orbit n t % 2 = 0 then 2 * unitAt n t else 2 * unitAt n t / 3 := by
      unfold unitAt
      rw [odds,pow_succ]
      split
      · ring
      · rw [pow_succ]; ring
    have r : past n (t+1) = past n t + unitAt n t := sum_range_succ _ _
    rw [r]
    split at u <;> split at z <;> first | contradiction | linarith only [ih,u,z]

theorem integer_recovery (n t : ℕ) :
    (4*(n : ℝ)+1 + past n t) * inverseUnit n t = 4*(orbit n t : ℝ)+1 := by
  rw [← mass_identity, mul_assoc, reciprocal_pair, mul_one]

theorem past_mono (n : ℕ) : Monotone (past n) := by
  apply monotone_nat_of_le_succ
  intro t
  unfold past
  rw [sum_range_succ]
  exact le_add_of_nonneg_right (unit_pos n t).le

theorem repeat_direction {n : ℕ} (fail : ¬Function.Injective (orbit n)) :
    Tendsto (unitAt n) atTop atTop ∧ Tendsto (inverseUnit n) atTop (nhds 0) := by
  unfold Function.Injective at fail
  push_neg at fail
  obtain ⟨i,j,e,ne⟩ := fail
  have box : ∃ B, ∀ t, orbit n t ≤ B := by
    rcases ne.lt_or_lt with l|l
    · exact repeat_bounded l e
    · exact repeat_bounded l e.symm
  obtain ⟨B,h⟩ := box
  let D := 4*(B:ℝ)+1
  have dp : 0 < D := by dsimp [D]; positivity
  have aux (t : ℕ) : 1 + past n t ≤ D * unitAt n t := by
    have ht : (orbit n t:ℝ) ≤ B := by exact_mod_cast h t
    have v := mul_le_mul_of_nonneg_right
      (show 4*(orbit n t:ℝ)+1 ≤ D by dsimp [D]; linarith) (unit_pos n t).le
    rw [mass_identity] at v
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have lo (t : ℕ) : D⁻¹ ≤ unitAt n t := by
    rw [← one_div,div_le_iff dp,mul_comm (unitAt n t)]
    have s : 0 ≤ past n t := sum_nonneg (fun i _ => (unit_pos n i).le)
    linarith [aux t]
  have tend : Tendsto (unitAt n) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun t : ℕ => (t:ℝ) * D⁻¹ * D⁻¹)
    · intro t
      have a : ∑ _i ∈ range t, D⁻¹ ≤ past n t := sum_le_sum (fun i _ => lo i)
      simp only [sum_const,card_range,nsmul_eq_mul] at a
      rw [← div_eq_mul_inv,div_le_iff dp,mul_comm (unitAt n t)]
      linarith [aux t]
    · exact (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr dp)).atTop_mul_const
        (inv_pos.mpr dp)
  exact ⟨tend,tend.inv_tendsto_atTop⟩

theorem escape_direction {n : ℕ} (p : 0 < n) (inj : Function.Injective (orbit n)) :
    Tendsto (unitAt n) atTop (nhds 0) ∧ Tendsto (inverseUnit n) atTop atTop := by
  have z := (unit_summable p inj).tendsto_atTop_zero
  refine ⟨z,tendsto_atTop.mpr ?_⟩
  intro b
  by_cases h : 0 < b
  · filter_upwards [z.eventually (gt_mem_nhds (inv_pos.mpr h))] with t ht
    exact le_of_lt (by simpa [inverseUnit] using
      (one_div_lt_one_div_of_lt (unit_pos n t) ht))
  · exact eventually_of_forall (fun t => (not_lt.mp h).trans (inv_pos.mpr (unit_pos n t)).le)

end MovingUnit

#print axioms MovingUnit.unit_pos
#print axioms MovingUnit.reciprocal_pair
#print axioms MovingUnit.mass_identity
#print axioms MovingUnit.integer_recovery
#print axioms MovingUnit.past_mono
#print axioms MovingUnit.repeat_direction
#print axioms MovingUnit.escape_direction
