import Endpoints

/- Trevor Ponto's reciprocal plus one. The plus one is applied before
   passing to the hyperreal representative, keeping the parity data. -/
noncomputable section
namespace MovingUnit
open Filter Hyperreal

theorem two_power_drop (q : ℕ) : orbit (4*q+1) 2 = 3*q+1 := by
  change step (step (4*q+1)) = _
  have h := step_odd (x:=4*q+1) (by omega)
  have u := step_even (x:=step (4*q+1)) (by omega)
  omega

theorem repeated_plus (j q : ℕ) : orbit (4^j*q+1) (2*j) = 3^j*q+1 := by
  induction j generalizing q with
  | zero => simp [orbit]
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (2*j),orbit_extend,
      pow_succ',mul_assoc, two_power_drop, mul_left_comm 3,ih,pow_succ,mul_assoc]

theorem plus_step {b : ℕ} (hb : 2 ≤ b) (even : b%2=0) (k : ℕ) :
    (b^horizon k + 1)%2=1 ∧
    4*orbit (b^horizon k+1) 2 = 3*b^horizon k+4 ∧
    orbit (b^horizon k+1) 2 < b^horizon k+1 := by
  obtain ⟨c,ec⟩ := Nat.dvd_of_mod_eq_zero even
  have d : 4 ∣ b^horizon k := by
    refine dvd_trans ?_ (pow_dvd_pow b (show 2 ≤ horizon k by unfold horizon; omega))
    rw [ec,mul_pow]
    exact dvd_mul_right _ _
  obtain ⟨q,eq⟩ := d
  have pos : 0 < b^horizon k := pow_pos (by omega) _
  rw [eq,two_power_drop]
  omega

def plusInput (b : ℕ) := ofSeq (fun k => ((b^horizon k+1:ℕ):ℝ))
def plusOutput (b : ℕ) := ofSeq (fun k => (orbit (b^horizon k+1) 2:ℝ))

theorem plus_inverse {b : ℕ} (hb : 2 ≤ b) :
    plusInput b = (won b)⁻¹ + 1 := by
  have h : (won b)⁻¹ = topUnit b := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact flip hb)
  rw [h]
  change ofSeq _ = ofSeq (fun k => (b:ℝ)^horizon k + 1)
  apply seq_equal
  exact eventually_of_forall fun k => by push_cast; rfl

theorem hyper_drop {b : ℕ} (hb : 2 ≤ b) (even : b%2=0) :
    plusOutput b < (won b)⁻¹ + 1 := by
  rw [← plus_inverse hb]
  apply ofSeq_lt_ofSeq.mpr
  exact eventually_of_forall fun k => by exact_mod_cast (plus_step hb even k).2.2

theorem hyper_after {b : ℕ} (hb : 2 ≤ b) (even : b%2=0) :
    4*plusOutput b = 3*topUnit b+4 := by
  change ofSeq (fun k => 4*(orbit (b^horizon k+1) 2:ℝ)) =
    ofSeq (fun k => 3*(b:ℝ)^horizon k+4)
  apply seq_equal
  exact eventually_of_forall fun k => by exact_mod_cast (plus_step hb even k).2.1
end MovingUnit

#print axioms MovingUnit.two_power_drop
#print axioms MovingUnit.repeated_plus
#print axioms MovingUnit.plus_step
#print axioms MovingUnit.plus_inverse
#print axioms MovingUnit.hyper_drop
#print axioms MovingUnit.hyper_after
