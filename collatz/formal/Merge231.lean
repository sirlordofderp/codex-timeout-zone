import Transfer
namespace MovingUnit

theorem meeting_231 (k : ℕ) :
    orbit (2048*k+231) 11 = 2187*k+248 ∧ orbit (1458*k+165) 1 = 2187*k+248 := by
  have f := (lift_prefix 231 11 k).1
  rw [show orbit 231 11 = 248 by decide,show odds 231 11 = 7 by decide] at f
  constructor
  · rw [add_comm (2048*k),show (2048:ℕ) = 2^11 by decide,f]; omega
  · change step (1458*k+165) = _
    rw [step,if_neg (by omega)]
    omega

theorem family_231 (k : ℕ) :
    ¬ LeastAbove (2048*k+231) ∧ ¬ LeastMiss (2048*k+231) := by
  have no : ¬ (LeastAbove (2048*k+231) ∨ LeastMiss (2048*k+231)) := by
    intro h
    have f := (meeting_231 k).1
    have b := one_inverse_bound h 11 (by rw [f]; omega)
    rw [f] at b
    omega
  exact not_or.mp no

theorem forward_231 (k : ℕ) : ∀ t ≤ 11, 2^t ≤ 3^odds (2048*k+231) t := by
  have checks : ∀ i : Fin 12, 2^i.val ≤ 3^odds 231 i.val := by decide
  intro t le
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le le
  have lift := (lift_prefix 231 t (2^s*k)).2
  rw [← mul_assoc,← pow_add,← eq,show (2:ℕ)^11=2048 by decide,add_comm 231] at lift
  rw [lift]
  exact checks ⟨t,by omega⟩

theorem pass_old_231 (r : ℕ) :
    admissible ((2048*(9*r)+231)%144) ∧ ¬ neighborFilter (2048*(9*r)+231) := by
  constructor
  · rw [show (2048*(9*r)+231)%144=87 by omega]
    unfold admissible
    decide
  · rintro ⟨a,q,e,_,odd,b⟩
    have v : a+1=3 := by
      by_cases g : 4 ≤ a+1
      · obtain ⟨s,h⟩ := Nat.exists_eq_add_of_le g
        rw [h,pow_add,mul_assoc] at e
        omega
      · have : a=0 ∨ a=1 ∨ a=2 := by omega
        rcases this with rfl|rfl|rfl <;> norm_num at e ⊢ <;> omega
    rw [v] at e b
    norm_num at e b
    omega

theorem boundary_self {n : ℕ} (odd : n%2 ≠ 0) :
    2*orbit n 1 = 3*n+1 ∧ (2*orbit n 1-1)/3 = n := by
  have b : 2*orbit n 1 = 3*n+1 := step_odd odd
  exact ⟨b,by omega⟩
end MovingUnit

#print axioms MovingUnit.meeting_231
#print axioms MovingUnit.family_231
#print axioms MovingUnit.forward_231
#print axioms MovingUnit.pass_old_231
#print axioms MovingUnit.boundary_self
