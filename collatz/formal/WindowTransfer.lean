import Escape

namespace MovingUnit

def lateAt (x H : ℕ) : Prop := 2 < orbit x H

theorem size_floor (x t : ℕ) : x ≤ 2^t * orbit x t := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [orbit,pow_succ,mul_assoc]
    apply le_trans ih
    apply Nat.mul_le_mul_left
    rw [step]
    split <;> omega

theorem late_earlier {x H j : ℕ} (p : lateAt x H) (l : j ≤ H) : lateAt x j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction k with
  | zero => exact p
  | succ k ih =>
    apply ih
    unfold lateAt at *
    rw [← add_assoc,orbit,step] at p
    split at p <;> omega

theorem late_meeting {x b H i j : ℕ} (late : lateAt x H)
    (eq : orbit b j = orbit x i) (time : i ≤ j) (large : 2^(i+1) < b) :
    lateAt b H := by
  by_cases h : H < i
  · have l := size_floor b H
    have p : 2^H*2 ≤ (2:ℕ)^(i+1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    by_contra e
    unfold lateAt at e
    exact (not_lt_of_ge (l.trans ((Nat.mul_le_mul_left _ (le_of_not_gt e)).trans p))) large
  · have bLate : lateAt b (j+(H-i)) := by
      unfold lateAt
      rw [orbit_extend,eq,← orbit_extend,Nat.add_sub_of_le (by omega)]
      exact late
    exact late_earlier bLate (by omega)

theorem late_transfer {x d b H l j : ℕ} (pos : 0 < d) (odd : d%2 = 1)
    (splitx : x = 2^l*d) (late : lateAt x H) (far : 4*x < b)
    (meet : orbit b j = step d) : lateAt b H := by
  have strip (k : ℕ) : orbit (2^k*d) k = d := by
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      have e : orbit (2^(k+1)*d) 1 = 2^k*d := by
        change step (2^(k+1)*d) = _
        rw [pow_succ',mul_assoc,step,if_pos (by omega)]
        omega
      rw [Nat.add_comm k 1,orbit_extend]
      rw [Nat.add_comm k 1] at e
      rwa [e]
  have big : 2^(l+1+1) ≤ 4*x := by
    rw [splitx,pow_succ,pow_succ]
    have le := Nat.le_mul_of_pos_right (2^l) pos
    linarith
  have clock : l+1 ≤ j := by
    by_contra h
    have u := size_floor b j
    rw [meet] at u
    have e : step d ≤ 2*d := by rw [step,if_neg (by omega)]; omega
    have w := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show j ≤ l by omega)
    have t := u.trans (Nat.mul_le_mul w e)
    rw [splitx] at far
    linarith [Nat.zero_le (2^l*d)]
  apply late_meeting (i:=l+1) (j:=j) late _ clock (big.trans_lt far)
  rw [meet,orbit,splitx,strip]

theorem shared_source (q t : ℕ) :
    orbit (4*q+2) (2+t) = orbit (3*(4*q+2)+2) (2+t) := by
  rw [orbit_extend,orbit_extend (3*(4*q+2)+2)]
  have eq : orbit (4*q+2) 2 = orbit (3*(4*q+2)+2) 2 := by
    simp only [orbit,step]
    split_ifs <;> omega
  rw [eq]

end MovingUnit
#print axioms MovingUnit.size_floor
#print axioms MovingUnit.late_earlier
#print axioms MovingUnit.late_meeting
#print axioms MovingUnit.late_transfer
#print axioms MovingUnit.shared_source
