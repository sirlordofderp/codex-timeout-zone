import RingGate

namespace MovingUnit

theorem lower_band {L m p a : ℕ} (b : band m p a) (hl : L ≤ m-3) :
    L*(2^p)^9 ≤ (L+3*a)*(3^a)^9 := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le hl
  have top := b.2
  rw [e,add_mul,show L+d+3*a=L+3*a+d by omega,add_mul (L+3*a)] at top
  have h := Nat.mul_le_mul_left d (Nat.pow_le_pow_left b.1.le 9)
  omega

theorem scale_reject {L B X Z : ℕ} (hz : 0 < Z)
    (reject : (L+B)*Z < L*X) (k : ℕ) (pos : 0 < k) :
    (L+B*k)*Z^k < L*X^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases zero : k = 0
    · subst k; simpa using reject
    have ux : Z < X := by
      apply Nat.lt_of_mul_lt_mul_left (a:=L)
      exact (Nat.mul_le_mul_right Z (Nat.le_add_right L B)).trans_lt reject
    have less := Nat.mul_le_mul_left (B*k) ux.le
    have lt : (L+B*(k+1))*Z < (L+B*k)*X := by
      rw [show L+B*(k+1)=L+B+B*k by ring,add_mul,add_mul L (B*k)]
      exact Nat.add_lt_add_of_lt_of_le reject less
    calc
      _ = ((L+B*(k+1))*Z)*Z^k := by rw [pow_succ']; ring
      _ < ((L+B*k)*X)*Z^k := Nat.mul_lt_mul_of_pos_right lt (pow_pos hz _)
      _ = ((L+B*k)*Z^k)*X := by ring
      _ < L*X^k*X := Nat.mul_lt_mul_of_pos_right (ih (by omega)) (hz.trans ux)
      _ = _ := by rw [pow_succ,mul_assoc]

theorem excluded_rays {m p r a L k : ℕ} (h : LoopData m p)
    (floor : L+3 ≤ m) (kpos : 0 < k)
    (oddCount : odds m p = a*k) (reject : (L+3*a)*(3^a)^9 < L*(2^r)^9) :
    p < r*k := by
  have upper := lower_band (loop_band h).2.2.2 (show L ≤ m-3 by omega)
  rw [oddCount, pow_mul 3,← mul_assoc 3 a k,← pow_mul (3^a), mul_comm k 9, pow_mul (3^a)] at upper
  have e := scale_reject (by exact pow_pos (pow_pos (by decide) _) _) reject k kpos
  by_contra! ge
  have bottom := Nat.mul_le_mul_left L (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ge) 9)
  rw [pow_mul 2 r k,← pow_mul (2^r), mul_comm k 9, pow_mul (2^r)] at bottom
  exact (not_lt_of_ge (bottom.trans upper)) e

theorem old_allows : 2^214 * 2048^135 ≤ (3*2048+1:ℕ)^135 := by decide

theorem cut_135 {m p k : ℕ} (h : LoopData m p) (kpos : 0 < k)
    (oddCount : odds m p = 135*k) : p < 214*k :=
  excluded_rays h (L:=2045) (loop_band h).1 kpos oddCount (by decide)

theorem no_135 {m p : ℕ} (h : LoopData m p) : odds m p ≠ 135 := by
  intro e
  have c := (loop_band h).2.2.2.1
  rw [e] at c
  have s := cut_135 h (k:=1) (by decide) (by simpa using e)
  have u := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : p ≤ 213)
  exact (not_lt_of_ge (u.trans (by decide : 2^213 ≤ (3:ℕ)^135))) c
end MovingUnit

#print axioms MovingUnit.lower_band
#print axioms MovingUnit.scale_reject
#print axioms MovingUnit.excluded_rays
#print axioms MovingUnit.old_allows
#print axioms MovingUnit.cut_135
#print axioms MovingUnit.no_135
