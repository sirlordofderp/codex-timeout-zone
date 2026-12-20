import Barrier

namespace MovingUnit

def Pattern (c : ℕ → ℕ) : Prop :=
  c 0 = 0 ∧ ∀ t, c (t+1) = c t ∨ c (t+1) = c t + 1

theorem preserve_prefix (n j k : ℕ) (le : j ≤ k) :
    odds (n+2^k) j = odds n j := by
  have h := (lift_prefix n j (2^(k-j))).2
  rw [← pow_add, Nat.add_sub_of_le le] at h
  exact h

theorem alternate (n k : ℕ) (x : ℕ)
    (choice : x = odds n k ∨ x = odds n k + 1) :
    odds n (k+1) = x ∨ odds (n+2^k) (k+1) = x := by
  have h := lift_prefix n k 1
  simp only [mul_one] at h
  have odd : (3:ℕ)^odds n k % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [odds, odds, h.1, h.2]
  split <;> split <;> omega

theorem finite_realizer {c : ℕ → ℕ} (hc : Pattern c) (k : ℕ) :
    ∃ n, 0 < n ∧ n ≤ 2^k ∧ ∀ j ≤ k, odds n j = c j := by
  induction k with
  | zero =>
    refine ⟨1, by decide, by decide, ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj, hc.1, odds]
  | succ k ih =>
    obtain ⟨n,pos,le,match_k⟩ := ih
    have step := hc.2 k
    rw [← match_k k le_rfl] at step
    rw [pow_succ]
    rcases alternate n k _ step with h | h
    · refine ⟨n,pos,by omega, ?_⟩
      intro j hj
      rcases lt_or_eq_of_le hj with l | r
      · exact match_k j (Nat.le_of_lt_succ l)
      · exact r.symm ▸ h
    · refine ⟨n+2^k,by omega,by omega,?_⟩
      intro j hj
      rcases lt_or_eq_of_le hj with l | r
      · exact (preserve_prefix n j k (Nat.le_of_lt_succ l)).trans
          (match_k j (Nat.le_of_lt_succ l))
      · exact r.symm ▸ h

def target (t : ℕ) : ℕ := (2^t)^128 * (t+4)^129
def level (a : ℕ) : ℕ := (3^a)^128 * 4^129

def schedule : ℕ → ℕ
  | 0 => 0
  | t+1 => if target (t+1) ≤ level (schedule t) then schedule t else schedule t + 1

theorem valid_schedule : Pattern schedule := by
  refine ⟨rfl, ?_⟩
  intro t
  rw [schedule]
  split <;> simp

theorem level_step (a : ℕ) : level (a+1) = level a * 3^128 := by
  unfold level
  rw [pow_succ 3 a, mul_pow, Nat.mul_right_comm]

theorem target_mono (t : ℕ) : target t ≤ target (t+1) := by
  exact Nat.mul_le_mul (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ t)) 128)
    (Nat.pow_le_pow_left (by omega) 129)

theorem target_step (t : ℕ) : target (t+1) ≤ target t * 3^128 := by
  have h : 4*(t+1+4) ≤ 5*(t+4) := by omega
  have bound : 2^128*5^129 ≤ (3:ℕ)^128 * 4^129 := by decide
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 4) (n := 129))
  unfold target
  rw [pow_succ 2 t, mul_pow]
  calc
    _ = (2^t)^128 * 2^128 * (4*(t+1+4))^129 := by
      rw [Nat.mul_pow 4, Nat.mul_comm (4^129), ← Nat.mul_assoc]
    _ ≤ (2^t)^128 * 2^128 * (5*(t+4))^129 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ = (2^t)^128 * (t+4)^129 * (2^128*5^129) := by
      rw [Nat.mul_pow 5]
      rw [Nat.mul_comm (5^129)]
      exact mul_mul_mul_comm _ _ _ _
    _ ≤ _ := by rw [Nat.mul_assoc _ (3^128)]; exact Nat.mul_le_mul_left _ bound

theorem sandwich (t : ℕ) :
    target t ≤ level (schedule t) ∧ level (schedule t) ≤ target t * 3^128 := by
  induction t with
  | zero => unfold target level; rw [schedule]; decide
  | succ t ih =>
    rw [schedule]
    split
    · next hl => exact ⟨hl, ih.2.trans (Nat.mul_le_mul_right _ (target_mono t))⟩
    · next hl =>
      rw [level_step]
      exact ⟨(target_step t).trans (Nat.mul_le_mul_right _ ih.1),
        Nat.mul_le_mul_right _ (le_of_not_ge hl)⟩

theorem schedule_low (t : ℕ) : 2^t ≤ 3^schedule t := by
  have b := (sandwich t).1
  have h : (2^t)^128 ≤ (3^schedule t)^128 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 4) (n := 129))
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_add_left 4 t) 129)).trans b
  exact le_of_not_gt fun gt => (not_lt_of_ge h) (Nat.pow_lt_pow_left gt (by decide))

theorem schedule_slow (t : ℕ) : (3^schedule t)^128 ≤ (2^t*3)^128*(t+1)^129 := by
  have b := (sandwich t).2
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 4) (n := 129))
  rw [mul_pow, Nat.mul_assoc _ ((t+1)^129), ← Nat.mul_pow (t+1) 4 129]
  apply b.trans
  unfold target
  rw [Nat.mul_right_comm _ ((t+4)^129)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t+4 ≤ (t+1)*4 by omega) 129)

theorem schedule_finite (k : ℕ) :
    ∃ n, 0 < n ∧ n ≤ 2^k ∧ ∀ j ≤ k,
      odds n j = schedule j ∧ 2^j ≤ 3^odds n j ∧ n ≤ orbit n j := by
  obtain ⟨n,p,u,h⟩ := finite_realizer valid_schedule k
  refine ⟨n,p,u,?_⟩
  intro j hj
  have low : 2^j ≤ 3^odds n j := by rw [h j hj]; exact schedule_low j
  exact ⟨h j hj,low,le_of_not_gt fun drop => (not_lt_of_ge low) (crossing_necessary drop)⟩

theorem schedule_impossible {n : ℕ} (pos : 0 < n) :
    ¬ ∀ t, odds n t = schedule t := by
  intro all_match
  have h : ∀ t, 2^t ≤ 3^odds n t := by
    intro t
    rw [all_match]
    exact schedule_low t
  obtain ⟨t, _, bad⟩ := frequent_growth pos (no_cross_injective pos h) 3 0
  rw [all_match] at bad
  exact (not_lt_of_ge (schedule_slow t)) bad

end MovingUnit

#print axioms MovingUnit.preserve_prefix
#print axioms MovingUnit.alternate
#print axioms MovingUnit.finite_realizer
#print axioms MovingUnit.valid_schedule
#print axioms MovingUnit.level_step
#print axioms MovingUnit.target_mono
#print axioms MovingUnit.target_step
#print axioms MovingUnit.sandwich
#print axioms MovingUnit.schedule_low
#print axioms MovingUnit.schedule_slow
#print axioms MovingUnit.schedule_finite
#print axioms MovingUnit.schedule_impossible
