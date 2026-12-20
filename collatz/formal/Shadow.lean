import Pattern

namespace MovingUnit
open Finset

theorem near_is_slow {n t K : ℕ} (near : odds n t ≤ schedule t + K) :
    Slow n (3*3^K) t := by
  have h := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 3) near) 128
  rw [pow_add, mul_pow] at h
  apply h.trans
  apply (Nat.mul_le_mul_right _ (schedule_slow t)).trans
  rw [← mul_assoc (2^t) 3, mul_pow (2^t*3)]
  exact (Nat.mul_right_comm _ _ _).le

theorem few_near {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n)) (K : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ S : Finset ℕ,
      (∀ t ∈ S, t < 31^m ∧ odds n t ≤ schedule t + K) → S.card ≤ C*30^m := by
  obtain ⟨C,h⟩ := sparse_slow pos inj (3*3^K)
  exact ⟨C, fun m S hs => h m S fun t ht =>
    ⟨(hs t ht).1, near_is_slow (hs t ht).2⟩⟩

theorem above_often {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n)) (K J : ℕ) :
    ∃ t ≥ J, schedule t + K < odds n t := by
  obtain ⟨t,ht,fast⟩ := frequent_growth pos inj (3*3^K) J
  exact ⟨t,ht,lt_of_not_ge (fun near => (not_lt_of_ge (near_is_slow near)) fast)⟩

theorem low_time {n t K B : ℕ} (pos : 0 < n) (small : orbit n t ≤ B)
    (near : schedule t ≤ odds n t + K) : t+4 ≤ (B*3^K)^128 * 4^129 := by
  have h : 3^odds n t ≤ 2^t * B := by
    have h1 := Nat.mul_le_mul_left (2^t) small
    rw [ledger] at h1
    exact (Nat.le_mul_of_pos_right _ pos).trans (le_trans (Nat.le_add_right _ _) h1)
  have c : 3^schedule t ≤ 2^t * (B*3^K) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 3) near).trans
    rw [pow_add, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h
  have hi := Nat.mul_le_mul_right (4^129) (Nat.pow_le_pow_left c 128)
  rw [Nat.mul_pow (2^t), Nat.mul_assoc ((2^t)^128)] at hi
  have cmp : (t+4)^129 ≤ (B*3^K)^128 * 4^129 :=
    Nat.le_of_mul_le_mul_left ((sandwich t).1.trans hi)
      (Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    t+4 = (t+4)^1 := (pow_one _).symm
    _ ≤ (t+4)^129 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := cmp

theorem bounded_below_schedule {n B : ℕ} (pos : 0 < n)
    (bounded : ∀ t, orbit n t ≤ B) (K : ℕ) :
    ∃ J, ∀ t ≥ J, odds n t + K < schedule t := by
  exact ⟨(B*3^K)^128 * 4^129, fun t ht => lt_of_not_ge fun near =>
    (not_lt_of_ge (low_time pos (bounded t) near)) (by omega)⟩

theorem count_dichotomy {n : ℕ} (pos : 0 < n) :
    ((∀ K J, ∃ t ≥ J, schedule t + K < odds n t) ∧
      ∀ K : ℕ, ∃ C : ℕ, ∀ m : ℕ, ∀ S : Finset ℕ,
        (∀ t ∈ S, t < 31^m ∧ odds n t ≤ schedule t + K) → S.card ≤ C*30^m) ∨
    (∀ K : ℕ, ∃ J, ∀ t ≥ J, odds n t + K < schedule t) := by
  by_cases inj : Function.Injective (orbit n)
  · exact Or.inl ⟨above_often pos inj, few_near pos inj⟩
  · have bound : ∃ B, ∀ t, orbit n t ≤ B := by
      unfold Function.Injective at inj
      push_neg at inj
      obtain ⟨i,j,h,ne⟩ := inj
      rcases lt_or_gt_of_ne ne with l | g
      · exact repeat_bounded l h
      · exact repeat_bounded g h.symm
    obtain ⟨B,b⟩ := bound
    exact Or.inr (bounded_below_schedule pos b)

theorem no_bounded_shadow {n : ℕ} (pos : 0 < n) (K J : ℕ) :
    ¬ ∀ t ≥ J, odds n t ≤ schedule t + K ∧ schedule t ≤ odds n t + K := by
  intro h
  rcases count_dichotomy pos with many | low
  · obtain ⟨t,ht,g⟩ := many.1 K J
    exact (not_lt_of_ge (h t ht).1) g
  · obtain ⟨j,hj⟩ := low K
    exact (not_lt_of_ge (h (max j J) (le_max_right _ _)).2) (hj _ (le_max_left _ _))

end MovingUnit

#print axioms MovingUnit.near_is_slow
#print axioms MovingUnit.few_near
#print axioms MovingUnit.above_often
#print axioms MovingUnit.low_time
#print axioms MovingUnit.bounded_below_schedule
#print axioms MovingUnit.count_dichotomy
#print axioms MovingUnit.no_bounded_shadow
