import Pattern

namespace MovingUnit

theorem count_join (n i j : ℕ) :
    odds n (i+j) = odds n i + odds (orbit n i) j := by
  induction j with
  | zero => simp [odds]
  | succ j ih =>
    rw [← Nat.add_assoc, odds, odds, orbit_extend, ih]
    split <;> omega

theorem prefix_gap {n m k : ℕ} (le : n ≤ m)
    (same : ∀ t ≤ k, odds n t = odds m t) :
    ∃ q, m = n + 2^k*q := by
  induction k with
  | zero => exact ⟨m-n, by simp; omega⟩
  | succ k ih =>
    obtain ⟨q,rfl⟩ := ih (fun t ht => same t (by omega))
    have e := same (k+1) le_rfl
    have h := lift_prefix n k q
    have odd : (3:ℕ)^odds n k % 2 = 1 := by rw [Nat.pow_mod]; simp
    rw [odds, odds, h.1, h.2, Nat.add_mod, Nat.mul_mod, odd, one_mul] at e
    have even : q = 2*(q/2) := by split at e <;> split at e <;> omega
    exact ⟨q/2, by rw [pow_succ, Nat.mul_assoc, ← even]⟩

theorem prefix_unique {n m k : ℕ} (pn : 0 < n) (pm : 0 < m)
    (a : n ≤ 2^k) (b : m ≤ 2^k) (same : ∀ t ≤ k, odds n t = odds m t) :
    n = m := by
  rcases le_total n m with h|h
  · obtain ⟨q,e⟩ := prefix_gap h same
    by_cases q0 : q = 0
    · simpa [q0] using e.symm
    · have := Nat.mul_le_mul_left (2^k) (show 1 ≤ q by omega)
      rw [mul_one] at this
      omega
  · obtain ⟨q,e⟩ := prefix_gap h (fun t ht => (same t ht).symm)
    by_cases q0 : q = 0
    · simpa [q0] using e
    · have := Nat.mul_le_mul_left (2^k) (show 1 ≤ q by omega)
      rw [mul_one] at this
      omega

theorem bounded_iff (c : ℕ → ℕ) :
    (∃ n, 0 < n ∧ ∀ t, odds n t = c t) ↔
    ∃ B, ∀ k, ∃ n, 0 < n ∧ n ≤ B ∧ ∀ t ≤ k, odds n t = c t := by
  constructor
  · rintro ⟨n,p,h⟩
    exact ⟨n,fun _ => ⟨n,p,le_rfl,fun t _ => h t⟩⟩
  · rintro ⟨B,h⟩
    have capB : B ≤ 2^B := (Nat.lt_pow_self (by decide : 1 < 2) B).le
    obtain ⟨n,p,a,f⟩ := h B
    refine ⟨n,p,fun t => ?_⟩
    obtain ⟨m,q,b,g⟩ := h (B+t)
    have e := prefix_unique p q (a.trans capB) (b.trans capB)
      (fun j hj => (f j hj).trans (g j (by omega)).symm)
    rw [e]
    exact g t (by omega)

theorem short_growth (n t : ℕ) : 2^t * (orbit n t + 1) ≤ 3^t * (n+1) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    have h : 2*(step (orbit n t)+1) ≤ 3*(orbit n t+1) := by
      by_cases e : orbit n t % 2 = 0
      · have := step_even e
        omega
      · have := step_odd e
        omega
    rw [orbit, pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ h).trans (by
      rw [← Nat.mul_assoc, Nat.mul_comm (2^t) 3, Nat.mul_assoc,
        pow_succ, Nat.mul_comm (3^t) 3, Nat.mul_assoc]
      exact Nat.mul_le_mul_left 3 ih)

theorem window_ceiling {n j m d : ℕ} (small : n < 2^d) (hj : j ≤ 5*m) :
    orbit n j < 2^(3*m+d) := by
  have e := Nat.mul_le_mul (short_growth n j)
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (5*m-j))
  rw [Nat.mul_right_comm, Nat.mul_right_comm (3^j), ← pow_add, ← pow_add,
    Nat.add_sub_of_le hj] at e
  have g : (3:ℕ)^(5*m) ≤ 2^(8*m) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) m
  have u := e.trans (Nat.mul_le_mul g (show n+1 ≤ 2^d from small))
  rw [← pow_add, show 8*m+d = 5*m+(3*m+d) by omega, pow_add] at u
  exact Nat.le_of_mul_le_mul_left u (Nat.pow_pos (by decide))

end MovingUnit

#print axioms MovingUnit.count_join
#print axioms MovingUnit.prefix_gap
#print axioms MovingUnit.prefix_unique
#print axioms MovingUnit.bounded_iff
#print axioms MovingUnit.short_growth
#print axioms MovingUnit.window_ceiling
