import HotWindow

namespace MovingUnit

def visits8 (x r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => visits8 x r k + if orbit x (r+2*k+2) % 9 = 8 then 1 else 0

theorem two_odd_reset (x : ℕ) (h : x % 2 ≠ 0) (g : step x % 2 ≠ 0) :
    step (step x) % 9 = 8 := by
  have a := step_odd h
  have b := step_odd g
  omega

theorem pair_cap (x r : ℕ) :
    odds x (r+2) ≤ odds x r + 1 + if orbit x (r+2) % 9 = 8 then 1 else 0 := by
  simp only [odds,orbit]
  have h := two_odd_reset (orbit x r)
  split_ifs <;> omega

theorem pairs_cap (x r k : ℕ) :
    odds x (r+2*k) ≤ odds x r + k + visits8 x r k := by
  induction k with
  | zero => simp [visits8]
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, visits8]
    have h := pair_cap x (r+2*k)
    split <;> split at h <;> omega

theorem failure_eights {x n : ℕ} (hx : 0 < x) (cap : x ≤ 2^(2*n))
    (fail : ¬ ∃ t, orbit x t = 1) :
    22*n ≤ 3*visits8 x (6*n) (100*n) := by
  have b (j : ℕ) : odds x j ≤ j := by
    induction j with
    | zero => simp [odds]
    | succ j ih => rw [odds]; split <;> omega
  have a := pairs_cap x (6*n) (100*n)
  have c := parity_row hx cap (6*n+2*(100*n))
  simp only [miss,if_neg fail,mul_one] at c
  have d := b (6*n)
  omega

theorem few_eights {x n : ℕ} (hx : 0 < x) (cap : x ≤ 2^(2*n))
    (few : 3*visits8 x (6*n) (100*n) < 22*n) : ∃ t, orbit x t = 1 := by
  by_contra fail
  exact (not_lt_of_ge (failure_eights hx cap fail)) few

#print axioms two_odd_reset
#print axioms pair_cap
#print axioms pairs_cap
#print axioms failure_eights
#print axioms few_eights
end MovingUnit
