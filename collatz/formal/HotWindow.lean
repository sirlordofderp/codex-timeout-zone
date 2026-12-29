import ParityBridge
import Escape

namespace MovingUnit

theorem window_odds_add (x a b : ℕ) :
    odds x (a+b) = odds x a + odds (orbit x a) b := by
  induction b with
  | zero => simp [odds]
  | succ b ih =>
    rw [← Nat.add_assoc, odds, odds, orbit_extend, ih]
    split <;> omega

theorem hot_partition (x k w : ℕ) (pos : 0 < k)
    (high : 11*(k*w) ≤ 20*odds x (k*w)) :
    ∃ j < k, 11*w ≤ 20*odds (orbit x (j*w)) w := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.succ_mul k w,window_odds_add] at high
    by_cases h : 11*w ≤ 20*odds (orbit x (k*w)) w
    · exact ⟨k,Nat.lt_succ_self _,h⟩
    cases k with
    | zero => simp only [Nat.zero_mul,odds] at high h; omega
    | succ k =>
      obtain ⟨j,hj,hit⟩ := ih (Nat.succ_pos k) (by omega)
      exact ⟨j,Nat.lt_succ_of_lt hj,hit⟩

theorem failure_hot {x n k w : ℕ} (hx : 0 < x) (cap : x ≤ 2^(2*n))
    (fail : ¬ ∃ t, orbit x t = 1) (pos : 0 < k) (len : 200*n ≤ k*w) :
    ∃ j < k, 11*w ≤ 20*odds (orbit x (j*w)) w := by
  have h := parity_row hx cap (k*w)
  simp only [miss,if_neg fail,mul_one] at h
  apply hot_partition x k w pos
  omega

theorem cool_converges {x n k w : ℕ} (hx : 0 < x) (cap : x ≤ 2^(2*n))
    (pos : 0 < k) (len : 200*n ≤ k*w)
    (cool : ∀ j < k, 20*odds (orbit x (j*w)) w < 11*w) :
    ∃ t, orbit x t = 1 := by
  by_contra fail
  obtain ⟨j,hj,h⟩ := failure_hot hx cap fail pos len
  exact (not_lt_of_ge h) (cool j hj)

#print axioms window_odds_add
#print axioms hot_partition
#print axioms failure_hot
#print axioms cool_converges
end MovingUnit
