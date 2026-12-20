import Finish

namespace MovingUnit

/-- Hamming distance between two parity prefixes of equal length. -/
def mismatches (n y : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => mismatches n y t + if orbit n t % 2 = orbit y t % 2 then 0 else 1

def spanSteps (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 10*m + spanSteps (4*m) k

theorem span_formula (m k : ℕ) :
    3 * spanSteps m k + 10*m = 10*m*4^k := by
  induction k generalizing m with
  | zero => simp [spanSteps]
  | succ k ih =>
    rw [spanSteps,pow_succ]
    nlinarith only [ih (4*m)]

theorem mismatch_add (n y s t : ℕ) :
    mismatches n y (s+t) =
    mismatches n y s + mismatches (orbit n s) (orbit y s) t := by
  induction t with
  | zero => simp [mismatches]
  | succ t ih =>
    rw [← Nat.add_assoc, mismatches, ih, mismatches,
      orbit_extend, orbit_extend, Nat.add_assoc]

theorem clean_counts {n y K : ℕ} (clean : mismatches n y K = 0) :
    ∀ t ≤ K, odds n t = odds y t := by
  induction K with
  | zero =>
    intro t h
    rw [Nat.eq_zero_of_le_zero h,odds,odds]
  | succ K ih =>
    rw [mismatches] at clean
    split at clean
    · rename_i same
      have f := ih (by omega)
      intro t ht
      rcases lt_or_eq_of_le ht with h|e
      · exact f t (Nat.le_of_lt_succ h)
      · rw [e, odds, odds, same, f K le_rfl]
    · exact False.elim clean

theorem clean_balance {n y K : ℕ} (clean : mismatches n y K = 0) (h : Evenly y K) :
    Evenly n K := by
  have match_count (i t : ℕ) (room : i+t ≤ K) : odds (orbit n i) t = odds (orbit y i) t := by
    have a := clean_counts clean _ room
    rw [count_join, count_join, clean_counts clean i (by omega)] at a
    omega
  intro i j t hi hj
  rw [match_count i t hi, match_count j t hj]
  exact h i j t hi hj

theorem distance_bound {n y m k : ℕ} (p : 0 < n) (hm : 1 ≤ m)
    (small : n < 2^(2*m-1)) (h : Evenly y (spanSteps m k))
    (miss : ∀ t ≤ spanSteps m k, orbit n t ≠ 1) :
    k ≤ mismatches n y (spanSteps m k) := by
  induction k generalizing n y m with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [spanSteps] at h miss ⊢
    have bad : 1 ≤ mismatches n y (10*m) := by
      by_contra! zero
      have sub : Evenly y (10*m) := fun i j t a b => h i j t (by omega) (by omega)
      obtain ⟨t,ht,e⟩ := balanced_hit p hm small (clean_balance (n:=n) (by omega) sub)
      exact miss t (by omega) e
    have bd : orbit n (10*m) < 2^(2*(4*m)-1) := by
      have w := window_ceiling (m:=2*m) (j:=10*m) small (by omega)
      rwa [show 3*(2*m)+(2*m-1) = 2*(4*m)-1 by omega] at w
    have next := ih (y:=orbit y (10*m)) (stays_positive p (10*m)) (by omega : 1 ≤ 4*m)
      bd (shift_balance h le_rfl) (fun t ht => by rw [← orbit_extend]; exact miss _ (by omega))
    rw [mismatch_add]
    omega

end MovingUnit

#print axioms MovingUnit.span_formula
#print axioms MovingUnit.mismatch_add
#print axioms MovingUnit.clean_counts
#print axioms MovingUnit.clean_balance
#print axioms MovingUnit.distance_bound
