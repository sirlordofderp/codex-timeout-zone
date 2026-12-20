import Packing

namespace MovingUnit

def cycleDrop (bound x : ℕ) : ℕ → Bool
  | 0 => decide (x < bound)
  | k+1 => if x < bound then true else cycleDrop bound (step x) k

theorem cycleDrop_sound {n x k : ℕ} (ok : cycleDrop n x k = true) : ∃ i, orbit x i < n := by
  induction k generalizing x with
  | zero => exact ⟨0,of_decide_eq_true ok⟩
  | succ k ih =>
    rw [cycleDrop] at ok
    split at ok
    · rename_i h
      exact ⟨0,h⟩
    · obtain ⟨i,e⟩ := ih ok
      exact ⟨1+i,by rw [orbit_extend]; exact e⟩

def threeStarts (i : ℕ) :=
   cycleDrop (16*i+7) (16*i+7) 240 &&
   cycleDrop (16*i+11) (16*i+11) 240 &&
   cycleDrop (16*i+15) (16*i+15) 240

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_minima : ∀ i : Fin 128, threeStarts i.val = true := by decide

theorem minimum_floor {m : ℕ} (big : 2 ≤ m) (low : ∀ j, m ≤ orbit m j) : 2048 ≤ m := by
  by_contra! tiny
  have e := forward_filter big low
  have test := small_minima ⟨m/16, by omega⟩
  simp only [threeStarts,Bool.and_eq_true] at test
  have drop : cycleDrop m m 240 = true := by
    rcases e with h|h|h
    · simpa only [show 16*(m/16)+7=m by omega] using test.1.1
    · simpa only [show 16*(m/16)+11=m by omega] using test.1.2
    · simpa only [show 16*(m/16)+15=m by omega] using test.2
  obtain ⟨j,h⟩ := cycleDrop_sound drop
  exact (not_lt_of_ge (low j)) h

theorem cycle_bracket : Accept (bracket 2048 9) 149 94 := by unfold Accept; decide

theorem million_bracket : Accept (bracket 1000000 19) 4701 2966 := by unfold Accept; decide

theorem return_cross {m p : ℕ} (pos : 0 < m) (hp : 0 < p) (ret : orbit m p = m) :
    3^odds m p < 2^p := by
  have e := ledger m p
  rw [ret] at e
  have h : 3^odds m p ≤ 2^p := Nat.le_of_mul_le_mul_right (by rw [e]; omega) pos
  have odd (a : ℕ) : 3^a%2=1 := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  refine lt_of_le_of_ne h ?_
  intro eq
  have even : 2^p%2 = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ,Nat.mul_mod_left]
  rw [← eq,odd] at even
  contradiction
end MovingUnit

#print axioms MovingUnit.cycleDrop_sound
#print axioms MovingUnit.small_minima
#print axioms MovingUnit.minimum_floor
#print axioms MovingUnit.cycle_bracket
#print axioms MovingUnit.million_bracket
#print axioms MovingUnit.return_cross
