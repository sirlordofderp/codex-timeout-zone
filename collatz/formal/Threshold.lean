import Tree

namespace MovingUnit

def down (bound x : ℕ) : ℕ → Bool
  | 0 => decide (x < bound)
  | k+1 => if x < bound then true else down bound (step x) k

theorem down_sound {n x k : ℕ} (ok : down n x k = true) : ∃ i, orbit x i < n := by
  induction k generalizing x with
  | zero => exact ⟨0,of_decide_eq_true ok⟩
  | succ k ih =>
    rw [down] at ok
    split at ok
    · rename_i h
      exact ⟨0,h⟩
    · obtain ⟨i,e⟩ := ih ok
      exact ⟨1+i,by rw [orbit_extend]; exact e⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem small_table : ∀ i : Fin 126, down (i.val+2) (i.val+2) 100 = true := by decide

theorem five_drop {n T : ℕ} (big : 2 ≤ n) (h : Chain n 1 T 5) : ∃ i, orbit n i < n := by
  by_cases l : 128 ≤ n
  · obtain ⟨i,_,d⟩ := five_forces l h
    exact ⟨i,d⟩
  · have v := small_table ⟨n-2,by omega⟩
    dsimp only at v
    rw [Nat.sub_add_cancel big] at v
    exact down_sound v

theorem always_after {n s : ℕ} (hit : orbit n s = 1) (k i : ℕ) :
    ∀ T ≥ s + 2*(i+k), Chain n (s+2*i) T k := by
  induction k generalizing i with
  | zero => exact fun _ _ => True.intro
  | succ k ih =>
    intro T hT
    have rest := ih (i+1) T (by omega)
    refine ⟨s+2*i,le_rfl,by omega,hit_pulse (after_hit hit i).1,?_⟩
    cases k with
    | zero => exact True.intro
    | succ k =>
      obtain ⟨j,hj,jt,g,a⟩ := rest
      exact ⟨j,by omega,jt,g,a⟩

theorem five_iff : Ordinary ↔ ∀ n : ℕ, 2 ≤ n → ∃ T, Chain n 1 T 5 := by
  rw [ordinary_iff]
  constructor
  · intro h n hn
    obtain ⟨s,e⟩ := h n (by omega)
    obtain ⟨j,hj,jt,g,a⟩ := always_after e 5 1 (s+12) (by omega)
    exact ⟨s+12,j,by omega,jt,g,a⟩
  · intro h
    by_contra bad
    obtain ⟨n,hn,_,_,floor⟩ := least_failure bad
    obtain ⟨T,ch⟩ := h n hn
    obtain ⟨j,drop⟩ := five_drop hn ch
    exact (not_lt_of_ge (floor j)) drop

end MovingUnit

#print axioms MovingUnit.down_sound
#print axioms MovingUnit.small_table
#print axioms MovingUnit.five_drop
#print axioms MovingUnit.always_after
#print axioms MovingUnit.five_iff
