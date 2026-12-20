import Transfer
namespace MovingUnit

theorem above_floor {n : ℕ} (h : Above n) (i : ℕ) : n ≤ orbit n i :=
  le_of_not_gt fun d => (not_lt_of_ge (h i)) (crossing_necessary d)

theorem above_backward {n : ℕ} (h : LeastAbove n) :
    n%9 = 0 ∨ n%9 = 1 ∨ n%9 = 3 ∨ n%9 = 6 ∨ n%9 = 7 := by
  have p := h.1
  have a : n%3 ≠ 2 := by
    intro mod
    have b := one_inverse_bound (Or.inl h) 0 mod
    rw [orbit] at b
    omega
  have b : n%9 ≠ 4 := by
    intro mod
    let k := n/9
    have f := lift_prefix 3 3 k
    rw [show orbit 3 3 = 4 by decide,show odds 3 3 = 2 by decide] at f
    have e : orbit n 0 = orbit (3+2^3*k) 3 := by rw [orbit,f.1]; dsimp [k]; omega
    have safe : ∀ i ≤ 3, 2^i ≤ 3^odds (3+2^3*k) i := by
      intro i hi
      have s := (lift_prefix 3 i (2^(3-i)*k)).2
      rw [← mul_assoc,← pow_add, Nat.add_sub_of_le hi] at s
      rw [s]
      exact (by decide : ∀ t : Fin 4, 2^t.val ≤ 3^odds 3 t.val) ⟨i,by omega⟩
    have lt : 3+2^3*k < n := by dsimp [k]; omega
    exact (forbid_transfer (by omega) lt e safe (by rw [f.2,odds]; decide)).1 h
  omega

theorem above_neighbor {n : ℕ} (h : LeastAbove n) : ¬ neighborFilter n := by
  rintro ⟨a,q,e,p,_,half⟩
  have eq := neighbor_meet e p half
  have left := initial_run (a+1) q p
  have ca := all_odd_count (a+1) q p
  rw [← e,Nat.add_sub_cancel] at left ca
  let y := 2^a*q-1
  have right : orbit y a+1 = 3^a*q := initial_run a q p
  have cb : odds y a = a := all_odd_count a q p
  rw [show 2^(a+1)*q=2*(2^a*q) by ring] at e
  rw [show 3^(a+1)*q=3*(3^a*q) by ring] at left half
  have ev : orbit n (a+1)%2=0 := by omega
  have ev2 : orbit n (a+2)%2=0 := by rw [orbit,step, if_pos ev]; omega
  have ey : orbit y a%2=0 := by omega
  have oy : orbit y (a+1)%2≠0 := by rw [orbit,step,if_pos ey]; omega
  have xcount : odds n (a+3) = a+1 := by rw [odds,if_pos ev2,odds,if_pos ev,ca]
  have ymid : odds y (a+1) = a := by rw [odds,if_pos ey,cb]
  have ycount : odds y (a+2) = a+1 := by rw [odds,if_neg oy,ymid]
  have big : 2 ≤ n := by
    by_contra! small
    have u := h.2.1 2
    rw [show n=1 by omega] at u
    exact (by decide : ¬ (2:ℕ)^2 ≤ 3^odds 1 2) u
  have yp : 0 < y := by dsimp [y]; omega
  have meet : orbit n (a+3) = orbit y (a+2) := by
    rw [eq,show a+3=1+(a+2) by omega,orbit_extend]
    have first : orbit (n-1) 1 = y := by
      change step (n-1) = _
      dsimp [y]
      rw [step,if_pos (by omega)]
      omega
    rw [first]
  have high := h.2.1 (a+3)
  rw [xcount,pow_succ (3:ℕ),show (2:ℕ)^(a+3)=2^(a+1)*4 by ring] at high
  have enough : 2^(a+1) ≤ (3:ℕ)^a :=
    Nat.le_of_mul_le_mul_right (high.trans (Nat.mul_le_mul_left _ (by decide : 3 ≤ 4))) (by decide)
  have safe : ∀ k ≤ a+2, 2^k ≤ 3^odds y k := by
    intro k hk
    by_cases early : k ≤ a
    · exact all_odd_safe p k early
    rcases (show k=a+1 ∨ k=a+2 by omega) with rfl|rfl
    · rw [ymid]; exact enough
    · rw [ycount,pow_succ (2:ℕ),pow_succ (3:ℕ)]; exact Nat.mul_le_mul enough (by decide)
  have cover : 2^(a+2)*3^odds n (a+3) ≤ 2^(a+3)*3^odds y (a+2) := by
    rw [xcount,ycount]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact (forbid_transfer yp (by dsimp [y]; omega : y < n) meet safe cover).1 h

theorem above_filters {n : ℕ} (h : LeastAbove n) :
    admissible (n%144) ∧ ¬neighborFilter n := by
  have big : 2 ≤ n := by
    have p := h.1
    by_contra! small
    have u := h.2.1 2
    rw [show n=1 by omega] at u
    exact (by decide : ¬ (2:ℕ)^2 ≤ 3^odds 1 2) u
  refine ⟨?_,above_neighbor h⟩
  unfold admissible
  rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 144), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 144)]
  exact ⟨forward_filter big (above_floor h.2.1),above_backward h⟩
end MovingUnit

#print axioms MovingUnit.above_floor
#print axioms MovingUnit.above_backward
#print axioms MovingUnit.above_neighbor
#print axioms MovingUnit.above_filters
