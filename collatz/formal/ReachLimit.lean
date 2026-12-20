import Transfer

namespace MovingUnit

theorem shift_ceiling (y j : ℕ) : 2^j * (orbit y j+1) ≤ 3^j*(y+1) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have s : 2*(step (orbit y j)+1) ≤ 3*(orbit y j+1) := by
      rw [step]; split <;> omega
    rw [orbit,pow_succ,pow_succ, mul_assoc]
    exact (Nat.mul_le_mul_left _ s).trans
      (by rw [mul_left_comm, mul_comm (3^j) 3, mul_assoc]; exact Nat.mul_le_mul_left 3 ih)

theorem depth_limit {n x d : ℕ} (gate : 3^d*(n+1) ≤ 2^d*(x+1))
    {y j : ℕ} (lt : y < n) (meet : orbit y j = x) : d < j := by
  by_contra! small
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le small
  have f := shift_ceiling y j
  rw [meet] at f
  have g : 2^(j+s)*(x+1) < 3^(j+s)*(n+1) := by
    calc
      _ = 2^s*(2^j*(x+1)) := by rw [pow_add]; ac_rfl
      _ ≤ 3^s*(3^j*(y+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) s) f
      _ = 3^(j+s)*(y+1) := by rw [pow_add]; ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  exact (not_lt_of_ge gate) g

theorem divisible_depth {n i d : ℕ} (h : LeastAbove n ∨ LeastMiss n)
    (dv : 3^d ∣ orbit n i+1) {y j : ℕ} (lt : y < n)
    (meet : orbit y j = orbit n i) : d < j :=
  depth_limit (odd_inverse_bound h i d dv) lt meet

theorem run_limit {n b q i y j : ℕ} (eq : n+1 = 2^b*q) (p : 0 < q)
    (front : i ≤ b) (lt : y < n) (meet : orbit y j = orbit n i) : i < j := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le front
  rw [pow_add,mul_assoc] at eq
  apply depth_limit _ lt meet
  have f := initial_run i (2^s*q) (by positivity)
  rw [← eq,Nat.add_sub_cancel] at f
  rw [eq,f]
  exact le_of_eq (by ac_rfl)

theorem late_run_limit (k : ℕ) {i y j : ℕ} (front : i ≤ 6*k+3)
    (lt : y < lateSeed k) (meet : orbit y j = orbit (lateSeed k) i) : i < j := by
  have e : lateSeed k + 1 = 2^(6*k+3)*1 := by
    unfold lateSeed
    rw [Nat.sub_add_cancel (by exact pow_pos (by decide : (0:ℕ) < 2) (6*k+3)),mul_one]
  exact run_limit e (by decide) front lt meet

theorem bounded_inverse_expires {n : ℕ} (esc : ∀ B, ∃ t, ∀ i ≥ t, B < orbit n i)
    (d : ℕ) : ∃ t, ∀ i ≥ t, ∀ y < n, ∀ j ≤ d, orbit y j ≠ orbit n i := by
  obtain ⟨t,tail⟩ := esc (3^d*(n+1))
  refine ⟨t, fun i hi y lt j low meet => ?_⟩
  have f := tail i hi
  have gate : 3^d*(n+1) ≤ 2^d*(orbit n i+1) :=
    (by omega : 3^d*(n+1) ≤ orbit n i+1).trans (Nat.le_mul_of_pos_left _ (by positivity))
  exact (not_lt_of_ge low) (depth_limit gate lt meet)

theorem fold_turn {n t p : ℕ} (turn : orbit n (t+p) = orbit n t) (pos : 0 < p)
    (i : ℕ) : ∃ r < t+p, orbit n i = orbit n r := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < t+p
    · exact ⟨i,small,rfl⟩
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    obtain ⟨r,lt,e⟩ := ih (t+s) (by omega)
    refine ⟨r,lt,?_⟩
    rw [orbit_extend,turn,← orbit_extend,e]

theorem whole_turn_merge {n t p y : ℕ} (turn : orbit n (t+p) = orbit n t) (pos : 0 < p) :
    (∃ i j, orbit n i = orbit y j) ↔ (∃ r < t+p, ∃ j, orbit n r = orbit y j) := by
  constructor
  · rintro ⟨i,j,e⟩
    obtain ⟨r,l,f⟩ := fold_turn turn pos i
    exact ⟨r,l,j,f.symm.trans e⟩
  · rintro ⟨r,_,j,e⟩
    exact ⟨r,j,e⟩

theorem odd_extension_gate {x n : ℕ} (odd : x%2 ≠ 0) (j : ℕ) :
    (3^(j+1) ∣ step x+1 ∧ 2^(j+1)*(step x+1) < 3^(j+1)*(n+1)) ↔
    (3^j ∣ x+1 ∧ 2^j*(x+1) < 3^j*(n+1)) := by
  have s := step_odd odd
  have e : 2*(step x+1) = 3*(x+1) := by omega
  have pair : 3^(j+1) ∣ step x+1 ↔ 3^j ∣ x+1 := by
    have cp : Nat.Coprime (3^(j+1)) 2 := Nat.Coprime.pow_left _ (by decide)
    rw [← cp.dvd_mul_left,e,pow_succ',mul_dvd_mul_iff_left (by decide : (3:ℕ) ≠ 0)]
  rw [pair,pow_succ,pow_succ',mul_assoc,e,mul_left_comm (2^j) 3,mul_assoc 3,
    mul_lt_mul_left (by decide : (0:ℕ)<3)]
end MovingUnit

#print axioms MovingUnit.shift_ceiling
#print axioms MovingUnit.depth_limit
#print axioms MovingUnit.divisible_depth
#print axioms MovingUnit.run_limit
#print axioms MovingUnit.late_run_limit
#print axioms MovingUnit.bounded_inverse_expires
#print axioms MovingUnit.fold_turn
#print axioms MovingUnit.whole_turn_merge
#print axioms MovingUnit.odd_extension_gate
