import Balance

namespace MovingUnit

theorem two_correction (x y : ℕ) (same : odds x 2 = odds y 2) :
    correction y 2 ≤ correction x 2 + 1 := by
  simp only [odds, correction, pow_zero, pow_one] at same ⊢
  split_ifs at * <;> omega

theorem cycle_margin {n p : ℕ} (pos : 0 < n) (hp : 3 ≤ p) (cy : orbit n p = n) :
    3^odds n p + 2 ≤ 2^p := by
  have e := ledger n p
  rw [cy] at e
  have le : 3^odds n p ≤ 2^p :=
    Nat.le_of_mul_le_mul_right (by rw [e]; omega) pos
  have r (a : ℕ) : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
    induction a with
    | zero => decide
    | succ a ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  have s : 2^p % 8 = 0 := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [pow_add, show (2:ℕ)^3 = 8 by decide, Nat.mul_mod_right]
  have := r (odds n p)
  omega

theorem cycle_unique_le {x y k : ℕ} (p : 0 < x) (hk : 1 ≤ k) (le : x ≤ y)
    (a : orbit x (k+2) = x) (b : orbit y (k+2) = y)
    (e : odds x (k+2) = odds y (k+2)) (same : ∀ t ≤ k, odds x t = odds y t) : x = y := by
  obtain ⟨q,eq⟩ := prefix_gap le same
  have lift : orbit y k = orbit x k + 3^odds x k*q := by
    rw [eq, (lift_prefix x k q).1]
  have gap := cycle_margin p (by omega) a
  rw [count_join, count_join y, ← same k le_rfl] at e
  have h : odds (orbit x k) 2 = odds (orbit y k) 2 := by omega
  have bound := two_correction _ _ h
  have f := ledger (orbit x k) 2
  have g := ledger (orbit y k) 2
  rw [← orbit_extend, a] at f
  rw [← orbit_extend, b, ← h, lift] at g
  rw [count_join, pow_add, pow_add] at gap
  have q0 : q = 0 := by
    have u := Nat.mul_le_mul_right q gap
    rw [lift] at bound
    rw [eq] at g
    ring_nf at f g u bound
    omega
  simpa [q0] using eq.symm

theorem rotate_cycle {n p : ℕ} (cy : orbit n p = n) (i : ℕ) :
    orbit (orbit n i) p = orbit n i ∧ odds (orbit n i) p = odds n p := by
  constructor
  · rw [← orbit_extend, Nat.add_comm, orbit_extend, cy]
  · have a := count_join n i p
    rw [Nat.add_comm i p, count_join n p i, cy] at a
    omega

theorem short_cycle {n p : ℕ} (pos : 0 < n)
    (cy : orbit n p = n) (distinct : ∀ i j, i < j → j < p → orbit n i ≠ orbit n j)
    (h : Evenly n (2*p)) : p ≤ 2 := by
  by_contra! large
  let k := p-2
  have ek : k+2 = p := by dsimp [k]; omega
  have u : ∀ i ≤ p-1, ∀ j ≤ p-1,
      (∀ t ≤ k, odds (orbit n i) t = odds (orbit n j) t) → orbit n i = orbit n j := by
    intro i _ j _ same
    have x := rotate_cycle cy i
    have y := rotate_cycle cy j
    rw [← ek] at x y
    rcases le_total (orbit n i) (orbit n j) with le|le
    · exact cycle_unique_le (stays_positive pos i) (by omega) le x.1 y.1
        (x.2.trans y.2.symm) same
    · exact (cycle_unique_le (stays_positive pos j) (by omega) le y.1 x.1
        (y.2.trans x.2.symm) (fun t ht => (same t ht).symm)).symm
  have := balance_limit h (by omega) u (fun i j ij hj => distinct i j ij (by omega))
  omega

theorem one_or_two {n p : ℕ} (pos : 0 < n) (hp : 0 < p) (short : p ≤ 2)
    (cy : orbit n p = n) : n = 1 ∨ n = 2 := by
  have two : orbit n 2 = n := by
    rcases (show p = 1 ∨ p = 2 by omega) with a|a
    · rw [← show p+p = 2 by omega, orbit_extend, cy, cy]
    · exact a ▸ cy
  simp only [orbit, step] at two
  split_ifs at two <;> omega

end MovingUnit

#print axioms MovingUnit.two_correction
#print axioms MovingUnit.cycle_margin
#print axioms MovingUnit.cycle_unique_le
#print axioms MovingUnit.rotate_cycle
#print axioms MovingUnit.short_cycle
#print axioms MovingUnit.one_or_two
