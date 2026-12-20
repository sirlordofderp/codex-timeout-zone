import MovingUnit

namespace MovingUnit

/-- While the orbit stays under a ceiling, every odd input contributes
    at least n/(3B) in the moving coordinates. Denominators are cleared. -/
theorem correction_floor {n B t : ℕ} (ceiling : ∀ j, j < t → orbit n j ≤ B) :
    odds n t * (3^odds n t * n) ≤ 3*B*correction n t := by
  induction t with
  | zero => simp [odds, correction]
  | succ t ih =>
    have old := ih (fun j hj => ceiling j (Nat.lt_succ_of_lt hj))
    rw [odds, correction]
    split
    · exact old
    · have more := Nat.mul_le_mul_left (2^t) (ceiling t (Nat.lt_succ_self t))
      rw [ledger] at more
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left 3 (le_trans (Nat.le_add_right _ _) more),
        Nat.mul_le_mul_left 3 old]

theorem boxed {n B t : ℕ}
    (ceiling : ∀ j, j ≤ t → orbit n j ≤ B) (low : 2^t ≤ 3^odds n t) :
    (3*B + odds n t)*n ≤ 3*B*B := by
  have h := correction_floor (n := n) (t := t) (B := B)
    (fun j hj => ceiling j hj.le)
  have e := Nat.mul_le_mul low (ceiling t le_rfl)
  rw [ledger] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 3) (n := odds n t))
  nlinarith only [h, Nat.mul_le_mul_left (3*B) e]

theorem excursion {n B t : ℕ} (pos : 0 < n) (low : 2^t ≤ 3^odds n t)
    (length : 6*B*B < t) : ∃ j ≤ t, B < orbit n j := by
  by_contra! ceiling
  have e := boxed ceiling low
  have le : odds n t ≤ 3*B*B := by
    exact (Nat.le_add_left _ _).trans
      ((Nat.le_mul_of_pos_right _ pos).trans e)
  have h : 2^t ≤ (2:ℕ)^(2*odds n t) := by
    rw [pow_mul]
    exact low.trans (Nat.pow_le_pow_left (by decide) _)
  have short : t ≤ 2*odds n t := le_of_not_gt fun g =>
    (not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) g)
  nlinarith only [short, le, length]

theorem orbit_extend (n i j : ℕ) : orbit n (i+j) = orbit (orbit n i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, orbit, ih, orbit]

/-- An orbit that repeats a state is bounded by a finite prefix. -/
theorem repeat_bounded {n i j : ℕ} (ij : i < j) (same : orbit n i = orbit n j) :
    ∃ B, ∀ t, orbit n t ≤ B := by
  have finite (k : ℕ) : ∃ B, ∀ t ≤ k, orbit n t ≤ B := by
    induction k with
    | zero =>
      exact ⟨n, fun t h => by rw [Nat.eq_zero_of_le_zero h]; exact le_rfl⟩
    | succ k ih =>
      obtain ⟨B,h⟩ := ih
      refine ⟨max B (orbit n (k+1)), ?_⟩
      intro t ht
      rcases lt_or_eq_of_le ht with l | r
      · exact (h t (Nat.le_of_lt_succ l)).trans (le_max_left _ _)
      · rw [r]
        exact le_max_right _ _
  obtain ⟨B, init⟩ := finite j
  refine ⟨B, ?_⟩
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases s : t ≤ j
    · exact init t s
    · have r : orbit n t = orbit n (i+(t-j)) := by
        calc
          _ = orbit n (j+(t-j)) := by rw [Nat.add_sub_of_le (by omega : j ≤ t)]
          _ = _ := by rw [orbit_extend, ← same, ← orbit_extend]
      rw [r]
      exact ih _ (by omega)

theorem no_cross_injective {n : ℕ} (pos : 0 < n) (low : ∀ t, 2^t ≤ 3^odds n t) :
    Function.Injective (orbit n) := by
  have diff : ∀ i j, i < j → orbit n i ≠ orbit n j := by
    intro i j h same
    obtain ⟨B, b⟩ := repeat_bounded h same
    obtain ⟨t, _, high⟩ := excursion (B := B) pos (low (6*B*B+1)) (Nat.lt_succ_self _)
    exact (not_lt_of_ge (b t)) high
  intro i j eq
  exact le_antisymm (le_of_not_gt fun g => diff j i g eq.symm)
    (le_of_not_gt fun g => diff i j g eq)

theorem no_cross_escapes {n : ℕ} (pos : 0 < n) (low : ∀ t, 2^t ≤ 3^odds n t) :
    ∀ B, ∃ k, ∀ t ≥ k, B < orbit n t := by
  have inj := no_cross_injective pos low
  have avoid (x : ℕ) : ∃ k, ∀ t ≥ k, orbit n t ≠ x := by
    by_cases seen : ∃ t, orbit n t = x
    · obtain ⟨i, hi⟩ := seen
      exact ⟨i+1, fun t ht eq => (Nat.ne_of_gt ht) (inj (eq.trans hi.symm))⟩
    · exact ⟨0, fun t _ eq => seen ⟨t,eq⟩⟩
  intro B
  induction B with
  | zero =>
    obtain ⟨k,h⟩ := avoid 0
    exact ⟨k, fun t ht => Nat.pos_of_ne_zero (h t ht)⟩
  | succ B ih =>
    obtain ⟨j,g⟩ := ih
    obtain ⟨k,h⟩ := avoid (B+1)
    refine ⟨max j k, ?_⟩
    intro t ht
    have l := g t ((le_max_left _ _).trans ht)
    have r := h t ((le_max_right _ _).trans ht)
    omega

end MovingUnit

#print axioms MovingUnit.correction_floor
#print axioms MovingUnit.boxed
#print axioms MovingUnit.excursion
#print axioms MovingUnit.orbit_extend
#print axioms MovingUnit.repeat_bounded
#print axioms MovingUnit.no_cross_injective
#print axioms MovingUnit.no_cross_escapes
