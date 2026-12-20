import Waiting

/- Trevor Ponto's inverse-branch approach. Codex formalization.
   Compare the reciprocal scales by integer cross multiplication. -/
namespace MovingUnit

def Above (n : ℕ) : Prop := ∀ t, 2^t ≤ 3^odds n t

def LeastAbove (n : ℕ) : Prop :=
  0 < n ∧ Above n ∧ ∀ y, 0 < y → y < n → ¬ Above y

def LeastMiss (n : ℕ) : Prop :=
  0 < n ∧ ¬ ReachesOne n ∧ ∀ y, 0 < y → y < n → ReachesOne y

theorem least_above_exists (h : ∃ n, 0 < n ∧ Above n) : ∃ n, LeastAbove n := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun _ p lt a => Nat.find_min h lt ⟨p,a⟩⟩

theorem transfer_above {n y i j : ℕ} (h : Above n) (meet : orbit n i = orbit y j)
    (safe : ∀ k ≤ j, 2^k ≤ 3^odds y k)
    (cover : 2^j * 3^odds n i ≤ 2^i * 3^odds y j) : Above y := by
  intro k
  by_cases small : k ≤ j
  · exact safe k small
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  have split (u b s : ℕ) : odds u (b+s) = odds u b + odds (orbit u b) s := by
    induction s with
    | zero => simp [odds]
    | succ s ih =>
      rw [← Nat.add_assoc,odds,odds,orbit_extend,ih]
      split <;> omega
  have b := h (i+t)
  rw [split,meet,pow_add,pow_add] at b
  rw [split,pow_add,pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^i by positivity)
  calc
    _ = 2^j * (2^i * 2^t) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ b
    _ = (2^j * 3^odds n i)*3^odds (orbit y j) t := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ cover
    _ = _ := by ac_rfl

theorem forbid_transfer {n y i j : ℕ} (pos : 0 < y) (lt : y < n)
    (meet : orbit n i = orbit y j) (safe : ∀ k ≤ j, 2^k ≤ 3^odds y k)
    (cover : 2^j * 3^odds n i ≤ 2^i * 3^odds y j) :
    ¬ LeastAbove n ∧ ¬ LeastMiss n :=
  ⟨fun h => h.2.2 y pos lt (transfer_above h.2.1 meet safe cover),
   fun h => h.2.1 (reuse_branch meet (h.2.2 y pos lt))⟩

theorem all_odd_count (j q : ℕ) (p : 0 < q) :
    odds (2^j*q-1) j = j := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    rw [odds, pow_succ, mul_assoc]
    have f := initial_run j (2*q) (by omega)
    rw [← mul_assoc (3^j),mul_right_comm (3^j)] at f
    rw [ih _ (by omega), if_neg (by omega)]

theorem all_odd_safe {j q : ℕ} (p : 0 < q) :
    ∀ k ≤ j, 2^k ≤ 3^odds (2^j*q-1) k := by
  intro k hk
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, mul_assoc, all_odd_count k _ (by positivity)]
  exact Nat.pow_le_pow_left (by decide) _

theorem odd_inverse_bound {n : ℕ} (h : LeastAbove n ∨ LeastMiss n) (i j : ℕ)
    (dv : 3^j ∣ orbit n i+1) :
    3^j*(n+1) ≤ 2^j*(orbit n i+1) := by
  have p : 0 < n := h.elim And.left And.left
  obtain ⟨q,hq⟩ := dv
  have qp : 0 < q := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at hq; omega)
  by_cases z : j=0
  · subst j
    simp only [pow_zero,one_mul]
    rcases h with h|h
    · have u := h.2.1 i
      exact Nat.add_le_add_right (le_of_not_gt fun d => (not_lt_of_ge u) (crossing_necessary d)) _
    · by_contra! bad
      exact h.2.1 (from_branch i (h.2.2 _ (stays_positive p i) (by omega)))
  have pos : 1 < 2^j*q := lt_of_lt_of_le
    (one_lt_pow (by decide : 1 < (2:ℕ)) z) (Nat.le_mul_of_pos_right _ qp)
  by_contra! bad
  have lt : 2^j*q ≤ n := by
    rw [hq, mul_left_comm] at bad
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_left' bad)
  have meet : orbit n i = orbit (2^j*q-1) j := by
    have := initial_run j q qp
    omega
  have room : 2^j*orbit n i ≤ 3^j*n := by
    have b := Nat.mul_le_mul_left (3^j) lt
    rw [mul_left_comm,← hq] at b
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans b
  have cover : 2^j * 3^odds n i ≤ 2^i * 3^odds (2^j*q-1) j := by
    rw [all_odd_count _ _ qp]
    apply Nat.le_of_mul_le_mul_right _ p
    calc
      _ = 2^j * (3^odds n i * n) := by ac_rfl
      _ ≤ 2^j * (2^i * orbit n i) := Nat.mul_le_mul_left _ (by rw [ledger]; omega)
      _ = 2^i * (2^j*orbit n i) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ room
      _ = _ := by ac_rfl
  have f := forbid_transfer (by omega : 0 < 2^j*q-1) (by omega : 2^j*q-1 < n)
    meet (all_odd_safe qp) cover
  exact h.elim f.1 f.2

theorem one_inverse_bound {n : ℕ} (h : LeastAbove n ∨ LeastMiss n) (i : ℕ)
    (r : orbit n i % 3 = 2) : 3*n+1 ≤ 2*orbit n i := by
  have := odd_inverse_bound h i 1 (by simp only [pow_one]; omega)
  simp only [pow_one] at this
  omega
end MovingUnit

#print axioms MovingUnit.least_above_exists
#print axioms MovingUnit.transfer_above
#print axioms MovingUnit.forbid_transfer
#print axioms MovingUnit.all_odd_count
#print axioms MovingUnit.all_odd_safe
#print axioms MovingUnit.odd_inverse_bound
#print axioms MovingUnit.one_inverse_bound
