import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Trevor Ponto's moving-unit proposal. Exact integer formulation by Codex.
   One step includes the forced halving after an odd step. -/
namespace MovingUnit

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | t+1 => step (orbit n t)

def odds (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if orbit n t % 2 = 0 then odds n t else odds n t + 1

def correction (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if orbit n t % 2 = 0 then correction n t else 3 * correction n t + 2^t

def cap : ℕ → ℕ
  | 0 => 0
  | a+1 => 3 * cap a + 2 ^ Nat.log 2 (3^a)

def First (n t : ℕ) : Prop :=
  3 ^ odds n t < 2^t ∧ ∀ j, j < t → 2^j ≤ 3 ^ odds n j

theorem step_even {x : ℕ} (h : x % 2 = 0) : 2 * step x = x := by
  rw [step, if_pos h]
  omega

theorem step_odd {x : ℕ} (h : x % 2 ≠ 0) : 2 * step x = 3*x+1 := by
  rw [step, if_neg h]
  omega

theorem ledger (n t : ℕ) :
    2^t * orbit n t = 3 ^ odds n t * n + correction n t := by
  induction t with
  | zero => simp [orbit, odds, correction]
  | succ t ih =>
    rw [orbit, odds, correction, pow_succ, mul_assoc]
    by_cases h : orbit n t % 2 = 0
    · rw [if_pos h, if_pos h, step_even h, ih]
    · rw [if_neg h, if_neg h, step_odd h, pow_succ]
      nlinarith [congrArg (fun z : ℕ => 3*z) ih]

theorem descent_iff (n t : ℕ) :
    orbit n t < n ↔ 3 ^ odds n t * n + correction n t < 2^t * n := by
  rw [← ledger, mul_lt_mul_left (show (0:ℕ) < 2^t from pow_pos (by decide) t)]

theorem crossing_necessary {n t : ℕ} (h : orbit n t < n) :
    3 ^ odds n t < 2^t := by
  have d := (descent_iff n t).mp h
  by_contra! no
  exact (not_lt_of_ge ((Nat.mul_le_mul_right n no).trans (Nat.le_add_right _ _))) d

theorem no_earlier_drop {n t : ℕ} (h : First n t) {j : ℕ} (hj : j < t) :
    n ≤ orbit n j := by
  exact le_of_not_gt fun d => (not_lt_of_ge (h.2 j hj)) (crossing_necessary d)

theorem budget {n t : ℕ} (h : ∀ j, j < t → 2^j ≤ 3 ^ odds n j) :
    correction n t ≤ cap (odds n t) := by
  induction t with
  | zero => simp [correction, odds]
  | succ t ih =>
    have old := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [odds, correction]
    by_cases e : orbit n t % 2 = 0
    · rw [if_pos e, if_pos e]
      exact old
    · rw [if_neg e, if_neg e, cap]
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (h t (Nat.lt_succ_self t))
      exact Nat.add_le_add (Nat.mul_le_mul_left 3 old) (Nat.pow_le_pow_right (by decide) hl)

def gap (a : ℕ) := 2 ^ (Nat.log 2 (3^a) + 1) - 3^a
def cutoff (a : ℕ) := cap a / gap a

theorem gap_pos (a : ℕ) : 0 < gap a := by
  exact Nat.sub_pos_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem obstruction {n t : ℕ} (h : First n t) (no : n ≤ orbit n t) :
    n ≤ cutoff (odds n t) := by
  let a := odds n t
  have earlier : Nat.log 2 (3^a) + 1 ≤ t :=
    Nat.log_lt_of_lt_pow (pow_ne_zero a (by decide) : (3:ℕ)^a ≠ 0) h.1
  have scale : gap a + 3^a ≤ 2^t := by
    unfold gap
    rw [Nat.sub_add_cancel (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le]
    exact Nat.pow_le_pow_right (by decide) earlier
  have total := (Nat.mul_le_mul_right n scale).trans (Nat.mul_le_mul_left (2^t) no)
  rw [ledger, add_mul, add_comm (gap a * n)] at total
  apply (Nat.le_div_iff_mul_le (gap_pos a)).mpr
  rw [mul_comm]
  exact (Nat.le_of_add_le_add_left total).trans (budget h.2)

theorem certified {n t : ℕ} (h : First n t) (big : cutoff (odds n t) < n) :
    orbit n t < n ∧ ∀ j, j < t → n ≤ orbit n j := by
  exact ⟨lt_of_not_ge (fun no => (not_lt_of_ge (obstruction h no)) big),
    fun _ hj => no_earlier_drop h hj⟩

theorem first_unique {n t u : ℕ} (h : First n t) (g : First n u) : t = u := by
  rcases lt_trichotomy t u with lt | eq | gt
  · exact ((not_lt_of_ge (g.2 t lt)) h.1).elim
  · exact eq
  · exact ((not_lt_of_ge (h.2 u gt)) g.1).elim

/-- The two finite premises are checked outside Lean in this release. -/
theorem reduction {A M : ℕ}
    (bound : ∀ a, a ≤ A → cutoff a ≤ M)
    (check : ∀ m, 2 ≤ m → m ≤ M → ∃ j, First m j ∧ orbit m j < m)
    {n t : ℕ} (start : 2 ≤ n) (first : First n t) (limit : odds n t ≤ A) :
    orbit n t < n ∧ ∀ j, j < t → n ≤ orbit n j := by
  by_cases small : n ≤ M
  · obtain ⟨j, hj, drop⟩ := check n start small
    rw [first_unique first hj]
    exact ⟨drop, fun _ h => no_earlier_drop hj h⟩
  · exact certified first ((bound _ limit).trans_lt (lt_of_not_ge small))

/-- An arbitrarily long run of odd inputs. Writing n+1 instead of n
    keeps the induction free of truncated subtraction. -/
theorem odd_run {n k m : ℕ} (h : n + 1 = 2^k*m) :
    orbit n k + 1 = 3^k*m ∧ odds n k = k := by
  induction k generalizing m with
  | zero => exact ⟨by simpa [orbit] using h, rfl⟩
  | succ k ih =>
    rw [pow_succ, mul_assoc] at h
    obtain ⟨eq, count⟩ := ih h
    have e : orbit n k + 1 = 2*(3^k*m) := eq.trans (by ring)
    have odd : orbit n k % 2 ≠ 0 := by omega
    have st := step_odd odd
    rw [orbit, odds, if_neg odd, count]
    refine ⟨?_, rfl⟩
    rw [pow_succ]
    have e' : 3^k*3*m = 3*(3^k*m) := by ring
    rw [e']
    omega

theorem long_delay {n k m : ℕ} (h : n + 1 = 2^k*m) :
    ∀ j, j ≤ k → n ≤ orbit n j := by
  intro j hj
  have h' : n+1 = 2^j * (2^(k-j)*m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hj, h]
  have no : 2^j ≤ 3 ^ odds n j := by
    rw [(odd_run h').2]
    exact Nat.pow_le_pow_left (by decide) j
  exact le_of_not_gt fun d => (not_lt_of_ge no) (crossing_necessary d)

theorem shifted_step (x z : ℕ) :
    step (x+2*z) = step x + (if x % 2 = 0 then z else 3*z) := by
  have e : (x+2*z)%2 = x%2 := by omega
  simp only [step,e]
  split <;> omega

/-- Exact lift of a prefix to the whole residue class. -/
theorem lift_prefix (r k q : ℕ) :
    orbit (r+2^k*q) k = orbit r k + 3^odds r k*q ∧
    odds (r+2^k*q) k = odds r k := by
  induction k generalizing q with
  | zero => simp [orbit, odds]
  | succ k ih =>
    obtain ⟨state, count⟩ := ih (2*q)
    rw [pow_succ, mul_assoc, orbit, orbit, odds, odds, state, count]
    rw [show 3^odds r k * (2*q) = 2*(3^odds r k*q) by ring, shifted_step]
    have e : (orbit r k + 2*(3^odds r k*q))%2 = orbit r k % 2 := by omega
    rw [e]
    split
    · exact ⟨rfl, rfl⟩
    · rw [pow_succ]
      exact ⟨by ring, rfl⟩

theorem lift_drop {r k : ℕ} (drop : orbit r k < r) (q : ℕ) :
    orbit (r+2^k*q) k < r+2^k*q := by
  rw [(lift_prefix r k q).1]
  exact Nat.add_lt_add_of_lt_of_le drop (Nat.mul_le_mul_right q (crossing_necessary drop).le)

theorem odds_mono (n : ℕ) : Monotone (odds n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [odds]
  split <;> omega

theorem return_barrier {A M : ℕ}
    (bound : ∀ a, a ≤ A → cutoff a ≤ M)
    (check : ∀ m, 2 ≤ m → m ≤ M → ∃ j, First m j ∧ orbit m j < m)
    {n t : ℕ} (start : 2 ≤ n) (ret : orbit n t = n)
    (bottom : ∀ i, i ≤ t → n ≤ orbit n i) (pos : 0 < correction n t) :
    A < odds n t := by
  classical
  have cross : 3 ^ odds n t < 2^t := by
    by_contra! fail
    have e := ledger n t
    rw [ret] at e
    have c := Nat.mul_le_mul_right n fail
    omega
  have hit : ∃ j, 3 ^ odds n j < 2^j := ⟨t, cross⟩
  have first : First n (Nat.find hit) := by
    exact ⟨Nat.find_spec hit, fun j h => le_of_not_gt (Nat.find_min hit h)⟩
  have early := Nat.find_min' hit cross
  by_contra! small
  have dec := (reduction bound check start first ((odds_mono n early).trans small)).1
  exact (not_lt_of_ge (bottom _ early)) dec

end MovingUnit

#print axioms MovingUnit.step_even
#print axioms MovingUnit.step_odd
#print axioms MovingUnit.ledger
#print axioms MovingUnit.descent_iff
#print axioms MovingUnit.crossing_necessary
#print axioms MovingUnit.no_earlier_drop
#print axioms MovingUnit.budget
#print axioms MovingUnit.gap_pos
#print axioms MovingUnit.obstruction
#print axioms MovingUnit.certified
#print axioms MovingUnit.first_unique
#print axioms MovingUnit.reduction
#print axioms MovingUnit.odd_run
#print axioms MovingUnit.long_delay
#print axioms MovingUnit.shifted_step
#print axioms MovingUnit.lift_prefix
#print axioms MovingUnit.lift_drop
#print axioms MovingUnit.odds_mono
#print axioms MovingUnit.return_barrier
