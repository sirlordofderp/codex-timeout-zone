import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MovingUnit

-- Reversed values y, suffix slopes w and running first and second moments s,q.
structure PeakPath (x : ℚ) (d : ℕ) (y w s q : ℕ → ℚ) : Prop where
  start : y 0 = x
  unit : w 0 = 1
  zeroS : s 0 = 0
  zeroQ : q 0 = 0
  pos : ∀ i, i ≤ d → 0 ≤ w i
  cap : ∀ i, i ≤ d → y i ≤ x
  edge : ∀ i, i < d → 2*w i*y i ≤ 2*w (i+1)*y (i+1) + w i
  addS : ∀ i, i < d → s (i+1) = s i + w i
  addQ : ∀ i, i < d → q (i+1) = q i + w i ^ 2

variable {x : ℚ} {d : ℕ} {y w s q : ℕ → ℚ}


theorem peak_tel (p : PeakPath x d y w s q) (i : ℕ) (hi : i ≤ d) : 2*x ≤ 2*w i*y i + s i := by
  induction i with
  | zero => rw [p.start, p.unit, p.zeroS]; linarith
  | succ i ih =>
    have h : i < d := hi
    linarith [p.edge i h, p.addS i h, ih (Nat.le_of_lt h)]

theorem peak_sq (p : PeakPath x d y w s q) (i : ℕ) (hi : i ≤ d) :
    12*s i ≤ 9*q i + 4*(i : ℚ) := by
  induction i with
  | zero => rw [p.zeroS, p.zeroQ]; simp
  | succ i ih =>
    have h : i < d := hi
    rw [Nat.cast_succ]
    linarith [p.addS i h, p.addQ i h, ih (Nat.le_of_lt h), sq_nonneg (3*w i - 2)]

theorem peak_cycle (p : PeakPath x d y w s q) (hx : 0 < x) (hd : (d : ℚ) = x) : 4*x ≤ 9*q d := by
  have aux : ∀ i : ℕ, i ≤ d → s i ≤ s d ∧
      (i : ℚ)*(2*x - s d) ≤ 2*x*s i := by
    intro i hi
    have mono : ∀ j : ℕ, j ≤ d → s j ≤ s d := by
      intro j hj
      have inc : ∀ k : ℕ, j ≤ k → k ≤ d → s j ≤ s k := by
        intro k hk
        induction hk with
        | refl => exact fun _ => le_rfl
        | @step k _ ih =>
          intro ht
          have t : k < d := ht
          linarith [ih (Nat.le_of_lt t), p.addS k t, p.pos k (Nat.le_of_lt t)]
      exact inc d hj le_rfl
    induction i with
    | zero => exact ⟨mono 0 hi, by rw [p.zeroS]; simp⟩
    | succ i ih =>
      have h : i < d := hi
      have a := ih (Nat.le_of_lt h)
      refine ⟨mono _ hi, ?_⟩
      rw [Nat.cast_succ, p.addS i h]
      have e := peak_tel p i (Nat.le_of_lt h)
      nlinarith [a.1, a.2, mul_le_mul_of_nonneg_left (p.cap i (Nat.le_of_lt h))
        (p.pos i (Nat.le_of_lt h))]
  have a := (aux d le_rfl).2
  rw [hd] at a
  have b : 2*x ≤ 3*s d := le_of_mul_le_mul_left (by linarith) hx
  linarith [peak_sq p d le_rfl]

theorem peak_record (p : PeakPath x d y w s q) (hd : (d : ℚ) ≤ x) (hy : y d ^ 2 ≤ x) :
    4*x ≤ 9*(q d + w d ^ 2) := by
  have a := peak_sq p d le_rfl
  by_cases h : 2*x ≤ 3*s d
  · linarith [sq_nonneg (w d)]
  have b : 2*x < 3*w d*y d := by linarith [peak_tel p d le_rfl]
  have hx : 0 ≤ x := le_trans (sq_nonneg _) hy
  have c : 4*x < 9*w d ^ 2 := by
    by_contra! hc
    nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg (3*w d)),
      mul_le_mul_of_nonneg_right hc hx, mul_pos (sub_pos.mpr b)
        (show 0 < 3*w d*y d + 2*x by linarith)]
  have z : ∀ i : ℕ, i ≤ d → 0 ≤ q i := by
    intro i hi
    induction i with
    | zero => rw [p.zeroQ]
    | succ i ih =>
      have t : i < d := hi
      linarith [ih (Nat.le_of_lt t), p.addQ i t, sq_nonneg (w i)]
  linarith [z d le_rfl]

-- A point y below m exits to at least m. A later point u below
-- m squared crosses to x. Both steps obey the shortcut upper bound.
theorem peak_crossing {m a b u : ℕ} (ha : a < m) (hexit : 2*m ≤ 3*a+1)
    (hu : u < m^2) (hcross : 2*b ≤ 3*u+1) (hb : m^2 ≤ b) :
    a^2 ≤ b ∧ 2*b+2 ≤ 3*m^2 ∧ 2*m ≤ 3*a+1 := by
  have h : a^2 ≤ m^2 := by nlinarith
  exact ⟨h.trans hb, by omega, hexit⟩

-- Geometric upper budget after peeling the first odd inverse edge.
theorem peak_peel {a b : ℚ} (ha : 0 ≤ a) (hb : b ≤ 4/3 + 12/5*a) :
    b + 20/21 ≤ 12/5*(a + 20/21) ∧ 0 ≤ 12/5*a := by
  constructor <;> linarith

#print axioms peak_tel
#print axioms peak_sq
#print axioms peak_cycle
#print axioms peak_record
#print axioms peak_crossing
#print axioms peak_peel
end MovingUnit
