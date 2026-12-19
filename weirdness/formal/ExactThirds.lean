import Cycle
import Mathlib.Tactic.Ring

/- Trevor Ponto's corrected thirds. Codex.
   All equations are in Cycle.N. No decimal precision parameter is used. -/
noncomputable section
namespace ExactThirds
open Cycle Cycle.N

def tri (x : N) := repeatN x 3
def clear (x : N) := x = zero ∨ ∃ r, x = pos r 0
def T (n : ℕ) := pos ((1/3:NNReal)^n) 0

-- The problem statement does not name W, give a residue, or specify T.
def System (e : N) (x : ℕ → N) : Prop :=
  times tenth e = e ∧ plus (x 0) e = oneN ∧ ∀ n, tri (x (n+1)) = x n

theorem tri_pos (r : NNReal) (i : ZMod 9) : tri (pos r i) = pos (3*r) (3*i) := by
  unfold tri
  rw [many r i 2]
  norm_num

theorem two_steps (x : N) : clear (tri (tri x)) := by
  cases x with
  | zero => exact Or.inl rfl
  | pos r i =>
    rw [tri_pos,tri_pos]
    have k : ∀ j : ZMod 9, 3*(3*j)=0 := by decide
    rw [k i]
    exact Or.inr ⟨_,rfl⟩

theorem clear_injective (x y : N) (hx : clear x) (hy : clear y)
    (e : tri x = tri y) : x = y := by
  rcases hx with rfl|⟨a,rfl⟩ <;> rcases hy with rfl|⟨b,rfl⟩
  · rfl
  · rw [tri_pos] at e
    change zero = pos _ _ at e
    cases e
  · rw [tri_pos] at e
    change pos _ _ = zero at e
    cases e
  · rw [tri_pos,tri_pos] at e
    have h := mul_left_cancel₀ (by norm_num : (3:NNReal) ≠ 0) (N.pos.inj e).1
    rw [h]

theorem base_forced (e y : N) (fixed : times tenth e = e)
    (sum : plus y e = oneN) (z : clear y) : e = W ∧ y = pos 1 0 := by
  rcases (fixed_iff e).mp fixed with rfl|⟨i,rfl⟩ <;>
    rcases z with rfl|⟨r,rfl⟩
  · cases sum
  · have h : (0:ZMod 9) = 1 := (N.pos.inj sum).2
    exact ((by decide : (0:ZMod 9) ≠ 1) h).elim
  · have h : (0:NNReal) = 1 := (N.pos.inj sum).1
    exact (zero_ne_one h).elim
  · have h : r+0=1 ∧ 0+i=1 := N.pos.inj sum
    rw [add_zero,zero_add] at h
    rw [h.1,h.2]
    exact ⟨rfl,rfl⟩

theorem two_splits_suffice (e x : N) (fixed : times tenth e = e)
    (sum : plus (tri (tri x)) e = oneN) :
    e = W ∧ tri (tri x) = pos 1 0 :=
  base_forced e _ fixed sum (two_steps x)

theorem next (n : ℕ) : tri (T (n+1)) = T n := by
  unfold T
  rw [tri_pos,mul_zero,pow_succ,mul_comm ((1/3:NNReal)^n),← mul_assoc,
      mul_one_div_cancel (by norm_num : (3:NNReal) ≠ 0),one_mul]

theorem exists_solution : System W T := by
  refine ⟨scale.2.1,?_,next⟩
  simp [T,W,plus,oneN]

theorem unique_solution (e : N) (x : ℕ → N) :
    System e x ↔ e = W ∧ x = T := by
  constructor
  · rintro ⟨fixed,sum,step⟩
    have hz : ∀ n, clear (x n) := by
      intro n
      have h := two_steps (x (n+1+1))
      rwa [step (n+1),step n] at h
    obtain ⟨he,hx⟩ := base_forced e _ fixed sum (hz 0)
    refine ⟨he,?_⟩
    funext n
    induction n with
    | zero => simpa [T] using hx
    | succ n ih =>
      apply clear_injective (x (n+1)) (T (n+1)) (hz _) (Or.inr ⟨_,rfl⟩)
      rw [step,next,ih]
  · rintro ⟨rfl,rfl⟩
    exact exists_solution

theorem multiply_back (n : ℕ) : repeatN (T n) (3^n) = pos 1 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show (3:ℕ)^n ≠ 0 by positivity)
  change 3^n = k+1 at hk
  unfold T
  rw [hk,many,mul_zero,← hk,Nat.cast_pow,Nat.cast_ofNat,← mul_pow,
    mul_one_div_cancel (by norm_num : (3:NNReal) ≠ 0),one_pow]

theorem corrected (n : ℕ) : plus (repeatN (T n) (3^n)) W = oneN := by
  rw [multiply_back]
  simp [W,plus,oneN]

theorem one_step_options (i : ZMod 9) :
    times tenth (pos 0 i) = pos 0 i ∧
    (∃ j, plus (tri (pos (1/3) j)) (pos 0 i) = oneN) ↔
    i = 1 ∨ i = 4 ∨ i = 7 := by
  have f : times tenth (pos 0 i) = pos 0 i := (fixed_iff _).mpr (Or.inr ⟨_,rfl⟩)
  have s : ∀ u : ZMod 9, (∃ j, 3*j+u=1) ↔ u = 1 ∨ u = 4 ∨ u = 7 := by decide
  simp only [f,true_and,tri_pos,plus,oneN,N.pos.injEq,add_zero,
    mul_one_div_cancel (by norm_num : (3:NNReal) ≠ 0)]
  simpa using s i

end ExactThirds
#print axioms ExactThirds.tri_pos
#print axioms ExactThirds.two_steps
#print axioms ExactThirds.clear_injective
#print axioms ExactThirds.base_forced
#print axioms ExactThirds.two_splits_suffice
#print axioms ExactThirds.next
#print axioms ExactThirds.exists_solution
#print axioms ExactThirds.unique_solution
#print axioms ExactThirds.multiply_back
#print axioms ExactThirds.corrected
#print axioms ExactThirds.one_step_options
