import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic

/- Trevor Ponto's terminal-circle test. Codex algebraic checks.
   Real coordinates at each finite stage. See README for geometric hypotheses. -/
noncomputable section
namespace TerminalMonge

-- At a proper contact the radius and tangent segment are perpendicular.
theorem cap (M d t : ℝ) (bound : d^2 ≤ M^2)
    (pyth : d^2 = M^2 + t^2) (proper : 0 < t) : False := by
  nlinarith [mul_pos proper proper]

-- Homogeneous representatives of ordinary external centers.
def row (a b r s : ℝ) := s*a - r*b
def det (a b c d e f g h i : ℝ) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem ordinary (a b c d e f r s t : ℝ) :
    det (row a c r s) (row b d r s) (s-r)
        (row a e r t) (row b f r t) (t-r)
        (row c e s t) (row d f s t) (t-s) = 0 := by
  unfold det row
  ring

def L (n : ℝ) := (79*n^2-75)/25
def H (n : ℝ) := L n / (n-1)
def slope (n : ℝ) := (5*H n - 3*n)/(9*n)
def area2 (n : ℝ) := det (-n) 0 1 0 3 1 (n^2) (H n) 1

theorem height (n : ℝ) (hn : 5 ≤ n) : 3*n < H n ∧ H n < 21*n/5 := by
  have e : H n * (n-1) = (79*n^2-75)/25 := div_mul_cancel₀ _ (by linarith)
  constructor
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ n-1 by linarith)]
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ n-1 by linarith),
      mul_nonneg (show 0 ≤ n-5 by linarith) (show 0 ≤ n by linarith)]

theorem normal (n : ℝ) (hn : 5 ≤ n) : 1 < slope n ∧ slope n < 2 := by
  obtain ⟨lo,hi⟩ := height n hn
  have e : slope n * (9*n) = 5*H n - 3*n := div_mul_cancel₀ _ (by linarith)
  constructor <;> by_contra! h <;> nlinarith

theorem residual (n : ℝ) (hn : 5 ≤ n) :
    25*(n-1)*area2 n = 4*n^3 := by
  have e : H n * (n-1) = (79*n^2-75)/25 := div_mul_cancel₀ _ (by linarith)
  unfold area2 det
  exact sub_eq_zero.mp (by
    convert congrArg (fun x : ℝ => 25*n*x) (sub_eq_zero.mpr e) using 1 <;> ring)

theorem noncollinear (n : ℝ) (hn : 5 ≤ n) : area2 n ≠ 0 := by
  intro h
  have e := residual n hn
  rw [h, mul_zero] at e
  have p : 0 < n := by linarith
  linarith [pow_pos p 3]

theorem contacts (n : ℝ) (hn : 5 ≤ n) :
    3*(24*n^2/25) + (-L n + 7*n^2/25) = 3 ∧
    3*n/5 - H n = slope n * (n^2 - n - 4*n/5 - n^2) ∧
    -L n + 3*n^2/5 - H n = slope n * (-4*n^2/5 - n^2) := by
  have e : H n * (n-1) = L n := div_mul_cancel₀ _ (by linarith)
  have f : slope n * (9*n) = 5*H n - 3*n := div_mul_cancel₀ _ (by linarith)
  refine ⟨?_,?_,?_⟩
  · unfold L
    ring
  · linarith
  · linarith [congrArg (fun x : ℝ => x*n) f]

end TerminalMonge
#print axioms TerminalMonge.contacts
#print axioms TerminalMonge.cap
#print axioms TerminalMonge.ordinary
#print axioms TerminalMonge.height
#print axioms TerminalMonge.normal
#print axioms TerminalMonge.residual
#print axioms TerminalMonge.noncollinear
