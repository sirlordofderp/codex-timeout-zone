import Mathlib.RingTheory.Algebraic
import Mathlib.RingTheory.IntegralClosure
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Trevor Ponto's question about transcendence. This file is independent of
   both terminal models. No exponential map or Schanuel theorem is assumed. -/
open Polynomial
namespace SmallField
variable {K : Type*} [LinearOrderedField K] {w : K}
def Tiny (w : K) : Prop := 0 < w ∧ ∀ q : ℚ, 0 < q → w < (q : K)

theorem polynomial_bound (tiny : Tiny w) (p : ℚ[X]) :
    ∃ b : ℚ, 0 < b ∧ |aeval w p| ≤ (b : K) := by
  have w1 : |w| ≤ 1 := by
    rw [abs_of_pos tiny.1]
    simpa using (tiny.2 1 (by norm_num)).le
  induction p using Polynomial.recOnHorner with
  | M0 => exact ⟨1,by norm_num,by simp⟩
  | MC p a _ _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨b+|a|,add_pos_of_pos_of_nonneg hb (abs_nonneg _),?_⟩
    rw [map_add,aeval_C]
    apply (abs_add _ _).trans
    simpa using add_le_add h (le_refl |(a : K)|)
  | MX p _ ih =>
    obtain ⟨b,hb,h⟩ := ih
    refine ⟨b,hb,?_⟩
    rw [map_mul,aeval_X,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) w1).trans h

theorem small_tail (tiny : Tiny w) (p : ℚ[X]) (a : ℚ) (ha : a ≠ 0) :
    |aeval w p * w| < |(a : K)| := by
  obtain ⟨b,hb,h⟩ := polynomial_bound tiny p
  have t := tiny.2 (|a|/b) (div_pos (abs_pos.mpr ha) hb)
  have pb : 0 < (b : K) := by exact_mod_cast hb
  rw [Rat.cast_div,Rat.cast_abs] at t
  rw [abs_mul,abs_of_pos tiny.1]
  exact (mul_le_mul_of_nonneg_right h tiny.1.le).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff pb).mp t)

theorem transcendence (tiny : Tiny w) : Transcendental ℚ w := by
  rintro ⟨p,hp,he⟩
  revert hp he
  induction p using Polynomial.recOnHorner with
  | M0 => intro hp; exact (hp rfl).elim
  | MC p a h0 ha _ =>
    intro _ he
    have e : p.divX * X = p := by simpa [h0] using divX_mul_X_add p
    have t := small_tail tiny p.divX a ha
    rw [map_add,aeval_C] at he
    rw [← e,map_mul,aeval_X] at he
    rw [eq_neg_of_add_eq_zero_left he,abs_neg] at t
    exact lt_irrefl _ t
  | MX p hp ih =>
    intro _ he
    rw [map_mul,aeval_X] at he
    exact ih hp ((mul_eq_zero.mp he).resolve_right (ne_of_gt tiny.1))

theorem smaller (tiny : Tiny w) : Tiny (w/2) ∧ w/2 < w :=
  ⟨⟨half_pos tiny.1,fun q h => (half_lt_self tiny.1).trans (tiny.2 q h)⟩,half_lt_self tiny.1⟩

theorem no_algebraic_product {a b : K} (t : Transcendental ℚ w)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : a*b ≠ w := by
  intro e
  exact t (e ▸ isAlgebraic_iff_isIntegral.mpr (ha.isIntegral.mul hb.isIntegral) :
    IsAlgebraic ℚ w)

theorem product_obstruction {a b : K} (t : Transcendental ℚ w)
    (h : a*b = w) (ha : IsAlgebraic ℚ a) : Transcendental ℚ b :=
  fun hb => no_algebraic_product t ha hb h

theorem factors (tiny : Tiny w) :
    ∃ a b : K, w < a ∧ a < 1 ∧ w < b ∧ b < 1 ∧ a*b = w ∧
      Transcendental ℚ a ∧ Transcendental ℚ b := by
  have half : w < (1:K)/2 := by
    simpa using tiny.2 (1/2) (by norm_num)
  have pos := tiny.1
  have den : 0 < 1-w := by linarith
  have lo : w < w/(1-w) := by
    apply (lt_div_iff den).mpr
    nlinarith [mul_pos pos pos]
  have hi : w/(1-w) < 1 := (div_lt_iff den).mpr (by linarith)
  refine ⟨1-w,w/(1-w),by linarith,by linarith,lo,hi,mul_div_cancel₀ _ den.ne',?_,?_⟩
  · intro h
    have u : IsAlgebraic ℚ (1:K) := isAlgebraic_one
    have e : IsAlgebraic ℚ ((1:K)-(1-w)) :=
      isAlgebraic_iff_isIntegral.mpr (u.isIntegral.sub h.isIntegral)
    exact transcendence tiny (by simpa using e)
  · apply transcendence
    refine ⟨lt_trans pos lo,?_⟩
    intro q hq
    have h := tiny.2 (q/2) (half_pos hq)
    rw [Rat.cast_div,Rat.cast_ofNat] at h
    have hp : 0 < (q:K) := by exact_mod_cast hq
    apply (div_lt_iff den).mpr
    nlinarith [mul_pos hp (sub_pos.mpr half)]

end SmallField
#print axioms SmallField.polynomial_bound
#print axioms SmallField.small_tail
#print axioms SmallField.transcendence
#print axioms SmallField.smaller
#print axioms SmallField.no_algebraic_product
#print axioms SmallField.product_obstruction
#print axioms SmallField.factors
