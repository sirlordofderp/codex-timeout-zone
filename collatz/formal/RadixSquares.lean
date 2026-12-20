import RadixSeries
import Mathlib.NumberTheory.SumFourSquares

/- Trevor Ponto's all-base unit and four-square proposal. Proofs by Codex.
   The real identities use the whole infinite tail at every finite depth. -/
noncomputable section
namespace MovingUnit

def tailUnit (x k : ℕ) : ℝ := ((x:ℝ)-1)*rest x k

def four (a b c d : ℕ) := a^2+b^2+c^2+d^2

def scaledFour (x k a b c d : ℕ) : ℝ :=
  ((a:ℝ)*tailUnit x k)^2 + ((b:ℝ)*tailUnit x k)^2 +
  ((c:ℝ)*tailUnit x k)^2 + ((d:ℝ)*tailUnit x k)^2

theorem scale_four (a b c d x k : ℕ) :
    scaledFour x k a b c d = (four a b c d:ℝ) * (tailUnit x k)^2 := by
  unfold scaledFour four
  push_cast
  ring

theorem radix_square {x : ℕ} (hx : 2 ≤ x) (k : ℕ) :
    (x:ℝ)*(tailUnit x (k+1))^2 = tailUnit x (2*k+1) := by
  unfold tailUnit
  rw [weighted_tail hx,weighted_tail hx]
  have h : (x:ℝ) * place x 1 = 1 := by simpa using reciprocal_scale hx 1
  unfold place at h ⊢
  rw [← pow_mul,show (k+1)*2 = 1+(2*k+1) by omega,pow_add _ 1,← mul_assoc,h,one_mul]

theorem all_base_squares {x : ℕ} (hx : 2 ≤ x) :
    ∃ a b c d : ℕ, four a b c d = x ∧
      ∀ k : ℕ, scaledFour x (k+1) a b c d = tailUnit x (2*k+1) := by
  obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares x
  have v : four a b c d = x := e
  refine ⟨a,b,c,d,v,fun k => ?_⟩
  rw [scale_four,v,radix_square hx]

theorem recover_four {x : ℕ} (hx : 2 ≤ x) (k a b c d : ℕ) :
    (x:ℝ)^(2*k) * scaledFour x k a b c d = four a b c d := by
  rw [scale_four,tailUnit,weighted_tail hx,Nat.mul_comm 2 k,pow_mul,mul_left_comm,
    ← mul_pow,reciprocal_scale hx]
  simp

theorem square_limit {x : ℕ} (hx : 2 ≤ x) {a b c d : ℕ} (e : four a b c d = x) :
    Filter.Tendsto (fun k => scaledFour x (k+1) a b c d) Filter.atTop (nhds 0) := by
  have g : Filter.Tendsto (fun k : ℕ => 2*k+1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => by change k ≤ 2*k+1; omega) Filter.tendsto_id
  have h := (place_zero_limit hx).comp g
  have eq : (fun k => scaledFour x (k+1) a b c d) = place x ∘ fun k : ℕ => 2*k+1 := by
    funext k
    rw [scale_four,e,radix_square hx,tailUnit,weighted_tail hx]
    rfl
  rwa [eq]

end MovingUnit

#print axioms MovingUnit.scale_four
#print axioms MovingUnit.radix_square
#print axioms MovingUnit.all_base_squares
#print axioms MovingUnit.recover_four
#print axioms MovingUnit.square_limit
