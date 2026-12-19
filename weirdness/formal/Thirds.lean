import Cycle
import Mathlib.Tactic.Ring

/- Trevor Ponto's single last-place correction for reciprocals of powers of 3.
   Codex verification. Positive n. Fixed-depth assertions are integer identities. -/
noncomputable section
namespace Thirds
open Cycle Cycle.N

theorem cube_lift (m : ℕ) :
    ∃ a : ℕ, 10^(3^m) = 3^(m+2)*a+1 := by
  induction m with
  | zero => exact ⟨1,rfl⟩
  | succ m ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨a + 3^(m+2)*a^2 + 3^(2*m+3)*a^3,?_⟩
    rw [pow_succ 3 m, pow_mul, e, show 2*m+3 = m*2+3 by omega]
    simp only [pow_add,pow_mul]
    ring

theorem block (n m : ℕ) (hn : n ≤ m+2) :
    ∃ a : ℕ, 10^(3^m) = 3^n*a+1 := by
  obtain ⟨a,e⟩ := cube_lift m
  obtain ⟨b,f⟩ := pow_dvd_pow (3:ℕ) hn
  exact ⟨b*a,by rw [e,f,mul_assoc]⟩

theorem numerator (N q a : ℕ) (h : 1 < q) (e : N = q*a+1) : N / q = a := by
  rw [Nat.mul_comm q a] at e
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul]
    omega

theorem single_unit (n m : ℕ) (hn : 0 < n) (hm : n ≤ m+2) :
    3^n*(10^(3^m)/3^n)+1 = (10^(3^m) : ℕ) := by
  obtain ⟨a,e⟩ := block n m hm
  rw [numerator _ _ _ (one_lt_pow (by decide : (1:ℕ)<3) hn.ne') e]
  exact e.symm

theorem short_block (n : ℕ) (h : 0 < n) :
    3^n*(10^(3^(n-2))/3^n)+1 = (10^(3^(n-2)) : ℕ) :=
  single_unit n (n-2) h (by omega)

theorem common_precision (n m : ℕ) (h : 0 < n) (hm : n ≤ m) :
    3^n*(10^(3^m)/3^n)+1 = (10^(3^m) : ℕ) ∧ 9 ∣ (10^(3^m)/3^n : ℕ) := by
  refine ⟨single_unit n m h (by omega),?_⟩
  obtain ⟨a,e⟩ := cube_lift m
  have f : (10^(3^m) : ℕ) = 3^n*(9*(3^(m-n)*a))+1 := by
    rw [e,show m+2=n+(m-n)+2 by omega, pow_add,pow_add]
    ring
  rw [numerator _ _ _ (one_lt_pow (by decide : (1:ℕ)<3) h.ne') f]
  exact dvd_mul_right _ _

theorem arbitrary_width_fails : (27:ℕ)*(100/27) + 1 ≠ 100 := by decide

-- This is a lifted truncation value, not a field inverse.
def lifted (q : ℕ) : N := pos (1/(q:NNReal)) 0

theorem cyclic_product (q : ℕ) (h : 0 < q) :
    repeatN (lifted q) q = pos 1 0 := by
  cases q with
  | zero => omega
  | succ k =>
    unfold lifted
    rw [many,mul_zero]
    have p : (0:NNReal) < ((k+1:ℕ) : NNReal) := by exact_mod_cast h
    rw [mul_one_div_cancel p.ne']

theorem corrected (q : ℕ) (h : 0 < q) :
    plus (repeatN (lifted q) q) W = oneN ∧ repeatN (lifted q) q ≠ oneN := by
  rw [cyclic_product q h]
  simp [W,oneN,plus]
  decide

theorem wraps_down : key oneN < key (pos 1 0) :=
  (Prod.Lex.lt_iff _ _).mpr (Or.inr ⟨rfl,by decide⟩)

theorem stable_residue (n m : ℕ) (h : 0 < n) (hm : n ≤ m) :
    (((10^(3^m)/3^n : ℕ) : ZMod 9)) = 0 := by
  obtain ⟨a,e⟩ := (common_precision n m h hm).2
  rw [e,Nat.cast_mul,show ((9:ℕ):ZMod 9) = 0 by decide,zero_mul]

theorem power_rule (n : ℕ) :
    plus (repeatN (lifted (3^n)) (3^n)) W = oneN :=
  (corrected _ (pow_pos (by decide : (0:ℕ)<3) n)).1

end Thirds
#print axioms Thirds.cube_lift
#print axioms Thirds.block
#print axioms Thirds.numerator
#print axioms Thirds.single_unit
#print axioms Thirds.short_block
#print axioms Thirds.common_precision
#print axioms Thirds.arbitrary_width_fails
#print axioms Thirds.cyclic_product
#print axioms Thirds.corrected
#print axioms Thirds.wraps_down
#print axioms Thirds.stable_residue
#print axioms Thirds.power_rule
