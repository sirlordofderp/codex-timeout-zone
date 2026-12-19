import Mathlib.Data.Real.NNReal
import Mathlib.Data.Prod.Lex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Trevor Ponto's cyclic condition. Codex. Zero is separate from every
   residue, including residue 0. A linear comparison need not be additive. -/
noncomputable section
namespace Cycle
inductive N where
  | zero
  | pos (r : NNReal) (i : ZMod 9)
open N

def digit (i : ZMod 9) : ℕ := if i.val = 0 then 9 else i.val
def key : N → NNReal ×ₗ ℕ
  | zero => toLex (0,0)
  | pos r i => toLex (r,digit i)

theorem digits : ∀ i : ZMod 9, 1 ≤ digit i ∧ digit i ≤ 9 := by decide
theorem distinct : ∀ i j : ZMod 9, digit i = digit j → i = j := by decide
theorem key_inj : Function.Injective key := by
  intro x y h
  cases x <;> cases y
  · rfl
  · next r i =>
      have e : 0 = digit i := congrArg (fun z : NNReal ×ₗ ℕ => (ofLex z).2) h
      have := (digits i).1
      omega
  · next r i =>
      have e : digit i = 0 := congrArg (fun z : NNReal ×ₗ ℕ => (ofLex z).2) h
      have := (digits i).1
      omega
  · next r i s j =>
      have a : r = s := congrArg (fun z : NNReal ×ₗ ℕ => (ofLex z).1) h
      have b : digit i = digit j := congrArg (fun z : NNReal ×ₗ ℕ => (ofLex z).2) h
      rw [a,distinct _ _ b]

def plus : N → N → N
  | zero,y => y
  | x,zero => x
  | pos a i,pos b j => pos (a+b) (i+j)

def times : N → N → N
  | zero,_ => zero
  | _,zero => zero
  | pos a i,pos b j => pos (a*b) (i*j)

def W := pos 0 1
def oneN := pos 1 1
def ten := pos 10 1
def tenth := pos (1/10) 1

theorem comm_plus (x y : N) : plus x y = plus y x := by
  cases x <;> cases y <;> simp [plus,add_comm]
theorem comm_times (x y : N) : times x y = times y x := by
  cases x <;> cases y <;> simp [times,mul_comm]
theorem assoc_plus (x y z : N) : plus (plus x y) z = plus x (plus y z) := by
  cases x <;> cases y <;> cases z <;> simp [plus,add_assoc]
theorem assoc_times (x y z : N) : times (times x y) z = times x (times y z) := by
  cases x <;> cases y <;> cases z <;> simp [times,mul_assoc]
theorem distribute (x y z : N) :
    times x (plus y z) = plus (times x y) (times x z) := by
  cases x <;> cases y <;> cases z <;> simp [plus,times,mul_add]
theorem identities (x : N) :
    plus zero x = x ∧ times zero x = zero ∧ times oneN x = x := by
  cases x <;> simp [plus,times,oneN]

theorem positive : key zero < key W :=
  (Prod.Lex.lt_iff _ _).mpr (Or.inr ⟨rfl,(digits 1).1⟩)
theorem least (x : N) (h : x ≠ zero) : key W ≤ key x := by
  cases x with
  | zero => exact (h rfl).elim
  | pos r i =>
    apply (Prod.Lex.le_iff _ _).mpr
    rcases (show (0:NNReal) ≤ r from zero_le _).lt_or_eq with t|t
    · exact Or.inl t
    · exact Or.inr ⟨t,(digits i).1⟩
theorem tiny (r : NNReal) (i : ZMod 9) (h : 0 < r) :
    key W < key (pos r i) := (Prod.Lex.lt_iff _ _).mpr (Or.inl h)

def repeatN (x : N) : ℕ → N
  | 0 => zero
  | n+1 => plus (repeatN x n) x

theorem many (r : NNReal) (i : ZMod 9) (n : ℕ) :
    repeatN (pos r i) (n+1) = pos ((n+1 : ℕ)*r) ((n+1 : ℕ)*i) := by
  induction n with
  | zero => simp [repeatN,plus]
  | succ n ih => rw [repeatN,ih]; simp [plus,add_mul]
theorem ten_ones : repeatN oneN 10 = ten := by
  rw [oneN, many 1 1 9]
  norm_num [ten]
  decide
theorem multiples (k : ℕ) : repeatN W (k+1) = pos 0 ((k+1:ℕ) : ZMod 9) := by
  rw [W,many]
  simp
theorem one_to_nine : ∀ k : Fin 9, digit (((k.val+1:ℕ)) : ZMod 9) = k.val+1 := by decide
theorem nine_live : repeatN W 9 = pos 0 0 ∧ repeatN W 9 ≠ zero := by
  rw [multiples 8]
  constructor
  · rfl
  · exact fun h => N.noConfusion h
theorem loop : repeatN W 10 = W := by rw [multiples 9]; rfl
theorem period (k : ℕ) : repeatN W (k+10) = repeatN W (k+1) := by
  rw [multiples (k+9),multiples k]
  simp only [Nat.cast_add,Nat.cast_one,show ((9:ℕ) : ZMod 9) = 0 by decide,add_zero]
theorem scale : times ten W = W ∧ times tenth W = W ∧ times W W = W := by
  simp [W,ten,tenth,times]
theorem inverse_ten : times tenth ten = oneN := by norm_num [times,tenth,ten,oneN]
theorem exact_tenth (x : N) : times ten x = W ↔ x = W := by
  constructor
  · intro h
    have e := congrArg (times tenth) h
    rw [← assoc_times,inverse_ten,(identities x).2.2,scale.2.1] at e
    exact e
  · rintro rfl; exact scale.1
theorem reversal :
    key (repeatN W 8) < key (repeatN W 9) ∧
    key (plus (repeatN W 9) W) < key (plus (repeatN W 8) W) := by
  change key (repeatN W 8) < key (repeatN W 9) ∧ key (repeatN W 10) < key (repeatN W 9)
  rw [loop,multiples 7,multiples 8]
  constructor <;> apply (Prod.Lex.lt_iff _ _).mpr <;> right <;> exact ⟨rfl,by decide⟩
theorem no_reciprocal (x : N) : times W x ≠ oneN := by
  cases x <;> simp [times,W,oneN]
theorem field_obstruction {F : Type*} [LinearOrderedField F] (x : F)
    (h : 10*x=x) : x=0 := by linarith

theorem no_ninth (x : N) : repeatN x 9 ≠ oneN := by
  cases x with
  | zero =>
    have z : ∀ k, repeatN zero k = zero := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [repeatN,ih]; rfl
    rw [z]; exact fun h => N.noConfusion h
  | pos r i =>
    rw [many r i 8]
    intro h
    have e := (N.pos.inj h).2
    have bad : ∀ j : ZMod 9, (((8+1:ℕ) : ZMod 9) * j) ≠ 1 := by decide
    exact bad i e

theorem every_residue_reached (i : ZMod 9) :
    repeatN W (digit i) = pos 0 i := by
  have h := (digits i).1
  have e : (((digit i : ℕ) : ZMod 9)) = i :=
    (by decide : ∀ j : ZMod 9, ((digit j : ℕ) : ZMod 9) = j) i
  have s : digit i - 1 + 1 = digit i := by omega
  have m := multiples (digit i - 1)
  rwa [s,e] at m

theorem ordinary_fixed (r : NNReal) (i : ZMod 9) (h : 0 < r) :
    times tenth (pos r i) ≠ pos r i := by
  intro e
  have z : (1/10:NNReal)*r = r := (N.pos.inj e).1
  have lo : (1/10:NNReal) < 1 := by
    apply (div_lt_iff (by norm_num : (0:NNReal)<10)).mpr
    norm_num
  exact ne_of_lt (mul_lt_of_lt_one_left h lo) z

theorem fixed_iff (x : N) :
    times tenth x = x ↔ x = zero ∨ ∃ i, x = pos 0 i := by
  cases x with
  | zero => simp [times,tenth]
  | pos r i =>
    constructor
    · intro h
      rcases (show (0:NNReal) ≤ r from zero_le _).lt_or_eq with t|t
      · exact (ordinary_fixed r i t h).elim
      · exact Or.inr ⟨i,by rw [t]⟩
    · rintro (h|⟨j,h⟩)
      · cases h
      · rw [h]
        simp [times,tenth]

theorem no_zero_divisors (a b : N) :
    times a b = zero ↔ a = zero ∨ b = zero := by
  cases a <;> cases b <;> simp [times]

theorem beyond_every_scale (n : ℕ) :
    key W < key (pos ((1/10:NNReal)^n) 1) :=
  tiny _ _ (pow_pos (div_pos zero_lt_one (by norm_num)) n)

theorem arbitrary_cycle {A : Type} [PartialOrder A] (f : A → A) (m : Monotone f)
    (x : ℕ → A) (step : ∀ k, x (k+1) = f (x k)) (up : x 0 ≤ x 1)
    (wrap : x 9 = x 0) : x 0 = x 1 := by
  have h : ∀ k, x k ≤ x (k+1) := by
    intro k
    induction k with
    | zero => exact up
    | succ k ih => exact (step k).trans_le ((m ih).trans_eq (step (k+1)).symm)
  exact le_antisymm up (((monotone_nat_of_le_succ h) (show 1 ≤ 9 by decide)).trans_eq wrap)

end Cycle
#print axioms Cycle.digits
#print axioms Cycle.distinct
#print axioms Cycle.key_inj
#print axioms Cycle.comm_plus
#print axioms Cycle.comm_times
#print axioms Cycle.assoc_plus
#print axioms Cycle.assoc_times
#print axioms Cycle.distribute
#print axioms Cycle.identities
#print axioms Cycle.positive
#print axioms Cycle.least
#print axioms Cycle.tiny
#print axioms Cycle.many
#print axioms Cycle.ten_ones
#print axioms Cycle.multiples
#print axioms Cycle.one_to_nine
#print axioms Cycle.nine_live
#print axioms Cycle.loop
#print axioms Cycle.period
#print axioms Cycle.scale
#print axioms Cycle.inverse_ten
#print axioms Cycle.exact_tenth
#print axioms Cycle.reversal
#print axioms Cycle.no_reciprocal
#print axioms Cycle.field_obstruction
#print axioms Cycle.no_ninth
#print axioms Cycle.every_residue_reached
#print axioms Cycle.ordinary_fixed
#print axioms Cycle.fixed_iff
#print axioms Cycle.no_zero_divisors
#print axioms Cycle.beyond_every_scale
#print axioms Cycle.arbitrary_cycle
