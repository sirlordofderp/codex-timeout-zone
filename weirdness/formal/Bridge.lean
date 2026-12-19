import Weirdness
import Cycle
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

/- Trevor Ponto suggested testing trailing-zero normalization.
   Codex separates this from prefix invariance and addition. -/
noncomputable section
namespace Bridge
variable {A : Type}

-- Raw finite value. For long fractional words m is the numerator at depth n.
def raw (m n : ℕ) : ℝ := m * ((1:ℝ)/10)^n

theorem trailing (m n : ℕ) : raw (10*m) (n+1) = raw m n := by
  simp only [raw,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
  ring

theorem same_depth (n : ℕ) : raw 1 n < raw 10 n := by
  simp [raw]

theorem no_prefix_real (n : ℕ) : raw 1 (n+1) < raw 1 n := by
  have h := same_depth (n+1)
  exact h.trans_eq
    (show raw 10 (n+1) = raw 1 n from trailing 1 n)

-- V m n reads the full stream k ↦ m / 10^(k+n), not an isolated finite number.
def AppendZero (V : ℕ → ℕ → A) := ∀ m n, V (10*m) (n+1) = V m n
def PrependZero (V : ℕ → ℕ → A) := ∀ m n, V m (n+1) = V m n
def Compatible (V : ℕ → ℕ → A) :=
  ∀ i j k, V i 0 = V j 0 → V (i+k) 0 = V (j+k) 0
def Separates (V : ℕ → ℕ → A) :=
  ∀ i j, i ≤ 9 → j ≤ 9 → V i 0 = V j 0 → i = j

theorem bridge (V : ℕ → ℕ → A) (a : AppendZero V) (p : PrependZero V)
    (m n : ℕ) : V (10*m) n = V m n :=
  (p (10*m) n).symm.trans (a m n)

theorem minimal_bridge (V : ℕ → ℕ → A) (a : AppendZero V)
    (p : V 10 1 = V 10 0) : V 1 0 = V 10 0 := (a 1 0).symm.trans p

theorem drop_offset (V : ℕ → ℕ → A) (p : PrependZero V) (m n : ℕ) :
    V m n = V m 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (p m n).trans ih

def code (m _n : ℕ) := Weirdness.W 9 m
theorem model : AppendZero code ∧ PrependZero code ∧ Compatible code ∧ Separates code := by
  refine ⟨fun m _ => Weirdness.step 9 m,fun _ _ => rfl,?_,?_⟩
  · exact fun i j k h => Weirdness.translate 9 i j k h
  · intro i j hi hj e
    exact (Weirdness.canonical 9 i hi).symm.trans (e.trans (Weirdness.canonical 9 j hj))

theorem bound (m n : ℕ) : code m n ≤ 9 := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact (Weirdness.bound 9 m (by decide)).2

theorem forced (V : ℕ → ℕ → A) (a : AppendZero V) (p : PrependZero V)
    (h : Compatible V) (m n : ℕ) : V m n = V (code m n) 0 :=
  (drop_offset V p m n).trans
    (Weirdness.factor (fun i => V i 0) 9 (minimal_bridge V a (p 10 0)) h m)

theorem iff_code (V : ℕ → ℕ → A) (a : AppendZero V) (p : PrependZero V)
    (h : Compatible V) (s : Separates V) (m n i j : ℕ) :
    V m n = V i j ↔ code m n = code i j := by
  rw [forced V a p h m n,forced V a p h i j]
  exact ⟨s _ _ (bound _ _) (bound _ _),fun e => congrArg (fun t => V t 0) e⟩

theorem no_carry_by_zeros_alone : ∃ V : ℕ → ℕ → ℕ, AppendZero V ∧
    PrependZero V ∧ V 1 0 ≠ V 19 0 := by
  let V : ℕ → ℕ → ℕ := fun m _ => if 19 ∣ m then 1 else 0
  refine ⟨V,?_,fun _ _ => rfl,by change (if 19 ∣ (1:ℕ) then (1:ℕ) else 0) ≠ (if 19 ∣ (19:ℕ) then (1:ℕ) else 0); decide⟩
  intro m n
  have e : 19 ∣ 10*m ↔ 19 ∣ m := by omega
  simp [V,e]

open Cycle
def count (m _n : ℕ) := repeatN W m

theorem count_add (m k : ℕ) :
    repeatN W (m+k) = plus (repeatN W m) (repeatN W k) := by
  induction k with
  | zero => rw [Nat.add_zero,repeatN,comm_plus,(identities _).1]
  | succ k ih => rw [Nat.add_succ,repeatN,ih,repeatN,assoc_plus]

theorem count_compatible : Compatible count := by
  intro i j k h
  unfold count at *
  rw [count_add,count_add,h]

theorem count_normal (m : ℕ) : count m 0 = count (code m 0) 0 :=
  Weirdness.factor (fun i => count i 0) 9 (by
    change repeatN W 1 = repeatN W 10
    rw [loop]; rfl) count_compatible m

theorem count_model : AppendZero count ∧ PrependZero count ∧ Compatible count := by
  refine ⟨?_,fun _ _ => rfl,count_compatible⟩
  intro m _n
  change count (10*m) 0 = count m 0
  rw [count_normal (10*m),count_normal m]
  exact congrArg (fun t => count t 0) (Weirdness.step 9 m)

theorem one_digit_suffices (V : ℕ → ℕ → A) (combine : A → A → A)
    (zero : V 0 1 = V 0 0) (one : V 1 1 = V 1 0)
    (add : ∀ i n, V (i+1) n = combine (V i n) (V 1 n))
    (app : AppendZero V) : V 1 0 = V 10 0 := by
  have p : ∀ i, V i 1 = V i 0 := by
    intro i
    induction i with
    | zero => exact zero
    | succ i ih => exact (add i 1).trans ((congrArg₂ combine ih one).trans (add i 0).symm)
  exact minimal_bridge V app (p 10)


theorem count_separates : Separates count := by
  have recover : ∀ n : ℕ, n ≤ 9 → (ofLex (key (count n 0))).2 = n := by
    intro n hn
    cases n with
    | zero => rfl
    | succ k =>
      unfold count
      rw [multiples k]
      exact one_to_nine ⟨k,by omega⟩
  intro i j hi hj e
  exact (recover i hi).symm.trans
    ((congrArg (fun a => (ofLex (key a)).2) e).trans (recover j hj))

theorem arithmetic_iff (m n i j : ℕ) :
    count m n = count i j ↔ code m n = code i j :=
  iff_code count count_model.1 count_model.2.1 count_compatible count_separates m n i j

end Bridge
#print axioms Bridge.trailing
#print axioms Bridge.same_depth
#print axioms Bridge.no_prefix_real
#print axioms Bridge.bridge
#print axioms Bridge.minimal_bridge
#print axioms Bridge.drop_offset
#print axioms Bridge.model
#print axioms Bridge.bound
#print axioms Bridge.forced
#print axioms Bridge.iff_code
#print axioms Bridge.no_carry_by_zeros_alone
#print axioms Bridge.count_add
#print axioms Bridge.count_compatible
#print axioms Bridge.count_normal
#print axioms Bridge.count_model
#print axioms Bridge.one_digit_suffices
#print axioms Bridge.count_separates
#print axioms Bridge.arithmetic_iff
