import Literal
import Cycle
import Mathlib.Data.Sum.Order

/- A two-ended decimal order. Authorship and assumptions in README. -/
noncomputable section
namespace Gap
open Literal
abbrev P := ℕ ⊕ₗ ℕᵒᵈ
def L (n : ℕ) : P := toLex (Sum.inl n)
def R (n : ℕ) : P := toLex (Sum.inr (OrderDual.toDual n))
def tape : Word P := UnitAt (R 0)

theorem sides (i : P) : (∃ n, i = L n) ∨ ∃ n, i = R n := by
  obtain ⟨a|b,e⟩ := toLex.surjective i
  · exact Or.inl ⟨a,e.symm⟩
  · exact Or.inr ⟨OrderDual.ofDual b,e.symm⟩

theorem across (i j : ℕ) : L i < R j := Sum.Lex.inl_lt_inr _ _
theorem onward (i : ℕ) : L i < L (i+1) := Sum.Lex.inl_lt_inl_iff.mpr (Nat.lt_succ_self _)
theorem earlier (i : ℕ) : R (i+1) < R i := Sum.Lex.inr_lt_inr_iff.mpr (Nat.lt_succ_self i)
theorem last (i : P) : i ≤ R 0 := by
  rcases sides i with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact (across n 0).le
  · exact Sum.Lex.inr_le_inr_iff.mpr (Nat.zero_le n)

theorem first : IsFirst tape := first_at_last _ last

theorem digits_left (i : ℕ) : tape (L i) = 0 := by
  simp [tape,UnitAt,ne_of_lt (across i 0)]
theorem digits_right (i : ℕ) : tape (R (i+1)) = 0 := by
  have e : R (i+1) < R 0 := Sum.Lex.inr_lt_inr_iff.mpr (Nat.zero_lt_succ i)
  simp [tape,UnitAt,ne_of_lt e]
theorem digit_last : tape (R 0) = 1 := by simp [tape,UnitAt]

theorem no_supremum (p : P) (upper : ∀ n, L n ≤ p) :
    ∃ q, q < p ∧ ∀ n, L n ≤ q := by
  rcases sides p with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact (not_lt_of_ge (upper (n+1)) (onward n)).elim
  · exact ⟨R (n+1),earlier n,fun k => (across k _).le⟩

-- At each stage every position below the current head has previously
-- been reached or passed. No time bound or deterministic update is assumed.
def NoJump {T : Type*} (r : T → T → Prop) (h : T → P) :=
  ∀ t i, i < h t → ∃ s, r s t ∧ i ≤ h s

theorem never_right {T : Type*} {r : T → T → Prop} (wf : WellFounded r)
    {h : T → P} (law : NoJump r h) (t : T) : ∃ n, h t = L n := by
  induction t using wf.induction with
  | h t ih =>
    rcases sides (h t) with x|⟨n,e⟩
    · exact x
    · obtain ⟨s,st,ge⟩ := law t (R (n+1)) ((earlier n).trans_eq e.symm)
      obtain ⟨k,u⟩ := ih s st
      rw [u] at ge
      exact (not_lt_of_ge ge (across _ _)).elim

theorem never_reads_one {T : Type*} {r : T → T → Prop} (wf : WellFounded r)
    {h : T → P} (law : NoJump r h) (t : T) : tape (h t) = 0 := by
  obtain ⟨n,e⟩ := never_right wf law t
  rw [e,digits_left]

theorem ordinary_scan : NoJump (fun m n : ℕ => m < n) L := by
  intro t i lt
  rcases sides i with ⟨n,rfl⟩|⟨n,rfl⟩
  · exact ⟨n,Sum.Lex.inl_lt_inl_iff.mp lt,le_rfl⟩
  · exact (not_lt_of_ge (across t n).le lt).elim

def insert (x : Word P) (i : P) : Digit :=
  match ofLex i with
  | Sum.inl 0 => 0
  | Sum.inl (n+1) => x (L n)
  | Sum.inr k => x (R (OrderDual.ofDual k))

theorem fixed (x : Word P) : insert x = x ↔ ∀ n, x (L n) = 0 := by
  constructor
  · intro h n
    induction n with
    | zero => exact (congrFun h (L 0)).symm
    | succ n ih => exact (congrFun h (L (n+1))).symm.trans ih
  · intro h
    funext i
    rcases sides i with ⟨n,rfl⟩|⟨n,rfl⟩
    · cases n with
      | zero => exact (h 0).symm
      | succ n => exact (h n).trans (h (n+1)).symm
    · rfl

theorem false_descent : insert tape = tape := (fixed tape).mpr digits_left

-- Only single-terminal words below are canonical encodings of the cycle.
def spelling (d : Digit) : Word P := fun i => if i = R 0 then d else 0
def readLast (x : Word P) := Cycle.repeatN Cycle.W (x (R 0)).val

theorem decoded : readLast tape = Cycle.W := by rw [readLast,digit_last]; rfl

theorem no_alias (a b : Digit) (e : readLast (spelling a) = readLast (spelling b)) :
    a = b := by
  have h : ∀ i j : Fin 10,
      Cycle.repeatN Cycle.W i.val = Cycle.repeatN Cycle.W j.val → i = j := by
    intro i j
    cases i with
    | mk i hi =>
      cases j with
      | mk j hj =>
        cases i with
        | zero =>
          cases j with
          | zero => exact fun _ => rfl
          | succ j =>
            change Cycle.N.zero = Cycle.repeatN Cycle.W (j+1) → _
            rw [Cycle.multiples]
            intro bad
            cases bad
        | succ i =>
          cases j with
          | zero =>
            change Cycle.repeatN Cycle.W (i+1) = Cycle.N.zero → _
            rw [Cycle.multiples]
            intro bad
            cases bad
          | succ j =>
            intro eq
            change Cycle.repeatN Cycle.W (i+1) = Cycle.repeatN Cycle.W (j+1) at eq
            rw [Cycle.multiples,Cycle.multiples] at eq
            have q := congrArg Cycle.digit (Cycle.N.pos.inj eq).2
            have a1 := Cycle.one_to_nine ⟨i,by omega⟩
            have a2 := Cycle.one_to_nine ⟨j,by omega⟩
            apply Fin.ext
            change i+1 = j+1
            exact a1.symm.trans (q.trans a2)
  apply h
  simpa only [readLast,spelling,if_pos rfl] using e

theorem spelling_identity (d : Digit) :
    readLast (spelling d) = Cycle.W ↔ spelling d = tape := by
  constructor
  · intro h
    have e : d = 1 := no_alias d 1 (h.trans decoded.symm)
    rw [e]
    rfl
  · intro h
    rw [h,decoded]

theorem every_fixed (x : Cycle.N) (h : Cycle.times Cycle.tenth x = x) :
    ∃! d : Digit, readLast (spelling d) = x := by
  have e : ∃ d : Digit, readLast (spelling d) = x := by
    rcases (Cycle.fixed_iff x).mp h with eq | ⟨i,eq⟩
    · exact ⟨0,by rw [eq]; exact (show readLast (spelling 0) = Cycle.N.zero by
        simp [readLast,spelling,Cycle.repeatN])⟩
    · refine ⟨⟨Cycle.digit i,by have := (Cycle.digits i).2; omega⟩,?_⟩
      rw [eq]
      simpa only [readLast,spelling,if_pos rfl] using Cycle.every_residue_reached i
  obtain ⟨d,hd⟩ := e
  exact ⟨d,hd,fun k hk => no_alias _ _ (hk.trans hd.symm)⟩

theorem word_collision : UnitAt (R 1) ≠ tape ∧ Cycle.repeatN Cycle.W 10 = Cycle.W := by
  refine ⟨?_,Cycle.loop⟩
  intro eq
  have e := congrFun eq (R 1)
  rw [show tape (R 1) = 0 from digits_right 0] at e
  simp [UnitAt] at e

end Gap
#print axioms Gap.sides
#print axioms Gap.across
#print axioms Gap.onward
#print axioms Gap.earlier
#print axioms Gap.last
#print axioms Gap.first
#print axioms Gap.digits_left
#print axioms Gap.digits_right
#print axioms Gap.digit_last
#print axioms Gap.no_supremum
#print axioms Gap.never_right
#print axioms Gap.never_reads_one
#print axioms Gap.ordinary_scan
#print axioms Gap.fixed
#print axioms Gap.false_descent
#print axioms Gap.decoded
#print axioms Gap.no_alias
#print axioms Gap.spelling_identity
#print axioms Gap.every_fixed
#print axioms Gap.word_collision
