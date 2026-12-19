import TerminalProof
import Mathlib.Algebra.Order.Group.Prod
import Mathlib.Tactic.Ring

/- Trevor Ponto's terminal decimal question. Codex audit.
   All digit claims use literal order of strings, with no numeric identification. -/
open Filter Topology
noncomputable section
namespace Literal

abbrev Digit := Fin 10
abbrev Word (I : Type) := I → Digit
variable {I : Type} [LinearOrder I]

def Before (x y : Word I) : Prop :=
  ∃ i, x i < y i ∧ ∀ j, j < i → x j = y j

def UnitAt (i : I) : Word I := fun j => if j = i then 1 else 0
def IsFirst (x : Word I) : Prop :=
  Before 0 x ∧ ∀ y, Before 0 y → y = x ∨ Before x y

theorem asymmetric {x y : Word I} (h : Before x y) (k : Before y x) : False := by
  obtain ⟨i,u,p⟩ := h
  obtain ⟨j,v,q⟩ := k
  rcases lt_trichotomy i j with t|t|t
  · exact (ne_of_lt u) (q i t).symm
  · subst j
    exact (not_lt_of_ge u.le) v
  · exact (ne_of_lt v) (p j t).symm

theorem unit_positive (i : I) : Before 0 (UnitAt i) := by
  refine ⟨i,?_,?_⟩
  · simp [UnitAt]
  · intro j h
    simp [UnitAt,ne_of_lt h]

theorem first_at_last (i : I) (last : ∀ j, j ≤ i) : IsFirst (UnitAt i) := by
  refine ⟨unit_positive i,?_⟩
  rintro y ⟨j,h,p⟩
  change (0 : Digit) < y j at h
  rcases (last j).lt_or_eq with t|t
  · right
    refine ⟨j,?_,?_⟩
    · simpa [UnitAt,ne_of_lt t] using h
    · intro k hk
      rw [← p k hk]
      simp [UnitAt,ne_of_lt (lt_trans hk t)]
  · subst j
    have q : ∀ k, k < i → UnitAt i k = y k := by
      intro k hk
      rw [← p k hk]
      simp [UnitAt,ne_of_lt hk]
    by_cases e : y i = 1
    · left
      funext k
      rcases (last k).lt_or_eq with hk|hk
      · exact (q k hk).symm
      · subst k
        simpa [UnitAt] using e
    · right
      refine ⟨i,?_,q⟩
      have f : (1 : Digit) < y i := (by decide : ∀ u : Digit, 0 < u → u ≠ 1 → 1 < u) (y i) h e
      simpa [UnitAt] using f

theorem characterization (x : Word I) :
    IsFirst x ↔ ∃ i, (∀ j, j ≤ i) ∧ x = UnitAt i := by
  constructor
  · rintro ⟨⟨i,h,p⟩,l⟩
    have top : ∀ j, j ≤ i := by
      intro j
      by_contra e
      have t := lt_of_not_ge e
      have b : Before (UnitAt j) x := by
        refine ⟨i,?_,?_⟩
        · simpa [UnitAt,ne_of_lt t] using h
        · intro k hk
          rw [← p k hk]
          simp [UnitAt,ne_of_lt (lt_trans hk t)]
      rcases l _ (unit_positive j) with z|z
      · rw [z] at b
        exact asymmetric b b
      · exact asymmetric b z
    refine ⟨i,top,?_⟩
    rcases (first_at_last i top).2 x ⟨i,h,p⟩ with z|z
    · exact z
    rcases l _ (unit_positive i) with e|e
    · exact e.symm
    · exact (asymmetric z e).elim
  · rintro ⟨i,h,rfl⟩
    exact first_at_last i h

theorem no_nat_last (x : Word ℕ) : ¬ IsFirst x := by
  intro h
  obtain ⟨i,t,_⟩ := (characterization x).mp h
  exact Nat.not_succ_le_self i (t (i+1))

abbrev Places := WithTop ℕ
def W : Word Places := UnitAt ⊤

theorem exact_word (x : Word Places) :
    IsFirst x ↔ (∀ n : ℕ, x (n : Places) = 0) ∧ x ⊤ = 1 := by
  rw [characterization]
  constructor
  · rintro ⟨i,t,rfl⟩
    have e : i = ⊤ := le_antisymm le_top (t ⊤)
    subst i
    simp [UnitAt]
  · rintro ⟨z,h⟩
    refine ⟨⊤,fun _ => le_top,?_⟩
    funext i
    cases i using WithTop.recTopCoe with
    | top => simpa [UnitAt] using h
    | coe n => simpa [UnitAt] using z n

theorem W_first : IsFirst W := first_at_last ⊤ (fun _ => le_top)

def insertZero (x : Word Places) : Word Places :=
  WithTop.recTopCoe (C := fun _ => Digit) (x ⊤)
    (fun n => match n with | 0 => 0 | k+1 => x (k : Places))

theorem fixed_iff (x : Word Places) :
    insertZero x = x ↔ ∀ n : ℕ, x (n : Places) = 0 := by
  constructor
  · intro e n
    induction n with
    | zero => exact (congrFun e ((0:ℕ) : Places)).symm
    | succ n ih => exact (congrFun e ((n+1:ℕ) : Places)).symm.trans ih
  · intro h
    funext i
    cases i using WithTop.recTopCoe with
    | top => rfl
    | coe n =>
      cases n with
      | zero => exact (h 0).symm
      | succ n => exact (h n).trans (h (n+1)).symm

theorem fixed : insertZero W = W := (fixed_iff W).mpr ((exact_word W).mp W_first).1

-- Pointwise finite sequences, and their old semantic values.
open Won

theorem collapse (k : ℝ) (h : 0 < k) :
    value (fun n => k * dec n) = value dec := (eval (scale k h)).trans (eval decimal).symm

theorem no_decoder (D : ℝ × Prop → Digit)
    (one : D (value dec) = 1)
    (two : D (value (fun n => 2 * dec n)) = 2) : False := by
  rw [collapse 2 (by norm_num),one] at two
  exact (by decide : (1:Digit) ≠ 2) two

theorem alternating :
    value (weave dec (fun n => 2 * dec n)) = value dec :=
  (eval (merge decimal (scale 2 (by norm_num)))).trans (eval decimal).symm

theorem real_zero (x : ℝ) (nn : 0 ≤ x) (h : ∀ n, x ≤ dec n) : x = 0 :=
  le_antisymm (ge_of_tendsto decimal.lim (eventually_of_forall h)) nn

-- This obstruction uses only the order. No stream assumptions.
theorem tail_collision {A : Type} [PartialOrder A] (d : ℕ → A) (w t : A)
    (infimum : ∀ x, (∀ n, x ≤ d n) → x ≤ w)
    (tiny : ∀ n, t ≤ d n) (distinct : w < t) : False :=
  (not_le_of_gt distinct) (infimum t tiny)

theorem not_infimum :
    ¬ (∀ x : Word Places, (∀ n : ℕ, Before x (UnitAt (n : Places))) →
      x = W ∨ Before x W) := by
  intro glb
  let t : Word Places := fun i => if i = ⊤ then 2 else 0
  have h : Before W t := by
    refine ⟨⊤,?_,?_⟩
    · simp [W,UnitAt,t]
    · intro j hj
      simp [W,UnitAt,t,ne_of_lt hj]
  have ht : ∀ n : ℕ, Before t (UnitAt (n : Places)) := by
    intro n
    refine ⟨(n : Places),?_,?_⟩
    · simp [UnitAt,t]
    · intro j hj
      simp [UnitAt,t,ne_of_lt hj,ne_of_lt (lt_trans hj (WithTop.coe_lt_top n))]
  rcases glb t ht with e|e
  · rw [e] at h
    exact asymmetric h h
  · exact asymmetric h e

def tail (d : Digit) : Word Places := fun i => if i = ⊤ then d else 0

theorem head_zero (d : Digit) (n : ℕ) : tail d (n : Places) = 0 := by simp [tail]

theorem tail_order (d e : Digit) : Before (tail d) (tail e) ↔ d < e := by
  constructor
  · rintro ⟨i,h,_⟩
    cases i using WithTop.recTopCoe with
    | top => simpa [tail] using h
    | coe n => simp [head_zero] at h
  · intro h
    refine ⟨⊤,?_,?_⟩
    · simpa [tail] using h
    · intro j hj
      simp [tail,ne_of_lt hj]

theorem smaller_than_finite (d : Digit) (n : ℕ) :
    Before (tail d) (UnitAt (n : Places)) := by
  refine ⟨(n : Places),?_,?_⟩
  · rw [head_zero]
    simp [UnitAt]
  · intro j hj
    simp [UnitAt,tail,ne_of_lt hj,ne_of_lt (lt_trans hj (WithTop.coe_lt_top n))]

theorem all_lower (x : Word Places) :
    (∀ n : ℕ, x = UnitAt (n : Places) ∨ Before x (UnitAt (n : Places))) ↔
    x = tail (x ⊤) := by
  constructor
  · intro h
    funext i
    cases i using WithTop.recTopCoe with
    | top => simp [tail]
    | coe n =>
      change x (n : Places) = tail (x ⊤) (n : Places)
      rw [head_zero (x ⊤) n]
      have e : (n : Places) < ((n+1 : ℕ) : Places) :=
        WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
      rcases h (n+1) with t | ⟨j,q,p⟩
      · rw [t]
        simp only [UnitAt,if_neg (ne_of_lt e)]
      · have k : j = ((n+1:ℕ) : Places) := by
          by_contra k
          have : x j < 0 := by simpa only [UnitAt,if_neg k] using q
          exact (by decide : ∀ a : Digit, ¬ a < 0) _ this
        subst j
        rw [p _ e]
        simp only [UnitAt,if_neg (ne_of_lt e)]
  · intro h n
    exact Or.inr (h.symm ▸ smaller_than_finite (x ⊤) n)

theorem nine_glb :
    (∀ n : ℕ, Before (tail 9) (UnitAt (n : Places))) ∧
    (∀ x : Word Places, (∀ n : ℕ, x = UnitAt (n : Places) ∨ Before x (UnitAt (n : Places))) →
      x = tail 9 ∨ Before x (tail 9)) := by
  refine ⟨smaller_than_finite 9,?_⟩
  intro x h
  have hx := (all_lower x).mp h
  have k : x ⊤ ≤ 9 := (by decide : ∀ d : Digit, d ≤ 9) _
  rcases k.lt_or_eq with t|t
  · right
    exact Eq.mp (congrArg (fun a => Before a (tail 9)) hx.symm) ((tail_order _ _).mpr t)
  · left
    exact hx.trans (congrArg tail t)

theorem terminal_not_forced_by_shift (d : Digit) : insertZero (tail d) = tail d :=
  (fixed_iff _).mpr (head_zero d)

-- A finite spelling with n zeros followed by a digit, padded on the right
-- for comparisons. Index 0 is the first fractional position.
def finite (d : Digit) (n i : ℕ) : Digit := if n = i then d else 0

def represents (d : Digit) (x : Word Places) : Prop :=
  (∀ i : ℕ, ∀ᶠ n : ℕ in atTop, finite d n i = x (i : Places)) ∧
  (∀ᶠ n : ℕ in atTop, finite d n n = x ⊤)

theorem left_and_final (d : Digit) (x : Word Places) :
    represents d x ↔ x = tail d := by
  constructor
  · rintro ⟨h,k⟩
    funext i
    cases i using WithTop.recTopCoe with
    | top =>
      obtain ⟨n,hn⟩ := k.exists
      simpa [finite,tail] using hn.symm
    | coe j =>
      obtain ⟨n,hn,gn⟩ := ((h j).and (eventually_gt_atTop j)).exists
      simpa [finite,tail,ne_of_gt gn] using hn.symm
  · rintro rfl
    constructor
    · intro i
      filter_upwards [eventually_gt_atTop i] with n h
      simp [finite,tail,ne_of_gt h]
    · exact eventually_of_forall (fun n => by simp [finite,tail])

theorem literal_target (x : Word Places) :
    represents 1 x ↔ IsFirst x := by
  rw [left_and_final]
  constructor
  · rintro rfl
    exact W_first
  · intro h
    obtain ⟨i,t,e⟩ := (characterization x).mp h
    have k : i = ⊤ := le_antisymm le_top (t ⊤)
    subst i
    exact e

theorem ordinary_tenth_collision {A : Type} [PartialOrder A]
    (u : ℕ → A) (mono : Monotone u) (shift_as_tenth : u 10 = u 1)
    (distinguishes : u 1 ≠ u 2) : False := by
  apply distinguishes
  exact le_antisymm (mono (by decide)) ((mono (show 2 ≤ 10 by decide)).trans_eq shift_as_tenth)

-- A valuation in a genuine ordered additive group. Ordinary real decimal
-- expansions with duplicate spellings need not be lexicographically ordered.
abbrev Scalar := ℝ ×ₗ ℤ
def epsilon : Scalar := toLex (0,1)
def embed (r : ℝ) : Scalar := toLex (r,0)

def term (x : Word Places) (n : ℕ) : ℝ :=
  ((x (n : Places)).val : ℝ) * dec (n+1)
def head (x : Word Places) := ∑' n, term x n
def number (x : Word Places) : Scalar := toLex (head x, ((x ⊤).val : ℤ))

theorem term_nonneg (x : Word Places) (n : ℕ) : 0 ≤ term x n :=
  mul_nonneg (Nat.cast_nonneg _) (strict n).1.le

theorem converges (x : Word Places) : Summable (term x) := by
  have q : Summable dec := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  apply Summable.of_nonneg_of_le (term_nonneg x) _ (q.mul_left 10)
  intro n
  change _ ≤ 10 * dec n
  exact mul_le_mul (by exact_mod_cast (x (n : Places)).isLt.le) (strict n).2.le
    (strict n).1.le (by norm_num)

theorem head_zero_iff (x : Word Places) :
    head x = 0 ↔ ∀ n : ℕ, x (n : Places) = 0 := by
  constructor
  · intro h n
    have e : term x n ≤ head x := le_tsum (converges x) n (fun j _ => term_nonneg x j)
    rw [h] at e
    have u := le_antisymm e (term_nonneg x n)
    have z := (mul_eq_zero.mp u).resolve_right (ne_of_gt (strict n).1)
    exact Fin.ext (Nat.cast_eq_zero.mp z)
  · intro h
    unfold head term
    simp only [h]
    simp

theorem scalar_iff (x : Word Places) : number x = epsilon ↔ IsFirst x := by
  rw [exact_word]
  change toLex (head x, ((x ⊤).val : ℤ)) = toLex ((0:ℝ),(1:ℤ)) ↔ _
  rw [toLex.injective.eq_iff,Prod.mk.injEq,head_zero_iff]
  have d : ∀ k : Digit, ((k.val : ℤ) = 1 ↔ k = 1) := by decide
  rw [d]

theorem scalar_positive : (0 : Scalar) < epsilon :=
  (Prod.Lex.lt_iff ((0:ℝ),(0:ℤ)) ((0:ℝ),(1:ℤ))).mpr (Or.inr ⟨rfl,by decide⟩)

theorem scalar_least (z : Scalar) (hz : 0 < z) : epsilon ≤ z := by
  obtain ⟨⟨a,k⟩,rfl⟩ := toLex.surjective z
  have h : (0:ℝ) < a ∨ (0:ℝ) = a ∧ (0:ℤ) < k :=
    (Prod.Lex.lt_iff ((0:ℝ),(0:ℤ)) (a,k)).mp hz
  apply (Prod.Lex.le_iff ((0:ℝ),(1:ℤ)) (a,k)).mpr
  rcases h with h|⟨e,t⟩
  · exact Or.inl h
  · exact Or.inr ⟨e,t⟩

theorem below_real (r : ℝ) (hr : 0 < r) : epsilon < embed r :=
  (Prod.Lex.lt_iff ((0:ℝ),(1:ℤ)) (r,(0:ℤ))).mpr (Or.inl hr)

theorem two_distinct : epsilon < epsilon + epsilon := by
  simpa using (add_lt_add_left scalar_positive epsilon)

theorem no_half (z : Scalar) : z + z ≠ epsilon := by
  obtain ⟨⟨a,k⟩,rfl⟩ := toLex.surjective z
  intro h
  have e : k+k = 1 := congrArg (fun t : Scalar => (ofLex t).2) h
  omega

theorem number_no_inf (a : Scalar)
    (h : ∀ n, a ≤ embed (dec n)) :
    ∃ b : Scalar, a < b ∧ ∀ n, b ≤ embed (dec n) := by
  refine ⟨a + epsilon,by simpa using add_lt_add_left scalar_positive a,?_⟩
  intro n
  have p := below_real (dec (n+1)) (strict n).1
  apply (add_le_add (h (n+1)) p.le).trans
  change toLex (dec (n+1) + dec (n+1), (0:ℤ) + 0) ≤ toLex (dec n, (0:ℤ))
  apply (Prod.Lex.le_iff _ _).mpr
  left
  change dec (n+1) + dec (n+1) < dec n
  have t : 0 < dec n := (strict n).1.trans (strict n).2
  unfold dec at *
  rw [pow_succ]
  linarith

def move (z : Scalar) : Scalar := toLex ((ofLex z).1 / 10, (ofLex z).2)

theorem insert_value (x : Word Places) : number (insertZero x) = move (number x) := by
  have hz : term (insertZero x) 0 = 0 := by
    change ((0 : ℕ) : ℝ) * dec 1 = 0
    norm_num
  have he : (fun i => term (insertZero x) (i+1)) = (fun i => term x i * (1/10)) := by
    funext i
    change ((x (i : Places)).val : ℝ) * dec (i+1+1) = term x i * (1/10)
    unfold term dec
    rw [pow_succ _ (i+1),mul_assoc]
  have h : head (insertZero x) = head x / 10 := by
    unfold head
    rw [tsum_eq_zero_add (converges (insertZero x)),hz,zero_add,he,tsum_mul_right]
    ring
  change toLex (head (insertZero x), ((x ⊤).val : ℤ)) =
    toLex (head x / 10, ((x ⊤).val : ℤ))
  rw [h]

theorem shift_number : move epsilon = epsilon := by
  have h := (scalar_iff W).mpr W_first
  rw [← h, ← insert_value, fixed]

theorem move_add (a b : Scalar) : move (a + b) = move a + move b := by
  apply ofLex.injective
  apply Prod.ext
  · change ((ofLex a).1 + (ofLex b).1) / 10 = (ofLex a).1 / 10 + (ofLex b).1 / 10
    exact add_div _ _ _
  · rfl

theorem shift_ordinary (r : ℝ) : move (embed r) = embed (r/10) := rfl

theorem full_characterization (x : Word Places) :
    represents 1 x ↔ number x = epsilon := by rw [literal_target,scalar_iff]


theorem no_unital_product (mul : Scalar → Scalar → Scalar)
    (one : mul (embed 1) epsilon = epsilon)
    (dist : ∀ a b, mul (a + b) epsilon = mul a epsilon + mul b epsilon) : False := by
  let h := embed (1/2)
  have e : h + h = embed 1 := by
    change toLex (((1:ℝ)/2 + 1/2), ((0:ℤ) + 0)) = toLex ((1:ℝ),(0:ℤ))
    norm_num
  exact no_half (mul h epsilon) ((dist h h).symm.trans
    ((congrArg (fun t => mul t epsilon) e).trans one))

theorem no_tenth (z : Scalar) : (10:ℕ) • z ≠ epsilon := by
  intro h
  apply no_half ((5:ℕ) • z)
  rw [← add_smul]
  exact h

theorem no_last_digit_nat (x : Word ℕ) (h : ∀ i, x i = 0) : x = 0 := funext h

theorem terminal_value (d : Digit) :
    number (tail d) = toLex ((0:ℝ),(d.val : ℤ)) := by
  unfold number
  rw [(head_zero_iff (tail d)).mpr (head_zero d)]
  simp [tail]

theorem no_alias (d e : Digit) (h : number (tail d) = number (tail e)) : d = e := by
  rw [terminal_value,terminal_value] at h
  exact Fin.ext (Int.ofNat_inj.mp (congrArg (fun z : Scalar => (ofLex z).2) h))

theorem unique_representative (x : Word Places) : number x = epsilon ↔ x = W := by
  rw [← full_characterization,left_and_final]
  rfl

end Literal
#print axioms Literal.asymmetric
#print axioms Literal.unit_positive
#print axioms Literal.first_at_last
#print axioms Literal.characterization
#print axioms Literal.no_nat_last
#print axioms Literal.exact_word
#print axioms Literal.W_first
#print axioms Literal.fixed_iff
#print axioms Literal.fixed
#print axioms Literal.collapse
#print axioms Literal.no_decoder
#print axioms Literal.alternating
#print axioms Literal.real_zero
#print axioms Literal.tail_collision
#print axioms Literal.not_infimum
#print axioms Literal.head_zero
#print axioms Literal.tail_order
#print axioms Literal.smaller_than_finite
#print axioms Literal.all_lower
#print axioms Literal.nine_glb
#print axioms Literal.terminal_not_forced_by_shift
#print axioms Literal.left_and_final
#print axioms Literal.literal_target
#print axioms Literal.ordinary_tenth_collision
#print axioms Literal.term_nonneg
#print axioms Literal.converges
#print axioms Literal.head_zero_iff
#print axioms Literal.scalar_iff
#print axioms Literal.scalar_positive
#print axioms Literal.scalar_least
#print axioms Literal.below_real
#print axioms Literal.two_distinct
#print axioms Literal.no_half
#print axioms Literal.number_no_inf
#print axioms Literal.insert_value
#print axioms Literal.shift_number
#print axioms Literal.move_add
#print axioms Literal.shift_ordinary
#print axioms Literal.full_characterization
#print axioms Literal.no_unital_product
#print axioms Literal.no_tenth
#print axioms Literal.no_last_digit_nat
#print axioms Literal.terminal_value
#print axioms Literal.no_alias
#print axioms Literal.unique_representative
