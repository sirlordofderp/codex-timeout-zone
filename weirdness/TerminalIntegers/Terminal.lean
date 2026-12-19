import Init

/- Trevor Ponto's requirements. Codex, terminal integer model.
   A stands for the ordinary part. No assumption of a multiplication on pairs. -/
namespace Terminal
variable {A : Type}
abbrev T (A : Type) := A × Int
def digit (z : A) (n : Int) : T A := (z,n)
def below (lt : A → A → Prop) (x y : T A) : Prop :=
  lt x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)
def shift (f : A → A) (x : T A) : T A := (f x.1,x.2)
def total (add : A → A → A) (x y : T A) : T A := (add x.1 y.1,x.2+y.2)

theorem least (lt : A → A → Prop) (z : A) (x : T A)
    (h : below lt (digit z 0) x) :
    digit z 1 = x ∨ below lt (digit z 1) x := by
  rcases x with ⟨a,n⟩
  simp only [below,digit] at *
  rcases h with h|⟨h,k⟩
  · exact Or.inr (Or.inl h)
  · subst a
    by_cases e : n = 1
    · subst n; exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl,by omega⟩)

theorem smaller (lt : A → A → Prop) (z r : A) (h : lt z r) (n : Int) :
    below lt (digit z n) (r,0) := Or.inl h

theorem distinct (z : A) (m n : Int) (h : m ≠ n) :
    digit z m ≠ digit z n := fun e => h (congrArg Prod.snd e)

theorem fixed (z : A) (f : A → A) (h : f z = z) (n : Int) :
    shift f (digit z n) = digit z n := by simp [shift,digit,h]

theorem add_shift (add : A → A → A) (f : A → A)
    (h : ∀ a b, f (add a b) = add (f a) (f b)) (x y : T A) :
    shift f (total add x y) = total add (shift f x) (shift f y) := by
  simp [shift,total,h]

theorem no_tenth (z : A) (x : T A) : (x.1,10*x.2) ≠ digit z 1 := by
  intro e
  have k : 10*x.2 = 1 := congrArg Prod.snd e
  omega

theorem no_half (z : A) (add : A → A → A) (x : T A) :
    total add x x ≠ digit z 1 := by
  intro e
  have k : x.2 + x.2 = 1 := congrArg Prod.snd e
  omega

theorem no_product (z one half : A) (add : A → A → A)
    (twice : add half half = one)
    (mul : T A → T A → T A)
    (unit : mul (one,0) (digit z 1) = digit z 1)
    (distrib : ∀ a b c, mul (total add a b) c = total add (mul a c) (mul b c)) :
    False := by
  have e := distrib (half,0) (half,0) (digit z 1)
  have h : total add (half,0) (half,0) = (one,0) := by simp [total,twice]
  rw [h,unit] at e
  exact no_half z add _ e.symm

-- In any strict order, an order isomorphism fixing zero fixes the first positive.
theorem forced {B : Type} (lt : B → B → Prop) (asymm : ∀ a b, lt a b → ¬ lt b a)
    (z w : B) (pos : lt z w) (leastPos : ∀ x, lt z x → w = x ∨ lt w x)
    (f : B → B) (fixZero : f z = z) (onto : ∀ y, ∃ x, f x = y)
    (ord : ∀ a b, lt (f a) (f b) ↔ lt a b) : f w = w := by
  obtain ⟨u,hu⟩ := onto w
  have p := (ord z w).mpr pos
  rw [fixZero] at p
  have q : lt z u := (ord z u).mp (by rw [fixZero, hu]; exact pos)
  rcases leastPos u q with h|h
  · exact (congrArg f h).trans hu
  · have t := (ord w u).mpr h
    rw [hu] at t
    rcases leastPos (f w) p with e|e
    · exact e.symm
    · exact False.elim (asymm _ _ t e)
end Terminal
#print axioms Terminal.least
#print axioms Terminal.smaller
#print axioms Terminal.distinct
#print axioms Terminal.fixed
#print axioms Terminal.add_shift
#print axioms Terminal.no_tenth
#print axioms Terminal.no_half
#print axioms Terminal.no_product
#print axioms Terminal.forced

