import Init

/- Trevor Ponto's minimum and false descent tests. Codex.
   A symbolic constant component plus a bit for the infinitesimal cut.
   The algebra laws for the constant component are explicit hypotheses. -/
namespace Minimum
structure Num (A : Type) where
  head : A
  halo : Bool

variable {A : Type}
def pureN (a : A) : Num A := ⟨a,false⟩
def W (z : A) : Num A := ⟨z,true⟩
def plus (add : A → A → A) (x y : Num A) : Num A :=
  ⟨add x.head y.head, x.halo || y.halo⟩
def times (mul : A → A → A) (nz : A → Bool) (x y : Num A) : Num A :=
  ⟨mul x.head y.head, (nz x.head && y.halo) ||
    (nz y.head && x.halo) || (x.halo && y.halo)⟩
def below (lt : A → A → Prop) (x y : Num A) :=
  lt x.head y.head ∨ (x.head = y.head ∧ x.halo = false ∧ y.halo = true)

theorem positive (lt : A → A → Prop) (z : A) :
    below lt (pureN z) (W z) :=
  Or.inr ⟨rfl,rfl,rfl⟩

theorem least (lt : A → A → Prop) (z : A) (x : Num A)
    (pos : below lt (pureN z) x) : W z = x ∨ below lt (W z) x := by
  rcases pos with h | ⟨h,_,k⟩
  · exact Or.inr (Or.inl h)
  · cases x with
    | mk a b =>
      change z = a at h
      change b = true at k
      subst a
      subst b
      exact Or.inl rfl

theorem tiny (lt : A → A → Prop) (z r : A) (h : lt z r) :
    below lt (W z) (pureN r) := Or.inl h

theorem scale_fixed (mul : A → A → A) (nz : A → Bool) (z r : A)
    (zero : mul r z = z) (hr : nz r = true) :
    times mul nz (pureN r) (W z) = W z := by
  simp [times, pureN, W, zero, hr]

theorem square_fixed (mul : A → A → A) (nz : A → Bool) (z : A)
    (zero : mul z z = z) : times mul nz (W z) (W z) = W z := by
  simp [times, W, zero]

theorem add_fixed (add : A → A → A) (z : A) (zero : add z z = z) :
    plus add (W z) (W z) = W z := by
  simp [plus, W, zero]

theorem plus_visible (add : A → A → A) (z r : A) :
    plus add (pureN r) (W z) ≠ pureN r := by
  intro e
  have := congrArg Num.halo e
  simp [plus, pureN, W] at this

/-- Every preimage of W under scaling by ten equals W whenever
    the ordinary component reflects zero and ten is nonzero. -/
theorem unique_tenth (mul : A → A → A) (nz : A → Bool) (z ten : A)
    (reflect : ∀ a, mul ten a = z → a = z)
    (ht : nz ten = true) (x : Num A)
    (e : times mul nz (pureN ten) x = W z) : x = W z := by
  cases x with
  | mk a b =>
    have h := reflect a (congrArg Num.head e)
    have k := congrArg Num.halo e
    simp [times, pureN, W, ht] at k
    subst a
    subst b
    rfl

/-- A least positive element forces every positive bijective order
    symmetry to fix it. Only monotonicity and a positive preimage are needed. -/
theorem forced (le : A → A → Prop)
    (anti : ∀ a b, le a b → le b a → a = b) (pos : A → Prop)
    (w : A) (leastP : ∀ x, pos x → le w x)
    (f : A → A) (mono : ∀ a b, le a b → le (f a) (f b))
    (fw : pos (f w)) (pre : ∃ u, pos u ∧ f u = w) : f w = w := by
  obtain ⟨u,hu,eq⟩ := pre
  have h := mono w u (leastP u hu)
  rw [eq] at h
  exact anti _ _ h (leastP _ fw)

/-- One comparison and a monotone step already collapse a nine-cycle
    in any partial order. -/
theorem cycle (le : A → A → Prop) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (anti : ∀ a b, le a b → le b a → a = b)
    (f : A → A) (mono : ∀ a b, le a b → le (f a) (f b))
    (x : Nat → A) (step : ∀ n, x (n+1) = f (x n))
    (first : le (x 0) (x 1)) (loop : x 9 = x 0) :
    ∀ n, x n = x 0 := by
  have inc (n : Nat) : le (x n) (x (n+1)) := by
    induction n with
    | zero => exact first
    | succ k ih => exact (step k ▸ (step (k+1) ▸ mono _ _ ih))
  have path (n : Nat) : le (x 1) (x (n+1)) := by
    induction n with
    | zero => exact refl _
    | succ k ih => exact trans _ _ _ ih (inc (k+1))
  have back : le (x 1) (x 9) := path 8
  rw [loop] at back
  have one := anti _ _ back first
  intro n
  induction n with
  | zero => rfl
  | succ k ih => rw [step, ih, ← step 0, one]

end Minimum
#print axioms Minimum.positive
#print axioms Minimum.least
#print axioms Minimum.tiny
#print axioms Minimum.scale_fixed
#print axioms Minimum.square_fixed
#print axioms Minimum.add_fixed
#print axioms Minimum.plus_visible
#print axioms Minimum.unique_tenth
#print axioms Minimum.forced
#print axioms Minimum.cycle
namespace Minimum

theorem correction {A : Type} (add : A → A → A)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (x w one : A) (same : add w w = w) (lower : add x w = one) :
    add one w = one := by
  rw [← lower, assoc, same]

end Minimum
#print axioms Minimum.correction
