import Init

/- Logical parts of the two arguments in TRANSLATIONS.md.
   No assumption about the cardinality of the continuum is built in. -/
namespace Continuum

/-- Along a ray whose successive colors agree, the color stays fixed. -/
theorem constant_ray (P : Nat → Prop) (step : ∀ n, P n ↔ P (n+1)) (n : Nat) :
    P 0 ↔ P n := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => exact ih.trans (step n)

/-- At every index the two rays disagree, provided they start with different
    colors and each ray is preserved by its unit step. -/
theorem mismatch (P Q : Nat → Prop)
    (p : ∀ n, P n ↔ P (n+1)) (q : ∀ n, Q n ↔ Q (n+1))
    (blue : ¬ P 0) (red : Q 0) (n : Nat) : ¬ (P n ↔ Q n) := by
  intro same
  exact blue ((constant_ray P p n).mpr (same.mpr ((constant_ray Q q n).mp red)))

/-- Outside a low square, a comparison of levels is stable when high levels
    stay fixed and low levels stay low. The relation is supplied explicitly. -/
theorem stable_comparison {L : Type} (le : L → L → Prop)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b ∨ le b a)
    (x y x' y' k : L)
    (sx : x' = x ∨ (le x k ∧ le x' k))
    (sy : y' = y ∨ (le y k ∧ le y' k))
    (outside : ¬ (le x k ∧ le y k)) : le y x ↔ le y' x' := by
  rcases sx with hx | ⟨hx, hx'⟩
  · subst x'
    rcases sy with hy | ⟨hy, hy'⟩
    · subst y'
      exact Iff.rfl
    · have kx := (total x k).resolve_left (fun h => outside ⟨h, hy⟩)
      exact ⟨fun _ => trans y' k x hy' kx, fun _ => trans y k x hy kx⟩
  · have high : ¬ le y k := fun h => outside ⟨hx, h⟩
    have eq := sy.resolve_right (fun h => high h.1)
    subst y'
    exact ⟨fun h => (high (trans y x k h hx)).elim,
           fun h => (high (trans y x' k h hx')).elim⟩

end Continuum

#print axioms Continuum.constant_ray
#print axioms Continuum.mismatch
#print axioms Continuum.stable_comparison
