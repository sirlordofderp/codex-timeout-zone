import Lean

namespace Shared

def diff (a b : Bool) : Nat := if a = b then 0 else 1

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

def flips (f : Nat → Bool) (r : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => diff (f r) (f (r+d)) + flips f (r+d) ds

theorem travel (f : Nat → Bool) (ds : List Nat) (r : Nat) :
    diff (f r) (f (r+total ds)) ≤ flips f r ds := by
  induction ds generalizing r with
  | nil => simp [diff, flips, total]
  | cons d ds ih =>
    have h := ih (r+d)
    rw [total, ← Nat.add_assoc, flips]
    have tri : ∀ u v w : Bool, diff u w ≤ diff u v + diff v w := by
      intro u v w
      cases u <;> cases v <;> cases w <;> decide
    exact Nat.le_trans (tri _ _ _) (Nat.add_le_add_left h _)

-- The middle term vanishes whenever the two padded trajectories meet.
theorem charge (f : Nat → Bool) (ds : List Nat) (r s : Nat) :
    diff (f r) (f s) ≤ flips f r ds + flips f s ds +
      diff (f (r+total ds)) (f (s+total ds)) := by
  have a := travel f ds r
  have b := travel f ds s
  have tri : ∀ u v w z : Bool, diff u v ≤ diff u w + diff v z + diff w z := by
    intro u v w z
    cases u <;> cases v <;> cases w <;> cases z <;> decide
  exact Nat.le_trans (tri _ _ _ _) (Nat.add_le_add_right (Nat.add_le_add a b) _)

#print axioms travel
#print axioms charge
end Shared
