import Lean
namespace Direction

-- Index the odd outputs 2,5,8,... by their rank. No surjectivity needed.
theorem rankRigid (p : Nat → Nat)
    (inj : ∀ i j, p i = p j → i = j) (cap : ∀ i, p i ≤ i) :
    ∀ i, p i = i := by
  intro i
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    have h := cap i
    by_cases e : p i < i
    · exact inj (p i) i (ih (p i) e)
    · omega

def T (x : Nat) := if x % 2 = 0 then x/2 else (3*x+1)/2

theorem oddRigid (U : Nat → Nat)
    (even : ∀ i, U (2*i) = i)
    (port : ∀ i, U (2*i+1) % 3 = 2)
    (inj : ∀ i j, U (2*i+1) = U (2*j+1) → i = j)
    (cap : ∀ i, U (2*i+1) ≤ 3*i+2) :
    ∀ x, U x = T x := by
  let p := fun i => U (2*i+1) / 3
  have rep (i : Nat) : U (2*i+1) = 3*p i + 2 := by
    have := port i
    dsimp [p]
    omega
  have id := rankRigid p (by
    intro i j h
    apply inj
    rw [rep i, rep j, h]) (by
    intro i
    have := cap i
    dsimp [p]
    omega)
  intro x
  by_cases e : x%2 = 0
  · have h := even (x/2)
    rw [show 2*(x/2) = x by omega] at h
    unfold T
    rw [if_pos e, h]
  · have h := rep (x/2)
    rw [id, show 2*(x/2)+1 = x by omega] at h
    unfold T
    rw [if_neg e]
    omega

#print axioms rankRigid
#print axioms oddRigid
end Direction
