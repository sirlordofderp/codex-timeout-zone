import RadixSquares

namespace MovingUnit

/-- First field distinguishes actual zero from a positive multiple of x-1. -/
def mark (x n : ℕ) := (decide (n=0),n%(x-1))
def merge (x : ℕ) (a b : Bool × ℕ) := (a.1 && b.1,(a.2+b.2)%(x-1))
def productMark (x : ℕ) (a b : Bool × ℕ) := (a.1 || b.1,(a.2*b.2)%(x-1))

theorem add_mark (x n m : ℕ) :
    mark x (n+m) = merge x (mark x n) (mark x m) := by
  apply Prod.ext
  · simp [merge,mark,Nat.add_eq_zero_iff]
  · exact Nat.add_mod _ _ _

theorem mul_mark (x n m : ℕ) :
    mark x (n*m) = productMark x (mark x n) (mark x m) := by
  apply Prod.ext
  · simp [productMark,mark,mul_eq_zero]
  · exact Nat.mul_mod _ _ _

def squaredMark (x a : ℕ) := productMark x (mark x a) (mark x a)
def fourMarks (x a b c d : ℕ) :=
  merge x (merge x (merge x (squaredMark x a) (squaredMark x b)) (squaredMark x c))
    (squaredMark x d)

theorem four_read (x a b c d : ℕ) :
    fourMarks x a b c d = mark x (four a b c d) := by
  simp only [fourMarks,squaredMark,← mul_mark,← add_mark,four,pow_two]

theorem radix_wrap {x : ℕ} (hx : 2 ≤ x) : mark x x = mark x 1 := by
  apply Prod.ext
  · simp [mark,show x ≠ 0 by omega]
  · change x%(x-1) = 1%(x-1)
    have e := Nat.add_mod_right 1 (x-1)
    rwa [show 1+(x-1) = x by omega] at e

theorem terminal_square {x : ℕ} (hx : 2 ≤ x) {a b c d : ℕ} (e : four a b c d = x) :
    fourMarks x a b c d = mark x 1 := by
  rw [four_read,e,radix_wrap hx]

theorem no_common_cycle {A : Type} (f : ℕ → A)
    (respect : ∀ i j k, f i = f j → f (i+k) = f (j+k))
    (binary : f 2 = f 1) (k : ℕ) : f (k+1) = f 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := respect 2 1 k binary
    rw [show k+1+1 = 2+k by omega,e,Nat.add_comm,ih]

end MovingUnit

#print axioms MovingUnit.add_mark
#print axioms MovingUnit.mul_mark
#print axioms MovingUnit.four_read
#print axioms MovingUnit.radix_wrap
#print axioms MovingUnit.terminal_square
#print axioms MovingUnit.no_common_cycle
