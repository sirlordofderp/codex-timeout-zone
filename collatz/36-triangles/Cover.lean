import Lean

namespace Arc

def agree (x y : Bool) : Nat := if x = y then 1 else 0
def err (x y : Bool) : Nat := if x = y then 0 else 1

theorem triangle (x y z u v w t : Bool) :
    1 ≤ agree x y + agree u v + agree w t +
        err y u + err z v + err x w + err z t := by
  cases x <;> cases y <;> cases z <;> cases u <;>
    cases v <;> cases w <;> cases t <;> decide

-- Integer coefficients in units of 1/540. Domain indices 0,...,47.
def a (i : Nat) : Nat :=
  if i < 3 then 0 else if i < 9 then 144 else if i < 12 then 96
  else if i < 18 then 0 else if i < 27 then 132 else if i < 36 then 148
  else if i < 48 then 180 else 0

def b (i : Nat) : Nat :=
  if i < 4 then 108 else if i < 16 then 0 else if i < 24 then 99 else 0

-- At t in [j/576,(j+1)/576), floor(48*k*t) = k*j/12 for k dividing 12.
def load (j : Nat) : Nat :=
  a (j/12) + b (j/12) +
  (if 2*j < 576 then 0 else 2*a (2*j/12-48)) +
  3*a (3*j/12) +
  (if 3*j < 576 then 0 else 3*b (3*j/12-48)) +
  4*b (4*j/12)

def total : Nat → Nat
  | 0 => 0
  | n+1 => total n + a n + b n

def check : Nat → Bool
  | 0 => true
  | n+1 => decide (load n ≤ 540) && check n

theorem checked (n : Nat) (h : check n = true) (j : Nat) (lt : j < n) :
    load j ≤ 540 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : j = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem capacity (j : Nat) (lt : j < 576) : load j ≤ 540 :=
  checked 576 (by decide) j lt

theorem mass : total 48 * 180 = 49 * (48 * 540) := by decide

#print axioms triangle
#print axioms capacity
#print axioms mass
end Arc
