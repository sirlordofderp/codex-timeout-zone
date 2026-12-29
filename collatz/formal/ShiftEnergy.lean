import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MovingUnit

-- Endpoints and the accumulator are rational. Each edge is explicit.
inductive ShiftWalk (x y c : ℚ) : ℚ → ℚ → ℚ → Prop
  | start : ShiftWalk x y c y c 1
  | odd {v h r} : ShiftWalk x y c v h r →
      ShiftWalk x y c ((3*v+1)/2) (1+9*h/4) (9*r/4)
  | even {v h r} : ShiftWalk x y c v h r → v ≤ x →
      ShiftWalk x y c (v/2) (1+h/4) (r/4)

variable {x y c v h b r : ℚ}

theorem shift_odd :
    (5*(1+9*h/4)+4)*b - 9*((3*v+1)/2+1)^2 =
      9/4*((5*h+4)*b-9*(v+1)^2) := by ring

theorem shift_even :
    (5*(1+h/4)+4)*b - 9*(v/2+1)^2 =
      ((5*h+4)*b-9*(v+1)^2 + 32*b-9*(2*v+3))/4 := by ring

theorem shift_propagate (p : ShiftWalk x y c v h r) (cost : 9*(2*x+3) ≤ 32*b) :
    r*((5*c+4)*b - 9*(y+1)^2) ≤ (5*h+4)*b - 9*(v+1)^2 := by
  induction p with
  | start => simp
  | @odd u s t _ ih => linarith [shift_odd (v:=u) (h:=s) (b:=b)]
  | @even u s t _ hu ih => linarith [shift_even (v:=u) (h:=s) (b:=b)]

theorem shift_record (p : ShiftWalk x y 1 x h r) (hx : 2 ≤ x)
    (small : (y+1)^2 ≤ x) (hr : 0 ≤ r) :
    9*(x+1)^2 ≤ (5*h+4)*x := by
  have q := shift_propagate p (b:=x) (by linarith)
  linarith [mul_nonneg hr (sub_nonneg.mpr small)]

-- A normalized lap starts and ends at the same energy.
theorem shift_lap (p : ShiftWalk x x h x h r) (hr : r < 1) :
    32*(x+1)^2 ≤ (5*h+4)*(2*x+3) := by
  have q := shift_propagate p (b:=9*(2*x+3)/32) (by linarith)
  by_contra! hn
  linarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hn)]

#print axioms shift_odd
#print axioms shift_even
#print axioms shift_propagate
#print axioms shift_record
#print axioms shift_lap
end MovingUnit
