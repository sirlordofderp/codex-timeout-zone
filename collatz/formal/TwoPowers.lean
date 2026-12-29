import MovingUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace MovingUnit

theorem binary_chart (f : ℤ → ℤ) (x d q : ℤ)
    (init : x = f 0 + d*q)
    (delta : ∀ i : ℕ, ∀ a : ℤ, ∃ z : ℤ,
      f (a + 2^i) = f a + d*2^i*(2*z+1)) (k : ℕ) :
    ∃ a r : ℤ, 0 ≤ a ∧ a < 2^k ∧ x = f a + d*2^k*r := by
  induction k with
  | zero => exact ⟨0,q,by decide,by decide,by simpa using init⟩
  | succ k ih =>
    obtain ⟨a,r,ha,hb,e⟩ := ih
    have hr : r = 2*(r/2) ∨ r = 2*(r/2)+1 := by omega
    rw [pow_succ]
    rcases hr with h|h
    · refine ⟨a,r/2,ha,by omega,?_⟩
      rw [e]
      linear_combination d*2^k*h
    · obtain ⟨z,hz⟩ := delta k a
      refine ⟨a+2^k,r/2-z,by omega,by omega,?_⟩
      rw [e,hz]
      linear_combination d*2^k*h

theorem cube_delta (u : ℤ) (i : ℕ) (a : ℤ) :
    ∃ z : ℤ, u^2+(2*(a+2^i)+1)^3 =
      (u^2+(2*a+1)^3) + 2*2^i*(2*z+1) := by
  exact ⟨6*a^2+6*a+1+3*(2*a+1)*2^i+2*(2^i)^2,by ring⟩

theorem square_delta (u b : ℤ) (i : ℕ) (a : ℤ) :
    ∃ z : ℤ, (u*(4*(a+2^i)+1))^2+b^3 =
      ((u*(4*a+1))^2+b^3) + 8*u^2*2^i*(2*z+1) := by
  exact ⟨2*a+2^i,by ring⟩

theorem two_power_chart (x : ℤ) (hx : x % 2 = 1) (j : ℕ) (hj : 0 < j) :
    ∃ b c q : ℤ, 0 < b ∧ b < 2^(2*j+3) ∧ 0 < c ∧ c < 2^(2*j+5) ∧
      x = (2^j*c)^2+b^3+2^(4*j+6)*q := by
  have he : (2:ℤ)^j = 2*2^(j-1) := by
    conv => lhs; rw [show j = (j-1)+1 by omega, pow_succ, mul_comm]
  have init : x = ((2:ℤ)^j)^2+(2*0+1)^3+2*(x/2-2*(2^(j-1))^2) := by
    rw [he]
    have e : x = 2*(x/2)+1 := by omega
    linarith
  obtain ⟨a,r,ha,ha',e⟩ := binary_chart (fun t => (2^j)^2+(2*t+1)^3)
    x 2 _ init (cube_delta (2^j)) (2*j+2)
  have h : x = (2^j*(4*0+1))^2+(2*a+1)^3+8*(2^j)^2*r := by
    rw [e, pow_add, show 2*j = j*2 by omega, pow_mul]
    ring
  obtain ⟨t,q,ht,ht',g⟩ := binary_chart (fun s => (2^j*(4*s+1))^2+(2*a+1)^3)
    x (8*(2^j)^2) _ h (square_delta (2^j) (2*a+1)) (2*j+3)
  refine ⟨2*a+1,4*t+1,q,by omega,?_,by omega,?_,?_⟩
  · rw [show 2*j+3 = 2*j+2+1 by omega,pow_succ]; omega
  · rw [show 2*j+5 = 2*j+3+2 by omega,pow_add]; norm_num; omega
  · rw [g,show 4*j+6 = 3+j*2+(2*j+3) by omega,
      pow_add 2 (3+j*2) (2*j+3), pow_add 2 3 (j*2), pow_mul 2 j 2]
    ring

theorem chart_drop (r k q t : ℕ) (ht : t ≤ k) (drop : orbit r t < r) :
    orbit (r+2^k*q) t < r+2^k*q := by
  rw [show k = t+(k-t) by omega,pow_add,mul_assoc]
  exact lift_drop drop _

#print axioms binary_chart
#print axioms cube_delta
#print axioms square_delta
#print axioms two_power_chart
#print axioms chart_drop
end MovingUnit
