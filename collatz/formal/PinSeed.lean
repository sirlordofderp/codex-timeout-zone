import Escape

namespace MovingUnit

theorem triple_lift (k : ℕ) :
    ∃ h c : ℕ, 2^h+1 = 3^(k+1)*c := by
  induction k with
  | zero => exact ⟨1,1,rfl⟩
  | succ k ih =>
    obtain ⟨h,c,e⟩ := ih
    have a : 2^h+1 = 3*(3^k*c) := by rw [e,pow_succ]; ring
    let v := 3^k*c-1
    have p : 2^h = 3*v+2 := by
      have nz : 3^k*c ≠ 0 := fun hz => by rw [hz,mul_zero] at a; exact Nat.succ_ne_zero _ a
      have hv : v+1 = 3^k*c := Nat.sub_add_cancel (Nat.pos_of_ne_zero nz)
      rw [← hv] at a
      linarith only [a]
    refine ⟨h*3,c*(3*v^2+3*v+1),?_⟩
    rw [pow_mul, pow_succ 3 (k+1)]
    calc
      _ = (2^h+1)*3*(3*v^2+3*v+1) := by rw [p]; ring
      _ = _ := by rw [e]; ring

theorem power_end (h : ℕ) : orbit (2^h) h = 1 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ, Nat.add_comm h 1,orbit_extend]
    have e : orbit (2^h*2) 1 = 2^h := by
      change step (2^h*2) = 2^h
      rw [step,if_pos (by omega : 2^h*2%2 = 0)]; omega
    rw [e,ih]

theorem seed_exists (D E : ℕ) :
    ∃ z t : ℕ, 0 < z ∧ 2^(D+1)*3^(E+2) ∣ z+1 ∧ orbit z t = 1 := by
  obtain ⟨h,c,b⟩ := triple_lift (D+E+2)
  have eq : 2^h+1 = 3^(D+1)*(3^(E+2)*c) := by
    rw [b,← mul_assoc,← pow_add]; congr 2; omega
  let m := 3^(E+2)*c
  have hm : 0 < m := by
    change 2^h+1 = 3^(D+1)*m at eq
    exact Nat.pos_of_ne_zero (fun no => by rw [no,mul_zero] at eq; exact Nat.succ_ne_zero _ eq)
  let z := 2^(D+1)*m-1
  have e : z+1 = 2^(D+1)*m := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hm)
  have p : 0 < z := by rw [pow_succ, mul_assoc] at e; nlinarith [Nat.pow_pos (by decide : 0 < 2) (n:=D)]
  have q : orbit z (D+1) = 2^h := Nat.add_right_cancel ((odd_run e).1.trans eq.symm)
  exact ⟨z,D+1+h,p,⟨c,by rw [e,mul_assoc]⟩,by rw [orbit_extend,q,power_end]⟩

theorem hidden_odd {z M : ℕ} (h : 2*M ∣ z+1) (odd : z%2 ≠ 0) :
    ∃ j, step z = z+M*j := by
  obtain ⟨j,e⟩ := h
  refine ⟨j,?_⟩
  rw [mul_assoc] at e
  have a := step_odd odd
  omega

theorem run_midpoint {x d e : ℕ} (h : 2^(d+e) ∣ x+1) :
    2^d*3^e ∣ orbit x e+1 := by
  obtain ⟨q,hq⟩ := h
  rw [Nat.add_comm d e,pow_add,mul_assoc] at hq
  exact ⟨q,by rw [(odd_run hq).1]; ring⟩

#print axioms triple_lift
#print axioms power_end
#print axioms seed_exists
#print axioms hidden_odd
#print axioms run_midpoint
end MovingUnit
