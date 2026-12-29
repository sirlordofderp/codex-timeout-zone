import Chain

namespace MovingUnit

theorem trit_jump (a : ℕ) :
    ∃ k d : ℕ, 2^k = 1 + 3^(a+1)*d ∧ d%3 = 1 := by
  induction a with
  | zero => exact ⟨2,1,rfl,rfl⟩
  | succ a ih =>
    obtain ⟨k,d,h,u⟩ := ih
    refine ⟨k*3,d+3*(3^a*d^2+3^a*3^a*d^3),?_,by omega⟩
    rw [pow_mul,h,pow_succ (3:ℕ) (a+1),pow_succ (3:ℕ) a]
    ring

theorem raise_trit (a c z e q : ℕ) (u : c%3 ≠ 0)
    (h : 2^e*z = c + 3^(a+1)*q) :
    ∃ f r : ℕ, 2^f*z = c + 3^(a+1+1)*r := by
  obtain ⟨k,d,p,d1⟩ := trit_jump a
  let jump := fun x => x+d*(c+3^(a+1)*x)
  have stepUp (b x : ℕ) (he : 2^b*z=c+3^(a+1)*x) :
      2^(k+b)*z=c+3^(a+1)*jump x := by
    rw [pow_add,mul_assoc,he,p]
    dsimp only [jump]
    ring
  have residue (x : ℕ) : jump x % 3 = (x+c)%3 := by
    dsimp only [jump]
    rw [Nat.add_mod, Nat.mul_mod, d1, one_mul,pow_succ',mul_assoc 3]
    omega
  have finish (b x : ℕ) (he : 2^b*z=c+3^(a+1)*x) (ex : x%3=0) :
      ∃ f r : ℕ, 2^f*z=c+3^(a+1+1)*r := by
    obtain ⟨r,rfl⟩ := Nat.dvd_of_mod_eq_zero ex
    exact ⟨b,r,by rw [he,pow_succ (3:ℕ) (a+1),mul_assoc]⟩
  have h1 := stepUp e q h
  have m := residue q
  have n := residue (jump q)
  by_cases b : q%3=0
  · exact finish e q h b
  by_cases b1 : jump q%3=0
  · exact finish _ _ h1 b1
  rw [Nat.add_mod q c] at m
  rw [Nat.add_mod (jump q) c,m] at n
  have hc := Nat.mod_lt c (by decide : 0<3)
  have hq := Nat.mod_lt q (by decide : 0<3)
  apply finish _ _ (stepUp _ _ h1)
  rw [n]
  rw [m] at b1
  generalize c%3 = C at hc u b1 ⊢
  generalize q%3 = Q at hq b b1 ⊢
  have hc1 : C = 1 ∨ C = 2 := by omega
  have hq1 : Q = 1 ∨ Q = 2 := by omega
  rcases hc1 with rfl|rfl <;> rcases hq1 with rfl|rfl <;> first | rfl | exact (b1 rfl).elim

theorem unit_route (a c z : ℕ) (u : c%3 ≠ 0) (v : z%3 ≠ 0) :
    ∃ e q : ℕ, 2^e*z = c + 3^(a+1)*q := by
  induction a with
  | succ a ih =>
    obtain ⟨e,q,h⟩ := ih
    exact raise_trit a c z e q u h
  | zero =>
    have b (n : ℕ) : n < 2^(2*n)*z ∧ (2^(2*n)*z)%3=z%3 := by
      induction n with
      | zero => simp; omega
      | succ n ih =>
        rw [show 2*(n+1) = 2+2*n by omega,pow_add,mul_assoc]
        norm_num
        omega
    obtain ⟨l,m⟩ := b c
    by_cases eq : z%3=c%3
    · exact ⟨2*c,(2^(2*c)*z-c)/3,by norm_num; omega⟩
    · refine ⟨1+2*c,(2*(2^(2*c)*z)-c)/3,?_⟩
      rw [pow_add,mul_assoc]
      have swap : 2*(2^(2*c)*z)%3 = c%3 := by
        rw [Nat.mul_mod,m]
        have hx : z%3=1 ∨ z%3=2 := by omega
        rcases hx with hx|hx <;> rw [hx] <;> norm_num <;> omega
      norm_num
      omega

theorem halve_run (z e : ℕ) : orbit (2^e*z) e = z := by
  induction e with
  | zero => simp [orbit]
  | succ e ih =>
    have f : orbit (2^(e+1)*z) 1 = 2^e*z := by
      change step (2^(e+1)*z) = 2^e*z
      rw [pow_succ',mul_assoc,step,if_pos (by omega)]
      omega
    rw [Nat.add_comm e 1,orbit_extend]
    rw [Nat.add_comm e 1] at f
    rwa [f]

def Synced (r len t a c : ℕ) : Prop :=
  ∀ i < len, orbit (r+i) t = c ∧ odds (r+i) t = a

theorem block_route {r len t a c z : ℕ} (s : Synced r len t (a+1) c)
    (u : c%3 ≠ 0) (v : z%3 ≠ 0) :
    ∃ q e : ℕ, ∀ i < len, orbit (r+2^t*q+i) (t+e) = z := by
  obtain ⟨e,q,p⟩ := unit_route a c z u v
  refine ⟨q,e,?_⟩
  intro i lt
  obtain ⟨x,y⟩ := s i lt
  rw [add_right_comm r,orbit_extend,(lift_prefix (r+i) t q).1,x,y,← p,halve_run]

theorem bounded_gaps (len : ℕ)
    (supply : ∃ r t a c, 0 < r ∧ c%3 ≠ 0 ∧ Synced r len t (a+1) c)
    (hit : ∀ b : ℕ, 0 < b → ∃ i < len, ReachesOne (b+i)) : Collatz := by
  obtain ⟨r,t,a,c,rp,u,s⟩ := supply
  have allUnits (z : ℕ) (v : z%3 ≠ 0) : ReachesOne z := by
    obtain ⟨q,e,p⟩ := block_route s u v
    obtain ⟨i,l,h⟩ := hit (r+2^t*q) (Nat.add_pos_left rp _)
    rw [← p i l]
    exact after_steps h _
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p
    apply lift_reaches (x:=n) rfl
    by_cases even : n%2=0
    · rw [step,if_pos even]
      exact ih _ (by omega) (by omega)
    · apply allUnits
      rw [step,if_neg even]
      omega

end MovingUnit
#print axioms MovingUnit.trit_jump
#print axioms MovingUnit.raise_trit
#print axioms MovingUnit.unit_route
#print axioms MovingUnit.halve_run
#print axioms MovingUnit.block_route
#print axioms MovingUnit.bounded_gaps
