import RowGate

namespace MovingUnit

theorem gap_padding (k z : ℕ) : orbit (2^k*z) k = z := by
  induction k with
  | zero => simp [orbit]
  | succ k ih =>
    have f : orbit (2^(k+1)*z) 1 = 2^k*z := by
      change step (2^(k+1)*z) = _
      rw [pow_succ',mul_assoc,step,if_pos (by omega)]
      omega
    rw [Nat.add_comm k 1,orbit_extend]
    rw [Nat.add_comm k 1] at f
    rwa [f]

theorem gap_edge {k z y : ℕ} (e : 3*y+1 = 2^(k+1)*z) :
    orbit y (k+1) = z := by
  rw [pow_succ',mul_assoc] at e
  have p : orbit y 1 = 2^k*z := by
    change step y = _
    rw [step,if_neg (by omega)]
    omega
  rw [Nat.add_comm,orbit_extend,p,gap_padding]

theorem gap_chart (m h z : ℕ) (u : z%3 ≠ 0) :
    ∃ s y : ℕ, s ≤ 4*m ∧ y%3 ≠ 0 ∧ orbit y (h+s) = z ∧
      3^m*y ≤ 2^(h+s)*z ∧ 2^(h+s)*z ≤ 3^m*y + 2^s*3^m := by
  induction m with
  | zero =>
    have a : (2^h*z)%3 ≠ 0 := by
      induction h with
      | zero => simpa
      | succ h ih =>
        rw [pow_succ',mul_assoc]
        omega
    exact ⟨0,2^h*z,by omega,a,gap_padding h z,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨s,y,b,p,f,l,r⟩ := ih
    obtain ⟨k,x,hk,hx,e⟩ := peel_digit y p
    refine ⟨s+(k+1),x,by omega,hx,?_,?_,?_⟩
    · rw [← add_assoc,add_comm (h+s),orbit_extend,gap_edge e,f]
    · calc
        _ ≤ 3^m*(3*x+1) := by rw [pow_succ,mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = 2^(k+1)*(3^m*y) := by rw [e]; ring
        _ ≤ 2^(k+1)*(2^(h+s)*z) := Nat.mul_le_mul_left _ l
        _ = _ := by rw [← add_assoc,pow_add (2:ℕ) (h+s)]; ring
    · have a : 3^m ≤ 2^(s+(k+1))*3^m :=
        Nat.le_mul_of_pos_left _ (by positivity)
      calc
        _ = 2^(k+1)*(2^(h+s)*z) := by rw [← add_assoc,pow_add (2:ℕ) (h+s)]; ring
        _ ≤ 2^(k+1)*(3^m*y + 2^s*3^m) := Nat.mul_le_mul_left _ r
        _ = 3^m*(3*x+1)+2^(s+(k+1))*3^m := by rw [e,pow_add (2:ℕ) s]; ring
        _ ≤ _ := by rw [pow_succ (3:ℕ) m]; linarith [Nat.zero_le (3^m)]

theorem gap_witness (K m h z : ℕ) (u : z%3 ≠ 0) (room : h+4*m ≤ K) :
    ∃ x : ℕ, 0 < x ∧ orbit x K = z ∧
      3^m*x ≤ 2^K*z ∧ 2^K*z ≤ 3^m*(x+2^(K-h)) := by
  obtain ⟨s,y,b,p,f,l,r⟩ := gap_chart m h z u
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show h+s ≤ K by omega)
  subst K
  refine ⟨2^d*y,Nat.mul_pos (by positivity) (by omega),?_,?_,?_⟩
  · rw [add_comm,orbit_extend,gap_padding,f]
  · rw [pow_add (2:ℕ) (h+s)]
    calc
      _ = 2^d*(3^m*y) := by ring
      _ ≤ 2^d*(2^(h+s)*z) := Nat.mul_le_mul_left _ l
      _ = _ := by ring
  · rw [show h+s+d-h=s+d by omega,pow_add (2:ℕ) (h+s),pow_add (2:ℕ) s]
    calc
      _ = 2^d*(2^(h+s)*z) := by ring
      _ ≤ 2^d*(3^m*y+2^s*3^m) := Nat.mul_le_mul_left _ r
      _ = _ := by ring

end MovingUnit
#print axioms MovingUnit.gap_padding
#print axioms MovingUnit.gap_edge
#print axioms MovingUnit.gap_chart
#print axioms MovingUnit.gap_witness
