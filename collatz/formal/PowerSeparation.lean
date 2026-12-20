import Tenth
namespace MovingUnit

theorem bracket_power (z : ℕ) (pos : 0 < z) :
    ∃ p : ℕ, z ≤ 2^p ∧ 2^p < 2*z := by
  have grow (n : ℕ) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have ex : ∃ p : ℕ, z ≤ 2^p := ⟨z, (grow z).le⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  cases e : Nat.find ex with
  | zero => simp only [pow_zero]; omega
  | succ p =>
    have lt := Nat.find_min ex (m:=p) (by omega)
    rw [pow_succ]
    omega

theorem gap_ten {M m b : ℕ} (low : 4 ≤ M) (large : M ≤ m) (hb : 16384 ≤ b) :
    m/2+10*((M-3)*(2*b)^9) < m/2*b^10 := by
  have h : M-3 ≤ 2*(m/2) := by omega
  have one : 1 ≤ b^9 := Nat.one_le_pow 9 b (by omega)
  have pos : 0 < m/2*b^9 := Nat.mul_pos (by omega) one
  have le := Nat.mul_le_mul_left (m/2) one
  rw [mul_one] at le
  calc
    _ ≤ m/2+10*((2*(m/2))*(2*b)^9) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _
    _ = m/2+10240*(m/2*b^9) := by ring
    _ < m/2*b^9*16384 := by omega
    _ ≤ m/2*b^9*b := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem separate_powers {M b : ℕ} (low : 4 ≤ M) (hb : 16384 ≤ b)
    (a : ℕ) (ha : a = (M-3)*(2*b)^9) :
    ∃ p, band M p a ∧ ∀ m, M ≤ m → LoopData m p → odds m p ≠ a := by
  have pos : 0 < (3:ℕ)^a := by positivity
  obtain ⟨p,l,r⟩ := bracket_power (b*3^a) (Nat.mul_pos (by omega) pos)
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · have := Nat.mul_le_mul_right (3^a) hb
    omega
  · rw [← mul_assoc] at r
    calc
      _ ≤ (M-3)*((2*b)*3^a)^9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le _)
      _ = a*(3^a)^9 := by rw [mul_pow,← mul_assoc,← ha]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro m large h eq
    have bound := tenth_bound h
    rw [eq] at bound
    have gap := gap_ten low large hb
    rw [← ha] at gap
    have bad : m/2*(2^p)^10 < m/2*(2^p)^10 := by
      calc
        _ ≤ _ := bound
        _ < m/2*b^10*(3^a)^10 := Nat.mul_lt_mul_of_pos_right gap (pow_pos pos _)
        _ = m/2*(b*3^a)^10 := by rw [mul_pow,← mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)
    exact (lt_irrefl _ bad)
end MovingUnit

#print axioms MovingUnit.bracket_power
#print axioms MovingUnit.gap_ten
#print axioms MovingUnit.separate_powers
