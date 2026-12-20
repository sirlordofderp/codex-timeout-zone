import SquareSieve

/- Trevor Ponto's filter question and inverse factor tree. Proofs by Codex. -/
namespace MovingUnit

theorem lift_reaches {x y : ℕ} (h : step x = y) (p : ReachesOne y) : ReachesOne x := by
  obtain ⟨t, ht⟩ := p
  exact ⟨1+t, by rw [orbit_extend]; change orbit (step x) t = 1; rwa [h]⟩

theorem filter_return {n : ℕ} (s : admissible (n%144)) :
    (3*n+1)%4 = 2 ∧ step n = (3*n+1)/2 ∧ step n % 6 = 5 ∧
    2*(step n / 3)+1 = n ∧ n < step n ∧ ¬admissible (step n % 144) := by
  have h := s.1
  have he := step_odd (x:=n) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro hs
  have := hs.2
  omega

theorem cleared_images_iff :
    (∀ n, admissible (n%144) → ReachesOne (step n)) ↔ Collatz := by
  constructor
  · intro hyp
    by_contra bad
    obtain ⟨n,_,miss,_,all⟩ := square_screen bad
    obtain ⟨a,b,c,d,e⟩ := Nat.sum_four_squares n
    have h : four a b c d = n := e
    have s := (all a b c d h).2
    rw [four_read,h] at s
    exact miss (lift_reaches rfl (hyp n s))
  · intro c n s
    exact c _ (by have := (filter_return s).2.2.2.2.1; omega)

theorem all_evens_iff : (∀ m, 0 < m → ReachesOne (2*m)) ↔ Collatz := by
  constructor
  · intro h
    apply cleared_images_iff.mp
    intro n hs
    have p := (filter_return hs).2.2.2.2.1
    obtain ⟨k, e⟩ := h (step n) (by omega)
    cases k with
    | zero => change 2 * step n = 1 at e; omega
    | succ k =>
      rw [Nat.add_comm, orbit_extend] at e
      have he : orbit (2*step n) 1 = step n := by
        change step (2 * step n) = step n
        rw [step, if_pos (by omega)]
        omega
      rw [he] at e
      exact ⟨k,e⟩
  · intro c m p
    exact c _ (by omega)

theorem inverse_edge {x y : ℕ} (odd : x % 2 = 1) (k : ℕ)
    (e : 3*x+1 = 2^(k+1)*y) (p : ReachesOne y) : ReachesOne x := by
  have up (j : ℕ) : ReachesOne (2^j*y) := by
    induction j with
    | zero => simpa using p
    | succ j ih =>
      apply lift_reaches _ ih
      rw [pow_succ, mul_comm (2^j), mul_assoc]
      rw [step, if_pos (by omega)]
      omega
  apply lift_reaches _ (up k)
  have h := step_odd (x:=x) (by omega)
  rw [pow_succ, mul_comm (2^k), mul_assoc] at e
  omega

theorem inverse_sibling {x y : ℕ} {k : ℕ} (e : 3*x+1 = 2^k*y) :
    3*(4*x+1)+1 = 2^(k+2)*y := by
  rw [pow_add]
  nlinarith

theorem inverse_leaf {y : ℕ} (h : y%3 = 0) (x k : ℕ) :
    3*x+1 ≠ 2^k*y := by
  intro e
  obtain ⟨z,hz⟩ := Nat.dvd_of_mod_eq_zero h
  rw [hz, mul_left_comm] at e
  omega
end MovingUnit

#print axioms MovingUnit.lift_reaches
#print axioms MovingUnit.filter_return
#print axioms MovingUnit.cleared_images_iff
#print axioms MovingUnit.all_evens_iff
#print axioms MovingUnit.inverse_edge
#print axioms MovingUnit.inverse_sibling
#print axioms MovingUnit.inverse_leaf
