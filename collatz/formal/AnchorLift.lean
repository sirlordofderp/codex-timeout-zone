import Deadline

namespace MovingUnit

theorem remove_lift {t y c w : ℕ} (p : 0 < c)
    (e : orbit y t = c + 3^odds y t*w) :
    ∃ r, 0 < r ∧ y = r + 2^t*w ∧ orbit r t = c ∧ odds r t = odds y t := by
  induction t generalizing c w with
  | zero =>
    simp only [orbit,odds,pow_zero,one_mul] at e
    exact ⟨c,p,by simpa using e,rfl,rfl⟩
  | succ t ih =>
    rw [orbit,odds] at e
    by_cases even : orbit y t % 2 = 0
    · rw [if_pos even] at e
      have h := step_even even
      have f : orbit y t = 2*c + 3^odds y t*(2*w) := by
        rw [mul_left_comm]
        omega
      obtain ⟨r,rp,hr,hc,ho⟩ := ih (w:=2*w) (by omega : 0<2*c) f
      refine ⟨r,rp,by rw [pow_succ,mul_assoc,hr],?_,?_⟩
      · rw [orbit,hc,step,if_pos (by omega)]
        omega
      · rw [odds,odds,hc,if_pos even,if_pos (by omega),ho]
    · rw [if_neg even,pow_succ,mul_assoc,mul_left_comm] at e
      have h := step_odd even
      let u := (2*c-1)/3
      have f : orbit y t = u + 3^odds y t*(2*w) := by
        rw [mul_left_comm]
        dsimp [u]
        omega
      have up : 0 < u := by dsimp [u]; omega
      have odd : u % 2 ≠ 0 := by dsimp [u]; omega
      obtain ⟨r,rp,hr,hc,ho⟩ := ih (w:=2*w) up f
      refine ⟨r,rp,by rw [pow_succ,mul_assoc,hr],?_,?_⟩
      · rw [orbit,hc,step,if_neg odd]
        dsimp [u]
        omega
      · rw [odds,odds,hc,if_neg even,if_neg odd,ho]

theorem anchor_scale {r t : ℕ} (hit : orbit r t = 1) :
    3^odds r t * r ≤ 2^t := by
  have l := ledger r t
  rw [hit,mul_one] at l
  omega

theorem must_use_more_odds {y s d t : ℕ} (lt : y < 3^s*d)
    (hit : orbit y t = 1+3^(s+1)*d) : s+1 < odds y t := by
  by_contra! small
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le small
  rw [e,pow_add,mul_assoc] at hit
  obtain ⟨r,p,eq,hr,ho⟩ := remove_lift (by decide : 0 < 1) hit
  have f := anchor_scale hr
  have l : 3^(s+1)*d ≤ 2^t*(3^u*d) := by
    rw [e,pow_add,mul_assoc,← ho]
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ p).trans f)
  have g := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (Nat.le_succ s))
  exact (not_lt_of_ge (g.trans l)) (lt_of_le_of_lt (Nat.le_add_left _ _) (eq ▸ lt : r + 2^t*(3^u*d) < 3^s*d))

theorem anchor_splice {s d c t r q : ℕ} (odd : (3^s*d)%2 ≠ 0)
    (hit : orbit c t = 1) (count : odds c t = s+1)
    (eq : c+2^t*d+1 = 3^r*q) (lo : 1 < 2^r*q) (hi : 2^r*q ≤ 3^s*d) :
    meetAt (3^s*d) (r+t+1) := by
  have qp : 0 < q := by
    by_contra! bad
    rw [show q=0 by omega,mul_zero] at lo
    omega
  have f := initial_run r q qp
  rw [← eq] at f
  have g := (lift_prefix c t d).1
  rw [hit,count,pow_succ',mul_assoc] at g
  refine ⟨2^r*q-1,1,r+t+1,by omega,by omega,by omega,le_rfl,?_⟩
  rw [orbit_extend _ (r+t),orbit_extend _ r,show orbit (2^r*q-1) r = c+2^t*d by omega,g]
  change step (3^s*d) = step (1+3*(3^s*d))
  have a := step_odd odd
  have b := step_even (x:=1+3*(3^s*d)) (by omega)
  omega
end MovingUnit

#print axioms MovingUnit.remove_lift
#print axioms MovingUnit.anchor_scale
#print axioms MovingUnit.must_use_more_odds
#print axioms MovingUnit.anchor_splice
