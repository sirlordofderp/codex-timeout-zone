import CycleCuts

/- Trevor Ponto's filter chain. Codex: invert the period bound and test only
   possible cycle minima. The starting range here is kernel checked. -/
namespace MovingUnit

def capMin (a p : ℕ) : ℕ := 3 + (3*a*(3^a)^9) / ((2^p)^9-(3^a)^9)

theorem cap_min {m p : ℕ} (h : LoopData m p) : m ≤ capMin (odds m p) p := by
  obtain ⟨big,_,_,c,b⟩ := loop_band h
  have gt := Nat.pow_lt_pow_left c (by decide : (9:ℕ) ≠ 0)
  unfold capMin
  have u : m-3 ≤ 3*odds m p*(3^odds m p)^9 / ((2^p)^9-(3^odds m p)^9) := by
    apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt gt)).2
    have e := congrArg (fun x : ℕ => (m-3)*x) (Nat.add_sub_of_le gt.le)
    dsimp only at e
    rw [mul_add] at e
    rw [add_mul] at b
    omega
  omega

theorem cycle_coprime {m p : ℕ} (h : LoopData m p) : m%3 ≠ 0 := by
  intro div
  have e := (back_three (n:=m) (t:=p) (by rwa [h.returns])).2
  rw [h.returns] at e
  have pos : 0 < m := lt_of_lt_of_le (by decide) h.big
  have eq : 1*m=2^p*m := (one_mul m).trans e
  have inc : 1 < (2:ℕ)^p := one_lt_pow (by decide) h.period.ne'
  exact (ne_of_lt inc) (Nat.eq_of_mul_eq_mul_right pos eq)

def localMinTest (m : ℕ) : Bool :=
  decide ((m%16=7 ∨ m%16=11 ∨ m%16=15) ∧ m%3≠0)

theorem required_min {m p : ℕ} (h : LoopData m p) : localMinTest m = true :=
  decide_eq_true ⟨forward_filter h.big h.least, cycle_coprime h⟩

def checkMin (n : ℕ) := !localMinTest n || cycleDrop n n 240

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem interval_table : ∀ i : Fin 1159, checkMin (2048+i.val) = true := by decide

theorem updated_min {m p : ℕ} (h : LoopData m p) : 3207 ≤ m := by
  have lo := (loop_band h).1
  by_contra! low
  have test := interval_table ⟨m-2048, by omega⟩
  change checkMin (2048+(m-2048)) = true at test
  rw [Nat.add_sub_of_le lo,checkMin,required_min h] at test
  have down : cycleDrop m m 240 = true := by simpa using test
  obtain ⟨i,lt⟩ := cycleDrop_sound down
  exact (not_lt_of_ge (h.least i)) lt

theorem cap_rehearsal : capMin 94 149 = 3206 := by decide

theorem no_94 {m p : ℕ} (h : LoopData m p) : odds m p ≠ 94 := by
  intro a
  have l := cap_min h
  have period := (loop_band h).2.1
  have upper := first_power h (by omega)
  rw [a] at upper l
  have small : p < 150 := by
    by_contra! ge
    have t := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ge
    exact (not_lt_of_ge ((by decide : 2*3^94 ≤ (2:ℕ)^150).trans t)) upper.2
  rw [show p=149 by omega,cap_rehearsal] at l
  have := updated_min h
  omega

theorem pred_filter {m p N : ℕ} (h : LoopData m p)
    (base : ∀ x, 0<x → x≤N → ReachesOne x) (r : m%3=2) : N < 2*(m/3)+1 := by
  by_contra! small
  have e : step (2*(m/3)+1) = m := by rw [step,if_neg (by omega)]; omega
  have c := after_step (base _ (by omega) small)
  rw [e] at c
  obtain ⟨j,hj⟩ := c
  have := h.least j
  have := h.big
  omega

theorem larger_caps : capMin 2966 4701 = 1161959 ∧ capMin 3631 5755 = 1500011 := by decide
end MovingUnit

#print axioms MovingUnit.cap_min
#print axioms MovingUnit.cycle_coprime
#print axioms MovingUnit.required_min
#print axioms MovingUnit.interval_table
#print axioms MovingUnit.updated_min
#print axioms MovingUnit.cap_rehearsal
#print axioms MovingUnit.no_94
#print axioms MovingUnit.pred_filter
#print axioms MovingUnit.larger_caps
