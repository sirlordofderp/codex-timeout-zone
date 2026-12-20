import Cycles

namespace MovingUnit

theorem shift_balance {n K i L : ℕ} (h : Evenly n K) (room : i+L ≤ K) :
    Evenly (orbit n i) L := by
  intro a b t ha hb
  rw [← orbit_extend, ← orbit_extend]
  exact h _ _ _ (by omega) (by omega)

theorem repeat_hit {n J a b : ℕ} (p : 0 < n) (h : Evenly n (2*J))
    (ab : a < b) (bm : b ≤ J) (e : orbit n a = orbit n b) :
    ∃ t ≤ J, orbit n t = 1 := by
  classical
  have ex : ∃ j, ∃ i < j, orbit n i = orbit n j := ⟨b,a,ab,e⟩
  let j := Nat.find ex
  have jm : j ≤ J := (Nat.find_min' ex ⟨a,ab,e⟩).trans bm
  obtain ⟨i,ij,r⟩ := Nat.find_spec ex
  change i < j at ij
  change orbit n i = orbit n j at r
  have cy : orbit (orbit n i) (j-i) = orbit n i := by
    rw [← orbit_extend,Nat.add_sub_of_le ij.le,r]
  have diff : ∀ u v, u < v → v < j-i → orbit (orbit n i) u ≠ orbit (orbit n i) v := by
    intro u v uv vj eq
    rw [← orbit_extend, ← orbit_extend] at eq
    exact Nat.find_min ex (m := i+v) (show i+v < j by omega) ⟨i+u,by omega,eq⟩
  have pos := stays_positive p i
  have len : 0 < j-i := by omega
  have s := short_cycle pos cy diff (shift_balance h (by omega))
  rcases one_or_two pos len s cy with one | two
  · exact ⟨i, by omega, one⟩
  · exact ⟨i+1, by omega, by rw [orbit,two]; rfl⟩

theorem balanced_hit {n m : ℕ} (p : 0 < n) (hm : 1 ≤ m)
    (small : n < 2^(2*m-1)) (h : Evenly n (10*m)) :
    ∃ t ≤ 5*m, orbit n t = 1 := by
  obtain ⟨a,b,ab,bm,e⟩ := forced_repeat p hm small h
  exact repeat_hit p (by rwa [show 2*(5*m) = 10*m by omega]) ab bm e

theorem balanced_lower {n m : ℕ} (p : 0 < n) (hm : 1 ≤ m)
    (h : Evenly n (10*m)) (low : ∀ t ≤ 5*m, 2^t ≤ 3^odds n t) :
    2^(2*m-1) ≤ n := by
  by_contra! small
  obtain ⟨t,ht,e⟩ := balanced_hit p hm small h
  by_cases a : n = 1
  · have bad := low 2 (by omega)
    rw [a] at bad
    exact (by decide : ¬ (2:ℕ)^2 ≤ 3^odds 1 2) bad
  · exact (not_lt_of_ge (low t ht)) (crossing_necessary (by omega : orbit n t < n))

theorem eventual_balance {n r : ℕ} (p : 0 < n)
    (h : ∀ k, Evenly (orbit n r) k) : ReachesOne n := by
  let x := orbit n r
  have px : 0 < x := stays_positive p r
  have capx : x < 2^(2*x-1) :=
    (Nat.lt_pow_self (by decide : 1 < 2) x).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t,_,e⟩ := balanced_hit px px capx (h _)
  exact ⟨r+t, by rw [orbit_extend]; exact e⟩

theorem balanced_peak {n J : ℕ} (p : 0 < n) (hj : 2 ≤ J)
    (h : Evenly n (2*J)) (low : ∀ t ≤ J, 2^t ≤ 3^odds n t) :
    ∃ i ≤ J, 2^(J-1) < orbit n i := by
  by_contra! bd
  have diff : ∀ a b, a < b → b ≤ J → orbit n a ≠ orbit n b := by
    intro a b ab bm e
    obtain ⟨t,ht,hit⟩ := repeat_hit p h ab bm e
    by_cases one : n = 1
    · have bad := low 2 hj
      rw [one] at bad
      exact (by decide : ¬ (2:ℕ)^2 ≤ 3^odds 1 2) bad
    · exact (not_lt_of_ge (low t ht)) (crossing_necessary (by omega : orbit n t < n))
  have := balance_limit (L:=J-1) (J:=J) h (by omega)
    (fun i hi j hj' => prefix_unique (stays_positive p i) (stays_positive p j)
      (bd i hi) (bd j hj')) diff
  omega

theorem balanced_endpoint {n J : ℕ} (p : 0 < n) (hj : 2 ≤ J)
    (h : Evenly n (2*J)) (low : ∀ t ≤ J, 2^t ≤ 3^odds n t) :
    2^(J-1) < 3 * orbit n J := by
  obtain ⟨i,hi,big⟩ := balanced_peak p hj h low
  have r := h 0 i (J-i) (by omega) (by omega)
  rw [orbit] at r
  have u := (low (J-i) (by omega)).trans (Nat.pow_le_pow_right (by decide) r)
  rw [pow_succ] at u
  have e := ledger (orbit n i) (J-i)
  rw [← orbit_extend, Nat.add_sub_of_le hi] at e
  apply lt_of_lt_of_le big
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n:=J-i))
  calc
    _ ≤ _ := Nat.mul_le_mul_right (orbit n i) u
    _ = 3 * (3^odds (orbit n i) (J-i) * orbit n i) := by ring
    _ ≤ 3 * (2^(J-i) * orbit n J) := by rw [e]; omega
    _ = _ := by ring

theorem correction_charge {n t : ℕ} (low : ∀ i ≤ t, 2^i ≤ 3^odds n i) :
    3 * correction n t ≤ odds n t * 3^odds n t := by
  induction t with
  | zero => simp [correction, odds]
  | succ t ih =>
    have old := ih (fun i hi => low i (by omega))
    rw [correction, odds]
    split
    · exact old
    · rw [pow_succ]
      nlinarith only [old, low t (by omega)]

theorem measured_lower {n J : ℕ} (p : 0 < n) (hj : 2 ≤ J)
    (h : Evenly n (2*J)) (low : ∀ t ≤ J, 2^t ≤ 3^odds n t) :
    2^(2*J-1) < 3^odds n J * (3*n + odds n J) := by
  have big := balanced_endpoint p hj h low
  have e := Nat.mul_lt_mul_of_pos_left big (Nat.pow_pos (by decide : 0 < 2) (n:=J))
  rw [← pow_add, show J + (J-1) = 2*J-1 by omega, ← Nat.mul_assoc, Nat.mul_comm (2^J),
    Nat.mul_assoc, ledger] at e
  nlinarith only [e, correction_charge low]

end MovingUnit

#print axioms MovingUnit.shift_balance
#print axioms MovingUnit.repeat_hit
#print axioms MovingUnit.balanced_hit
#print axioms MovingUnit.balanced_lower
#print axioms MovingUnit.eventual_balance
#print axioms MovingUnit.balanced_peak
#print axioms MovingUnit.balanced_endpoint
#print axioms MovingUnit.correction_charge
#print axioms MovingUnit.measured_lower
