import Five

noncomputable section
namespace MovingUnit

/-- At time i, A/D is past (i+1), U/D is the current unit, r pulses remain. -/
def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, _, D, r =>
    decide (57*D ≤ 20*A ∧ 101*D*3^r ≤ 20*A*4^r)
  | k+1, A, U, D, r =>
    let visit := fun b =>
      if A*b < 10*U then
        if 101*(D*b) < 200*U then true
        else if r = 0 then false else tree k (A*b+2*U) (2*U) (D*b) (r-1)
      else tree k (A*b+2*U) (2*U) (D*b) r
    visit 1 && visit 3

theorem eight : tree 8 1 1 1 4 = true := by decide

theorem chain_shift {n i k T : ℕ} (h : Chain n i T k) (no : ¬Pulse n i) :
    Chain n (i+1) T k := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    obtain ⟨j,hj,jt,p,t⟩ := h
    have ne : j ≠ i := by rintro rfl; contradiction
    exact ⟨j,by omega,jt,p,t⟩

theorem chain_weaken {n i k T : ℕ} (h : Chain n i T (k+1)) :
    Chain n (i+1) T k := by
  obtain ⟨j,hj,_,_,rest⟩ := h
  cases k with
  | zero => exact True.intro
  | succ k =>
    obtain ⟨s,hs,st,p,t⟩ := rest
    exact ⟨s,by omega,st,p,t⟩

theorem tree_safe {n T : ℕ} (cap : Ceiling n T) (k i A U D r : ℕ) (dp : 0 < (D:ℝ))
    (a : past n (i+1)*D = A) (u : unitAt n i*D = U)
    (cert : tree k A U D r = true) : ¬Chain n (i+1) T (r+1) := by
  induction k generalizing i A U D r with
  | zero =>
    simp only [tree,decide_eq_true_eq] at cert
    have lo : 57*(D:ℝ) ≤ 20*A := by exact_mod_cast cert.1
    have hi : 101*(D:ℝ)*3^r ≤ 20*A*4^r := by exact_mod_cast cert.2
    intro ch
    have e : (57:ℝ)/20 ≤ past n (i+1) := by
      apply le_of_mul_le_mul_right _ dp
      linarith
    have v := late_cost cap e ch
    rw [div_pow,← mul_div_assoc,div_lt_iff (by positivity)] at v
    rw [← a] at hi
    nlinarith only [hi,mul_lt_mul_of_pos_right v dp]
  | succ k ih =>
    simp only [tree,Bool.and_eq_true] at cert
    have choose : ∃ b : ℕ, 0 < (b:ℝ) ∧ unitAt n (i+1)*b = 2*unitAt n i ∧
        (if A*b < 10*U then
          if 101*(D*b) < 200*U then true
          else if r = 0 then false else tree k (A*b+2*U) (2*U) (D*b) (r-1)
        else tree k (A*b+2*U) (2*U) (D*b) r) = true := by
      rw [next_unit]
      split
      · exact ⟨1,by norm_num,by norm_num,cert.1⟩
      · exact ⟨3,by norm_num,by norm_num,cert.2⟩
    obtain ⟨b,bp,stepB,c⟩ := choose
    have prod : 0 < ((D*b:ℕ):ℝ) := by rw [Nat.cast_mul]; positivity
    have cu : unitAt n (i+1)*((D*b:ℕ):ℝ) = ((2*U:ℕ):ℝ) := by
      push_cast
      rw [mul_comm (D:ℝ),← mul_assoc,stepB,mul_assoc,u]
    have ca : past n (i+1+1)*((D*b:ℕ):ℝ) = ((A*b+2*U:ℕ):ℝ) := by
      rw [mass_next,add_mul,cu]
      push_cast
      rw [← mul_assoc,a]
    intro ch
    by_cases yes : A*b < 10*U
    · rw [if_pos yes] at c
      have signal : Pulse n (i+1) := by
        unfold Pulse
        apply lt_of_mul_lt_mul_right _ prod.le
        rw [mul_assoc 5,cu]
        have l : (A:ℝ)*b < 10*U := by exact_mod_cast yes
        push_cast
        rw [← mul_assoc,a]
        linarith
      have room : i+1 ≤ T := by
        obtain ⟨j,hj,jt,_⟩ := ch
        omega
      have bound := mul_le_mul_of_nonneg_right (cap _ room signal) prod.le
      rw [cu] at bound
      have no : ¬101*(D*b) < 200*U := by
        push_cast at bound
        have l : 200*(U:ℝ) ≤ 101*(D*b) := by linarith
        exact not_lt.mpr (by exact_mod_cast l)
      rw [if_neg no] at c
      cases r with
      | zero => simp at c
      | succ r =>
        rw [if_neg (by omega)] at c
        exact ih _ _ _ _ r prod ca cu c (chain_weaken ch)
    · rw [if_neg yes] at c
      have quiet : ¬Pulse n (i+1) := by
        unfold Pulse
        apply not_lt.mpr
        apply le_of_mul_le_mul_right _ prod
        rw [mul_assoc 5,cu]
        have l : 10*(U:ℝ) ≤ A*b := by exact_mod_cast le_of_not_gt yes
        push_cast
        rw [← mul_assoc (past n _),a]
        linarith
      exact ih _ _ _ _ r prod ca cu c (chain_shift ch quiet)

theorem five_forces {n T : ℕ} (big : 128 ≤ n) (h : Chain n 1 T 5) :
    ∃ i ≤ T, orbit n i < n := by
  by_contra! floor
  exact tree_safe (floor_ceiling big floor) 8 0 1 1 1 4 (by norm_num)
    (by simp [past,unitAt,odds]) (by simp [unitAt,odds]) eight h

end MovingUnit

#print axioms MovingUnit.eight
#print axioms MovingUnit.chain_shift
#print axioms MovingUnit.chain_weaken
#print axioms MovingUnit.tree_safe
#print axioms MovingUnit.five_forces
