import ReachLimit
import Filters
namespace MovingUnit

theorem correction_cap (y j : ℕ) : correction y j + 2^j ≤ 3^j := by
  induction j with
  | zero => simp [correction]
  | succ j ih =>
    rw [correction,pow_succ,pow_succ]
    split <;> linarith [Nat.zero_le (correction y j),Nat.zero_le ((2:ℕ)^j)]

def slopeAt (y j K : ℕ) := 2^(K-j)*3^odds y j

theorem common_scale {j K : ℕ} (y : ℕ) (hj : j ≤ K) :
    slopeAt y j K * y ≤ 2^K * orbit y j ∧
    2^K * orbit y j < slopeAt y j K * y + 3^K := by
  have base := correction_cap y j
  have ec : correction y j < 3^j := by
    have p : 0 < (2:ℕ)^j := by positivity
    omega
  have f : 2^(K-j)*correction y j < 3^K := by
    calc
      _ ≤ 3^(K-j)*correction y j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ < 3^(K-j)*3^j := Nat.mul_lt_mul_of_pos_left ec (by positivity)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hj]
  have eq : 2^K*orbit y j = slopeAt y j K*y + 2^(K-j)*correction y j := by
    unfold slopeAt
    rw [mul_assoc (2^(K-j)) (3^odds y j),← mul_add, ← ledger,
        ← mul_assoc,← pow_add,Nat.sub_add_cancel hj]
  rw [eq]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left f _⟩

theorem scale_cover {n y i j K : ℕ} (hi : i ≤ K) (hj : j ≤ K) (large : 3^K ≤ n)
    (lt : y < n) (meet : orbit n i = orbit y j) :
    2^j*3^odds n i ≤ 2^i*3^odds y j := by
  have a := (common_scale n hi).1
  have b := (common_scale y hj).2
  rw [meet] at a
  have le : slopeAt n i K ≤ slopeAt y j K := by
    by_contra! bad
    have c := Nat.mul_le_mul_right n (show slopeAt y j K+1 ≤ slopeAt n i K from bad)
    rw [add_mul, one_mul] at c
    have := Nat.mul_le_mul_left (slopeAt y j K) lt.le
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^K by positivity)
  calc
    _ = (2^i*2^j)*slopeAt n i K := by
      unfold slopeAt
      rw [show (2:ℕ)^K=2^i*2^(K-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ le
    _ = _ := by
      unfold slopeAt
      rw [show (2:ℕ)^K=2^j*2^(K-j) by rw [← pow_add,Nat.add_sub_of_le hj]]
      ac_rfl

theorem shorten_unsafe {n y k K : ℕ} (hk : k ≤ K) (large : 3^K ≤ n)
    (lt : y < n) (bad : 3^odds y k < 2^k) : orbit y k < n := by
  have b := (common_scale y hk).2
  have gap : slopeAt y k K < 2^K := by
    unfold slopeAt
    calc
      _ < 2^(K-k)*2^k := Nat.mul_lt_mul_of_pos_left bad (by positivity)
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel hk]
  have c := Nat.mul_le_mul_right n (show slopeAt y k K+1 ≤ 2^K from gap)
  rw [add_mul,one_mul] at c
  have le := Nat.mul_le_mul_left (slopeAt y k K) lt.le
  by_contra! no
  have := Nat.mul_le_mul_left ((2:ℕ)^K) no
  omega

theorem normalize_meeting {n y i j K : ℕ} (hi : i ≤ K) (hj : j ≤ K)
    (large : 3^K ≤ n) (p : 0 < y) (lt : y < n) (meet : orbit n i = orbit y j) :
    ∃ z d, 0 < z ∧ z < n ∧ d ≤ j ∧ orbit n i = orbit z d ∧
      (∀ h ≤ d, 2^h ≤ 3^odds z h) ∧ 2^d*3^odds n i ≤ 2^i*3^odds z d := by
  induction j using Nat.strong_induction_on generalizing y with
  | h j ih =>
    by_cases ok : ∀ k ≤ j, 2^k ≤ 3^odds y k
    · exact ⟨y,j,p,lt,le_rfl,meet,ok,scale_cover hi hj large lt meet⟩
    push_neg at ok
    obtain ⟨k,hk,bad⟩ := ok
    have kp : 0 < k := by
      by_contra! no
      rw [show k=0 by omega,odds,pow_zero,pow_zero] at bad
      omega
    have e : orbit n i = orbit (orbit y k) (j-k) := by
      rw [← orbit_extend,Nat.add_sub_of_le hk,meet]
    obtain ⟨z,d,a,b,c,f,g,h⟩ := ih (j-k) (by omega) (by omega) (stays_positive p k)
      (shorten_unsafe (hk.trans hj) large lt bad) e
    exact ⟨z,d,a,b,by omega,f,g,h⟩

theorem bounded_meeting_ban {n y i j K : ℕ} (hi : i ≤ K) (hj : j ≤ K)
    (large : 3^K ≤ n) (p : 0 < y) (lt : y < n) (meet : orbit n i = orbit y j) :
    ¬ LeastAbove n ∧ ¬ LeastMiss n := by
  obtain ⟨z,d,a,b,_,e,s,c⟩ := normalize_meeting hi hj large p lt meet
  exact forbid_transfer a b e s c

theorem window_27 {n y i j : ℕ} (hi : i ≤ 27) (hj : j ≤ 27)
    (large : 10259603128320 ≤ n) (p : 0 < y) (lt : y < n)
    (meet : orbit n i = orbit y j) : ¬ LeastAbove n ∧ ¬ LeastMiss n :=
  bounded_meeting_ban hi hj (le_trans (by decide) large) p lt meet
end MovingUnit

#print axioms MovingUnit.correction_cap
#print axioms MovingUnit.common_scale
#print axioms MovingUnit.scale_cover
#print axioms MovingUnit.shorten_unsafe
#print axioms MovingUnit.normalize_meeting
#print axioms MovingUnit.bounded_meeting_ban
#print axioms MovingUnit.window_27
