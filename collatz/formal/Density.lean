import Crossing
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MovingUnit
open Finset

theorem odds_le (n k : ℕ) : odds n k ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [odds]
    split <;> omega

def weight (n k : ℕ) := 5^odds n k * 3^(k - odds n k)

theorem weight_step (n k : ℕ) : weight n (k+1) =
    weight n k * (if orbit n k % 2 = 0 then 3 else 5) := by
  have le := odds_le n k
  unfold weight
  rw [odds]
  split
  · rw [show k+1-odds n k = k-odds n k + 1 by omega, pow_succ, mul_assoc]
  · rw [Nat.add_sub_add_right, pow_succ]
    ring

theorem pair_weight (n k : ℕ) :
    weight n (k+1) + weight (n+2^k) (k+1) = weight n k * 8 := by
  have h := lift_prefix n k 1
  simp only [mul_one] at h
  have eq : weight (n+2^k) k = weight n k := by
    unfold weight
    rw [h.2]
  have odd : (3:ℕ)^odds n k % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  rw [weight_step, weight_step, eq, h.1, ← Nat.left_distrib]
  congr 1
  split <;> split <;> omega

theorem block_sum (L k : ℕ) :
    ∑ i ∈ range (2^k), weight (L+i) k = 8^k := by
  induction k with
  | zero => simp [weight,odds]
  | succ k ih =>
    rw [pow_succ, Nat.mul_two, sum_range_add, ← sum_add_distrib]
    calc
      _ = ∑ i ∈ range (2^k), weight (L+i) k * 8 := by
        refine sum_congr rfl ?_
        intro i _
        rw [show L+(2^k+i) = L+i+2^k by omega]
        exact pair_weight _ _
      _ = _ := by rw [← sum_mul, ih, pow_succ]

def NoDrop (n k : ℕ) : Prop := ∀ j, j ≤ k → n ≤ orbit n j

theorem odd_density {n k : ℕ} (big : 32 ≤ n) (slow : NoDrop n k) :
    5*k ≤ 8*odds n k := by
  have h := growth (n := n) (M := 32) (t := k) (fun j hj => big.trans (slow j hj.le))
  have up := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (slow k le_rfl)).trans h) (show 0 < n by omega)
  by_cases z : odds n k = 0
  · rw [z, pow_zero, mul_one, pow_zero] at up
    by_cases k0 : k = 0
    · simp [k0]
    · have bad := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.pos_of_ne_zero k0)
      rw [pow_zero] at bad
      exact (not_lt_of_ge up bad).elim
  · have hi : (3*32+1:ℕ)^5 < 2^8*32^5 := by decide
    have lt := upper_fraction (Nat.pos_of_ne_zero z) hi up
    rw [Nat.mul_comm 5]
    exact lt.le

theorem heavy {n m : ℕ} (big : 32 ≤ n) (slow : NoDrop n (8*m)) :
    (5^5 * 3^3)^m ≤ weight n (8*m) := by
  have h := odd_density big slow
  have le := odds_le n (8*m)
  let a := odds n (8*m)
  let d := a - 5*m
  have e1 : a = 5*m+d := by dsimp only [d, a]; omega
  have e2 : 3*m = d+(8*m-a) := by dsimp only [d, a]; omega
  rw [mul_pow, ← pow_mul, ← pow_mul, e2, pow_add, ← mul_assoc]
  change _ ≤ 5^a * 3^(8*m-a)
  apply Nat.mul_le_mul_right
  rw [e1, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

open scoped Classical in
noncomputable def survivors (L k : ℕ) : Finset ℕ :=
  (range (2^k)).filter (fun i => NoDrop (L+i) k)

theorem block_bound (L m : ℕ) (big : 32 ≤ L) :
    (survivors L (8*m)).card * 84375^m ≤ 8^(8*m) := by
  classical
  rw [← block_sum L (8*m)]
  unfold survivors
  rw [card_filter, sum_mul]
  apply sum_le_sum
  intro i _
  split
  · next slow =>
      rw [one_mul]
      exact heavy (big.trans (Nat.le_add_right _ _)) slow
  · simp

theorem tiny_fraction (L : ℕ) (big : 32 ≤ L) :
    (survivors L 4096).card * 10^56 < 2^4096 := by
  have b := block_bound L 512 big
  have c : (8:ℕ)^(8*512) * 10^56 < 2^4096 * 84375^512 := by decide
  apply Nat.lt_of_mul_lt_mul_right (a := 84375^512)
  rw [Nat.mul_right_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ b) c

/-- For every finite horizon, every full block contains a survivor.
    The chosen start depends on the horizon. -/
theorem every_block (L k : ℕ) : (survivors L k).Nonempty := by
  classical
  let b := (2:ℕ)^k
  let i := b - 1 - L%b
  have pos : 0 < b := Nat.pow_pos (by decide)
  have r := Nat.mod_lt L pos
  have e : (L+i)+1 = 2^k * (L/b+1) := by
    change (L+i)+1 = b * (L/b + 1)
    rw [Nat.mul_add, Nat.mul_one]
    have key := Nat.div_add_mod L b
    dsimp only [i]
    omega
  refine ⟨i, mem_filter.mpr ⟨mem_range.mpr ?_, long_delay e⟩⟩
  change i < b
  dsimp only [i]
  omega

theorem no_uniform_deadline (L k : ℕ) :
    ∃ n ≥ L, ∀ j, j ≤ k → n ≤ orbit n j := by
  classical
  obtain ⟨i, hi⟩ := every_block L k
  exact ⟨L+i, Nat.le_add_right _ _, (mem_filter.mp hi).2⟩

end MovingUnit

#print axioms MovingUnit.odds_le
#print axioms MovingUnit.weight_step
#print axioms MovingUnit.pair_weight
#print axioms MovingUnit.block_sum
#print axioms MovingUnit.odd_density
#print axioms MovingUnit.heavy
#print axioms MovingUnit.block_bound
#print axioms MovingUnit.tiny_fraction
#print axioms MovingUnit.every_block
#print axioms MovingUnit.no_uniform_deadline
