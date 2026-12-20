import PulseCount

noncomputable section
namespace MovingUnit
open Finset

def delayed (a b k r : ℕ) :=
  (range (2^k)).filter (fun i => hits (a+b*i) k ≤ r)

theorem count_weight {a b k r : ℕ} (odd : b%2 = 1) :
    ((delayed a b k r).card : ℝ) * (1/20:ℝ)^r ≤ (197/100:ℝ)^k := by
  have h : ∑ _i ∈ delayed a b k r, ((1:ℝ)/20)^r * Real.sqrt 3 ≤
      ∑ i ∈ range (2^k), potential (a+b*i) k := by
    unfold delayed
    rw [sum_filter]
    refine sum_le_sum ?_
    intro i _
    unfold potential
    split
    · rename_i l
      exact mul_le_mul
        (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num) l)
        (energy_floor _) (by positivity) (by positivity)
    · exact mul_nonneg (by positivity) (le_trans (Real.sqrt_nonneg _) (energy_floor _))
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at h
  exact le_of_mul_le_mul_right (h.trans (odd_block odd a k)) (by positivity)

theorem delay_bound (a b k r : ℕ) (odd : b%2 = 1) :
    (delayed a b k r).card * 100^k ≤ 20^r * 197^k := by
  have e := count_weight (a:=a) (k:=k) (r:=r) odd
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_div_iff (by positivity) (by positivity),mul_comm ((197:ℝ)^k)] at e
  exact_mod_cast e

theorem pulse_or_drop {n k : ℕ} (big : 128 ≤ n) (h : 5 ≤ hits n k) :
    ∃ i ≤ k, orbit n i < n :=
  five_forces big (hits_chain n k 5 0 (by simpa [hits] using h))

theorem rare_delay (a b : ℕ) (odd : b%2 = 1) :
    (delayed a b 4096 4).card * 10^21 < 2^4096 := by
  have e := delay_bound a b 4096 4 odd
  have g : (20:ℕ)^4 * 197^4096 * 10^21 < 2^4096 * 100^4096 := by decide
  apply Nat.lt_of_mul_lt_mul_right (a:=100^4096)
  rw [Nat.mul_right_comm]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ e) g

theorem uncrossed_few {n k : ℕ} (h : ∀ t ≤ k, 2^t ≤ 3^odds n t) : hits n k ≤ 4 := by
  have cap : Ceiling n k := by
    intro t ht _
    have c : (2:ℝ)^t ≤ 3^odds n t := by exact_mod_cast h t ht
    have l : unitAt n t ≤ 1 := by
      unfold unitAt
      rw [div_le_iff (by positivity),one_mul]
      exact c
    linarith
  by_contra! many
  have ch : Chain n 1 k 5 := hits_chain n k 5 0 (by rw [hits]; omega)
  exact tree_safe cap 8 0 1 1 1 4 (by norm_num)
    (by simp [past,unitAt,odds]) (by simp [unitAt,odds]) eight ch

theorem delayed_in_every_block (a k : ℕ) : (delayed a 1 k 4).Nonempty := by
  let b := (2:ℕ)^k
  let i := b-1-a%b
  have bp : 0 < b := Nat.pow_pos (by decide)
  have r := Nat.mod_lt a bp
  have eq : a+i+1 = 2^k*(a/b+1) := by
    change a+i+1 = b*(a/b+1)
    rw [Nat.mul_add,mul_one]
    have key := Nat.div_add_mod a b
    dsimp only [i]
    omega
  refine ⟨i,mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩⟩
  · change i < b
    dsimp only [i]
    omega
  · rw [one_mul]
    apply uncrossed_few
    intro t ht
    have e : a+i+1 = 2^t*(2^(k-t)*(a/b+1)) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ht,eq]
    rw [(odd_run e).2]
    exact Nat.pow_le_pow_left (by decide) _

end MovingUnit

#print axioms MovingUnit.count_weight
#print axioms MovingUnit.delay_bound
#print axioms MovingUnit.pulse_or_drop
#print axioms MovingUnit.rare_delay
#print axioms MovingUnit.uncrossed_few
#print axioms MovingUnit.delayed_in_every_block
