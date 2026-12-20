import Lamp

noncomputable section
namespace MovingUnit
open Finset

def stateRatio (n t : ℕ) := past n t / unitAt n t

theorem pulse_ratio (n t : ℕ) : Pulse n t ↔ stateRatio n t < 5 := by
  unfold Pulse stateRatio
  rw [div_lt_iff (unit_pos n t)]

theorem ratio_step (n t : ℕ) :
    stateRatio n (t+1) = if orbit n t % 2 = 0 then (stateRatio n t + 1)/2
    else 3*(stateRatio n t + 1)/2 := by
  have nz := (unit_pos n t).ne'
  unfold stateRatio
  rw [mass_next,next_unit]
  split <;> field_simp <;> ring_nf
  simp

def hits (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => hits n j + if stateRatio n (j+1) < 5 then 1 else 0

theorem hits_mono (n : ℕ) : Monotone (hits n) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [hits]
  omega

theorem hits_chain (n k : ℕ) (r i : ℕ) (h : hits n i + r ≤ hits n k) :
    Chain n (i+1) k r := by
  induction r generalizing i with
  | zero => exact True.intro
  | succ r ih =>
    have ex : ∃ j, hits n i < hits n j := ⟨k,by omega⟩
    let j := Nat.find ex
    have lt : hits n i < hits n j := Nat.find_spec ex
    have ij : i < j := lt_of_not_ge (fun le => (not_lt.mpr (hits_mono n le)) lt)
    have jk : j ≤ k := Nat.find_min' ex (m:=k) (by omega)
    have e : hits n j = hits n (j-1) + if stateRatio n j < 5 then 1 else 0 := by
      have a := hits.eq_2 n (j-1)
      rwa [Nat.succ_eq_add_one,show j-1+1=j by omega] at a
    have le : ¬hits n i < hits n (j-1) :=
      Nat.find_min ex (show j-1 < j by omega)
    split at e
    · rename_i sig
      exact ⟨j,ij,jk,(pulse_ratio _ _).mpr sig,ih j (by omega)⟩
    · omega

theorem lift_state (n t q : ℕ) :
    stateRatio (n+2^t*q) t = stateRatio n t ∧ hits (n+2^t*q) t = hits n t := by
  induction t generalizing q with
  | zero => simp [stateRatio,past,hits]
  | succ t ih =>
    rw [pow_succ,Nat.mul_assoc]
    have l := ih (2*q)
    have e := (lift_prefix n t (2*q)).1
    have even : orbit (n+2^t*(2*q)) t % 2 = orbit n t % 2 := by
      rw [e, ← Nat.mul_assoc, Nat.mul_right_comm (3^odds n t)]
      omega
    have same : stateRatio (n+2^t*(2*q)) (t+1) = stateRatio n (t+1) := by
      rw [ratio_step,ratio_step n,even,l.1]
    refine ⟨same,?_⟩
    rw [hits,hits,l.2,same]

def potential (n t : ℕ) := ((1:ℝ)/20)^hits n t * energy (stateRatio n t)

theorem potential_next (n t : ℕ) :
    potential n (t+1) = ((1:ℝ)/20)^hits n t * cost (stateRatio n (t+1)) := by
  unfold potential cost
  rw [hits,pow_add,mul_assoc]
  split <;> simp

theorem paired_cost {b : ℕ} (odd : b%2 = 1) (n t : ℕ) :
    potential n (t+1) + potential (n+2^t*b) (t+1) ≤
    (197/100) * potential n t := by
  have l := lift_state n t b
  have u := (lift_prefix n t b).1
  have v : 3^odds n t * b % 2 = 1 := by
    rw [Nat.mul_mod,Nat.pow_mod,odd]
    simp
  rw [potential_next,potential_next,l.2,← mul_add]
  unfold potential
  rw [mul_left_comm (197/100:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [ratio_step,ratio_step (n+2^t*b),u,l.1]
  by_cases h : orbit n t % 2 = 0
  · rw [if_pos h,if_neg (by omega)]
    exact pair_energy _
  · rw [if_neg h,if_pos (by omega),add_comm]
    exact pair_energy _

theorem odd_block {b : ℕ} (odd : b%2 = 1) (a k : ℕ) :
    ∑ i ∈ range (2^k), potential (a+b*i) k ≤ (197/100)^k * Real.sqrt 3 := by
  induction k with
  | zero => simp [potential, hits, energy, stateRatio, past]; norm_num
  | succ k ih =>
    rw [pow_succ (2:ℕ),Nat.mul_two,sum_range_add,← sum_add_distrib]
    calc
      _ ≤ ∑ i ∈ range (2^k), (197/100:ℝ) * potential (a+b*i) k := by
        refine sum_le_sum ?_
        intro i _
        rw [show a+b*(2^k+i) = a+b*i+2^k*b by ring]
        exact paired_cost odd _ _
      _ ≤ _ := by
        rw [← mul_sum,pow_succ',mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (by norm_num)

end MovingUnit

#print axioms MovingUnit.pulse_ratio
#print axioms MovingUnit.ratio_step
#print axioms MovingUnit.hits_mono
#print axioms MovingUnit.hits_chain
#print axioms MovingUnit.lift_state
#print axioms MovingUnit.potential_next
#print axioms MovingUnit.paired_cost
#print axioms MovingUnit.odd_block
