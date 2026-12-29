import MovingUnit
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace MovingUnit
open Finset
open scoped Classical

noncomputable def miss (x : ℕ) : ℕ := if ∃ i, orbit x i = 1 then 0 else 1

theorem parity_pos {x : ℕ} (hx : 0 < x) (t : ℕ) : 0 < orbit x t := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [orbit,step]
    split <;> omega

theorem parity_local {x : ℕ} (hx : 0 < x) (t : ℕ)
    (odd : orbit x t % 2 ≠ 0) :
    (2*step (orbit x t))^5 ≤ 2^(10-miss x) * (orbit x t)^5 := by
  rw [step_odd odd]
  unfold miss
  split
  · have h := Nat.pow_le_pow_left (show 3*orbit x t+1 ≤ 4*orbit x t by
      have := parity_pos hx t; omega) 5
    rw [mul_pow] at h
    exact h
  · rename_i no
    have ne : orbit x t ≠ 1 := fun e => no ⟨t,e⟩
    have h := Nat.pow_le_pow_left (show 3*(3*orbit x t+1) ≤ 10*orbit x t by
      have := parity_pos hx t; omega) 5
    rw [mul_pow,mul_pow] at h
    norm_num at h ⊢
    omega

theorem parity_path {x : ℕ} (hx : 0 < x) (t : ℕ) :
    2^(5*t) * (orbit x t)^5 ≤ 2^((10-miss x)*odds x t) * x^5 := by
  induction t with
  | zero => simp [orbit, odds]
  | succ t ih =>
    rw [orbit,odds,Nat.mul_succ,pow_add]
    split
    · rename_i he
      calc
        _ = 2^(5*t) * (2*step (orbit x t))^5 := by rw [mul_pow,mul_assoc]
        _ ≤ _ := by rw [step_even he]; exact ih
    · rename_i ho
      rw [Nat.mul_succ,pow_add]
      calc
        _ = 2^(5*t) * (2*step (orbit x t))^5 := by rw [mul_pow,mul_assoc]
        _ ≤ 2^(5*t) * (2^(10-miss x) * (orbit x t)^5) :=
          Nat.mul_le_mul_left _ (parity_local hx t ho)
        _ = 2^(10-miss x) * (2^(5*t) * (orbit x t)^5) := by ring
        _ ≤ _ := by
          refine (Nat.mul_le_mul_left _ ih).trans ?_
          exact le_of_eq (by ring)

theorem parity_row {x n : ℕ} (hx : 0 < x) (cap : x ≤ 2^n) (t : ℕ) :
    t * miss x + 9*t ≤ 18 * odds x t + 10*n := by
  have e : 2^(5*t) ≤ 2^((10-miss x)*odds x t + n*5) := by
    rw [pow_add,pow_mul 2 n 5]
    exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (parity_pos hx t))).trans
      ((parity_path hx t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 5)))
  have b : 5*t ≤ (10-miss x)*odds x t + n*5 := by
    by_contra! h
    exact (not_lt_of_ge e) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  by_cases yes : ∃ i, orbit x i = 1
  · simp only [miss, if_pos yes] at b ⊢; omega
  · simp only [miss, if_neg yes] at b ⊢; omega

noncomputable def missed (n : ℕ) := ∑ i ∈ range (2^n), miss (i+1)
def mass (n t : ℕ) := ∑ i ∈ range (2^n), odds (i+1) t

theorem parity_total (n t : ℕ) :
    t * missed n + 9*t*2^n ≤ 18*mass n t + 10*n*2^n := by
  have z := sum_le_sum (s := range (2^n)) (fun i hi =>
    parity_row (Nat.succ_pos i) (show i+1 ≤ 2^n from mem_range.mp hi) t)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at z
  unfold missed mass
  simp only [Nat.succ_eq_add_one] at z
  linarith only [z]

def DensityInput : Prop := (∃ x : ℕ, 0 < x ∧ ¬ ∃ t, orbit x t = 1) →
    ∃ D N : ℕ, 0 < D ∧ ∀ n ≥ N, 2^n ≤ D * missed n

def ParityTarget : Prop := ∀ D N : ℕ, 0 < D → ∃ n ≥ N, ∃ t : ℕ,
    D*(18*mass n t + 10*n*2^n) < (9*D+1)*t*2^n

theorem parity_finish (density : DensityInput) (gate : ParityTarget)
    (x : ℕ) (hx : 0 < x) : ∃ t, orbit x t = 1 := by
  by_contra no
  obtain ⟨D,N,hD,h⟩ := density ⟨x,hx,no⟩
  obtain ⟨n,hn,t,small⟩ := gate D N hD
  have a := Nat.mul_le_mul_left t (h n hn)
  have b := Nat.mul_le_mul_left D (parity_total n t)
  linarith only [a,b,small]

def SquareRootTarget : Prop := ∃ C : ℕ, ∀ K N : ℕ, ∃ k ≥ K, ∃ n ≥ N,
    2 * mass n (k^2*n) ≤ k^2*n*2^n + C*k*n*2^n

theorem squareRoot_suffices (gate : SquareRootTarget) : ParityTarget := by
  obtain ⟨C,g⟩ := gate
  intro D N _hD
  obtain ⟨k,hk,n,hn,b⟩ := g (9*D*C+10*D+1) (N+1)
  refine ⟨n,by omega,k^2*n,?_⟩
  have pos : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk
  have gap : 9*D*C*k+10*D < k^2 := by
    have a := Nat.mul_le_mul_right k hk
    have c := Nat.mul_le_mul_left (10*D) (show 1 ≤ k by omega)
    nlinarith only [a,c,pos]
  have sharp := Nat.mul_lt_mul_of_pos_right gap
    (show 0 < n*2^n from Nat.mul_pos (lt_of_lt_of_le (Nat.succ_pos _) hn) (Nat.pow_pos (by decide : 0 < 2)))
  have weak := Nat.mul_le_mul_left (9*D) b
  linarith only [sharp,weak]

#print axioms parity_pos
#print axioms parity_local
#print axioms parity_path
#print axioms parity_row
#print axioms parity_total
#print axioms parity_finish
#print axioms squareRoot_suffices
end MovingUnit
