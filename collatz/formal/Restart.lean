import ParityBridge
import Escape
import Mathlib.Tactic.IntervalCases

namespace MovingUnit
open Finset
open scoped Classical

def phiR (x : ℕ) := if x = 1 then 2 else x^10
def outR (x : ℕ) := if 2 < x then 1 else 0

def timeOut (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => timeOut x t + outR (orbit x t)

theorem local_cost {x : ℕ} (hx : 0 < x) :
    2^(9 + outR x) * phiR (step x) ≤
    2^(18 * (if x % 2 = 0 then 0 else 1)) * phiR x := by
  by_cases small : x ≤ 2
  · interval_cases x <;> decide
  have ex : x ≠ 1 := by omega
  have es : step x ≠ 1 := by unfold step; split <;> omega
  rw [phiR, phiR, if_neg ex, if_neg es, outR, if_pos (by omega : 2 < x), ← mul_pow]
  split
  · rename_i he
    rw [step_even he]; simp
  · rename_i ho
    rw [step_odd ho]
    have p := Nat.pow_le_pow_left (show 3*(3*x+1) ≤ 10*x by omega) 10
    rw [mul_pow,mul_pow] at p
    norm_num at p ⊢
    omega

theorem path_cost {x : ℕ} (hx : 0 < x) (t : ℕ) :
    2^(9*t+timeOut x t) * phiR (orbit x t) ≤ 2^(18*odds x t) * phiR x := by
  induction t with
  | zero => simp [orbit,odds,timeOut]
  | succ t ih =>
    let y := orbit x t
    let a : ℕ := if y % 2 = 0 then 0 else 1
    have o : odds x (t+1) = odds x t + a := by
      simp only [a,y,odds]; split <;> simp
    rw [o,orbit,timeOut,show 9*(t+1)+(timeOut x t+outR (orbit x t)) =
      (9*t+timeOut x t)+(9+outR (orbit x t)) by omega, pow_add, mul_assoc,
      Nat.left_distrib, pow_add 2 (18*odds x t) (18*a)]
    refine (Nat.mul_le_mul_left _ (local_cost (parity_pos hx t))).trans ?_
    change 2^(9*t+timeOut x t) * (2^(18*a)*phiR y) ≤ _
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

def bitsR (x : ℕ) := Nat.log 2 x + 1

theorem window_cost {x : ℕ} (hx : 0 < x) (t : ℕ) :
    9*t + timeOut x t ≤ 18*odds x t + 10*bitsR x := by
  have a : 0 < phiR (orbit x t) := by
    unfold phiR; split
    · decide
    · exact Nat.pow_pos (parity_pos hx t)
  have b : phiR x ≤ 2^(10*bitsR x) := by
    unfold phiR; split
    · subst x; decide
    · rw [mul_comm 10, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le _
  have e : 2^(9*t+timeOut x t) ≤ 2^(18*odds x t + 10*bitsR x) := by
    rw [pow_add 2 (18*odds x t) (10*bitsR x)]
    exact (Nat.le_mul_of_pos_right _ a).trans
      ((path_cost hx t).trans (Nat.mul_le_mul_left _ b))
  by_contra! h
  exact (not_lt_of_ge e) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)

theorem miss_window (x r t : ℕ) (hx0 : x ≠ 0) : t * miss x ≤ timeOut (orbit x r) t := by
  by_cases hit : ∃ i, orbit x i = 1
  · simp [miss,hit]
  have h (u : ℕ) : 2 < orbit (orbit x r) u ∨ x = 0 := by
    rw [← orbit_extend]
    have h1 : orbit x (r+u) ≠ 1 := fun e => hit ⟨_,e⟩
    have h2 : orbit x (r+u) ≠ 2 := by
      intro e
      exact hit ⟨r+u+1,by rw [orbit,e]; rfl⟩
    by_cases z : x = 0
    · exact Or.inr z
    have p := parity_pos (Nat.pos_of_ne_zero z) (r+u)
    omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [timeOut, Nat.succ_mul, outR, if_pos ((h t).resolve_right hx0)]
    exact Nat.add_le_add ih (by simp [miss,hit])

def statR (f : ℕ → ℕ) (n r : ℕ) := ∑ i ∈ range (2^n), f (orbit (i+1) r)

theorem restart_total (n r t : ℕ) :
    t * missed n + 9*t*2^n ≤
    18*statR (fun x => odds x t) n r + 10*statR bitsR n r := by
  have point (i : ℕ) : t * miss (i+1) + 9*t ≤
      18*odds (orbit (i+1) r) t + 10*bitsR (orbit (i+1) r) := by
    have c := window_cost (parity_pos (x:=i+1) (by omega) r) t
    have d := miss_window (i+1) r t (by omega)
    omega
  have e := sum_le_sum (s := range (2^n)) (fun i _ => point i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul] at e
  unfold statR missed
  linarith only [e]

def RestartBound : Prop := ∀ D N : ℕ, 0 < D → ∃ n ≥ N, ∃ r t : ℕ,
    D*(18*statR (fun x => odds x t) n r + 10*statR bitsR n r) < (9*D+1)*t*2^n

theorem restart_finish (density : DensityInput) (balance : RestartBound)
    (x : ℕ) (hx : 0 < x) : ∃ t, orbit x t = 1 := by
  by_contra no
  obtain ⟨D,N,hD,h⟩ := density ⟨x,hx,no⟩
  obtain ⟨n,hn,r,t,small⟩ := balance D N hD
  have a := Nat.mul_le_mul_left t (h n hn)
  have b := Nat.mul_le_mul_left D (restart_total n r t)
  linarith only [a,b,small]

def rawR (x : ℕ) := if x % 2 = 0 then x/2 else 3*x+1
def rawPath (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => rawPath (rawR x) k

theorem shortcut_head (x t : ℕ) : orbit x (t+1) = orbit (step x) t := by
  rw [Nat.add_comm,orbit_extend]; rfl

theorem raw_pair {x : ℕ} (h : x%2 ≠ 0) : rawR (rawR x) = step x := by
  have e : rawR x = 3*x+1 := by rw [rawR, if_neg h]
  rw [e, rawR, if_pos (by omega : (3*x+1)%2=0), step, if_neg h]

theorem steps_agree (x : ℕ) :
    (∃ t, orbit x t = 1) ↔ (∃ t, rawPath x t = 1) := by
  constructor
  · rintro ⟨t,e⟩
    induction t generalizing x with
    | zero => exact ⟨0,e⟩
    | succ t ih =>
      rw [shortcut_head] at e
      obtain ⟨k,hk⟩ := ih (step x) e
      by_cases h : x%2 = 0
      · exact ⟨k+1,by simpa only [rawPath,rawR,step,if_pos h] using hk⟩
      · exact ⟨k+2,by rw [rawPath,rawPath,raw_pair h]; exact hk⟩
  · rintro ⟨t,e⟩
    induction t using Nat.strong_induction_on generalizing x with
    | h t ih =>
      cases t with
      | zero => exact ⟨0,e⟩
      | succ t =>
        suffices a : ∃ s, orbit (step x) s = 1 by
          obtain ⟨s,hs⟩ := a
          exact ⟨s+1,by rw [shortcut_head,hs]⟩
        by_cases h : x%2 = 0
        · apply ih t (by omega)
          simpa only [rawPath,rawR,step,if_pos h] using e
        · cases t with
          | zero => simp only [rawPath,rawR,if_neg h] at e; omega
          | succ t =>
            rw [rawPath,rawPath,raw_pair h] at e
            exact ih t (by omega) _ e

noncomputable def rawMiss (x : ℕ) : ℕ := if ∃ t, rawPath x t = 1 then 0 else 1
def RawDensity : Prop := (∃ x : ℕ, 0 < x ∧ ¬ ∃ t, rawPath x t = 1) →
    ∃ D N : ℕ, 0 < D ∧ ∀ n ≥ N, 2^n ≤ D * ∑ i ∈ range (2^n), rawMiss (i+1)

theorem raw_input (h : RawDensity) : DensityInput := by
  rintro ⟨x,p,no⟩
  have eq : miss = rawMiss := by
    funext v
    simp only [miss,rawMiss,steps_agree]
  unfold missed
  rw [eq]
  exact h ⟨x,p,fun e => no ((steps_agree x).mpr e)⟩

def LowEntry (r w : ℕ → ℕ) : Prop := ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    d * statR bitsR n (r n) < w n * 2^n

def ShortBalance (r w : ℕ → ℕ) : Prop := ∀ d N : ℕ, ∃ n ≥ N,
    d * (2 * statR (fun x => odds x (w n)) n (r n)) ≤ (d+1) * w n * 2^n

theorem short_finish (density : RawDensity) (r w : ℕ → ℕ) (low : LowEntry r w)
    (bal : ShortBalance r w) (x : ℕ) (hx : 0 < x) : ∃ t, rawPath x t = 1 := by
  apply (steps_agree x).mp
  apply restart_finish (raw_input density) _ x hx
  intro D N _hD
  obtain ⟨M,g⟩ := low (20*D)
  obtain ⟨n,hn,h⟩ := bal (18*D) (max M N)
  refine ⟨n,le_trans (le_max_right _ _) hn,r n,w n,?_⟩
  have b := g n (le_trans (le_max_left _ _) hn)
  linarith only [b,h]

#print axioms local_cost
#print axioms path_cost
#print axioms window_cost
#print axioms miss_window
#print axioms restart_total
#print axioms restart_finish
#print axioms shortcut_head
#print axioms raw_pair
#print axioms steps_agree
#print axioms raw_input
#print axioms short_finish
end MovingUnit
