import Dual

noncomputable section
namespace MovingUnit
open Finset

def Pulse (n t : ℕ) := past n t < 5 * unitAt n t

theorem hit_pulse {n t : ℕ} (hit : orbit n t = 1) : Pulse n t := by
  have h := mass_identity n t
  rw [hit, Nat.cast_one] at h
  unfold Pulse
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem pulse_upper {n t : ℕ} (p : 0 < n) (miss : ¬ ReachesOne n) (h : Pulse n t) :
    8 * past n t < 5 * (4*(n:ℝ)+1) := by
  have lo : 3 ≤ orbit n t := by
    have one : orbit n t ≠ 1 := fun e => miss ⟨t,e⟩
    have two : orbit n t ≠ 2 := fun e => miss ⟨t+1,by rw [orbit,e]; rfl⟩
    have := stays_positive p t
    omega
  have x : (3:ℝ) ≤ orbit n t := by exact_mod_cast lo
  have e := mass_identity n t
  unfold Pulse at h
  nlinarith only [e,h,mul_le_mul_of_nonneg_right x (unit_pos n t).le]

theorem pulse_growth {n : ℕ} {f : ℕ → ℕ} (start : 1 ≤ f 0)
    (inc : StrictMono f) (k : ℕ) (h : ∀ i < k, Pulse n (f i)) :
    ((6:ℝ)/5)^k ≤ past n (f k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    have r : past n 1 = 1 := by simp [past,unitAt,odds]
    exact r.ge.trans (past_mono n start)
  | succ k ih =>
    have prev := ih (fun i hi => h i (by omega))
    have grow := h k (by omega)
    unfold Pulse at grow
    have more := past_mono n (show f k + 1 ≤ f (k+1) from inc k.lt_succ_self)
    have add : past n (f k+1) = past n (f k) + unitAt n (f k) := sum_range_succ _ _
    rw [add] at more
    rw [pow_succ]
    linarith only [prev, grow, more]

def Many (n k : ℕ) := ∃ f : ℕ → ℕ, 1 ≤ f 0 ∧ StrictMono f ∧ ∀ i ≤ k, Pulse n (f i)

theorem many_iff {n k : ℕ} (p : 0 < n)
    (cap : 5 * (4*(n:ℝ)+1) ≤ 8 * ((6:ℝ)/5)^k) :
    Many n k ↔ ReachesOne n := by
  constructor
  · rintro ⟨f,start,inc,h⟩
    by_contra miss
    have u := pulse_upper p miss (h k le_rfl)
    have l := pulse_growth (n:=n) start inc k (fun i hi => h i hi.le)
    linarith only [u,l,cap]
  · rintro ⟨s,hit⟩
    refine ⟨fun i => s+2*(i+1),by change 1 ≤ s+2*(0+1); omega,?_,?_⟩
    · intro a b ab
      dsimp
      omega
    · exact fun i _ => hit_pulse (after_hit hit (i+1)).1

theorem pulse_form : Ordinary ↔ ∀ n : ℕ, 0 < n → ∀ k, Many n k := by
  rw [ordinary_iff]
  constructor
  · intro h n p k
    obtain ⟨s,hit⟩ := h n p
    refine ⟨fun i => s+2*(i+1),by change 1 ≤ s+2*(0+1); omega,?_,?_⟩
    · intro a b ab
      dsimp
      omega
    · exact fun i _ => hit_pulse (after_hit hit (i+1)).1
  · intro h n p
    have u := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 6/5)
    obtain ⟨k,hk⟩ := (Filter.eventually_atTop.1
      (u.eventually (Filter.eventually_ge_atTop (5 * (4*(n:ℝ)+1)))) )
    exact (many_iff (k:=k) p (by have z := hk k le_rfl; linarith)).mp (h n p k)

end MovingUnit

#print axioms MovingUnit.hit_pulse
#print axioms MovingUnit.pulse_upper
#print axioms MovingUnit.pulse_growth
#print axioms MovingUnit.many_iff
#print axioms MovingUnit.pulse_form
