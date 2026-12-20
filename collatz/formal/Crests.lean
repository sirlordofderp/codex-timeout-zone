import Signals
import Finish

noncomputable section
namespace MovingUnit
open Finset Filter

theorem multiply_units (n i t : ℕ) :
    unitAt n (i+t) = unitAt n i * unitAt (orbit n i) t := by
  unfold unitAt
  rw [count_join,pow_add,pow_add]
  ring

theorem crest {n : ℕ} (p : 0 < n) (inj : Function.Injective (orbit n)) :
    ∃ i, ∀ t, 2^t ≤ 3^odds (orbit n i) t := by
  have z := (escape_direction p inj).1
  obtain ⟨K,hK⟩ := eventually_atTop.1 (z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  obtain ⟨i,_,big⟩ := exists_max_image (range (K+1)) (unitAt n)
    ⟨0,mem_range.mpr (by omega)⟩
  have peak (s : ℕ) : unitAt n s ≤ unitAt n i := by
    by_cases b : s ≤ K
    · exact big s (mem_range.mpr (by omega))
    · have m := big 0 (mem_range.mpr (by omega))
      have e : unitAt n 0 = 1 := by simp [unitAt,odds]
      rw [e] at m
      exact (le_of_lt (hK s (by omega))).trans m
  refine ⟨i,fun t => ?_⟩
  have u := peak (i+t)
  rw [multiply_units] at u
  have a : unitAt (orbit n i) t ≤ 1 :=
    le_of_mul_le_mul_left (by rwa [mul_one]) (unit_pos n i)
  unfold unitAt at a
  rw [div_le_iff (by positivity),one_mul] at a
  exact_mod_cast a

def CrossAll := ∀ n : ℕ, 0 < n → ∃ t, 3^odds n t < 2^t

theorem crossing_classification :
    CrossAll ↔ ∀ n : ℕ, 0 < n → ¬ Function.Injective (orbit n) := by
  constructor
  · intro h n p inj
    obtain ⟨i,peak⟩ := crest p inj
    obtain ⟨t,ht⟩ := h _ (stays_positive p i)
    exact (not_lt_of_ge (peak t)) ht
  · intro h n p
    by_contra! low
    exact h n p (no_cross_injective p low)

def ShortReturns := ∀ x k : ℕ, 0 < x → 0 < k → orbit x k = x → x ≤ 2

theorem returns_small (h : Collatz) : ShortReturns := by
  intro x k p hk back
  obtain ⟨s,hit⟩ := h x p
  have loop (i : ℕ) : orbit x (k*i) = x := by
    induction i with
    | zero => simp [orbit]
    | succ i ih => rw [Nat.mul_succ,orbit_extend,ih,back]
  have stay (i : ℕ) : orbit x (s+i) = 1 ∨ orbit x (s+i) = 2 := by
    induction i with
    | zero => exact Or.inl hit
    | succ i ih =>
      rw [← Nat.add_assoc,orbit]
      rcases ih with a|a
      · rw [a]; exact Or.inr rfl
      · rw [a]; exact Or.inl rfl
  have hs := stay (k*s-s)
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left s hk),loop] at hs
  omega

theorem dual_split : Ordinary ↔ CrossAll ∧ ShortReturns := by
  rw [ordinary_iff,crossing_classification]
  constructor
  · intro h
    refine ⟨?_, returns_small h⟩
    intro n p inj
    obtain ⟨s,hit⟩ := h n p
    have impossible := inj (((after_hit hit 1).1).trans hit.symm)
    omega
  · rintro ⟨repeats,small⟩ n p
    have back (i j : ℕ) (ij : i < j) (eq : orbit n i = orbit n j) : ReachesOne n := by
      have e : orbit (orbit n i) (j-i) = orbit n i := by
        rw [← orbit_extend,Nat.add_sub_of_le ij.le,eq]
      have pos := stays_positive p i
      have b := small _ _ pos (by omega) e
      rcases (show orbit n i = 1 ∨ orbit n i = 2 by omega) with a|a
      · exact ⟨i,a⟩
      · exact ⟨i+1,by rw [orbit,a]; rfl⟩
    have fail := repeats n p
    unfold Function.Injective at fail
    push_neg at fail
    obtain ⟨i,j,e,ne⟩ := fail
    rcases ne.lt_or_lt with l|l
    · exact back i j l e
    · exact back j i l e.symm

/-- Passing to a terminal value cannot preserve both a multiplicative inverse
    and invariance under a shift of one ternary place. -/
theorem no_absorbing_pair {F : Type} [LinearOrderedField F] (w v : F)
    (opposite : w*v = 1) (terminal : 3*w = w) : False := by
  have a := congrArg (fun z => z*v) terminal
  change 3*w*v = w*v at a
  rw [mul_assoc,opposite] at a
  norm_num at a

theorem no_least_unit {F : Type} [LinearOrderedField F] {w : F} (pos : 0 < w) :
    ∃ y, 0 < y ∧ y < w := by
  exact ⟨w/3,by positivity,by linarith⟩

end MovingUnit

#print axioms MovingUnit.multiply_units
#print axioms MovingUnit.crest
#print axioms MovingUnit.crossing_classification
#print axioms MovingUnit.returns_small
#print axioms MovingUnit.dual_split
#print axioms MovingUnit.no_absorbing_pair
#print axioms MovingUnit.no_least_unit
