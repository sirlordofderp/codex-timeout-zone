import UnitSum

namespace MovingUnit
open Finset

/-- The multiplier 3^a / 2^t is at most D times (t+1)^(129/128).
    This definition uses integers only. -/
def Slow (n D t : ℕ) : Prop :=
  (3^odds n t)^128 ≤ (2^t*D)^128 * (t+1)^129

theorem slow_in_block {n D m t : ℕ} (h : Slow n D t) (ht : t < 31^m) :
    3^odds n t ≤ 2^t*(D*32^m) := by
  have k : (t+1)^129 ≤ (32^m)^128 := by
    apply (Nat.pow_le_pow_left ht 129).trans
    rw [← pow_mul, ← pow_mul, Nat.mul_comm m 129, Nat.mul_comm m 128, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  by_contra! no
  have u := h.trans (Nat.mul_le_mul_left _ k)
  rw [← mul_pow, mul_assoc] at u
  exact (not_lt_of_ge u) (Nat.pow_lt_pow_left no (by decide))

theorem scale_covers (n D : ℕ) :
    ∃ d : ℕ, (n:ℝ) * Real.exp 480 * D < 32^d := by
  obtain ⟨d,hd⟩ := exists_nat_gt ((n:ℝ)*Real.exp 480*D)
  refine ⟨d, hd.trans ?_⟩
  exact_mod_cast Nat.lt_pow_self (by decide : 1 < 32) d

theorem slow_small {n D d t m : ℕ}
    (scale : (n:ℝ)*Real.exp 480*D < 32^d)
    (pos : 0 < n) (inj : Function.Injective (orbit n))
    (h : Slow n D t) (ht : t < 31^m) : orbit n t < 32^(d+m) := by
  have c := scaled_ceiling pos inj t
  have e : (3:ℝ)^odds n t ≤ 2^t*((D:ℝ)*32^m) := by exact_mod_cast slow_in_block h ht
  have eq : (orbit n t : ℝ) * 2^t = scaled n t * 3^odds n t := by
    unfold scaled unitAt
    field_simp
    ring
  have bound : (orbit n t : ℝ) < 32^(d+m) := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2^t by positivity)
    calc
      _ = _ := eq
      _ ≤ _ := mul_le_mul c e (by positivity) (by positivity)
      _ = ((n:ℝ)*Real.exp 480*D)*(32^m*2^t) := by ring
      _ < 32^d*(32^m*2^t) := mul_lt_mul_of_pos_right scale (by positivity)
      _ = _ := by rw [pow_add]; ring
  exact_mod_cast bound

theorem sparse_slow {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n)) (D : ℕ) :
    ∃ C : ℕ, ∀ m : ℕ, ∀ S : Finset ℕ,
      (∀ t ∈ S, t < 31^m ∧ Slow n D t) → S.card ≤ C * 30^m := by
  obtain ⟨d,scale⟩ := scale_covers n D
  refine ⟨3*30^d, ?_⟩
  intro m S h
  rw [mul_assoc, ← pow_add]
  exact visit_bound inj (d+m) S fun t ht =>
    slow_small scale pos inj (h t ht).2 (h t ht).1

theorem dominates (B : ℕ) : ∃ m : ℕ, B*30^m < 31^m := by
  refine ⟨22*B, ?_⟩
  rw [pow_mul, pow_mul]
  have h := Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_self (by decide : 1 < 2) B)
    (Nat.pow_pos (by decide : 0 < (30:ℕ)^22) (n := B))
  rw [← mul_pow] at h
  exact h.trans_le (Nat.pow_le_pow_left (by decide) _)

theorem frequent_growth {n : ℕ} (pos : 0 < n) (inj : Function.Injective (orbit n))
    (D K : ℕ) : ∃ t ≥ K, (2^t*D)^128 * (t+1)^129 < (3^odds n t)^128 := by
  obtain ⟨C,h⟩ := sparse_slow pos inj D
  obtain ⟨m,hm⟩ := dominates (C+K)
  by_contra! no
  let S := (range (31^m)).filter (fun t => K ≤ t)
  have upper : S.card ≤ C * 30^m := by
    apply h m S
    intro t ht
    obtain ⟨a,b⟩ := mem_filter.mp ht
    exact ⟨mem_range.mp a, no t b⟩
  have sub : range (31^m) ⊆ S ∪ range K := by
    intro t ht
    rcases le_or_lt K t with h₁ | h₂
    · exact mem_union_left _ (mem_filter.mpr ⟨ht, h₁⟩)
    · exact mem_union_right _ (mem_range.mpr h₂)
  have u := (card_le_card sub).trans (card_union_le S (range K))
  rw [card_range, card_range] at u
  have k : K ≤ K*30^m := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  rw [add_mul] at hm
  omega

end MovingUnit

#print axioms MovingUnit.slow_in_block
#print axioms MovingUnit.scale_covers
#print axioms MovingUnit.slow_small
#print axioms MovingUnit.sparse_slow
#print axioms MovingUnit.dominates
#print axioms MovingUnit.frequent_growth
