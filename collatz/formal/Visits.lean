import Density
import Escape

/- Trevor Ponto's moving-unit question. Analysis and verification by Codex.
   Finite packing along an injective orbit, without a probabilistic model. -/
namespace MovingUnit
open Finset

theorem endpoint_bound (n k : ℕ) :
    2^k * orbit n k ≤ 3^odds n k * (n+2^k) := by
  induction k with
  | zero => simp [orbit, odds]
  | succ k ih =>
    rw [orbit, odds, pow_succ, mul_assoc]
    have h : 1 ≤ (3:ℕ)^odds n k := Nat.pow_pos (by decide)
    have b := Nat.mul_le_mul_right (2^k) h
    by_cases e : orbit n k % 2 = 0
    · rw [if_pos e, step_even e]
      exact ih.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)) _))
    · rw [if_neg e, step_odd e, pow_succ]
      nlinarith only [b, ih, Nat.zero_le (2^k)]

theorem light_image {x m : ℕ} (small : x < 32^m) (light : odds x (5*m) ≤ 3*m) :
    orbit x (5*m) < 2*27^m := by
  have s : x < 2^(5*m) := by rw [pow_mul]; exact small
  have c : 3^odds x (5*m) ≤ 27^m := by
    have b := Nat.pow_le_pow_right (by decide : 0 < 3) light
    rw [pow_mul 3 3] at b
    exact b
  apply Nat.lt_of_mul_lt_mul_left (a := (2:ℕ)^(5*m))
  calc
    _ ≤ _ := endpoint_bound x (5*m)
    _ ≤ 27^m*(x+2^(5*m)) := Nat.mul_le_mul_right _ c
    _ < 27^m*(2^(5*m)+2^(5*m)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right s _) (Nat.pow_pos (by decide))
    _ = _ := by ring

theorem heavy_cost {x m : ℕ} (h : 3*m ≤ odds x (5*m)) :
    1125^m ≤ weight x (5*m) := by
  let d := odds x (5*m) - 3*m
  have le := odds_le x (5*m)
  have eq : odds x (5*m) = 3*m+d := by dsimp only [d]; omega
  have sum : 2*m = d+(5*m-odds x (5*m)) := by dsimp only [d]; omega
  change (5^3 * 3^2)^m ≤ 5^odds x (5*m) * 3^(5*m - odds x (5*m))
  rw [mul_pow, ← pow_mul, ← pow_mul, sum, pow_add, ← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [eq, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)

theorem heavy_count {s : Finset ℕ} {m : ℕ}
    (small : ∀ x ∈ s, x < 32^m) (large : ∀ x ∈ s, 3*m ≤ odds x (5*m)) :
    s.card ≤ 30^m := by
  have sub : s ⊆ range (2^(5*m)) := by
    intro i hi
    rw [mem_range, pow_mul]
    exact small i hi
  have total := block_sum 0 (5*m)
  simp only [zero_add] at total
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 1125) (n := m))
  calc
    s.card * 1125^m = ∑ _i ∈ s, 1125^m := by simp
    _ ≤ ∑ i ∈ s, weight i (5*m) := sum_le_sum fun i hi => heavy_cost (large i hi)
    _ ≤ ∑ i ∈ range (2^(5*m)), weight i (5*m) :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = 8^(5*m) := total
    _ ≤ _ := by
      rw [pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) _

theorem visit_bound {n : ℕ} (inj : Function.Injective (orbit n)) (m : ℕ)
    (S : Finset ℕ) (small : ∀ i ∈ S, orbit n i < 32^m) :
    S.card ≤ 3*30^m := by
  let P := fun i => odds (orbit n i) (5*m) ≤ 3*m
  let A := S.filter P
  let B := S.filter fun i => ¬ P i
  have split_card : A.card + B.card = S.card := by
    have h := sum_filter_add_sum_filter_not S P (fun _ => 1 : ℕ → ℕ)
    simpa [A, B] using h
  let f (i : ℕ) := orbit n (i+5*m)
  have fi : Function.Injective f := fun _ _ h => Nat.add_right_cancel (inj h)
  have sub : A.image f ⊆ range (2*27^m) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨mem, few⟩ := mem_filter.mp hi
    rw [mem_range]
    dsimp only [f]
    rw [orbit_extend]
    exact light_image (small i mem) few
  have ha := card_le_card sub
  rw [card_image_of_injective A fi, card_range] at ha
  have hb : (B.image (orbit n)).card ≤ 30^m := by
    apply heavy_count
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact small i (mem_filter.mp hi).1
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (lt_of_not_ge (mem_filter.mp hi).2).le
  rw [card_image_of_injective B inj] at hb
  have le := Nat.pow_le_pow_left (by decide : 27 ≤ 30) m
  omega

end MovingUnit

#print axioms MovingUnit.endpoint_bound
#print axioms MovingUnit.light_image
#print axioms MovingUnit.heavy_cost
#print axioms MovingUnit.heavy_count
#print axioms MovingUnit.visit_bound
