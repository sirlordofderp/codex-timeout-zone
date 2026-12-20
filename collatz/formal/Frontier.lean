import Density
import Escape

namespace MovingUnit

def ReachesOne (n : ℕ) : Prop := ∃ k, orbit n k = 1
def Collatz : Prop := ∀ n, 0 < n → ReachesOne n

theorem stays_positive {n : ℕ} (pos : 0 < n) (k : ℕ) : 0 < orbit n k := by
  induction k with
  | zero => exact pos
  | succ k ih =>
    rw [orbit, step]
    split <;> omega

theorem least_failure (bad : ¬ Collatz) :
    ∃ n, 2 ≤ n ∧ ¬ ReachesOne n ∧ (∀ m, 0 < m → m < n → ReachesOne m) ∧
      ∀ t, n ≤ orbit n t := by
  classical
  have any_bad : ∃ n, 0 < n ∧ ¬ ReachesOne n := by
    by_contra! all
    exact bad all
  let n := Nat.find any_bad
  have pos : 0 < n := (Nat.find_spec any_bad).1
  have miss : ¬ ReachesOne n := (Nat.find_spec any_bad).2
  have small : ∀ m, 0 < m → m < n → ReachesOne m := by
    intro m pm lt
    by_contra no
    exact Nat.find_min any_bad lt ⟨pm, no⟩
  have ne : n ≠ 1 := fun eq => miss ⟨0,eq⟩
  refine ⟨n, by omega, miss, small, ?_⟩
  intro t
  by_contra! drop
  obtain ⟨j, h⟩ := small _ (stays_positive pos t) drop
  exact miss ⟨t+j, (orbit_extend n t j).trans h⟩

theorem no_drop_alternatives {n : ℕ} (big : 2^71 ≤ n)
    (floor : ∀ t, n ≤ orbit n t) :
    (∀ t, t < 114208327604 ∨ odds n t < 72057431991 → 2^t ≤ 3^odds n t) ∧
    (((∀ t, 2^t ≤ 3^odds n t) ∧ Function.Injective (orbit n) ∧
      (∀ B, ∃ k, ∀ t ≥ k, B < orbit n t)) ∨
      (∃ j, First n j ∧ 114208327604 ≤ j ∧ 72057431991 ≤ odds n j)) := by
  classical
  have pos : 0 < n := lt_of_lt_of_le (by decide) big
  have large := fun t => large_prefix (t := t) big (fun j _ => floor j)
  constructor
  · intro t short
    by_contra! cross
    obtain ⟨x,y⟩ := large t cross
    omega
  · by_cases h : ∃ t, 3^odds n t < 2^t
    · exact Or.inr ⟨Nat.find h, ⟨Nat.find_spec h, fun _ lt =>
        le_of_not_gt (Nat.find_min h lt)⟩, large _ (Nat.find_spec h)⟩
    · have low : ∀ t, 2^t ≤ 3^odds n t :=
        fun t => le_of_not_gt (fun cross => h ⟨t,cross⟩)
      exact Or.inl ⟨low, no_cross_injective pos low, no_cross_escapes pos low⟩

/-- The initial segment premise is an input, not a claim to have verified it. -/
theorem counterexample_test
    (initial : ∀ n, 0 < n → n < 2^71 → ReachesOne n) (bad : ¬ Collatz) :
    ∃ n, 2^71 ≤ n ∧ ¬ ReachesOne n ∧ (∀ t, n ≤ orbit n t) ∧
      ((∀ B, ∃ k, ∀ t ≥ k, B < orbit n t) ∨
        ∃ j, First n j ∧ 114208327604 ≤ j ∧ 72057431991 ≤ odds n j) := by
  obtain ⟨n,pos,miss,_,floor⟩ := least_failure bad
  have big : 2^71 ≤ n := le_of_not_gt fun h => miss (initial n (by omega) h)
  refine ⟨n,big,miss,floor,?_⟩
  rcases (no_drop_alternatives big floor).2 with left | right
  · exact Or.inl left.2.2
  · exact Or.inr right

end MovingUnit

#print axioms MovingUnit.stays_positive
#print axioms MovingUnit.least_failure
#print axioms MovingUnit.no_drop_alternatives
#print axioms MovingUnit.counterexample_test
