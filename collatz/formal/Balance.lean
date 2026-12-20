import Windows

namespace MovingUnit

def Evenly (n K : ℕ) : Prop :=
  ∀ i j t, i+t ≤ K → j+t ≤ K → odds (orbit n i) t ≤ odds (orbit n j) t + 1

theorem ordered_blocks {n K i j L : ℕ} (h : Evenly n K) (hi : i+L ≤ K) (hj : j+L ≤ K) :
    (∀ t ≤ L, odds (orbit n i) t ≤ odds (orbit n j) t) ∨
    (∀ t ≤ L, odds (orbit n j) t ≤ odds (orbit n i) t) := by
  have never (a b s t : ℕ) (ha : a+L ≤ K) (hb : b+L ≤ K) (hs : s ≤ t) (ht : t ≤ L)
      (x : odds (orbit n b) s < odds (orbit n a) s)
      (y : odds (orbit n a) t < odds (orbit n b) t) : False := by
    have e := h (b+s) (a+s) (t-s) (by omega) (by omega)
    rw [orbit_extend,orbit_extend] at e
    have f := count_join (orbit n a) s (t-s)
    have g := count_join (orbit n b) s (t-s)
    rw [Nat.add_sub_of_le hs] at f g
    omega
  by_contra! no
  obtain ⟨⟨s,hs,x⟩,⟨t,ht,y⟩⟩ := no
  rcases le_total s t with st | ts
  · exact never i j s t hi hj st ht x y
  · exact never j i t s hj hi ts hs y x

open Finset

def score (x L : ℕ) := ∑ t ∈ range L, odds x (t+1)

theorem score_span {n K i j L : ℕ} (h : Evenly n K) (hi : i+L ≤ K) (hj : j+L ≤ K) :
    score (orbit n i) L ≤ score (orbit n j) L + L := by
  have e := sum_le_sum (s := range L) (fun t ht =>
    h i j (t+1) (by have := mem_range.mp ht; omega) (by have := mem_range.mp ht; omega))
  simpa [score, sum_add_distrib] using e

theorem score_rigid {x y L : ℕ} (le : ∀ t ≤ L, odds x t ≤ odds y t)
    (eq : score x L = score y L) : ∀ t ≤ L, odds x t = odds y t := by
  intro t ht
  cases t with
  | zero => rfl
  | succ t =>
    by_contra ne
    have small : score x L < score y L := by
      unfold score
      exact sum_lt_sum (fun j hj => le (j+1) (mem_range.mp hj))
        ⟨t,mem_range.mpr ht,lt_of_le_of_ne (le _ ht) ne⟩
    exact (ne_of_lt small) eq

theorem balance_limit {n K L J : ℕ} (h : Evenly n K)
    (room : J+L ≤ K) (uniq : ∀ i ≤ J, ∀ j ≤ J,
      (∀ t ≤ L, odds (orbit n i) t = odds (orbit n j) t) → orbit n i = orbit n j)
    (diff : ∀ i j, i < j → j ≤ J → orbit n i ≠ orbit n j) : J ≤ L := by
  let S := range (J+1)
  let f := fun i => score (orbit n i) L
  obtain ⟨u,hu,minimal⟩ := exists_min_image S f ⟨0,mem_range.mpr (by omega)⟩
  have uJ : u ≤ J := Nat.le_of_lt_succ (mem_range.mp hu)
  let key := fun i => f i - f u
  have sub : S.image key ⊆ range (L+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have iJ : i ≤ J := Nat.le_of_lt_succ (mem_range.mp hi)
    have bound : f i ≤ f u + L := score_span h (by omega) (by omega)
    apply mem_range.mpr
    dsimp only [key]
    omega
  have inj : Set.InjOn key ↑S := by
    intro i hi j hj eq
    have iJ : i ≤ J := Nat.le_of_lt_succ (mem_range.mp hi)
    have jJ : j ≤ J := Nat.le_of_lt_succ (mem_range.mp hj)
    have same : f i = f j := by
      have := minimal i hi
      have := minimal j hj
      dsimp only [key] at eq
      omega
    have equal : orbit n i = orbit n j := by
      apply uniq i iJ j jJ
      rcases ordered_blocks (i:=i) (j:=j) (L:=L) h (by omega) (by omega) with a|a
      · exact score_rigid a same
      · exact fun t ht => (score_rigid a same.symm t ht).symm
    rcases lt_trichotomy i j with lt|e|gt
    · exact False.elim (diff i j lt jJ equal)
    · exact e
    · exact False.elim (diff j i gt iJ equal.symm)
  have c := card_le_card sub
  rw [card_image_iff.mpr inj, card_range] at c
  rw [card_range] at c
  omega

theorem forced_repeat {n m : ℕ} (p : 0 < n) (hm : 1 ≤ m)
    (small : n < 2^(2*m-1)) (h : Evenly n (10*m)) :
    ∃ i j, i < j ∧ j ≤ 5*m ∧ orbit n i = orbit n j := by
  by_contra! diff
  have bd : ∀ i ≤ 5*m, orbit n i ≤ 2^(3*m+(2*m-1)) :=
    fun i hi => (window_ceiling small hi).le
  have := balance_limit (L:=3*m+(2*m-1)) (J:=5*m) h (by omega)
    (fun i hi j hj => prefix_unique (stays_positive p i) (stays_positive p j)
      (bd i hi) (bd j hj)) diff
  omega

end MovingUnit

#print axioms MovingUnit.ordered_blocks
#print axioms MovingUnit.score_span
#print axioms MovingUnit.score_rigid
#print axioms MovingUnit.balance_limit
#print axioms MovingUnit.forced_repeat
