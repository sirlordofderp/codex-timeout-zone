import CycleFloor

namespace MovingUnit

structure LoopData (m p : ℕ) : Prop where
  big : 2 ≤ m
  period : 0 < p
  returns : orbit m p = m
  simple : distinctTurn m p
  least : ∀ j, m ≤ orbit m j

theorem find_loop {n : ℕ} (big : 2 ≤ n)
    (miss : ¬ dropsFrom n) (rep : ¬Function.Injective (orbit n)) :
    ∃ m p, n ≤ m ∧ LoopData m p := by
  classical
  have pair : ∃ i j, i < j ∧ orbit n i = orbit n j := by
    by_contra! no
    apply rep
    intro i j eq
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i j h eq)
    · exact h
    · exact False.elim (no j i h eq.symm)
  obtain ⟨i,j,lt,same⟩ := pair
  have has : ∃ m, ∃ t, orbit (orbit n i) t = m := ⟨_,0,rfl⟩
  let m := Nat.find has
  obtain ⟨t,et⟩ := Nat.find_spec has
  change orbit (orbit n i) t = m at et
  have low : ∀ s, m ≤ orbit m s := by
    intro s
    exact Nat.find_min' has ⟨t+s, by rw [orbit_extend,et]⟩
  have ge : n ≤ m := by
    by_contra! h
    exact miss ⟨i+t,by rw [orbit_extend,et]; exact h⟩
  have hasPeriod : ∃ p, 0 < p ∧ orbit m p = m := by
    refine ⟨j-i,by omega,?_⟩
    rw [← et, ← orbit_extend, Nat.add_comm t, orbit_extend,
        ← orbit_extend n i, Nat.add_sub_of_le lt.le, ← same]
  let p := Nat.find hasPeriod
  have hp : 0 < p ∧ orbit m p = m := Nat.find_spec hasPeriod
  refine ⟨m,p,ge,big.trans ge,hp.1,hp.2,?_,low⟩
  intro a b ab bp eq
  have early : orbit m (a+(p-b)) = m := by
    rw [orbit_extend,eq,← orbit_extend,Nat.add_sub_of_le bp.le,hp.2]
  have le : p ≤ a+(p-b) := Nat.find_min' hasPeriod ⟨by omega,early⟩
  omega

def band (m p a : ℕ) : Prop :=
  3^a < 2^p ∧ (m-3)*(2^p)^9 ≤ (m-3+3*a)*(3^a)^9

theorem loop_band {m p : ℕ} (h : LoopData m p) :
    2048 ≤ m ∧ 149 ≤ p ∧ 94 ≤ odds m p ∧ band m p (odds m p) := by
  have low := minimum_floor h.big h.least
  have pos : 0 < m := by omega
  have c := return_cross pos h.period h.returns
  have u := interval_bound cycle_bracket pos low (fun j _ => h.least j) c
  have f := primitive_bound (L:=m-3) h.period h.returns h.simple
    (fun j _ => le_trans (by omega : m-3+3 ≤ m) (h.least j))
  exact ⟨low,u.1,u.2,c,f⟩

theorem repeat_reduction (bad : ¬repeatGate) :
    ∃ k m p, waiting k ≤ m ∧ LoopData m p ∧
      2048 ≤ m ∧ 149 ≤ p ∧ 94 ≤ odds m p ∧ band m p (odds m p) := by
  unfold repeatGate at bad
  push_neg at bad
  obtain ⟨k,rep,miss⟩ := bad
  obtain ⟨m,p,ge,h⟩ := find_loop (waiting_spec k).1 miss rep
  exact ⟨k,m,p,ge,h,loop_band h⟩

theorem certified_floor {m p M : ℕ} (h : LoopData m p)
    (seed : ∀ x, 0<x → x<M → ReachesOne x) : M ≤ m := by
  by_contra! small
  have big := h.big
  obtain ⟨j,e⟩ := seed m (by omega) small
  have := h.least j
  omega

theorem million_return {m p : ℕ} (h : LoopData m p)
    (seed : ∀ x, 0<x → x<1000000 → ReachesOne x) :
    4701 ≤ p ∧ 2966 ≤ odds m p := by
  have hm := certified_floor h seed
  have pos : 0 < m := by omega
  exact interval_bound million_bracket pos hm (fun j _ => h.least j)
    (return_cross pos h.period h.returns)

theorem single_period {m a p : ℕ} (h : band m p a) (narrow : 3*a < 511*(m-3)) :
    2^p < 2*3^a := by
  by_contra! ge
  have up := h.2
  have r := (Nat.mul_le_mul_left (m-3) (Nat.pow_le_pow_left ge 9)).trans up
  rw [mul_pow,← mul_assoc] at r
  have hh := Nat.le_of_mul_le_mul_right r (pow_pos (pow_pos (by decide) a) 9)
  omega

theorem first_power {m p : ℕ} (h : LoopData m p) (limit : odds m p ≤ 348331) :
    3^odds m p < 2^p ∧ 2^p < 2*3^odds m p := by
  obtain ⟨big,_,_,b⟩ := loop_band h
  exact ⟨b.1,single_period b (by omega)⟩

theorem period_locked {m p z r : ℕ} (h : LoopData m p) (g : LoopData z r)
    (limit : odds m p ≤ 348331) (same : odds m p = odds z r) : p=r := by
  have a := first_power h limit
  have b := first_power g (by omega)
  rw [← same] at b
  rcases lt_trichotomy p r with l|l|l
  · have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) l
    rw [pow_succ] at v
    omega
  · exact l
  · have v := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) l
    rw [pow_succ] at v
    omega
end MovingUnit

#print axioms MovingUnit.find_loop
#print axioms MovingUnit.loop_band
#print axioms MovingUnit.repeat_reduction
#print axioms MovingUnit.certified_floor
#print axioms MovingUnit.million_return
#print axioms MovingUnit.single_period
#print axioms MovingUnit.first_power
#print axioms MovingUnit.period_locked
