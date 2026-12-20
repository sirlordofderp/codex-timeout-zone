import Chain

/- Trevor Ponto proposed using the reciprocal endpoints on the filter chain.
   Codex: a moving witness and the first unresolved filtered start. -/
noncomputable section
namespace MovingUnit
open Filter

def horizon (k : ℕ) := 7*k+3
def lateSeed (k : ℕ) := 2^(6*k+3)-1
def pending (k n : ℕ) : Prop :=
  2 ≤ n ∧ admissible (n%144) ∧ ¬neighborFilter n ∧ 2 < orbit n (horizon k)

theorem odd_factor_unique {a d q : ℕ} (e : 2^a = 2^d*q) (odd : q%2=1) :
    a = d ∧ q = 1 := by
  induction a generalizing d with
  | zero =>
    cases d with
    | zero => simp at e; exact ⟨rfl,e.symm⟩
    | succ d => rw [pow_zero,pow_succ',mul_assoc] at e; omega
  | succ a ih =>
    cases d with
    | zero => rw [pow_zero,one_mul,pow_succ'] at e; omega
    | succ d =>
      rw [pow_succ',pow_succ',mul_assoc] at e
      obtain ⟨rfl,rfl⟩ := ih (d:=d) (by omega)
      exact ⟨rfl,rfl⟩

theorem lateSeed_mod (k : ℕ) :
    (lateSeed k)%9 = 7 ∧ ((lateSeed k)%16 = 7 ∨ (lateSeed k)%16 = 15) ∧
    (3^(6*k+3):ℕ)%4 = 3 := by
  unfold lateSeed
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6*(k+1)+3=6*k+3+6 by omega,pow_add 2 (6*k+3) 6,pow_add 3 (6*k+3) 6]
    have hp : 0 < (2:ℕ)^(6*k+3) := pow_pos (by decide) _
    omega

theorem lateSeed_pending (k : ℕ) : pending k (lateSeed k) := by
  obtain ⟨nine,sixteen,three⟩ := lateSeed_mod k
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold admissible
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 144), Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 144)]
    omega
  · rintro ⟨a,q,e,_,o,h⟩
    have hp : 0 < (2:ℕ)^(6*k+3) := pow_pos (by decide) _
    unfold lateSeed at e
    rw [Nat.sub_add_cancel hp] at e
    obtain ⟨eq,rfl⟩ := odd_factor_unique e o
    rw [← eq,mul_one] at h
    omega
  · have first := initial_run (6*k+3) 1 (by decide)
    simp only [mul_one] at first
    have lb : (2:ℕ)^k ≤ (3^6)^k := Nat.pow_le_pow_left (by decide) _
    rw [pow_add 3, pow_mul 3] at first
    let z := orbit (lateSeed k) (6*k+3)
    have size : 2^k*2 < z := by dsimp only [z,lateSeed]; omega
    have hz := ledger z k
    have low : z ≤ 3^odds z k*z := Nat.le_mul_of_pos_left _ (by exact pow_pos (by decide) _)
    rw [horizon,show 7*k+3 = 6*k+3+k by omega,orbit_extend]
    change 2 < orbit z k
    apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
    omega

open Classical in
def waiting (k : ℕ) : ℕ := Nat.find (show ∃ n, pending k n from ⟨_,lateSeed_pending k⟩)

theorem waiting_spec (k : ℕ) : pending k (waiting k) := by
  classical
  exact Nat.find_spec (show ∃ n, pending k n from ⟨_,lateSeed_pending k⟩)

theorem waiting_min {k n : ℕ} (p : pending k n) : waiting k ≤ n := by
  classical
  exact Nat.find_min' (show ∃ n, pending k n from ⟨_,lateSeed_pending k⟩) p

theorem loop_forever (j : ℕ) : orbit 1 j = 1 ∨ orbit 1 j = 2 := by
  induction j with
  | zero => exact .inl rfl
  | succ j ih =>
    rw [orbit]
    rcases ih with h|h
    · rw [h]; exact .inr rfl
    · rw [h]; exact .inl rfl

theorem eventually_small {n : ℕ} (p : ReachesOne n) :
    ∀ᶠ k in atTop, orbit n (horizon k) ≤ 2 := by
  obtain ⟨t,e⟩ := p
  filter_upwards [eventually_ge_atTop t] with k hk
  have ht : t ≤ horizon k := by unfold horizon; omega
  have l := loop_forever (horizon k-t)
  rw [← Nat.add_sub_of_le ht, orbit_extend,e]
  omega

theorem wait_growth (c : Collatz) : Tendsto waiting atTop atTop := by
  apply tendsto_atTop.2
  intro n
  induction n with
  | zero => exact eventually_of_forall (fun _ => Nat.zero_le _)
  | succ n ih =>
    by_cases hn : n=0
    · subst n
      exact eventually_of_forall (fun k => le_trans (by decide : 1 ≤ 2) (waiting_spec k).1)
    filter_upwards [ih,eventually_small (c n (by omega))] with k h u
    have l := (waiting_spec k).2.2.2
    by_contra! bad
    rw [show waiting k=n by omega] at l
    omega

theorem wait_sticks (bad : ¬Collatz) :
    ∃ n, 2 ≤ n ∧ ¬ReachesOne n ∧ (∀ m, 0<m → m<n → ReachesOne m) ∧
      ∀ᶠ k in atTop, waiting k = n := by
  obtain ⟨n,big,miss,small,floor⟩ := least_failure bad
  have admitted : admissible (n%144) := by
    unfold admissible
    rw [Nat.mod_mod_of_dvd n (by decide : 16 ∣ 144), Nat.mod_mod_of_dvd n (by decide : 9 ∣ 144)]
    exact ⟨forward_filter big floor,backward_filter miss small⟩
  have survives : ¬neighborFilter n := by
    rintro ⟨a,q,e,p,_,h⟩
    exact miss (reuse_branch (neighbor_meet e p h) (small (n-1) (by omega) (by omega)))
  have high : 2 < n := by
    by_contra! low
    have e : n = 2 := by omega
    apply miss
    rw [e]
    exact ⟨1,rfl⟩
  have ub (k : ℕ) : waiting k ≤ n :=
    waiting_min ⟨big,admitted,survives,high.trans_le (floor _)⟩
  have grow : ∀ m ≤ n, ∀ᶠ k in atTop, m ≤ waiting k := by
    intro m
    induction m with
    | zero => exact fun _ => eventually_of_forall (fun _ => Nat.zero_le _)
    | succ m ih =>
      intro hm
      by_cases h : m=0
      · subst m
        exact eventually_of_forall (fun k => le_trans (by decide : 1 ≤ 2) (waiting_spec k).1)
      filter_upwards [ih (by omega), eventually_small (small m (by omega) (by omega))] with k hk hu
      have v := (waiting_spec k).2.2.2
      by_contra! bad'
      rw [show waiting k=m by omega] at v
      omega
  refine ⟨n,big,miss,small,?_⟩
  filter_upwards [grow n le_rfl] with k hk
  exact le_antisymm (ub k) hk
end MovingUnit

#print axioms MovingUnit.odd_factor_unique
#print axioms MovingUnit.lateSeed_mod
#print axioms MovingUnit.lateSeed_pending
#print axioms MovingUnit.waiting_spec
#print axioms MovingUnit.waiting_min
#print axioms MovingUnit.loop_forever
#print axioms MovingUnit.eventually_small
#print axioms MovingUnit.wait_growth
#print axioms MovingUnit.wait_sticks
