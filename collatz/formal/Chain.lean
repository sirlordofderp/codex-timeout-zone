import InverseForest

/- Trevor Ponto proposed a cascade of filters with shared loop certificates.
   A branch inherits convergence as soon as it meets a certified trajectory. -/
namespace MovingUnit

theorem after_step {x : ℕ} (p : ReachesOne x) : ReachesOne (step x) := by
  obtain ⟨t,h⟩ := p
  cases t with
  | zero =>
    change x = 1 at h
    rw [h]
    exact ⟨1, rfl⟩
  | succ t =>
    rw [Nat.add_comm, orbit_extend] at h
    exact ⟨t,h⟩

theorem after_steps {x : ℕ} (p : ReachesOne x) (j : ℕ) : ReachesOne (orbit x j) := by
  induction j with
  | zero => exact p
  | succ j ih => exact after_step ih

theorem from_branch {x : ℕ} (i : ℕ) (p : ReachesOne (orbit x i)) : ReachesOne x := by
  obtain ⟨k,h⟩ := p
  exact ⟨i+k, (orbit_extend x i k).trans h⟩

theorem reuse_branch {x y i j : ℕ} (e : orbit x i = orbit y j)
    (p : ReachesOne y) : ReachesOne x := by
  apply from_branch i
  rw [e]
  exact after_steps p j

theorem initial_run (a q : ℕ) (h : 0 < q) :
    orbit (2^a*q-1) a + 1 = 3^a*q := by
  induction a generalizing q with
  | zero => simp only [orbit, pow_zero, one_mul]; omega
  | succ a ih =>
    have pos : 0 < 2^a*q := Nat.mul_pos (by exact pow_pos (by decide) _) h
    have first : orbit (2^(a+1)*q-1) 1 = 2^a*(3*q)-1 := by
      change step (2^(a+1)*q-1) = _
      rw [show 2^(a+1)*q=2*(2^a*q) by ring,
          show 2^a*(3*q)=3*(2^a*q) by ring,step, if_neg (by omega)]
      omega
    rw [Nat.add_comm a 1] at first
    rw [Nat.add_comm a 1, orbit_extend, first, ih _ (by omega)]
    ring

theorem neighbor_meet {n a q : ℕ} (e : n+1 = 2^(a+1)*q)
    (pos : 0 < q) (halves : (3^(a+1)*q)%4=1) :
    orbit n (a+3) = orbit (n-1) (a+3) := by
  have left := initial_run (a+1) q pos
  rw [← e, Nat.add_sub_cancel] at left
  rw [show 2^(a+1)*q=2*(2^a*q) by ring] at e
  have first : orbit (n-1) 1 = 2^a*q-1 := by
    change step (n-1) = _
    rw [step, if_pos (by omega)]
    omega
  have right : orbit (n-1) (a+1) + 1 = 3^a*q := by
    rw [Nat.add_comm a 1, orbit_extend, first]
    exact initial_run a q pos
  rw [show 3^(a+1)*q=3*(3^a*q) by ring] at left halves
  have L := step_even (x:=orbit n (a+1)) (by omega)
  have R := step_even (x:=orbit (n-1) (a+1)) (by omega)
  have LL := step_even (x:=step (orbit n (a+1))) (by omega)
  have RR := step_odd (x:=step (orbit (n-1) (a+1))) (by omega)
  change step (step (orbit n (a+1))) = step (step (orbit (n-1) (a+1)))
  omega

def neighborFilter (n : ℕ) : Prop :=
  ∃ a q : ℕ, n+1 = 2^(a+1)*q ∧ 0 < q ∧ q%2=1 ∧ (3^(a+1)*q)%4=1

theorem chain_through (N : ℕ)
    (remaining : ∀ n, 2 ≤ n → n ≤ N → admissible (n%144) →
        ¬ neighborFilter n → ReachesOne n) :
    ∀ n, 0 < n → n ≤ N → ReachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p le
    by_cases one : n=1
    · rw [one]; exact ⟨0,rfl⟩
    have big : 2 ≤ n := by omega
    have small (m : ℕ) (pm : 0 < m) (lt : m < n) : ReachesOne m :=
      ih m lt pm (by omega)
    by_contra miss
    have floor (i : ℕ) : n ≤ orbit n i := by
      by_contra! lt
      exact miss (from_branch i (small _ (stays_positive p i) lt))
    have ok : admissible (n%144) := by
      unfold admissible
      rw [Nat.mod_mod_of_dvd n (by decide : 16 ∣ 144), Nat.mod_mod_of_dvd n (by decide : 9 ∣ 144)]
      exact ⟨forward_filter big floor,backward_filter miss small⟩
    apply miss
    apply remaining n big le ok
    rintro ⟨a,q,e,h,_,d⟩
    exact miss (reuse_branch (neighbor_meet e h d) (small (n-1) (by omega) (by omega)))

end MovingUnit

#print axioms MovingUnit.after_step
#print axioms MovingUnit.after_steps
#print axioms MovingUnit.from_branch
#print axioms MovingUnit.reuse_branch
#print axioms MovingUnit.initial_run
#print axioms MovingUnit.neighbor_meet
#print axioms MovingUnit.chain_through
