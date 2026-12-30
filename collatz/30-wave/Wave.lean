import Lean
namespace Wave

def Period {A : Type} (f : Nat → A) (p : Nat) :=
  ∀ n, 0 < n → f (n+p) = f n

theorem collapse {A : Type} (f : Nat → A)
    (blue : ∀ n, 0 < n → f (2*n) = f n)
    (red : ∀ n, n%2 = 1 → f (3*n+1) = f n)
    (p : Nat) (pos : 0 < p) (per : Period f p) : Period f 1 := by
  induction p using Nat.strongInductionOn with
  | ind p ih =>
    by_cases e : p%2 = 0
    · apply ih (p/2) (by omega) (by omega)
      intro n hn
      rw [← blue (n+p/2) (by omega), show 2*(n+p/2) = 2*n+p by omega,
        per (2*n) (by omega), blue n hn]
    have allRed : ∀ n, 0 < n → f (3*n+1) = f n := by
      intro n hn
      by_cases b : n%2 = 1
      · exact red n b
      have r := red (n+p) (by omega)
      rw [show 3*(n+p)+1 = 3*n+1+p+p+p by omega, per _ (by omega),
        per _ (by omega), per _ (by omega), per n hn] at r
      exact r
    by_cases t : p%3 = 0
    · apply ih (p/3) (by omega) (by omega)
      intro n hn
      rw [← allRed (n+p/3) (by omega), show 3*(n+p/3)+1 = 3*n+1+p by omega,
        per _ (by omega), allRed n hn]
    intro n hn
    have lift : ∀ k : Nat, ∀ x, 0 < x → f (x+k*p) = f x := by
      intro k x hx
      induction k with
      | zero => simp
      | succ k hk => rw [Nat.succ_mul, ← Nat.add_assoc, per _ (Nat.add_pos_left hx _), hk]
    obtain ⟨k, d⟩ : ∃ k : Nat, (n+k*p)%6 = 1 := by
      refine ⟨(1+5*n)*p, ?_⟩
      have pp : p%6 = 1 ∨ p%6 = 5 := by omega
      rw [Nat.mul_assoc, Nat.add_mod, Nat.mul_mod, Nat.mul_mod p p]
      rcases pp with h|h <;> rw [h] <;> simp <;> omega
    let y := (n+k*p)/6+p
    have hy : 0 < y := Nat.add_pos_right _ pos
    have eq : 6*y+1 = n+(k+6)*p := by rw [Nat.add_mul]; dsimp [y]; omega
    have a := allRed (2*y) (by omega)
    rw [blue y hy, show 3*(2*y)+1 = 6*y+1 by omega, eq, lift _ n hn] at a
    have b := blue (3*y+1) (by omega)
    rw [allRed y hy, show 2*(3*y+1) = n+1+(k+6)*p by omega, lift _ _ (by omega)] at b
    exact b.trans a.symm

-- Doubling pulls any repeated tail back to every positive input.
theorem tailCollapse {A : Type} (f : Nat → A)
    (blue : ∀ n, 0 < n → f (2*n) = f n)
    (red : ∀ n, n%2 = 1 → f (3*n+1) = f n)
    (p : Nat) (pos : 0 < p) (N : Nat)
    (tail : ∀ n, N ≤ n → f (n+p) = f n) : Period f 1 := by
  apply collapse f blue red p pos
  suffices h : ∀ d n, 0 < n → N ≤ n+d → f (n+p) = f n from
    fun n hn => h N n hn (by omega)
  intro d
  induction d with
  | zero => intro n _ h; exact tail n h
  | succ d ih =>
    intro n hn h
    rw [← blue (n+p) (by omega), show 2*(n+p) = 2*n+p+p by omega,
      ih (2*n+p) (by omega) (by omega), ih (2*n) (by omega) (by omega), blue n hn]

theorem differentTails {A : Type} (f : Nat → A)
    (blue : ∀ n, 0 < n → f (2*n) = f n)
    (red : ∀ n, n%2 = 1 → f (3*n+1) = f n)
    (gap : ¬ Period f 1) (i j : Nat) (lt : i < j) :
    ∃ k, f (i+1+k) ≠ f (j+1+k) := by
  apply Classical.byContradiction
  intro h
  apply gap
  apply tailCollapse f blue red (j-i) (by omega) (i+1)
  intro n hn
  apply Classical.byContradiction
  intro ne
  apply h
  refine ⟨n-(i+1), ?_⟩
  rw [show i+1+(n-(i+1)) = n by omega, show j+1+(n-(i+1)) = n+(j-i) by omega]
  exact Ne.symm ne

theorem fiveCut (n : Nat) :
    ((2*n)%5 = 0 ↔ n%5 = 0) ∧ ((3*n+5)%5 = 0 ↔ n%5 = 0) := by omega

#print axioms differentTails
#print axioms fiveCut
#print axioms collapse
#print axioms tailCollapse
end Wave
