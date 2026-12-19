import Init

/- The Weirdness. Trevor Ponto's question, formal checks by Codex.
   The parameter p denotes base minus one. -/
namespace Weirdness

def W (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => n % p + 1

theorem period (p n : Nat) : W p ((n+1)+p) = W p (n+1) := by
  rw [show n+1+p = (n+p)+1 by omega]
  simp [W]

theorem step (p n : Nat) : W p ((p+1)*n) = W p n := by
  cases n with
  | zero => simp [W]
  | succ n =>
    have iter (j : Nat) : W p (n+1+p*j) = W p (n+1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ, show n+1+(p*j+p) = (n+p*j+1)+p by omega,
          period, show n+p*j+1 = n+1+p*j by omega]
        exact ih
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact iter (n+1)

theorem canonical (p n : Nat) (hn : n ≤ p) : W p n = n := by
  cases n with
  | zero => rfl
  | succ k => simp [W, Nat.mod_eq_of_lt (show k < p by omega)]

theorem bound (p n : Nat) (hp : 0 < p) : 1 ≤ W p (n+1) ∧ W p (n+1) ≤ p := by
  have := Nat.mod_lt n hp
  simp only [W]
  omega

theorem zero_iff (p n : Nat) : W p n = 0 ↔ n = 0 := by
  cases n <;> simp [W]

theorem translate (p a b k : Nat) (h : W p a = W p b) :
    W p (a+k) = W p (b+k) := by
  cases a with
  | zero =>
    have hb := (zero_iff p b).mp h.symm
    rw [hb]
  | succ a =>
    cases b with
    | zero => simp [W] at h
    | succ b =>
      simp only [W, Nat.add_right_cancel_iff] at h
      rw [Nat.succ_add, Nat.succ_add]
      simp only [W, Nat.add_mod a k p, Nat.add_mod b k p, h]

/-- Any observation that respects adding a common context, and identifies
    one with the base, factors through W. -/
theorem factor {A : Type} (f : Nat → A) (p : Nat)
    (bridge : f 1 = f (p+1))
    (add : ∀ a b k, f a = f b → f (a+k) = f (b+k))
    (n : Nat) : f n = f (W p n) := by
  cases n with
  | zero => rfl
  | succ n =>
    have iter (k j : Nat) : f (k+1+p*j) = f (k+1) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hh := add 1 (p+1) (k+p*j) bridge
        rw [Nat.mul_succ]
        exact (show f (k+1+(p*j+p)) = f (k+1+p*j) by
          rw [show k+1+(p*j+p) = p+1+(k+p*j) by omega,
              show k+1+p*j = 1+(k+p*j) by omega]
          exact hh.symm).trans ih
    have eq : n+1 = n%p+1+p*(n/p) := by
      have := Nat.mod_add_div n p
      omega
    exact (congrArg f eq).trans (iter (n%p) (n/p))

/-- Extending each denominator by a factor of nine already identifies
    every pair of positive numerators at the old denominator. -/
theorem collapse {A : Type} (f g : Nat → A)
    (refine : ∀ n, f n = g (9*n))
    (bridge : g 1 = g 10)
    (add : ∀ a b k, g a = g b → g (a+k) = g (b+k))
    (m n : Nat) : f (m+1) = f (n+1) := by
  have all (j : Nat) : g (9*(j+1)) = g 9 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hh := add 1 10 (9*j+8) bridge
      rw [show 9*(j+1+1) = 10+(9*j+8) by omega]
      rw [show 9*(j+1) = 1+(9*j+8) by omega] at ih
      exact hh.symm.trans ih
  rw [refine, refine, all, all]

theorem weak_flat (m : Nat → Nat) (mono : ∀ k, m k ≤ m (k+1))
    (loop : m 1 = m 10) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 10) :
    m k = m 1 := by
  have inc (a b : Nat) (h : a ≤ b) : m a ≤ m b := by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (mono _)
  have := inc 1 k lo
  have := inc k 10 hi
  omega

theorem exit_separates {A : Type} (read : Nat → A) (decode : A → Nat)
    (correct : ∀ d, 1 ≤ d → d ≤ 9 → decode (read d) = d)
    (a b : Nat) (ha : 1 ≤ a ∧ a ≤ 9) (hb : 1 ≤ b ∧ b ≤ 9)
    (eq : read a = read b) : a = b := by
  exact (correct a ha.1 ha.2).symm.trans
    ((congrArg decode eq).trans (correct b hb.1 hb.2))

end Weirdness
#print axioms Weirdness.weak_flat
#print axioms Weirdness.exit_separates
#print axioms Weirdness.period
#print axioms Weirdness.step
#print axioms Weirdness.canonical
#print axioms Weirdness.bound
#print axioms Weirdness.zero_iff
#print axioms Weirdness.translate
#print axioms Weirdness.factor
#print axioms Weirdness.collapse
namespace Weirdness

/-- k represents the label assigned to W squared. -/
def positiveLabel (n : Nat) := n % 9

theorem binary_parameter (k : Nat) (hk : k < 9) :
    (positiveLabel (k*k) = 1 ∧ k ≠ 1) ↔ k = 8 := by
  have all : ∀ j : Fin 9, (positiveLabel (j.val*j.val) = 1 ∧ j.val ≠ 1) ↔ j.val = 8 := by
    decide
  exact all ⟨k,hk⟩

/-- In a period-two model the factor 1+W kills every phase difference. -/
theorem reset (x : Nat) : (x + 8*x) % 9 = 0 := by
  omega

end Weirdness
#print axioms Weirdness.binary_parameter
#print axioms Weirdness.reset

