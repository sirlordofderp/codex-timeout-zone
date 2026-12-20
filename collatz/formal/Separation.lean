import Shadow
import Decay

namespace MovingUnit

def Rises (c : ℕ → ℕ) (t : ℕ) : Prop := c (t+1) = c t + 1

theorem next_mismatch {n : ℕ} (pos : 0 < n) (J : ℕ) :
    ∃ t ≥ J, ¬ (Rises (odds n) t ↔ Rises schedule t) := by
  by_contra! agree
  have eq (t : ℕ) (ht : J ≤ t) :
      odds n t + schedule J = schedule t + odds n J := by
    induction t, ht using Nat.le_induction with
    | base => omega
    | succ t ht ih =>
      have a := agree t ht
      unfold Rises at a
      have b := valid_schedule.2 t
      have c : odds n (t+1) = odds n t ∨ odds n (t+1) = odds n t + 1 := by
        rw [odds]; split <;> simp
      omega
  apply no_bounded_shadow pos (odds n J + schedule J) J
  intro t ht
  have h := eq t ht
  omega

theorem separation :
    Pattern schedule ∧ Summable synthetic ∧
    (∀ k, ∃ n, 0 < n ∧ n ≤ 2^k ∧ ∀ j ≤ k,
      odds n j = schedule j ∧ 2^j ≤ 3^odds n j ∧ n ≤ orbit n j) ∧
    (∀ n, 0 < n → ∀ J, ∃ t ≥ J, ¬ (Rises (odds n) t ↔ Rises schedule t)) ∧
    (∀ n, 0 < n → ∀ K J : ℕ, ¬ ∀ t ≥ J,
      odds n t ≤ schedule t + K ∧ schedule t ≤ odds n t + K) :=
  ⟨valid_schedule, synthetic_summable, schedule_finite, fun _ p => next_mismatch p,
    fun _ p => no_bounded_shadow p⟩

end MovingUnit

#print axioms MovingUnit.next_mismatch
#print axioms MovingUnit.separation
