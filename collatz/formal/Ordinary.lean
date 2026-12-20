import Frontier

/- Hollow Purple Integer Approach, Trevor Ponto and Codex.
   Copy only the definition of the ordinary step from the pinned statement.
   No import of the open conjecture or use of it as a lemma. -/
namespace CollatzConjecture

def collatzStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else 3 * n + 1

end CollatzConjecture

namespace MovingUnit
open CollatzConjecture

def Ordinary : Prop := ∀ n : ℕ, n > 0 → ∃ m : ℕ, collatzStep^[m] n = 1

theorem ordinary_single (n : ℕ) :
    collatzStep^[if n%2 = 0 then 1 else 2] n = step n := by
  by_cases e : n%2 = 0
  · rw [if_pos e, Function.iterate_one, collatzStep, step, if_pos (Nat.even_iff.mpr e), if_pos e]
  · have h : (3*n+1)%2 = 0 := by omega
    rw [if_neg e, Function.iterate_succ_apply, Function.iterate_one, step, if_neg e]
    simp only [collatzStep, Nat.even_iff, if_neg e, if_pos h]

theorem ordinary_clock (n t : ℕ) :
    collatzStep^[t+odds n t] n = orbit n t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : t+1 + odds n (t+1) =
        (if orbit n t % 2 = 0 then 1 else 2) + (t + odds n t) := by
      rw [odds]
      split <;> omega
    rw [e, Function.iterate_add_apply, ih, ordinary_single, orbit]

theorem shortcut_hit {n m : ℕ} (hit : collatzStep^[m] n = 1) : ReachesOne n := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases z : m = 0
    · exact ⟨0, by rw [z] at hit; exact hit⟩
    let b := if n%2 = 0 then 1 else 2
    have pos : 0 < b := by dsimp only [b]; split <;> decide
    have le : b ≤ m := by
      dsimp only [b]
      split
      · omega
      · rename_i h
        by_contra! l
        rw [show m = 1 by omega, Function.iterate_one, collatzStep, if_neg (fun hh => h (Nat.even_iff.mp hh))] at hit
        omega
    have rest : collatzStep^[m-b] (step n) = 1 := by
      rw [← ordinary_single, ← Function.iterate_add_apply]
      change collatzStep^[m-b+b] n = 1
      rwa [Nat.sub_add_cancel le]
    obtain ⟨t,ht⟩ := ih (m-b) (by omega) rest
    exact ⟨1+t, by rw [orbit_extend]; exact ht⟩

theorem ordinary_iff : Ordinary ↔ Collatz := by
  constructor
  · intro h n p
    obtain ⟨_,e⟩ := h n p
    exact shortcut_hit e
  · intro h n p
    obtain ⟨t,e⟩ := h n p
    exact ⟨t+odds n t,(ordinary_clock n t).trans e⟩

end MovingUnit

#print axioms MovingUnit.ordinary_single
#print axioms MovingUnit.ordinary_clock
#print axioms MovingUnit.shortcut_hit
#print axioms MovingUnit.ordinary_iff
