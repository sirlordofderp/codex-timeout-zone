import OddEndpoint
import Ordinary

/- Trevor Ponto's inverse tree and reciprocal plus one. Codex formalization.
   The universal meeting statement below is a premise. -/
namespace MovingUnit

def meetAt (n k : ℕ) : Prop :=
  ∃ y i j : ℕ, 0 < y ∧ y < n ∧ i ≤ k ∧ j ≤ k ∧ orbit n i = orbit y j

def bitBudget (n : ℕ) := 12*(Nat.log 2 n + 1)

theorem meeting_reduction (allMeet : ∀ n : ℕ, 1 < n → ∃ k, meetAt n k) : Ordinary := by
  apply ordinary_iff.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pos
    by_cases one : n=1
    · exact ⟨0,one⟩
    obtain ⟨_,y,i,j,p,lt,_,_,e⟩ := allMeet n (by omega)
    exact reuse_branch e (ih y lt p)

theorem deadline_reduction (bound : ∀ n : ℕ, 1 < n → meetAt n (bitBudget n)) : Ordinary :=
  meeting_reduction (fun n big => ⟨bitBudget n, bound n big⟩)

theorem shorter_word {s d q : ℕ} (p : 0 < d)
    (eq : 4^(s+1)*d+2 = 3^(s+5)*q) :
    0 < 2^(s+5)*q-1 ∧ 2^(s+5)*q-1 < 3^s*d := by
  have qp : 0 < q := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at eq; exact (Nat.succ_ne_zero _) eq)
  have pos : 1 < 2^(s+5)*q := lt_of_lt_of_le
    (one_lt_pow (by decide : 1 < (2:ℕ)) (by omega)) (Nat.le_mul_of_pos_right _ qp)
  have f : 2^(s+5)*q ≤ 3^s*d := by
    apply Nat.le_of_mul_le_mul_left _ (by exact pow_pos (by decide : (0:ℕ)<3) (s+5))
    calc
      _ = 2^(s+5)*(4^(s+1)*d+2) := by rw [eq]; ac_rfl
      _ ≤ 2^(s+5)*(6*(4^s*d)) := by
        apply Nat.mul_le_mul_left
        have big : 0 < 4^s*d := by positivity
        rw [pow_succ',mul_assoc]
        omega
      _ = 192*8^s*d := by
        rw [show (8:ℕ)=2*4 by decide, mul_pow, pow_add]
        ring
      _ ≤ 243*9^s*d := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by
        rw [show (9:ℕ)=3*3 by decide,mul_pow,pow_add]
        ring
  omega

theorem loop_splice {s d q : ℕ} (odd : (3^s*d)%2 ≠ 0)
    (eq : 4^(s+1)*d+2 = 3^(s+5)*q) :
    orbit (3^s*d) 1 = orbit (2^(s+5)*q-1) (3*s+8) := by
  have qp : 0 < q := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at eq; exact (Nat.succ_ne_zero _) eq)
  have f := initial_run (s+5) q qp
  rw [← eq] at f
  have e : orbit (2^(s+5)*q-1) (s+5) = 4^(s+1)*d+1 := by omega
  rw [show 3*s+8=s+5+2*(s+1)+1 by omega,orbit_extend _ (s+5+2*(s+1)),
      orbit_extend _ (s+5),e,repeated_plus, pow_succ',mul_assoc]
  change step (3^s*d) = step (3*(3^s*d)+1)
  have a := step_odd odd
  have b := step_even (x:=3*(3^s*d)+1) (by omega)
  omega

theorem loop_splice_budget {s d : ℕ} (p : 0 < d) : 3*s+8 ≤ bitBudget (3^s*d) := by
  have g : 2^s ≤ 3^s*d := (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) s).trans
    (Nat.le_mul_of_pos_right _ p)
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) g
  unfold bitBudget
  omega

theorem splice_meeting {s d : ℕ} (p : 0 < d) (odd : (3^s*d)%2 ≠ 0)
    (dv : 3^(s+5) ∣ 4^(s+1)*d+2) : meetAt (3^s*d) (bitBudget (3^s*d)) := by
  obtain ⟨q,eq⟩ := dv
  have h := shorter_word p eq
  have cap := loop_splice_budget (s:=s) p
  exact ⟨_,1,3*s+8,h.1,h.2,by omega,cap,loop_splice odd eq⟩
end MovingUnit

#print axioms MovingUnit.meeting_reduction
#print axioms MovingUnit.deadline_reduction
#print axioms MovingUnit.shorter_word
#print axioms MovingUnit.loop_splice
#print axioms MovingUnit.loop_splice_budget
#print axioms MovingUnit.splice_meeting
