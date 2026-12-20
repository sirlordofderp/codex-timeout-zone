import Ordinary
import Windows

namespace MovingUnit

def denP (n t : ℕ) := 2^t * (2*n+1)^(t-odds n t)
def numP (n t : ℕ) := 3^odds n t * (2*n+2)^(t-odds n t)

theorem scale_update (n t : ℕ) :
    denP n (t+1) = denP n t * (if orbit n t % 2 = 0 then 2*(2*n+1) else 2) ∧
    numP n (t+1) = numP n t * (if orbit n t % 2 = 0 then 2*n+2 else 3) := by
  have u := odds_le n t
  unfold denP numP
  rw [odds, pow_succ]
  split
  · rw [show t+1-odds n t = t-odds n t+1 by omega, pow_succ, pow_succ]
    constructor <;> ring
  · rw [Nat.add_sub_add_right, pow_succ]
    constructor <;> ring

theorem shifted_control {n t : ℕ} (floor : ∀ i ≤ t, n ≤ orbit n i) :
    denP n t * (orbit n t+1) ≤ numP n t * (n+1) := by
  induction t with
  | zero => simp [denP,numP,orbit,odds]
  | succ t ih =>
    have prev := ih (fun i hi => floor i (by omega))
    have lo := floor (t+1) le_rfl
    rw [orbit] at lo
    rw [(scale_update n t).1,(scale_update n t).2,orbit]
    split
    · rename_i h
      have even := step_even h
      have gain : 2*(2*n+1)*(step (orbit n t)+1) ≤ (2*n+2)*(orbit n t+1) := by
        nlinarith only [lo,even,congrArg (fun z : ℕ => n*z) even]
      rw [Nat.mul_assoc]
      apply (Nat.mul_le_mul_left _ gain).trans
      nlinarith only [Nat.mul_le_mul_left (2*n+2) prev]
    · rename_i h
      have gain : 2*(step (orbit n t)+1) = 3*(orbit n t+1) := by
        have := step_odd h
        omega
      rw [Nat.mul_assoc, gain]
      nlinarith only [prev]

theorem purple_drop {n t : ℕ} (test : numP n t < denP n t) :
    ∃ j ≤ t, orbit n j < n := by
  by_contra! floor
  have u := shifted_control floor
  have v := Nat.mul_lt_mul_of_pos_right test (Nat.succ_pos n)
  exact (not_lt_of_ge u) (v.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_succ (floor t le_rfl))))

theorem dominate {A B D C : ℕ} (gap : B < A) (b : 0 < B) (d : 0 < D) :
    ∃ k : ℕ, C*B^k < D*A^k := by
  have aux (k : ℕ) : (B+k)*B^k ≤ B*A^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      have e : (B+(k+1))*B ≤ (B+k)*A := by
        nlinarith only [Nat.mul_le_mul_left (B+k) (show B+1 ≤ A from gap), Nat.zero_le k]
      nlinarith only [Nat.mul_le_mul_right (B^k) e, Nat.mul_le_mul_right A ih]
  refine ⟨B*C, ?_⟩
  have u := aux (B*C)
  have h := Nat.mul_pos b (Nat.pow_pos b (n:=B*C))
  have v : C*B^(B*C) < A^(B*C) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=B)
    nlinarith only [u,h]
  exact v.trans_le (Nat.le_mul_of_pos_left _ d)

theorem after_hit {n s : ℕ} (e : orbit n s = 1) (k : ℕ) :
    orbit n (s+2*k) = 1 ∧
    denP n (s+2*k) = denP n s * (4*(2*n+1))^k ∧
    numP n (s+2*k) = numP n s * (3*(2*n+2))^k := by
  induction k with
  | zero => simpa using e
  | succ k ih =>
    rw [show s+2*(k+1) = s+2*k+1+1 by omega]
    have two : orbit n (s+2*k+1) = 2 := by rw [orbit,ih.1]; rfl
    have one : orbit n (s+2*k+1+1) = 1 := by rw [orbit,two]; rfl
    refine ⟨one,?_⟩
    rw [(scale_update _ _).1,(scale_update _ _).2,
      (scale_update n (s+2*k)).1,(scale_update n (s+2*k)).2, two, ih.1, ih.2.1, ih.2.2,
      pow_succ, pow_succ]
    norm_num
    constructor <;> ring

def Gate : Prop := ∀ n : ℕ, 2 ≤ n → ∃ t, numP n t < denP n t

theorem purple_equivalence : Ordinary ↔ Gate := by
  rw [ordinary_iff]
  constructor
  · intro h n hn
    obtain ⟨s,e⟩ := h n (by omega)
    have p : 0 < denP n s := by unfold denP; positivity
    obtain ⟨k,hk⟩ := dominate (A:=4*(2*n+1)) (B:=3*(2*n+2)) (C:=numP n s)
      (by omega) (by omega) p
    refine ⟨s+2*k,?_⟩
    rw [(after_hit e k).2.1,(after_hit e k).2.2]
    exact hk
  · intro h
    by_contra bad
    obtain ⟨n,hn,_,_,floor⟩ := least_failure bad
    obtain ⟨_,g⟩ := h n hn
    obtain ⟨j,_,drop⟩ := purple_drop g
    exact (not_lt_of_ge (floor j)) drop

end MovingUnit

#print axioms MovingUnit.scale_update
#print axioms MovingUnit.shifted_control
#print axioms MovingUnit.purple_drop
#print axioms MovingUnit.dominate
#print axioms MovingUnit.after_hit
#print axioms MovingUnit.purple_equivalence
