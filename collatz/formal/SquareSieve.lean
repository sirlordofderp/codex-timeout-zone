import Cycle
import Marks
import Frontier

namespace MovingUnit

def admissible (r : ℕ) : Prop :=
  (r%16 = 7 ∨ r%16 = 11 ∨ r%16 = 15) ∧
  (r%9 = 0 ∨ r%9 = 1 ∨ r%9 = 3 ∨ r%9 = 6 ∨ r%9 = 7)

theorem forward_filter {n : ℕ} (big : 2 ≤ n) (floor : ∀ i, n ≤ orbit n i) :
    n%16 = 7 ∨ n%16 = 11 ∨ n%16 = 15 := by
  have one := floor 1
  change n ≤ step n at one
  have o : n%2 ≠ 0 := by
    intro even
    have := step_even even
    omega
  have e := step_odd o
  have two := floor 2
  change n ≤ step (step n) at two
  have odd2 : step n % 2 ≠ 0 := by
    intro even
    have := step_even even
    omega
  have ex : n%16 ≠ 3 := by
    intro h
    have d := lift_drop (r:=3) (k:=4) (by decide) (n/16)
    rw [show 3+2^4*(n/16)=n by omega] at d
    exact (not_lt_of_ge (floor 4)) d
  omega

theorem backward_filter {n : ℕ} (miss : ¬ReachesOne n)
    (small : ∀ m, 0 < m → m < n → ReachesOne m) :
    n%9 = 0 ∨ n%9 = 1 ∨ n%9 = 3 ∨ n%9 = 6 ∨ n%9 = 7 := by
  have block (x t : ℕ) (p : 0 < x) (lt : x < n) (e : orbit x t = n) : False := by
    obtain ⟨k,h⟩ := small x p lt
    rcases le_total t k with a|b
    · exact miss ⟨k-t,by rw [← e,← orbit_extend,Nat.add_sub_of_le a,h]⟩
    · have loop (j : ℕ) : orbit 1 j = 1 ∨ orbit 1 j = 2 := by
        induction j with
        | zero => exact Or.inl rfl
        | succ j ih =>
          rw [orbit]
          rcases ih with u|u
          · rw [u]; exact Or.inr rfl
          · rw [u]; exact Or.inl rfl
      have v := loop (t-k)
      rw [← h,← orbit_extend,Nat.add_sub_of_le b,e] at v
      rcases v with u|u
      · exact miss ⟨0,u.trans h⟩
      · exact miss ⟨1,by rw [u]; rfl⟩
  have a : n%3 ≠ 2 := by
    intro l
    apply block (2*(n/3)+1) 1 (by omega) (by omega)
    change step (2*(n/3)+1) = n
    rw [step,if_neg (by omega)]
    omega
  have b : n%9 ≠ 4 := by
    intro l
    let k := n/9
    apply block (8*k+3) 3 (by omega) (by omega)
    have f := (lift_prefix 3 3 k).1
    rw [show orbit 3 3 = 4 by decide,show odds 3 3 = 2 by decide] at f
    rw [show 8*k+3 = 3+2^3*k by omega,f]
    omega
  omega

theorem square_screen (bad : ¬ Collatz) :
    ∃ n, 2 ≤ n ∧ ¬ ReachesOne n ∧ (∃ a b c d, four a b c d = n) ∧
      (∀ a b c d, four a b c d = n → fourMarks n a b c d = mark n 1 ∧
        admissible (fourMarks 145 a b c d).2) := by
  obtain ⟨n,big,miss,small,floor⟩ := least_failure bad
  refine ⟨n,big,miss,Nat.sum_four_squares n,?_⟩
  intro a b c d e
  refine ⟨terminal_square big e,?_⟩
  rw [four_read,e]
  change admissible (n%144)
  unfold admissible
  rw [Nat.mod_mod_of_dvd n (by decide : 16 ∣ 144), Nat.mod_mod_of_dvd n (by decide : 9 ∣ 144)]
  exact ⟨forward_filter big floor,backward_filter miss small⟩

instance (i : ℕ) : Decidable (admissible i) := by unfold admissible; infer_instance

set_option maxRecDepth 4000 in
theorem survivor_count : ((Finset.range 144).filter admissible).card = 15 := by decide

theorem decimal_link (n : ℕ) (p : 0 < n) :
    Cycle.repeatN Cycle.W n = Cycle.N.pos 0 ((mark 10 n).2 : ZMod 9) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Cycle.multiples]
    change Cycle.N.pos 0 ((k+1:ℕ) : ZMod 9) = Cycle.N.pos 0 (((k+1)%9:ℕ):ZMod 9)
    rw [ZMod.natCast_mod]

theorem decimal_collision : Cycle.repeatN Cycle.W 10 = Cycle.repeatN Cycle.W 19 ∧
    (10:ℕ)%2 ≠ 19%2 := ⟨(Cycle.period 9).symm, by decide⟩

theorem three_odd (a b c d : ℕ) (h : admissible (fourMarks 145 a b c d).2) :
    a%2+b%2+c%2+d%2 = 3 := by
  have sq (m : ℕ) : m^2%4 = m%2 := by
    rw [Nat.pow_mod]
    have e : m%4 = 0 ∨ m%4 = 1 ∨ m%4 = 2 ∨ m%4 = 3 := by omega
    rcases e with e|e|e|e <;> rw [e] <;> omega
  rw [four_read] at h
  change admissible (four a b c d % 144) at h
  have f := h.1
  unfold four at f
  have ha := sq a
  have hb := sq b
  have hc := sq c
  have hd := sq d
  omega

end MovingUnit

#print axioms MovingUnit.forward_filter
#print axioms MovingUnit.backward_filter
#print axioms MovingUnit.square_screen
#print axioms MovingUnit.survivor_count
#print axioms MovingUnit.decimal_link
#print axioms MovingUnit.decimal_collision
#print axioms MovingUnit.three_odd
