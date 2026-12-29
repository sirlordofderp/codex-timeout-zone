import Deadline

/- Trevor Ponto's inverse meeting question. Codex and team.
   true is odd. Coordinates are shifted by one. -/
namespace MovingUnit

def coef : List Bool → ℕ
  | [] => 1
  | b::w => (if b then 3 else 1)*coef w

def bias : List Bool → ℕ
  | [] => 0
  | b::w => (if b then 0 else coef w)+2*bias w

theorem coef_odd (w : List Bool) : coef w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [coef] <;> omega

theorem word_back (w : List Bool) (x z : ℕ)
    (e : 2^w.length*(z+1)=coef w*(x+1)+bias w) :
    orbit x w.length = z := by
  induction w generalizing x with
  | nil => simp [coef,bias] at e; change x=z; omega
  | cons b w ih =>
    rw [List.length_cons,Nat.succ_eq_add_one,Nat.add_comm,orbit_extend]
    change orbit (step x) w.length = z
    apply ih
    have h := coef_odd w
    rw [List.length_cons,Nat.succ_eq_add_one,pow_succ,mul_right_comm] at e
    cases b
    · simp only [coef,bias,Bool.false_eq_true,if_false,one_mul] at e
      have even : x%2=0 := by
        rw [mul_add (coef w),mul_one] at e
        have g := Nat.mod_mul_mod (coef w) x 2
        rw [h,one_mul] at g
        omega
      have f := congrArg (fun t : ℕ => coef w*t) (step_even even)
      dsimp at f
      rw [mul_left_comm] at f
      rw [mul_add (coef w),mul_one] at e ⊢
      omega
    · simp only [coef,bias,if_true,zero_add] at e
      rw [mul_assoc 3] at e
      have odd : x%2≠0 := by
        have g := Nat.mod_mul_mod (coef w) (x+1) 2
        rw [h,one_mul] at g
        omega
      have f := congrArg (fun t : ℕ => coef w*t) (step_odd odd)
      dsimp at f
      rw [mul_left_comm,mul_add,mul_one,mul_left_comm (coef w)] at f
      rw [mul_add (coef w),mul_one] at e ⊢
      omega

theorem suffix_meeting {w v : List Bool} {u g q z : ℕ} (pos : 0 < q)
    (base : 0 < u) (gap : 0 < g) (len : w.length = v.length)
    (equal : bias w = bias v) (gain : coef v = coef w*3^g)
    (endpt : 2^w.length*(z+1)=coef w*(3^(u+g)*q)+bias w) :
    meetAt (2^(u+g)*q-1) (u+g+w.length) := by
  have left := initial_run (u+g) q pos
  have right := initial_run u q pos
  have big : 1 < 2^u*q := lt_of_lt_of_le (one_lt_pow (by decide : 1<(2:ℕ)) base.ne')
    (Nat.le_mul_of_pos_right _ pos)
  have lt : 2^u*q < 2^(u+g)*q :=
    Nat.mul_lt_mul_of_pos_right (pow_lt_pow_right (by decide) (by omega)) pos
  refine ⟨2^u*q-1, u+g+w.length, u+v.length, by omega, by omega, le_rfl, by omega, ?_⟩
  rw [orbit_extend,orbit_extend (2^u*q-1) u]
  apply Eq.trans (word_back w _ z (by rw [left]; exact endpt))
  symm
  apply word_back v
  rw [right,gain,← equal,← len,endpt,pow_add]
  ring

def os : ℕ → List Bool → List Bool
  | 0, w => w
  | k+1, w => true :: os k w

theorem odd_block (k : ℕ) (w : List Bool) :
    coef (os k w) = 3^k * coef w ∧ bias (os k w) = 2^k * bias w ∧
    (os k w).length = k+w.length := by
  induction k with
  | zero => simp [os]
  | succ k ih =>
    simp only [os,coef,bias,if_true,zero_add,List.length_cons,ih.1,ih.2.1,ih.2.2]
    exact ⟨by ring,by ring,by omega⟩

def firstWord (k : ℕ) := false::true::true::false::false::false::false::os k [false,true]
def otherWord (k : ℕ) := false::true::true::true::false::os k [true,true,false,false]

theorem word_identity (k : ℕ) :
    (firstWord k).length = (otherWord k).length ∧
    bias (firstWord k) = bias (otherWord k) ∧
    coef (otherWord k) = coef (firstWord k)*3^2 := by
  have a := odd_block k [false,true]
  have b := odd_block k [true,true,false,false]
  unfold firstWord otherWord
  simp only [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2,List.length_cons,coef,bias,
    Bool.false_eq_true,if_false,if_true,List.length_nil]
  constructor
  · simp only [a.2.2,b.2.2,List.length_cons,List.length_nil]
  · constructor <;> ring

theorem two_less (k u q z : ℕ) (p : 0 < q) (base : 0 < u)
    (e : 2^(firstWord k).length*(z+1) =
      coef (firstWord k)*(3^(u+2)*q)+bias (firstWord k)) :
    meetAt (2^(u+2)*q-1) (u+2+(firstWord k).length) := by
  obtain ⟨l,a,b⟩ := word_identity k
  exact suffix_meeting p base (by decide : 0 < 2) l a b e

theorem shifted_bound (w : List Bool) :
    bias w + coef w ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [coef,bias,List.length_cons,Bool.false_eq_true,if_false,if_true,
      pow_succ] <;> linarith [Nat.zero_le (bias w),Nat.zero_le (coef w)]

theorem shifted_small (w : List Bool) : bias w < 3^w.length := by
  have p := coef_odd w
  have f := shifted_bound w
  omega

theorem forced_bias {w v : List Bool} {b c q r : ℕ}
    (len : w.length = v.length) (l : w.length ≤ b) (m : v.length ≤ c)
    (meet : coef w*(3^b*q)+bias w = coef v*(3^c*r)+bias v) :
    bias w = bias v := by
  have a : 3^w.length ∣ coef w*(3^b*q) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ l) _) _
  have d : 3^w.length ∣ coef v*(3^c*r) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (len.le.trans m)) _) _
  have f := congrArg (fun z : ℕ => z % 3^w.length) meet
  have g := shifted_small v
  rw [← len] at g
  dsimp at f
  rwa [Nat.add_mod, Nat.mod_eq_zero_of_dvd a,zero_add,Nat.mod_mod,
    Nat.mod_eq_of_lt (shifted_small w),Nat.add_mod,Nat.mod_eq_zero_of_dvd d,zero_add,
    Nat.mod_mod,Nat.mod_eq_of_lt g] at f
end MovingUnit
#print axioms MovingUnit.coef_odd
#print axioms MovingUnit.word_back
#print axioms MovingUnit.suffix_meeting
#print axioms MovingUnit.odd_block
#print axioms MovingUnit.word_identity
#print axioms MovingUnit.two_less
#print axioms MovingUnit.shifted_bound
#print axioms MovingUnit.shifted_small
#print axioms MovingUnit.forced_bias
