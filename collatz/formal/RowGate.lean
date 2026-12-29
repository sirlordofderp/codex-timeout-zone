import Chain

namespace MovingUnit

def row (h r : ℕ) : ℕ → Prop := fun q => ReachesOne (2^h*q+r)

theorem dyadic_fate (k x : ℕ) : ReachesOne (2^k*x) ↔ ReachesOne x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have e : step (2*(2^k*x)) = 2^k*x := by
      rw [step, if_pos (by omega)]
      omega
    exact Iff.trans ⟨fun p => e ▸ after_step p, lift_reaches e⟩ ih

theorem inverse_fate {x y k : ℕ} (eq : 3*x+1 = 2^(k+1)*y) :
    ReachesOne x ↔ ReachesOne y := by
  rw [pow_succ',mul_assoc] at eq
  have s : step x = 2^k*y := by
    rw [step, if_neg (by omega)]
    omega
  exact Iff.trans ⟨fun p => s ▸ after_step p, lift_reaches s⟩ (dyadic_fate k y)

theorem peel_digit (c : ℕ) (unit : c%3 ≠ 0) :
    ∃ k d : ℕ, k < 4 ∧ d%3 ≠ 0 ∧ 3*d+1 = 2^(k+1)*c := by
  have choices : (c%9=1 ∨ c%9=4) ∨ (c%9=2 ∨ c%9=8) ∨ c%9=5 ∨ c%9=7 := by omega
  rcases choices with h|h|h|h
  · exact ⟨1,(4*c-1)/3,by decide,by omega,by norm_num; omega⟩
  · exact ⟨0,(2*c-1)/3,by decide,by omega,by norm_num; omega⟩
  · exact ⟨2,(8*c-1)/3,by decide,by omega,by norm_num; omega⟩
  · exact ⟨3,(16*c-1)/3,by decide,by omega,by norm_num; omega⟩

theorem ternary_row (a h c : ℕ) (unit : c%3 ≠ 0) (small : c < 2^h*3^a) :
    ∃ j r : ℕ, j ≤ h+4*a ∧ r < 2^j ∧ r%3 ≠ 0 ∧
      (fun q => ReachesOne (2^h*3^a*q+c)) = row j r := by
  induction a generalizing h c with
  | zero =>
    simp only [pow_zero,mul_one] at *
    exact ⟨h,c,by omega,small,unit,rfl⟩
  | succ a ih =>
    obtain ⟨k,d,hk,hd,e⟩ := peel_digit c unit
    have mul : 3*(2^(h+(k+1))*3^a) = 2^(k+1)*(2^h*3^(a+1)) := by
      rw [pow_add,pow_succ]; ring
    have lt := Nat.mul_lt_mul_of_pos_left small (by positivity : 0 < (2:ℕ)^(k+1))
    rw [← mul, ← e] at lt
    obtain ⟨j,r,b,t,u,f⟩ := ih (h+(k+1)) d hd (by omega)
    refine ⟨j,r,by omega,t,u,?_⟩
    rw [← f]
    funext q
    apply propext
    apply Iff.symm
    apply inverse_fate (k:=k)
    rw [mul_add, ← mul_assoc, mul, mul_assoc, add_assoc _ (3*d), e,
      mul_add (2^(k+1))]

def rows (h : ℕ) : Set (ℕ → Prop) := {f | ∃ r, r < 2^h ∧ row h r = f}

theorem rows_nested (h : ℕ) : rows h ⊆ rows (h+1) := by
  rintro _ ⟨r,lt,rfl⟩
  refine ⟨2*r,by rw [pow_succ']; omega,?_⟩
  funext q
  unfold row
  rw [pow_succ',mul_assoc,← mul_add]
  exact propext (dyadic_fate 1 _)

theorem rows_next (h : ℕ) (f : ℕ → Prop) :
    f ∈ rows (h+1) ↔ ∃ g ∈ rows h, ∃ i : ℕ, i < 2 ∧ f = fun q => g (2*q+i) := by
  constructor
  · rintro ⟨r,lt,rfl⟩
    rw [pow_succ'] at lt
    by_cases p : r < 2^h
    · refine ⟨row h r,⟨r,p,rfl⟩,0,by decide,?_⟩
      funext q
      unfold row
      rw [pow_succ,mul_assoc,add_zero]
    · refine ⟨row h (r-2^h),⟨_,by omega,rfl⟩,1,by decide,?_⟩
      funext q
      unfold row
      rw [pow_succ,mul_assoc,mul_add,mul_one]
      congr 1
      omega
  · rintro ⟨_,⟨r,p,rfl⟩,i,hi,rfl⟩
    refine ⟨2^h*i+r,?_,?_⟩
    · rw [pow_succ']
      have := Nat.mul_le_mul_left (2^h) (show i ≤ 1 by omega)
      rw [mul_one] at this
      omega
    · funext q
      unfold row
      rw [pow_succ,mul_assoc,mul_add,add_assoc]

theorem plateau (h : ℕ) (stop : rows (h+1) = rows h) (j : ℕ) :
    rows j ⊆ rows h := by
  induction j with
  | zero =>
    intro f e
    obtain ⟨r,lt,rfl⟩ := e
    simp only [pow_zero] at lt
    have z : r = 0 := by omega
    subst r
    refine ⟨0,by positivity,?_⟩
    funext q
    unfold row
    simp only [pow_zero,one_mul,add_zero]
    exact propext (dyadic_fate h q)
  | succ j ih =>
    intro f e
    obtain ⟨g,m,i,l,t⟩ := (rows_next j f).mp e
    rw [← stop]
    exact (rows_next h f).mpr ⟨g,ih m,i,l,t⟩


theorem row_error (y j : ℕ) :
    correction y j + 2^j ≤ 3^j ∧ 3^odds y j ≤ 3^j := by
  induction j with
  | zero => simp [correction,odds]
  | succ j ih =>
    rw [correction,odds,pow_succ,pow_succ]
    split
    · constructor <;> linarith [ih.1,ih.2,Nat.zero_le (3^j), Nat.zero_le (correction y j)]
    · rw [pow_succ]
      constructor <;> linarith [ih.1,ih.2]

theorem row_separation {y n i j L h : ℕ}
    (top : n+1 = 2^(L+h+1)) (low : 2^(L+h) ≤ y+2^h)
    (high : y < 2^(L+h)) (early : i ≤ L+h+1) (few : 3^j ≤ 2^L) :
    orbit n i ≠ orbit y j := by
  intro eq
  let M := 2^(L+h)
  have mp : 0 < M := by dsimp only [M]; positivity
  have big : 2 * M = 2^i * 2^(L+h+1-i) := by
    rw [← pow_add,Nat.add_sub_of_le early,pow_succ']
  rw [pow_succ'] at top
  have f := (odd_run (top.trans big)).1
  rw [eq] at f
  have fe : 2^i*(orbit y j+1) = 3^i*(2*M) := by rw [f,big]; ring
  obtain ⟨c,a⟩ := row_error y j
  have narrow : 3^odds y j * M < 2^j*(orbit y j+1)+M ∧
      2^j*(orbit y j+1) < (3^odds y j+1)*M := by
    have lo := Nat.mul_le_mul_left (3^odds y j) low
    rw [mul_add] at lo
    have hi := Nat.mul_lt_mul_of_pos_left high (by positivity : 0 < (3:ℕ)^odds y j)
    have sm : 3^odds y j * 2^h ≤ M := by
      dsimp only [M]
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (a.trans few)
    have lm : 2^L ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
    rw [mul_add,mul_one,ledger,add_mul,one_mul]
    change 3^odds y j * M ≤ _ at lo
    change _ < 3^odds y j * M at hi
    have pos : 0 < (2:ℕ)^j := by positivity
    constructor <;> omega
  by_cases ij : i ≤ j
  · have z : 2^j*(orbit y j+1) = (2^(j-i)*3^i*2)*M := by
      rw [show 2^j = (2:ℕ)^(j-i)*2^i by rw [← pow_add,Nat.sub_add_cancel ij], mul_assoc, fe]
      ring
    rw [z,← add_one_mul (2^(j-i)*3^i*2)] at narrow
    have l := (mul_lt_mul_right mp).mp narrow.1
    have u := (mul_lt_mul_right mp).mp narrow.2
    have p : 3^odds y j % 2 = 1 := by
      rw [Nat.pow_mod]; simp
    omega
  · have growth : 2^i * (3^j*M*2) ≤ 2^j*(3^i*(2*M)) := by
      have t := Nat.pow_le_pow_left (show 2 ≤ (3:ℕ) by decide) (i-j)
      calc
        _ = 2^(i-j)*(2^j*3^j*M*2) := by rw [show 2^i = 2^(i-j)*2^j by rw [← pow_add,Nat.sub_add_cancel (by omega)]]; ring
        _ ≤ 3^(i-j)*(2^j*3^j*M*2) := Nat.mul_le_mul_right _ t
        _ = _ := by rw [show 3^i = 3^(i-j)*3^j by rw [← pow_add,Nat.sub_add_cancel (by omega)]]; ring
    rw [← fe, mul_left_comm (2^j)] at growth
    have g := Nat.le_of_mul_le_mul_left growth (by positivity : 0 < (2:ℕ)^i)
    have t := Nat.mul_le_mul_right M (show 3^odds y j+1 ≤ 3^j*2 by
      have : 0 < (3:ℕ)^j := by positivity
      omega)
    rw [mul_right_comm (3^j)] at t
    omega

end MovingUnit
#print axioms MovingUnit.dyadic_fate
#print axioms MovingUnit.inverse_fate
#print axioms MovingUnit.peel_digit
#print axioms MovingUnit.ternary_row
#print axioms MovingUnit.rows_nested
#print axioms MovingUnit.rows_next
#print axioms MovingUnit.plateau
#print axioms MovingUnit.row_error
#print axioms MovingUnit.row_separation
