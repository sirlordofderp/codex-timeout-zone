import Init

/- Trevor Ponto's minimum problem. Independent formal audit by Codex.
   An integer part paired with a bit recording addition of the cut. -/
namespace Boundary

abbrev N := Nat × Bool
def nat (n : Nat) : N := (n,false)
def W : N := (0,true)
def E : N := (1,true)
def live (x : N) : Bool := decide (x.1 ≠ 0) || x.2
def plus (x y : N) : N := (x.1+y.1, x.2 || y.2)
def mark (p a q b : Bool) : Bool := (p && b) || (a && q)
def mul (x y : N) : N := (x.1*y.1, mark (live x) x.2 (live y) y.2)
def dvd (x y : N) : Prop := ∃ z, y = mul x z

theorem live_zero (x : N) : live x = false ↔ x = nat 0 := by
  rcases x with ⟨n,b⟩
  simp [live,nat]

theorem live_plus (x y : N) : live (plus x y) = (live x || live y) := by
  simp [plus,live,Nat.add_eq_zero_iff]
  <;> grind

private theorem bprod :
    ∀ a b c d : Bool, ((a && c) || mark (a || b) b (c || d) d) =
        ((a || b) && (c || d)) := by decide

theorem live_mul (x y : N) : live (mul x y) = (live x && live y) := by
  have h : decide (x.1*y.1 ≠ 0) =
      (decide (x.1 ≠ 0) && decide (y.1 ≠ 0)) := by
    simp [Nat.mul_eq_zero,not_or]
  unfold live mul
  simp only [h]
  exact bprod _ _ _ _

theorem add_comm (x y : N) : plus x y = plus y x := by
  simp [plus,Nat.add_comm,Bool.or_comm]

theorem add_assoc (x y z : N) : plus (plus x y) z = plus x (plus y z) := by
  simp [plus,Nat.add_assoc,Bool.or_assoc]

theorem add_zero (x : N) : plus x (nat 0) = x := by simp [plus,nat]

theorem mul_comm (x y : N) : mul x y = mul y x := by
  apply Prod.ext
  · exact Nat.mul_comm _ _
  · exact (show ∀ p a q b, mark p a q b = mark q b p a by decide) _ _ _ _

theorem mul_assoc (x y z : N) : mul (mul x y) z = mul x (mul y z) := by
  apply Prod.ext
  · exact Nat.mul_assoc _ _ _
  · change mark (live (mul x y)) (mul x y).2 (live z) z.2 =
        mark (live x) x.2 (live (mul y z)) (mul y z).2
    rw [live_mul,live_mul]
    exact (show ∀ p a q b r c : Bool,
      mark (p && q) (mark p a q b) r c = mark p a (q && r) (mark q b r c)
      by decide) _ _ _ _ _ _

theorem distrib (x y z : N) : mul x (plus y z) = plus (mul x y) (mul x z) := by
  apply Prod.ext
  · exact Nat.mul_add _ _ _
  · change mark (live x) x.2 (live (plus y z)) (plus y z).2 = _
    rw [live_plus]
    exact (show ∀ p a q b r c : Bool, mark p a (q || r) (b || c) =
      (mark p a q b || mark p a r c) by decide) _ _ _ _ _ _

theorem mul_zero (x : N) : mul x (nat 0) = nat 0 := by
  simp [mul,mark,nat,live]

theorem mul_nat (n : Nat) (x : N) (hn : n ≠ 0) :
    mul (nat n) x = (n*x.1,x.2) := by simp [mul,nat,mark,live,hn]

theorem mul_one (x : N) : mul x (nat 1) = x := by
  rw [mul_comm,mul_nat 1 x (by decide)]
  simp

theorem nat_add (a b : Nat) : plus (nat a) (nat b) = nat (a+b) := rfl

theorem nat_mul (a b : Nat) : mul (nat a) (nat b) = nat (a*b) := by
  simp [mul,mark,nat]

theorem W_mul (x : N) (hx : live x = true) : mul x W = W := by
  unfold mul
  rw [hx]
  simp [mark,W]

theorem E_square : mul E E = E := by decide +revert
theorem E_ne_one : E ≠ nat 1 := by decide

theorem nat_cancel (n : Nat) (hn : n ≠ 0) (x y : N)
    (h : mul (nat n) x = mul (nat n) y) : x = y := by
  rw [mul_nat n x hn, mul_nat n y hn, Prod.mk.injEq] at h
  exact Prod.ext (Nat.mul_left_cancel (Nat.pos_of_ne_zero hn) h.1) h.2

theorem divisor_test (x y : N) :
    dvd x y ↔ x.1 ∣ y.1 ∧
      (live y = true → live x = true ∧ (x.2 = true → y.2 = true)) := by
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨⟨z.1,rfl⟩,?_⟩
    rw [live_mul, Bool.and_eq_true]
    intro h
    refine ⟨h.1,?_⟩
    intro hx
    simp [mul,mark,hx,h.2]
  · rintro ⟨⟨k,hk⟩,cond⟩
    cases hy : live y with
    | false =>
      rw [(live_zero y).mp hy]
      exact ⟨nat 0,(mul_zero x).symm⟩
    | true =>
      obtain ⟨hx,flag⟩ := cond hy
      refine ⟨(k,y.2),Prod.ext hk ?_⟩
      change y.2 = mark (live x) x.2 _ _
      rw [hx]
      cases h : x.2 with
      | false => simp [mark]
      | true => simp [mark,flag h]

theorem divides_W (x : N) (hx : live x = true) : dvd x W :=
  ⟨W,(W_mul _ hx).symm⟩

theorem W_divides (x : N) : dvd W x ↔ x.1 = 0 := by
  rw [divisor_test]
  simp [W,live]
  grind

theorem nat_divides (n : Nat) (hn : n ≠ 0) (x : N) :
    dvd (nat n) x ↔ n ∣ x.1 := by
  rw [divisor_test]
  simp [live,nat,hn]

theorem E_divides (x : N) : dvd E x ↔ x = nat 0 ∨ x.2 = true := by
  rw [divisor_test]
  cases h : live x with
  | false => simp [(live_zero x).mp h,E,live,nat]
  | true =>
    have nx : x ≠ nat 0 := fun ex => by
      have := (live_zero x).mpr ex
      rw [h] at this
      contradiction
    simp [nx,E,live]
    <;> grind [live]

/-- The prime divisibility implication, kept separate from nonunit status. -/
def primeLaw (p : N) : Prop :=
  ∀ x y, dvd p (mul x y) → dvd p x ∨ dvd p y

theorem W_prime_law : primeLaw W := by
  intro x y
  rw [W_divides,W_divides,W_divides]
  exact Nat.mul_eq_zero.mp

theorem E_prime_law : primeLaw E := by
  intro x y
  rw [E_divides,E_divides,E_divides]
  rintro (h | h)
  · have hv := (live_zero _).mpr h
    rw [live_mul] at hv
    rw [← live_zero, ← live_zero]
    grind
  · change mark _ x.2 _ y.2 = true at h
    simp [mark] at h
    grind

theorem extend_prime (p : Nat) (hp : p ≠ 0)
    (prime : ∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b) : primeLaw (nat p) := by
  intro x y
  rw [nat_divides p hp,nat_divides p hp,nat_divides p hp]
  exact prime _ _

theorem E_lift (n : Nat) (hn : n ≠ 0) : mul (nat n) E = (n,true) := by
  rw [mul_nat n _ hn]
  simp [E]

theorem marked_not_prime (n : Nat) (hn : 1 < n) :
    ¬ primeLaw (n,true) := by
  intro law
  have ne : n ≠ 0 := by omega
  have m := E_lift n ne
  have d : dvd (n,true) (mul (nat n) E) := by
    rw [m]
    exact ⟨nat 1,(mul_one _).symm⟩
  rcases law _ _ d with h | h
  · have bad := ((divisor_test _ _).mp h).2 (by simp [live,nat,ne])
    exact Bool.noConfusion (bad.2 rfl)
  · have a : n ∣ 1 := ((divisor_test _ _).mp h).1
    have := Nat.le_of_dvd (by decide : 0 < 1) a
    omega

theorem natural_successor_skips_W (x : N) : plus x (nat 1) ≠ W := by
  intro e
  have h := congrArg Prod.fst e
  simp [plus,W,nat] at h

theorem cancel_image {A : Type} (f : N → A) (add : A → A → A)
    (preserve : ∀ x y, f (plus x y) = add (f x) (f y))
    (cancel : ∀ a b c, add a b = add a c → b = c) :
    ∀ x, f x = f (nat x.1) := by
  have kill : f W = f (nat 0) := by
    apply cancel (f W)
    rw [← preserve,← preserve]
    rfl
  rintro ⟨m,b⟩
  cases b with
  | false => rfl
  | true =>
    have e : plus (nat m) W = (m,true) := rfl
    change f (m,true) = f (nat m)
    rw [← e,preserve,kill,← preserve,add_zero]

/-- Only a left additive inverse for 1 and one distributive law
    are required. No global order or cancellation hypothesis. -/
theorem minus_one_obstruction {A : Type} (add mul : A → A → A)
    (zero one neg w : A)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (left : ∀ x, add zero x = x)
    (dist : ∀ x y, mul (add x y) w = add (mul x w) (mul y w))
    (minus : add neg one = zero)
    (unit : mul one w = w) (ann : mul zero w = zero)
    (idem : add w w = w) : w = zero := by
  have e : add (mul neg w) w = zero := by
    have h := dist neg one
    rw [minus,unit,ann] at h
    exact h.symm
  calc
    w = add zero w := (left _).symm
    _ = add (add (mul neg w) w) w := by rw [e]
    _ = zero := by rw [assoc,idem,e]


def rank (x : N) : Nat := x.1*2 + x.2.toNat

theorem between (n : Nat) :
    rank (nat n) < rank (plus (nat n) W) ∧
    rank (plus (nat n) W) < rank (nat (n+1)) := by
  simp [rank,nat,plus,W]
  <;> omega

theorem rank_injective (x y : N) (h : rank x = rank y) : x = y := by
  rcases x with ⟨a,hx⟩
  rcases y with ⟨b,hy⟩
  cases hx <;> cases hy <;> simp [rank] at * <;> omega

theorem plus_mono (x y z : N) (h : rank x ≤ rank y) :
    rank (plus x z) ≤ rank (plus y z) := by
  rcases x with ⟨a,hx⟩
  rcases y with ⟨b,hy⟩
  rcases z with ⟨c,hz⟩
  cases hx <;> cases hy <;> cases hz <;> simp [rank,plus] at * <;> omega

theorem mul_mono (x y z : N) (h : rank x ≤ rank y) :
    rank (mul x z) ≤ rank (mul y z) := by
  have head : x.1 ≤ y.1 := by
    simp only [rank] at h
    cases hx : x.2 <;> cases hy : y.2 <;> simp [hx,hy] at h <;> omega
  by_cases c : z.1 = 0
  · have flag : live x = true → live y = true := by
      intro hx
      cases hy : live y with
      | true => rfl
      | false =>
        have ey := (live_zero _).mp hy
        have eq : rank x = rank (nat 0) := by
          rw [ey] at h
          exact Nat.eq_zero_of_le_zero h
        have f := (live_zero x).mpr (rank_injective _ _ eq)
        simp [f] at hx
    have zm (a : N) : mul a z = if live a then z else nat 0 := by
      cases v : live a with
      | false => rw [(live_zero _).mp v,mul_comm,mul_zero]; rfl
      | true =>
        cases b : z.2 with
        | false =>
          have e : z = nat 0 := Prod.ext c b
          rw [e,mul_zero]; rfl
        | true =>
          have e : z = W := Prod.ext c b
          rw [e,W_mul a v]; rfl
    rw [zm,zm]
    split
    · rename_i hx
      simp [flag hx]
    · exact Nat.zero_le _
  · rcases Nat.eq_or_lt_of_le head with eq | lt
    · have b : x.2 = true → y.2 = true := by
        simp only [rank,eq] at h
        cases hx : x.2 <;> cases hy : y.2 <;> simp [hx,hy] at * <;> omega
      simp only [rank,mul,mark,live,eq]
      by_cases yz : y.1 = 0 <;> cases hx : x.2 <;> cases hy : y.2 <;> cases hz : z.2 <;>
        simp [hx,hy,hz,c,yz] at * <;> omega
    · have strict := Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_ne_zero c)
      change x.1*z.1*2 + (mul x z).2.toNat ≤ y.1*z.1*2 + (mul y z).2.toNat
      cases (mul x z).2 <;> cases (mul y z).2 <;> simp <;> omega

theorem cancellation_failure : plus W (nat 0) = plus W W ∧ nat 0 ≠ W := by decide
theorem every_positive_scale (n : Nat) (hn : 0 < n) : mul (nat n) W = W :=
  W_mul _ (by simp [live,nat,Nat.ne_of_gt hn])


theorem difference_test (x y : N) :
    (∃ z, plus x z = y) ↔ x.1 ≤ y.1 ∧ (x.2 = true → y.2 = true) := by
  constructor
  · rintro ⟨z,rfl⟩
    simp [plus]
    <;> grind
  · rintro ⟨h,k⟩
    refine ⟨(y.1-x.1,y.2), Prod.ext ?_ ?_⟩
    · change x.1 + (y.1-x.1) = y.1
      omega
    · change (x.2 || y.2) = y.2
      cases hx : x.2 <;> simp [hx] at * <;> grind

theorem unique_clean_difference (n : Nat) (x y : N)
    (eq : plus (nat n) x = plus (nat n) y) : x = y := by
  simp [plus,nat] at eq
  exact Prod.ext eq.1 eq.2

theorem marked_difference (m n : Nat) (z : N) :
    plus (m,true) z = (n,true) ↔ m + z.1 = n := by
  simp [plus]

end Boundary
#print axioms Boundary.live_zero
#print axioms Boundary.live_plus
#print axioms Boundary.live_mul
#print axioms Boundary.add_comm
#print axioms Boundary.add_assoc
#print axioms Boundary.add_zero
#print axioms Boundary.mul_comm
#print axioms Boundary.mul_assoc
#print axioms Boundary.distrib
#print axioms Boundary.mul_zero
#print axioms Boundary.mul_nat
#print axioms Boundary.mul_one
#print axioms Boundary.nat_add
#print axioms Boundary.nat_mul
#print axioms Boundary.W_mul
#print axioms Boundary.E_square
#print axioms Boundary.E_ne_one
#print axioms Boundary.nat_cancel
#print axioms Boundary.divisor_test
#print axioms Boundary.divides_W
#print axioms Boundary.W_divides
#print axioms Boundary.nat_divides
#print axioms Boundary.E_divides
#print axioms Boundary.W_prime_law
#print axioms Boundary.E_prime_law
#print axioms Boundary.extend_prime
#print axioms Boundary.E_lift
#print axioms Boundary.marked_not_prime
#print axioms Boundary.natural_successor_skips_W
#print axioms Boundary.cancel_image
#print axioms Boundary.minus_one_obstruction
#print axioms Boundary.between
#print axioms Boundary.rank_injective
#print axioms Boundary.plus_mono
#print axioms Boundary.mul_mono
#print axioms Boundary.cancellation_failure
#print axioms Boundary.every_positive_scale
#print axioms Boundary.difference_test
#print axioms Boundary.unique_clean_difference
#print axioms Boundary.marked_difference
