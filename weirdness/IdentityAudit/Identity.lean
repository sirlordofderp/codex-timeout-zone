import Integers

/- Exact identity audit of Trevor Ponto's target.
   The generic results require no order, topology or cut construction. -/
namespace Identity
variable {A : Type}

/-- x n is the nth repeated sum. A return at 10 makes every
    positive multiple agree with the multiple nine steps later. -/
theorem repeat_nine (x : Nat → A) (next : A → A)
    (step : ∀ n, x (n+1) = next (x n)) (ret : x 10 = x 1) (n : Nat) :
    x (n+10) = x (n+1) := by
  induction n with
  | zero => exact ret
  | succ n ih =>
    rw [show n+1+10 = (n+10)+1 by omega, step (n+10), ih, step (n+1)]

/-- Tripling 1 and 4 gives the same state. Only the stated
    compatibility of tripling with repeated sums is used. -/
theorem collision (x : Nat → A) (next triple : A → A)
    (step : ∀ n, x (n+1) = next (x n)) (ret : x 10 = x 1)
    (scale : ∀ n, triple (x n) = x (3*n)) :
    triple (x 4) = triple (x 1) := by
  rw [scale,scale]
  exact repeat_nine x next step ret 2

/-- Even without order, left cancellation of tripling forces
    all positive multiples to be identical. -/
theorem collapse (x : Nat → A) (next triple : A → A)
    (step : ∀ n, x (n+1) = next (x n)) (ret : x 10 = x 1)
    (scale : ∀ n, triple (x n) = x (3*n))
    (inj : ∀ i j, triple (x i) = triple (x j) → x i = x j) :
    ∀ n, x (n+1) = x 1 := by
  have four := inj 4 1 (collision x next triple step ret scale)
  have six : x 6 = x 3 := by
    rw [step 5, step 4, four, step 2, step 1]
  have two : x 2 = x 1 := by
    apply inj
    rw [scale,scale]
    exact six
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step (n+1),ih,← step 1,two]

/-- For a quotient q, the weak check triple(q) = dividend alone
    already prevents (3W)/3 = 1 when ordinary 3 and 12 differ.
    p and x represent the multiples of 1 and W respectively. -/
theorem direct_example (x p : Nat → A) (next four triple : A → A)
    (step : ∀ n, x (n+1) = next (x n)) (ret : x 10 = x 1)
    (fourW : four (x 3) = x 12) (fourOrd : four (p 3) = p 12)
    (ordinary : p 12 ≠ p 3) (three : triple (p 1) = p 3)
    (q : A) (exactQ : triple q = x 3) : q ≠ p 1 := by
  intro eq
  have h : p 3 = x 3 := three.symm.trans ((congrArg triple eq.symm).trans exactQ)
  apply ordinary
  rw [← fourOrd,h,fourW]
  exact repeat_nine x next step ret 2

/-- The upper and lower corrections cannot both be exact inverse
    additions if W is additively idempotent. -/
theorem correction (add : A → A → A)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (w one : A) (idem : add w w = w) (upper : add one w ≠ one) :
    ¬ ∃ t, add t w = one := by
  rintro ⟨t,ht⟩
  apply upper
  rw [← ht,assoc,idem]

open Boundary
theorem second_digit : plus W W = W := by decide

theorem third_quotient (q : N) :
    mul (nat 3) q = mul (nat 3) W ↔ q = W := by
  exact ⟨nat_cancel 3 (by decide) q W, fun h => congrArg (mul (nat 3)) h⟩

theorem ordinary_third (q : N) : mul (nat 3) q = nat 3 ↔ q = nat 1 := by
  constructor
  · intro h
    apply nat_cancel 3 (by decide)
    rw [mul_one,h]
  · intro h
    rw [h,mul_one]

theorem no_lower : ¬ ∃ x, plus x W = nat 1 :=
  correction plus add_assoc W (nat 1) second_digit E_ne_one

theorem no_inverse : ¬ ∃ x, mul W x = nat 1 := by
  rintro ⟨x,h⟩
  have := congrArg Prod.fst h
  simp [mul,W,nat] at this

theorem no_positive_alternation (pow : Nat → N) (start : pow 1 = W)
    (step : ∀ n, pow (n+1) = mul (pow n) W) : ∀ n, pow (n+1) = W := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [step (n+1), ih]
    rfl

end Identity
#print axioms Identity.repeat_nine
#print axioms Identity.collision
#print axioms Identity.collapse
#print axioms Identity.direct_example
#print axioms Identity.correction
#print axioms Identity.second_digit
#print axioms Identity.third_quotient
#print axioms Identity.ordinary_third
#print axioms Identity.no_lower
#print axioms Identity.no_inverse
#print axioms Identity.no_positive_alternation
