import MovingUnit

/- Trevor Ponto's moving-unit project. Short integer certificates by Codex.
   All numeric certificate checks use kernel reduction on bounded values. -/
namespace MovingUnit

/-- For pairs of powers, store lower bounds on both ratios at scale D. -/
def D : ℕ := 10^30

structure Node where
  p : ℕ
  q : ℕ
  lo : ℕ
  hi : ℕ

def Valid (M : ℕ) (s : Node) : Prop :=
  s.lo * 2^s.p ≤ D * 3^s.q ∧
  s.hi * (3*M+1)^s.q ≤ D * (2^s.p * M^s.q)

def combine (u v : Node) : Node :=
  ⟨u.p+v.p, u.q+v.q, u.lo*v.lo/D, u.hi*v.hi/D⟩

def seeds (M : ℕ) : Node × Node :=
  (⟨1,1,D*3/2,D*(2*M)/(3*M+1)⟩, ⟨2,1,D*3/4,D*(4*M)/(3*M+1)⟩)

def refinePair (pair : Node × Node) : Node × Node :=
  let z := combine pair.1 pair.2
  if D < z.lo then (z, pair.2) else (pair.1, z)

def bracket (M : ℕ) : ℕ → Node × Node
  | 0 => seeds M
  | n+1 => refinePair (bracket M n)

def Accept (z : Node × Node) (t a : ℕ) : Prop :=
  D < z.1.lo ∧ D < z.2.hi ∧ 0 < z.1.q ∧ 0 < z.2.q ∧
  z.2.p*z.1.q = z.1.p*z.2.q + 1 ∧ t = z.1.p+z.2.p ∧ a = z.1.q+z.2.q

theorem rounded_product {a b x y r s : ℕ}
    (h : a*x ≤ D*r) (g : b*y ≤ D*s) :
    a*b/D*(x*y) ≤ D*(r*s) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < D by decide)
  calc
    D*(a*b/D*(x*y)) = (D*(a*b/D))*(x*y) := by ring
    _ ≤ a*b*(x*y) := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
    _ = (a*x)*(b*y) := by ring
    _ ≤ (D*r)*(D*s) := Nat.mul_le_mul h g
    _ = D*(D*(r*s)) := by ring

theorem combine_valid {M : ℕ} {u v : Node} (h : Valid M u) (g : Valid M v) :
    Valid M (combine u v) := by
  simp only [Valid, combine, pow_add]
  constructor
  · exact rounded_product h.1 g.1
  · rw [show (2^u.p*2^v.p)*(M^u.q*M^v.q) = (2^u.p*M^u.q)*(2^v.p*M^v.q) by ring]
    exact rounded_product h.2 g.2

theorem bracket_valid (M k : ℕ) :
    Valid M (bracket M k).1 ∧ Valid M (bracket M k).2 := by
  induction k with
  | zero =>
    simp only [bracket, seeds, Valid, pow_one]
    exact ⟨⟨Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _⟩,
      ⟨Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _⟩⟩
  | succ k ih =>
    have v := combine_valid ih.1 ih.2
    simp only [bracket, refinePair]
    split
    · exact ⟨v, ih.2⟩
    · exact ⟨ih.1, v⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem accepted : Accept (bracket (2^71) 135) 114208327604 72057431991 := by
  unfold Accept
  decide

/-- Every prefix staying above M satisfies the upper growth bound. -/
theorem growth {M n t : ℕ} (floor : ∀ j, j < t → M ≤ orbit n j) :
    (2^t * M^odds n t) * orbit n t ≤ (3*M+1)^odds n t * n := by
  induction t with
  | zero => simp [orbit, odds]
  | succ t ih =>
    have old := ih (fun j hj => floor _ (Nat.lt_succ_of_lt hj))
    rw [odds, orbit, pow_succ]
    by_cases e : orbit n t % 2 = 0
    · rw [if_pos e]
      rw [Nat.mul_right_comm (2^t) 2, mul_assoc _ 2, step_even e]
      exact old
    · rw [if_neg e, pow_succ, pow_succ]
      have local_bound : M * (2*step (orbit n t)) ≤ (3*M+1)*orbit n t := by
        rw [step_odd e]
        nlinarith [floor t (Nat.lt_succ_self t)]
      calc
        _ = (2^t*M^odds n t) * (M*(2*step (orbit n t))) := by ring
        _ ≤ (2^t*M^odds n t) * ((3*M+1)*orbit n t) := Nat.mul_le_mul_left _ local_bound
        _ = (3*M+1) * ((2^t*M^odds n t) * orbit n t) := by ring
        _ ≤ (3*M+1) * ((3*M+1)^odds n t * n) := Nat.mul_le_mul_left _ old
        _ = _ := by ring

theorem lower_fraction {p q t a : ℕ} (qpos : 0 < q)
    (left : 2^p < 3^q) (cross : 3^a < 2^t) : p*a < t*q := by
  have cmp : (2:ℕ)^(p*a) < 2^(t*q) := by
    rw [pow_mul, pow_mul]
    refine (Nat.pow_le_pow_left left.le a).trans_lt ?_
    rw [← pow_mul, Nat.mul_comm q a, pow_mul]
    exact Nat.pow_lt_pow_left cross qpos.ne'
  exact lt_of_not_ge fun no => (not_lt_of_ge (Nat.pow_le_pow_right (by decide) no)) cmp

theorem upper_fraction {p q t a M : ℕ} (apos : 0 < a)
    (right : (3*M+1)^q < 2^p*M^q) (bound : 2^t*M^a ≤ (3*M+1)^a) : t*q < p*a := by
  have cmp := (Nat.pow_le_pow_left bound q).trans_lt (by
    rw [← pow_mul, Nat.mul_comm a q, pow_mul]
    exact Nat.pow_lt_pow_left right apos.ne' : ((3*M+1)^a)^q < (2^p*M^q)^a)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
    Nat.mul_comm a q] at cmp
  exact lt_of_not_ge fun no => (not_lt_of_ge
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) no))) cmp

theorem between_neighbors {p q r s t a : ℕ}
    (det : r*q = p*s+1) (lo : p*a < t*q) (hi : t*s < r*a) :
    p+r ≤ t ∧ q+s ≤ a := by
  have ea : r*a*q + t*q*s = p*a*s + t*s*q + a := by
    nlinarith only [congrArg (fun x => x*a) det]
  have et : r*(t*q) + p*(r*a) = r*(p*a) + p*(t*s) + t := by
    nlinarith only [congrArg (fun x => x*t) det]
  have i := Nat.mul_le_mul_right q hi
  have j := Nat.mul_le_mul_right s lo
  have l := Nat.mul_le_mul_left r lo
  have m := Nat.mul_le_mul_left p hi
  constructor
  · nlinarith only [et, l, m]
  · nlinarith only [ea, i, j]

theorem use_pair {M t a u v : ℕ} {z : Node × Node}
    (h : Valid M z.1 ∧ Valid M z.2) (ok : Accept z u v)
    (apos : 0 < a) (cross : 3^a < 2^t) (up : 2^t*M^a ≤ (3*M+1)^a) :
    u ≤ t ∧ v ≤ a := by
  obtain ⟨l,r,q,_,det,rfl,rfl⟩ := ok
  have left : 2^z.1.p < 3^z.1.q :=
    Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right l
      (Nat.pow_pos (by decide : 0 < 2))).trans_le h.1.1)
  have right : (3*M+1)^z.2.q < 2^z.2.p*M^z.2.q :=
    Nat.lt_of_mul_lt_mul_left ((Nat.mul_lt_mul_of_pos_right r
      (Nat.pow_pos (Nat.succ_pos _))).trans_le h.2.2)
  exact between_neighbors det (lower_fraction q left cross) (upper_fraction apos right up)

/-- The first crossing must occur on an even input. -/
theorem last_even {n k : ℕ} (h : First n (k+1)) :
    orbit n k % 2 = 0 := by
  by_contra odd
  have prev := h.2 k (Nat.lt_succ_self k)
  have c := h.1
  rw [odds, if_neg odd, pow_succ, pow_succ] at c
  exact (not_lt_of_ge (Nat.mul_le_mul prev (by decide : 2 ≤ 3))) c

/-- Applies to any prefix that stays above its starting value and
    has crossed by its endpoint. No periodicity premise. -/
theorem interval_bound {M n t u v k : ℕ} (ok : Accept (bracket M k) u v)
    (pos : 0 < n) (big : M ≤ n)
    (floor : ∀ j, j ≤ t → n ≤ orbit n j)
    (cross : 3^odds n t < 2^t) : u ≤ t ∧ v ≤ odds n t := by
  have h := growth (n := n) (M := M) (t := t) (fun j hj => big.trans (floor j hj.le))
  have up := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ (floor t le_rfl)).trans h) pos
  have ap : 0 < odds n t := by
    by_contra! no
    have e := Nat.eq_zero_of_le_zero no
    rw [e, pow_zero, pow_zero, mul_one] at up
    rw [e, pow_zero] at cross
    exact (not_lt_of_ge up) cross
  exact use_pair (bracket_valid M k) ok ap cross up

theorem large_prefix {n t : ℕ} (big : 2^71 ≤ n)
    (floor : ∀ j, j ≤ t → n ≤ orbit n j)
    (cross : 3^odds n t < 2^t) :
    114208327604 ≤ t ∧ 72057431991 ≤ odds n t :=
  interval_bound accepted (lt_of_lt_of_le (by decide) big) big floor cross

theorem large_failure {n t : ℕ} (big : 2^71 ≤ n) (hit : First n t)
    (miss : n ≤ orbit n t) : 114208327604 ≤ t ∧ 72057431991 ≤ odds n t := by
  apply large_prefix big _ hit.1
  intro j hj
  rcases lt_or_eq_of_le hj with early | eq
  · exact no_earlier_drop hit early
  · exact eq.symm ▸ miss

theorem large_success {n t : ℕ} (big : 2^71 ≤ n) (hit : First n t)
    (short : t < 114208327604 ∨ odds n t < 72057431991) :
    orbit n t < n ∧ ∀ j, j < t → n ≤ orbit n j := by
  refine ⟨?_, fun _ hj => no_earlier_drop hit hj⟩
  by_contra! miss
  obtain ⟨h,g⟩ := large_failure big hit miss
  omega

/-- A nontrivial return requires a strict crossing, unless it is the
    trivial empty path. -/
theorem large_return {n t : ℕ} (big : 2^71 ≤ n) (len : 0 < t)
    (floor : ∀ j, j ≤ t → n ≤ orbit n j) (ret : orbit n t = n) :
    114208327604 ≤ t ∧ 72057431991 ≤ odds n t := by
  have e := ledger n t
  rw [ret] at e
  have odd : n % 2 ≠ 0 := by
    intro ev
    have u := floor 1 len
    change n ≤ step n at u
    have v := step_even ev
    omega
  have c : ∀ i, 0 < i → 0 < correction n i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro _
      cases i with
      | zero => simp [correction, orbit, odd]
      | succ j =>
        have v := ih (Nat.succ_pos j)
        rw [correction]
        split
        · exact v
        · exact Nat.add_pos_left (Nat.mul_pos (by decide) v) _
  apply large_prefix big floor
  by_contra! fail
  have aux := Nat.mul_le_mul_right n fail
  have cp := c t len
  omega

/- Parallel certificate for the start range used in the literature.
    This proof itself never assumes an external verification. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem baseline_pair :
    Accept (bracket (28*10^18) 125) 10439860591 6586818670 := by
  unfold Accept
  decide

theorem baseline_failure {n t : ℕ} (big : 28*10^18 ≤ n) (hit : First n t)
    (miss : n ≤ orbit n t) : 10439860591 ≤ t ∧ 6586818670 ≤ odds n t := by
  apply interval_bound baseline_pair (lt_of_lt_of_le (by decide) big) big _ hit.1
  intro j hj
  rcases lt_or_eq_of_le hj with early | eq
  · exact no_earlier_drop hit early
  · exact eq.symm ▸ miss

/-- The range premise is explicit. Eventual convergence is insufficient
    as a replacement for this premise. -/
theorem all_failure
    (small : ∀ n, 2 ≤ n → n ≤ 28*10^18 → ∀ k, First n k → orbit n k < n)
    {n t : ℕ} (start : 2 ≤ n) (hit : First n t) (miss : n ≤ orbit n t) :
    10439860591 ≤ t ∧ 6586818670 ≤ odds n t := by
  rcases le_total n (28*10^18) with h | h
  · exact ((not_lt_of_ge miss) (small n start h t hit)).elim
  · exact baseline_failure h hit miss

end MovingUnit

#print axioms MovingUnit.rounded_product
#print axioms MovingUnit.combine_valid
#print axioms MovingUnit.bracket_valid
#print axioms MovingUnit.accepted
#print axioms MovingUnit.growth
#print axioms MovingUnit.lower_fraction
#print axioms MovingUnit.upper_fraction
#print axioms MovingUnit.between_neighbors
#print axioms MovingUnit.use_pair
#print axioms MovingUnit.last_even
#print axioms MovingUnit.interval_bound
#print axioms MovingUnit.large_prefix
#print axioms MovingUnit.large_failure
#print axioms MovingUnit.large_success
#print axioms MovingUnit.large_return
#print axioms MovingUnit.baseline_pair
#print axioms MovingUnit.baseline_failure
#print axioms MovingUnit.all_failure
