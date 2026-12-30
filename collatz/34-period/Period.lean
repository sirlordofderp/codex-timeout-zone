import Lean
/- Trevor Ponto's wave question. Codex, Lean 4.8.0, no external imports
   beyond Lean. S n f sums f over [0,2^n). P n f is spatial periodicity.
   E f n counts disagreed pairs separated by the highest bit.
   No hypothesis on convergence or the time to a first meeting. -/
namespace Wave34

def S : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n+1, f => S n f + S n (fun i => f (i+2^n))

def P (n : Nat) (f : Nat → Nat) := ∀ x, f (x+2^n) = f x

theorem add (n : Nat) (f g : Nat → Nat) :
    S n (fun x => f x + g x) = S n f + S n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [S, S, S, ih, ih (fun x => f (x+2^n)) (fun x => g (x+2^n))]
    exact Nat.add_add_add_comm _ _ _ _

theorem per {n : Nat} {f : Nat → Nat} (h : P n f) (x k : Nat) :
    f (x+2^n*k) = f x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, h _, ih]

-- Odd affine coefficients permute each full binary block modulo its size.
theorem aff (n : Nat) (f : Nat → Nat) (h : P n f) (a b : Nat) (ha : a%2=1) :
    S n (fun x => f (b+a*x)) = S n f := by
  induction n generalizing f with
  | zero =>
    simp only [S, Nat.mul_zero, Nat.add_zero]
    simpa using per h 0 b
  | succ n ih =>
    have shift (x : Nat) : f (b+a*(x+2^n)) = f (b+a*x+2^n) := by
      have e : a*2^n = 2^n + 2^(n+1)*(a/2) := by
        calc
          _ = 2^n*(1+2*(a/2)) := by rw [Nat.mul_comm a, show 1+2*(a/2) = a by omega]
          _ = _ := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.pow_succ]
      rw [Nat.mul_add, e, ← Nat.add_assoc, ← Nat.add_assoc, per h]
    let g := fun x => f x + f (x+2^n)
    have hg : P n g := by
      intro x
      dsimp [g]
      rw [Nat.add_assoc, ← Nat.mul_two, ← Nat.pow_succ, h _, Nat.add_comm]
    rw [S, S]
    simp only [shift]
    simpa only [g, add] using ih g hg

theorem eo (n : Nat) (f : Nat → Nat) :
    S (n+1) f = S n (fun i => f (2*i)) + S n (fun i => f (2*i+1)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [S, ih, ih, S, S]
    simp only [Nat.mul_add, Nat.pow_succ, Nat.mul_comm 2 (2^n), Nat.add_right_comm _ (2^n*2) 1]
    omega

def T (x : Nat) := if x%2=0 then x/2 else (3*x+1)/2

theorem station (n : Nat) (f : Nat → Nat) (h : P n f) :
    S (n+1) (fun i => f (T i)) = 2 * S n f := by
  have e (i : Nat) : T (2*i) = i := by unfold T; split <;> omega
  have o (i : Nat) : T (2*i+1) = 2+3*i := by unfold T; split <;> omega
  rw [eo]
  simp only [e, o]
  rw [aff n f h 3 2 (by decide), Nat.two_mul]

def it : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => it k (T x)

theorem lift (k x : Nat) : ∃ a, a%2=1 ∧ ∀ q, it k (x+2^k*q) = it k x + a*q := by
  induction k generalizing x with
  | zero => exact ⟨1, rfl, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨a, odd, e⟩ := ih (T x)
    have sh (q : Nat) : T (x+2^(k+1)*q) = T x + 2^k*((if x%2=0 then 1 else 3)*q) := by
      rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
      unfold T
      split <;> split <;> simp only [Nat.one_mul, Nat.mul_left_comm (2^k) 3 q] <;> omega
    refine ⟨a*(if x%2=0 then 1 else 3), by split <;> omega, ?_⟩
    intro q
    rw [it, it, sh, e, Nat.mul_assoc]

theorem blocks (n k : Nat) (g : Nat → Nat) :
    S (n+k) g = S n (fun x => S k (fun q => g (x+2^n*q))) := by
  induction k generalizing g with
  | zero => simp [S]
  | succ k ih =>
    rw [← Nat.add_assoc, S, ih, ih]
    simp only [S, Nat.mul_add, Nat.pow_add, ← Nat.add_assoc]
    exact (add _ _ _).symm

def d (x y : Nat) := if x=y then 0 else 1

theorem tri (x y z : Nat) : d x z ≤ d x y + d y z := by
  unfold d
  split <;> split <;> split <;> omega

theorem mono (n : Nat) (g h : Nat → Nat) (le : ∀ i, g i ≤ h i) :
    S n g ≤ S n h := by
  induction n generalizing g h with
  | zero => exact le 0
  | succ n ih =>
    rw [S, S]
    exact Nat.add_le_add (ih g h le) (ih _ _ (fun _ => le _))

def gap (f : Nat → Nat) (k x : Nat) := d (f x) (f (it k x))

theorem gapP (n k : Nat) (f : Nat → Nat) (h : P n f) : P (n+k) (gap f k) := by
  intro x
  obtain ⟨a, _, e⟩ := lift k x
  unfold gap
  rw [Nat.pow_add, per h, Nat.mul_comm (2^n), e, Nat.mul_comm a, per h]

theorem twice (n : Nat) (f : Nat → Nat) (h : P n f) :
    S (n+1) f = 2 * S n f := by
  rw [S, Nat.two_mul, show (fun i => f (i+2^n)) = f from funext h]

theorem stretch (n k : Nat) (f : Nat → Nat) (h : P n f) :
    S (n+k) f = 2^k * S n f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : P (n+k) f := fun x => by rw [Nat.pow_add, per h]
    rw [← Nat.add_assoc, twice _ _ hp, ih, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]

-- Count disagreements over k steps by charging each one to an edge.
theorem cost (n k : Nat) (f : Nat → Nat) (h : P n f) :
    2 * S (n+k) (gap f k) ≤ k * (2^k * S (n+1) (gap f 1)) := by
  induction k with
  | zero =>
    have z (i : Nat) : S i (fun _ => 0) = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [S, ih]
    have g : gap f 0 = fun _ => 0 := by funext x; simp [gap,it,d]
    simp [g,z]
  | succ k ih =>
    have r := mono (n+k+1) (gap f (k+1)) (fun x => gap f 1 x + gap f k (T x))
      (fun x => tri (f x) (f (T x)) (f (it k (T x))))
    rw [add, station _ _ (gapP n k f h), Nat.add_right_comm n k 1,
        stretch _ _ _ (gapP n 1 f h)] at r
    rw [Nat.add_right_comm n 1 k, Nat.add_assoc n k 1] at r
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc, Nat.succ_mul k,
        Nat.mul_left_comm k 2]
    omega

-- Varying the high n bits makes the endpoint residue exactly uniform.
theorem decorrelate (n : Nat) (f : Nat → Nat) (h : P n f) :
    S (n+n) (gap f n) = S n (fun x => S n (fun y => d (f x) (f y))) := by
  rw [blocks]
  apply congrArg (S n)
  funext x
  obtain ⟨a, odd, e⟩ := lift n x
  simp only [gap, per h, e]
  exact aff n (fun y => d (f x) (f y)) (fun y => by dsimp; rw [h _]) a (it n x) odd

theorem periodBound (n : Nat) (f : Nat → Nat) (h : P n f) :
    2 * S n (fun x => S n (fun y => d (f x) (f y))) ≤ n * (2^n * S (n+1) (gap f 1)) := by
  rw [← decorrelate n f h]
  exact cost n n f h

-- Bounded comparisons and an increasing subsum.
theorem bounded (n : Nat) (f g : Nat → Nat) (le : ∀ i, i < 2^n → f i ≤ g i) :
    S n f ≤ S n g := by
  induction n generalizing f g with
  | zero => exact le 0 (by decide)
  | succ n ih =>
    rw [Nat.pow_succ] at le
    rw [S, S]
    exact Nat.add_le_add (ih _ _ (fun i hi => le i (by omega)))
      (ih _ _ (fun i hi => le (i+2^n) (by omega)))

def R (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => R g k + g k

theorem inc (g : Nat → Nat) {a b : Nat} (h : a ≤ b) : R g a ≤ R g b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [R]; omega

theorem extend (g : Nat → Nat) (n a : Nat) :
    R g (a+2^n) = R g a + S n (fun i => g (a+i)) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc, ih, ih, S, Nat.add_assoc]
    simp only [Nat.add_assoc, Nat.add_comm (2^n)]

theorem asR (g : Nat → Nat) (n : Nat) : R g (2^n) = S n g := by
  simpa [R] using extend g n 0

theorem sub (g : Nat → Nat) (n : Nat) :
    S n (fun i => g (2+3*i)) ≤ S (n+2) g := by
  have aux (k : Nat) : R (fun i => g (2+3*i)) k ≤ R g (3*k) := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [R, show 3*(k+1) = 2+3*k+1 by omega, R]
      exact Nat.add_le_add_right (Nat.le_trans ih (inc g (by omega))) _
  rw [← asR, ← asR]
  exact Nat.le_trans (aux _) (inc g (by rw [Nat.pow_add, Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ (by decide)))

def E (f : Nat → Nat) (n : Nat) := S n (fun i => d (f i) (f (i+2^n)))

theorem grow (f : Nat → Nat) (hf : ∀ i, f (T (2*i)) = f (2*i)) (n : Nat) :
    E f n ≤ E f (n+1) := by
  have ev (i : Nat) : f (2*i) = f i := by
    have h := hf i
    rw [show T (2*i) = i by unfold T; split <;> omega] at h
    exact h.symm
  unfold E
  rw [eo n]
  have e (i : Nat) : f (2*i+2^(n+1)) = f (i+2^n) := by
    rw [show 2*i+2^(n+1) = 2*(i+2^n) by rw [Nat.pow_succ]; omega, ev]
  simp only [e, ev]
  exact Nat.le_add_right _ _

-- Compare a repeated first block to the actual labels on four blocks.
theorem bridge (n : Nat) (f h : Nat → Nat) (hf : ∀ i, f (T (2*i)) = f (2*i))
    (hp : P n h) (agree : ∀ i, i < 2^n → h i = f i) :
    S (n+1) (gap h 1) ≤ 4 * E f (n+1) + S (n+1) (gap f 1) := by
  let g := fun x => d (h x) (f x)
  have first : S n g ≤ 0 := by
    have z (i : Nat) : S i (fun _ => 0) = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [S, ih]
    rw [← z n]
    apply bounded
    intro i hi
    simp [g, agree i hi, d]
  have half : S (n+1) g ≤ E f n := by
    rw [S]
    have a : S n (fun i => g (i+2^n)) ≤ E f n := by
      apply bounded
      intro i hi
      dsimp [g]
      rw [hp _, agree i hi]
      exact Nat.le_refl _
    omega
  have half2 : S (n+1) (fun i => g i) ≤ E f n := half
  have full : S (n+2) g ≤ 2*E f n + E f (n+1) := by
    have a := mono (n+1) (fun i => g (i+2^(n+1))) (fun i => g i + d (f i) (f (i+2^(n+1))))
      (fun i => by
        dsimp [g]
        rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc, hp _, hp _]
        exact tri _ _ _)
    rw [add] at a
    change _ ≤ _ + E f (n+1) at a
    rw [show n+2=n+1+1 from rfl, S]
    omega
  have a := mono (n+1) (gap h 1) (fun i => (g i + g (T i)) + gap f 1 i) (fun i => by
    dsimp [g,gap,it]
    have p := tri (h i) (f i) (h (T i))
    have q := tri (f i) (f (T i)) (h (T i))
    rw [show d (h (T i)) (f (T i)) = d (f (T i)) (h (T i)) by unfold d; split <;> split <;> omega]
    omega)
  rw [add, add, eo n (fun i => g (T i))] at a
  have ev (i : Nat) : T (2*i) = i := by unfold T; split <;> omega
  have od (i : Nat) : T (2*i+1) = 2+3*i := by unfold T; split <;> omega
  simp only [ev, od] at a
  have b := sub g n
  have c := grow f hf n
  have ce : S (n+1) (fun i => gap f 1 i) = S (n+1) (gap f 1) := rfl
  have z : S n (fun i => g i) ≤ 0 := first
  omega

theorem defectBound (n : Nat) (f : Nat → Nat) (hf : ∀ i, f (T (2*i)) = f (2*i)) :
    2 * S n (fun x => S n (fun y => d (f x) (f y))) ≤ n * (2^n * (4 * E f (n+1) + S (n+1) (gap f 1))) := by
  let h := fun x => f (x % 2^n)
  have hp : P n h := by
    intro x
    dsimp [h]
    rw [Nat.add_mod_right]
  have agree (i : Nat) (hi : i < 2^n) : h i = f i := by
    dsimp [h]
    rw [Nat.mod_eq_of_lt hi]
  have cmp : S n (fun x => S n (fun y => d (f x) (f y))) ≤
      S n (fun x => S n (fun y => d (h x) (h y))) := by
    apply bounded
    intro i hi
    apply bounded
    intro j hj
    rw [agree i hi, agree j hj]
    exact Nat.le_refl _
  exact Nat.le_trans (Nat.mul_le_mul_left 2 cmp) (Nat.le_trans (periodBound n h hp)
    (Nat.mul_le_mul_left n (Nat.mul_le_mul_left _ (bridge n f h hf hp agree))))

theorem topBound (n : Nat) (f : Nat → Nat) (hf : ∀ i, f (T i) = f i) :
    2 * S n (fun x => S n (fun y => d (f x) (f y))) ≤ n * (2^n * (4 * E f (n+1))) := by
  have z (k : Nat) : S k (fun _ => 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [S, ih]
  have g : gap f 1 = fun _ => 0 := by funext x; simp [gap,it,hf,d]
  have b := defectBound n f (fun i => hf (2*i))
  rw [g, z, Nat.add_zero] at b
  exact b

#print axioms periodBound
#print axioms defectBound
#print axioms topBound
end Wave34
