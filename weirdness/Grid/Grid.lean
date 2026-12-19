import Init

/- Trevor Ponto's terminal 1. Codex formal checks, Lean 4.36.0.
   x n is the signed integer numerator at precision n. -/
namespace Grid
abbrev Seq := Nat → Int
def Ev (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n
def Lt (x y : Seq) := Ev (fun n => x n < y n)
def Same (x y : Seq) := Ev (fun n => x n = y n)
def const (k : Int) : Seq := fun _ => k
def W := const 1
def insertZero (x : Seq) : Seq := fun n => x (n-1)
def delta (b : Int) (x : Seq) : Seq := fun n => x n - b * insertZero x n

theorem first (x : Seq) (h : Lt (const 0) x) :
    Ev (fun n => W n ≤ x n) := by
  obtain ⟨N,h⟩ := h
  exact ⟨N,fun n hn => (show (1:Int) ≤ x n from h n hn)⟩

theorem shift : insertZero W = W := rfl

theorem bounded (z : Seq) (a : Int) (width : Nat)
    (bd : Ev (fun n => a ≤ z n ∧ z n ≤ a + (width : Int)))
    (cmp : ∀ k, Lt z (const k) ∨ Same z (const k) ∨ Lt (const k) z) :
    ∃ k, Same z (const k) := by
  induction width generalizing a with
  | zero =>
    obtain ⟨N,h⟩ := bd
    refine ⟨a,N,fun n hn => ?_⟩
    have := h n hn
    unfold const
    omega
  | succ w ih =>
    obtain ⟨N,h⟩ := bd
    rcases cmp a with ⟨M,hm⟩|eq|⟨M,hm⟩
    · have a1 := h (max N M) (Nat.le_max_left _ _)
      have a2 := hm (max N M) (Nat.le_max_right _ _)
      unfold const at a2
      omega
    · exact ⟨a,eq⟩
    · apply ih (a+1)
      refine ⟨max N M,fun n hn => ?_⟩
      have a1 := h n (Nat.le_trans (Nat.le_max_left _ _) hn)
      have a2 := hm n (Nat.le_trans (Nat.le_max_right _ _) hn)
      unfold const at a2
      omega

theorem forcedTail (G : Seq → Prop) (b : Int) (x : Seq) (hx : G x)
    (closed : ∀ y, G y → G (delta b y))
    (contains : ∀ k, G (const k))
    (total : ∀ u v, G u → G v → Lt u v ∨ Same u v ∨ Lt v u)
    (a : Int) (w : Nat) (bd : Ev (fun n => a ≤ delta b x n ∧ delta b x n ≤ a + (w : Int))) :
    ∃ k, Same (delta b x) (const k) :=
  bounded _ a w bd (fun k => total _ _ (closed _ hx) (contains k))

theorem divisor (b m : Int) (h : Ev (fun n => m ∣ b^n - 1)) :
    m ∣ b - 1 := by
  obtain ⟨N,h⟩ := h
  have a := h N (Nat.le_refl _)
  have c := h (N+1) (Nat.le_succ _)
  have e : b^(N+1) - 1 - (b^N - 1)*b = b-1 := by
    rw [Int.pow_succ,Int.sub_mul,Int.one_mul]
    omega
  exact e ▸ (show m ∣ b^(N+1) - 1 - (b^N - 1)*b from Int.dvd_sub c (Int.dvd_mul_of_dvd_left a))

theorem converse (b m : Int) (h : m ∣ b-1) (n : Nat) : m ∣ b^n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : b^(n+1) - 1 = (b^n - 1)*b + (b-1) := by
      rw [Int.pow_succ,Int.sub_mul,Int.one_mul]
      omega
    rw [e]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih) h

theorem iffDivisor (b m : Int) : Ev (fun n => m ∣ b^n - 1) ↔ m ∣ b - 1 :=
  ⟨divisor b m,fun h => ⟨0,fun n _ => converse b m h n⟩⟩

theorem noHalf (x : Seq) : ¬ Same (fun n => x n + x n) W := by
  rintro ⟨N,h⟩
  have e := h N (Nat.le_refl N)
  change x N + x N = 1 at e
  omega
-- No associativity if left multiplication by two is doubling,
-- half times two is one and one acts normally on W.
theorem noAssoc (mul : Seq → Seq → Seq) (two half one : Seq)
    (assoc : ∀ x y z, Same (mul (mul x y) z) (mul x (mul y z)))
    (resp : ∀ x y, Same x y → Same (mul x W) (mul y W))
    (inverse : Same (mul two half) one)
    (unit : Same (mul one W) W)
    (double : ∀ x, Same (mul two x) (fun n => x n + x n)) : False := by
  obtain ⟨A,ha⟩ := assoc two half W
  obtain ⟨B,hb⟩ := resp _ _ inverse
  obtain ⟨C,hc⟩ := unit
  obtain ⟨D,hd⟩ := double (mul half W)
  apply noHalf (mul half W)
  refine ⟨A+B+C+D,fun n hn => ?_⟩
  exact (hd n (by omega)).symm.trans ((ha n (by omega)).symm.trans
    ((hb n (by omega)).trans (hc n (by omega))))

end Grid
#print axioms Grid.noAssoc

#print axioms Grid.first
#print axioms Grid.shift
#print axioms Grid.bounded
#print axioms Grid.forcedTail
#print axioms Grid.divisor
#print axioms Grid.converse
#print axioms Grid.iffDivisor
#print axioms Grid.noHalf
