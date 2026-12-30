import Lean
namespace Cut38
-- Invert an odd shortcut edge on its actual domain.
def T (n : Nat) := if n%2 = 0 then n/2 else (3*n+1)/2

theorem oddInverse (x y : Nat) :
    (x%2=1 ∧ T x=y) ↔ 3*(x+1)=2*(y+1) := by
  unfold T
  split <;> omega

def walk : Nat → Nat → Nat
  | 0,x => x
  | j+1,x => T (walk j x)

theorem cell (u x j : Nat) :
    (walk j x = 2*u ∧ ∀ i, i<j → walk i x % 2 = 1) ↔
    3^j*(x+1)=2^j*(2*u+1) := by
  induction j generalizing x with
  | zero => simp [walk]; omega
  | succ j ih =>
    have rev (i : Nat) : walk (i+1) x = walk i (T x) := by
      induction i with
      | zero => rfl
      | succ i hi => exact congrArg T hi
    have pow : 3^(j+1)*(x+1) = 2^(j+1)*(2*u+1) ↔
        x%2=1 ∧ 3^j*(T x+1)=2^j*(2*u+1) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc (2^j),
        Nat.mul_left_comm (2^j) 2]
      have odd : 3^j%2=1 := by
        clear ih rev
        induction j with
        | zero => rfl
        | succ m h => rw [Nat.pow_succ]; omega
      constructor
      · intro e
        have ev : (3^j*(3*(x+1)))%2=0 := by rw [e]; omega
        rw [Nat.mul_mod, odd, Nat.one_mul, Nat.mod_mod] at ev
        have hx : x%2=1 := by omega
        have z := (oddInverse x (T x)).mp ⟨hx,rfl⟩
        rw [z, Nat.mul_left_comm] at e
        exact ⟨hx, by omega⟩
      · rintro ⟨hx,z⟩
        rw [(oddInverse x (T x)).mp ⟨hx,rfl⟩, Nat.mul_left_comm, z]
    rw [pow, rev]
    have h := ih (T x)
    rw [← h]
    constructor
    · rintro ⟨e,g⟩
      exact ⟨g 0 (by omega), e, fun i hi => by rw [← rev]; exact g _ (by omega)⟩
    · rintro ⟨hx,e,g⟩
      refine ⟨e, ?_⟩
      intro i hi
      cases i with
      | zero => exact hx
      | succ i => rw [rev]; exact g i (by omega)

-- Clear denominators on each finite calculation. Nodes are listed once.
def mass (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => w x + mass w xs

theorem allocated (vertices : List Nat) (requests : List Nat)
    (pay : Nat → Nat → Nat) (cap : Nat → Nat)
    (budget : ∀ i, mass (pay i) requests ≤ cap i) :
    mass (fun j => mass (fun i => pay i j) vertices) requests ≤ mass cap vertices := by
  induction vertices with
  | nil =>
    induction requests with
    | nil => exact Nat.le_refl _
    | cons j js ih => simp [mass] at *; exact ih (fun i => by have := budget i; omega)
  | cons i vs ih =>
    have split (qs : List Nat) :
        mass (fun j => mass (fun k => pay k j) (i::vs)) qs =
        mass (pay i) qs + mass (fun j => mass (fun k => pay k j) vs) qs := by
      induction qs with
      | nil => rfl
      | cons j js h =>
        rw [mass, h]
        simp only [mass]
        omega
    rw [split, mass]
    exact Nat.add_le_add (budget i) ih

-- Elementwise cut bound. inW, outW sum the edge weights ending and starting
-- in S. excess is an upper bound on the inbound boundary.
theorem upper (demand supply margin inW outW received available bonus excess : Nat)
    (balance : demand+outW = supply+inW+margin)
    (sub : received + margin ≤ demand + bonus)
    (covers : supply ≤ available)
    (cross : inW ≤ outW + excess) :
    received ≤ available + bonus + excess := by omega

theorem lower (demand supply margin inW outW available boundary annulus : Nat)
    (balance : demand+outW = supply+inW+margin)
    (covers : available ≤ supply+annulus)
    (cross : outW ≤ inW+boundary) :
    margin + available ≤ demand + annulus + boundary := by omega

theorem average (L : List Nat) (gap fixed : Nat)
    (each : ∀ w ∈ L, gap ≤ fixed + w) :
    L.length * gap ≤ L.length * fixed + mass id L := by
  induction L with
  | nil => simp [mass]
  | cons a l ih =>
    have ha := each a (by simp)
    have hl := ih (fun w hw => each w (by simp [hw]))
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul, mass]
    simp only [id]
    omega
#print axioms cell
#print axioms allocated
#print axioms upper
#print axioms lower
#print axioms average
end Cut38
