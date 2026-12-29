import WindowTransfer

namespace MovingUnit

def enters (a x : ℕ) : Prop := ∃ j, orbit x j = a

def pinned (a x : ℕ) : ℕ := if x = a then a else step x

def pinnedOrbit (a x : ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => pinned a (pinnedOrbit a x j)

theorem defect_only {a x : ℕ} (ne : x ≠ a) :
    enters a x ↔ enters a (step x) := by
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero => exact (ne h).elim
    | succ k =>
      rw [Nat.add_comm,orbit_extend] at h
      exact ⟨k,h⟩
  · rintro ⟨j,h⟩
    exact ⟨1+j,by rw [orbit_extend]; exact h⟩

theorem pin_prefix {a x H : ℕ} (big : 2^H*a < x) :
    pinnedOrbit a x H = orbit x H := by
  induction H with
  | zero => rfl
  | succ H ih =>
    have w : 2^H*a < x := by rw [pow_succ',mul_assoc] at big; omega
    have ne : orbit x H ≠ a := by
      intro e
      have b := size_floor x H
      rw [e] at b
      omega
    rw [pinnedOrbit,ih w,pinned,if_neg ne,orbit]

theorem pin_stays {a x j : ℕ} (hit : orbit x j = a) (k : ℕ) :
    pinnedOrbit a x (j+k) = a := by
  have dichotomy (s : ℕ) : pinnedOrbit a x s = a ∨ pinnedOrbit a x s = orbit x s := by
    induction s with
    | zero => exact Or.inr rfl
    | succ s ih =>
      rw [pinnedOrbit,pinned,orbit]
      split
      · exact Or.inl rfl
      · next h => exact Or.inr (congrArg step (ih.resolve_left h))
  induction k with
  | zero => exact (dichotomy j).elim id (fun e => e.trans hit)
  | succ k ih => rw [← add_assoc,pinnedOrbit,ih,pinned,if_pos rfl]

theorem synced_late {x y t H : ℕ} (meet : orbit x t = orbit y t) (early : t ≤ H) :
    lateAt x H ↔ lateAt y H := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le early
  unfold lateAt
  rw [orbit_extend,orbit_extend y,meet]

theorem synced_pin {a x y t H : ℕ} (meet : orbit x t = orbit y t)
    (big : 2^t*a < x) (bigger : 2^t*a < y) (early : t ≤ H) :
    pinnedOrbit a x H = pinnedOrbit a y H := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le early
  clear early
  induction k with
  | zero => rw [Nat.add_zero,pin_prefix big,pin_prefix bigger,meet]
  | succ k ih => rw [← Nat.add_assoc]; exact congrArg (pinned a) ih

theorem sync_lifts {x y t : ℕ} (meet : orbit x t = orbit y t)
    (eq : odds x t = odds y t) (q : ℕ) :
    orbit (x+2^t*q) t = orbit (y+2^t*q) t := by
  rw [(lift_prefix x t q).1,(lift_prefix y t q).1,meet,eq]

end MovingUnit
#print axioms MovingUnit.defect_only
#print axioms MovingUnit.pin_prefix
#print axioms MovingUnit.pin_stays
#print axioms MovingUnit.synced_late
#print axioms MovingUnit.synced_pin
#print axioms MovingUnit.sync_lifts
