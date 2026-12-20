import Sibling
open Finset
namespace MovingUnit

set_option maxHeartbeats 1000000 in
theorem tenth_local {u y : ℕ} (h : u+9 ≤ y) :
    u*(y+1)^10 ≤ (u+10)*y^10 := by
  have base (v : ℕ) : v*(v+9+1)^10 ≤ (v+10)*(v+9)^10 := by
    ring_nf
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have t := base (u+d)
  rw [show u+d+9=y by omega] at t
  have diff := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.le_succ y) 10)
  change d*y^10 ≤ d*(y+1)^10 at diff
  rw [add_mul, show u+d+10=u+10+d by omega, add_mul (u+10)] at t
  omega

theorem pack_ten {m p : ℕ} (h : LoopData m p) (s : Finset ℕ)
    (sub : s ⊆ oddVisits m p) :
    m/2*(numer s)^10 ≤ (m/2+10*s.card)*(denom s)^10 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases em : s = ∅
    · simp [em,numer,denom]
    have ne := Finset.nonempty_iff_ne_empty.mpr em
    let x := s.max' ne
    have hx : x ∈ s := Finset.max'_mem s ne
    have count : s.card ≤ (Finset.range ((3*x-(m/2+9))/10+1)).card := by
      apply Finset.card_le_card_of_inj_on (address m)
      · intro y hy
        have low := (address_info h (sub hy)).2
        have l : y ≤ x := Finset.le_max' s y hy
        rw [Finset.mem_range]
        omega
      · intro y hy z hz e
        exact address_injective h (sub hy) (sub hz) e
    rw [Finset.card_range] at count
    have size := Finset.card_erase_add_one hx
    have low := (address_info h (sub hx)).2
    have loc := tenth_local (u:=m/2+10*(s.erase x).card) (y:=3*x) (by omega)
    have tail := ih _ (Finset.erase_ssubset hx) (fun _ hy => sub (Finset.mem_of_mem_erase hy))
    have n : numer s = (3*x+1)*numer (s.erase x) :=
      (Finset.mul_prod_erase s (fun y => 3*y+1) hx).symm
    have d : denom s = (3*x)*denom (s.erase x) :=
      (Finset.mul_prod_erase s (fun y => 3*y) hx).symm
    calc
      _ = (m/2*(numer (s.erase x))^10)*(3*x+1)^10 := by rw [n,mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ tail
      _ = ((m/2+10*(s.erase x).card)*(3*x+1)^10)*(denom (s.erase x))^10 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ loc
      _ = _ := by rw [d,mul_pow (3*x) (denom (s.erase x)),show m/2+10*(s.erase x).card+10=m/2+10*s.card by omega]; ac_rfl

theorem tenth_bound {m p : ℕ} (h : LoopData m p) :
    m/2*(2^p)^10 ≤ (m/2+10*odds m p)*(3^odds m p)^10 := by
  have pos : 0 < m := lt_of_lt_of_le (by decide) h.big
  have positive : 0 < denom (oddVisits m p) := by
    apply Finset.prod_pos
    intro x hx
    have := (visit_facts h hx).1
    omega
  obtain ⟨size,eq⟩ := visit_product m p h.simple
  rw [h.returns, mul_right_comm, mul_right_comm (3^odds m p)] at eq
  have ret := Nat.eq_of_mul_eq_mul_right pos eq
  have pack := pack_ten h (oddVisits m p) (Finset.Subset.refl _)
  rw [size] at pack
  apply Nat.le_of_mul_le_mul_right _ (pow_pos positive 10)
  rw [mul_assoc, ← mul_pow, ret, mul_pow, mul_assoc (m/2+_), mul_left_comm (m/2), mul_left_comm (m/2+_)]
  exact Nat.mul_le_mul_left _ pack
end MovingUnit

#print axioms MovingUnit.tenth_local
#print axioms MovingUnit.pack_ten
#print axioms MovingUnit.tenth_bound
