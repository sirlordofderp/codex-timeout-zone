import IntervalCut
open Finset
namespace MovingUnit

theorem same_time_injective {x y p : ℕ} (hp : 0 < p)
    (hx : orbit x p = x) (hy : orbit y p = y) (e : step x = step y) : x = y := by
  have a : orbit x (1+(p-1)) = orbit y (1+(p-1)) := by
    rw [orbit_extend, orbit_extend y]
    change orbit (step x) (p-1) = orbit (step y) (p-1)
    rw [e]
  rwa [Nat.add_sub_of_le hp,hx,hy] at a

theorem periodic_phase {m p : ℕ} (h : LoopData m p) (j : ℕ) :
    orbit (orbit m j) p = orbit m j := by
  rw [← orbit_extend,Nat.add_comm,orbit_extend,h.returns]

theorem visit_facts {m p x : ℕ} (h : LoopData m p) (mem : x ∈ oddVisits m p) :
    m ≤ x ∧ x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ orbit x p = x := by
  obtain ⟨v,o⟩ := mem_filter.mp mem
  obtain ⟨j,_,rfl⟩ := mem_image.mp v
  exact ⟨h.least j,o,fun d => cycle_coprime h (back_three d).1,periodic_phase h j⟩

theorem sibling_ban {m p x : ℕ} (h : LoopData m p) (mem : x ∈ oddVisits m p) :
    4*x+1 ∉ oddVisits m p := by
  intro other
  obtain ⟨_,odd,_,cy⟩ := visit_facts h mem
  have r := (visit_facts h other).2.2.2
  let v := 4*x+1
  have even : step v = 2*(3*x+1) := by
    dsimp [v]; rw [step,if_neg (by omega)]; omega
  have s : step (step v) = 3*x+1 := by rw [even,step,if_pos (by omega)]; omega
  have e : step (3*x+1) = step x := by
    have o := step_odd odd
    have t := step_even (x:=3*x+1) (by omega)
    omega
  have a : orbit (3*x+1) p = 3*x+1 := by
    have q : orbit (orbit v 2) p = orbit v 2 := by
      rw [← orbit_extend,Nat.add_comm,orbit_extend,show orbit v p = v from r]
    rwa [show orbit v 2 = 3*x+1 from s] at q
  have := same_time_injective h.period a cy e
  omega

def shadow (x : ℕ) := if x%24=5 then x/4 else x
def slot (y : ℕ) := 7*(y/24) + (if y%24 = 1 then 0 else y%24/3-1)
def address (m x : ℕ) := slot (shadow x) - m/16

theorem shadow_range {x : ℕ} (o : x%2 ≠ 0) (t : x%3 ≠ 0) :
    (shadow x)%2 ≠ 0 ∧ (shadow x)%3 ≠ 0 ∧ (shadow x)%24 ≠ 5 ∧
    shadow x ≤ x ∧ x ≤ 4*shadow x+1 := by
  unfold shadow
  split <;> omega

theorem shadow_injective {m p x y : ℕ} (h : LoopData m p)
    (u : x ∈ oddVisits m p) (v : y ∈ oddVisits m p) (e : shadow x = shadow y) :
    x = y := by
  unfold shadow at e
  split_ifs at e <;> try omega
  · exact False.elim (sibling_ban h v (by rwa [show 4*y+1=x by omega]))
  · exact False.elim (sibling_ban h u (by rwa [show 4*x+1=y by omega]))

theorem slot_info {x : ℕ} (o : x%2 ≠ 0) (t : x%3 ≠ 0) (z : x%24 ≠ 5) :
    slot x/7 = x/24 ∧ (slot x)%7 ≤ 6 ∧
    (if slot x%7=0 then x%24=1 else x%24/3=slot x%7+1) ∧
    7*x ≤ 24*slot x+48 ∧ 24*slot x ≤ 7*x+48 := by
  unfold slot
  split_ifs <;> omega

theorem slot_injective {x y : ℕ}
    (xo : x%2 ≠ 0) (xt : x%3 ≠ 0) (xz : x%24 ≠ 5)
    (yo : y%2 ≠ 0) (yt : y%3 ≠ 0) (yz : y%24 ≠ 5) (e : slot x = slot y) :
    x = y := by
  have a := slot_info xo xt xz
  have b := slot_info yo yt yz
  rw [e] at a
  have f (n : ℕ) : n/3 = 8*(n/24) + n%24/3 := by omega
  have := f x
  have _g := f y
  split_ifs at a b <;> omega

theorem address_info {m p x : ℕ} (h : LoopData m p) (u : x ∈ oddVisits m p) :
    m/16 ≤ slot (shadow x) ∧ m/2 + 10*address m x + 9 ≤ 3*x := by
  obtain ⟨lo,o,t,_⟩ := visit_facts h u
  obtain ⟨a,b,c,d,e⟩ := shadow_range o t
  have q := slot_info a b c
  have := (loop_band h).1
  unfold address
  omega

theorem address_injective {m p x y : ℕ} (h : LoopData m p)
    (u : x ∈ oddVisits m p) (v : y ∈ oddVisits m p) (e : address m x = address m y) :
    x = y := by
  obtain ⟨_,o,t,_⟩ := visit_facts h u
  obtain ⟨_,r,s,_⟩ := visit_facts h v
  obtain ⟨a,b,c,_⟩ := shadow_range o t
  obtain ⟨d,f,g,_⟩ := shadow_range r s
  have l := (address_info h u).1
  have k := (address_info h v).1
  unfold address at e
  exact shadow_injective h u v (slot_injective a b c d f g (by omega))
end MovingUnit

#print axioms MovingUnit.same_time_injective
#print axioms MovingUnit.periodic_phase
#print axioms MovingUnit.visit_facts
#print axioms MovingUnit.sibling_ban
#print axioms MovingUnit.shadow_range
#print axioms MovingUnit.shadow_injective
#print axioms MovingUnit.slot_info
#print axioms MovingUnit.slot_injective
#print axioms MovingUnit.address_info
#print axioms MovingUnit.address_injective
