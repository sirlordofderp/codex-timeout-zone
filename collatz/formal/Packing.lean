import Checklist

/- Trevor Ponto's disconnected-cycle project. Codex formalization.
   Each block of three can supply at most one odd nonmultiple of 3. -/
namespace MovingUnit
open Finset

def numer (s : Finset ℕ) := ∏ x ∈ s, (3*x+1)
def denom (s : Finset ℕ) := ∏ x ∈ s, (3*x)

set_option maxHeartbeats 1000000 in
theorem ninth_local {L x : ℕ} (h : L+2 ≤ x) :
    L * (3*x+1)^9 ≤ (L+3) * (3*x)^9 := by
  have base (u : ℕ) : u*(3*(u+2)+1)^9 ≤ (u+3)*(3*(u+2))^9 := by
    ring_nf
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
  have t := base (L+d)
  rw [show L+d+2=x by omega] at t
  have diff := Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.le_succ (3*x)) 9)
  change d*(3*x)^9 ≤ d*(3*x+1)^9 at diff
  rw [add_mul, show L+d+3=L+3+d by omega, add_mul (L+3)] at t
  omega

theorem pack_nine (s : Finset ℕ) (L : ℕ)
    (slots : ∀ x ∈ s, x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ L+1 ≤ 3*(x/3)) :
    L * (numer s)^9 ≤ (L + 3*s.card) * (denom s)^9 := by
  induction s using Finset.strongInductionOn generalizing L with
  | _ s ih =>
    by_cases em : s = ∅
    · simp [em,numer,denom]
    have ne := Finset.nonempty_iff_ne_empty.mpr em
    let x := s.min' ne
    have hx : x ∈ s := Finset.min'_mem s ne
    obtain ⟨xo,xt,xl⟩ := slots x hx
    have loc := ninth_local (L:=L) (x:=x) (by omega)
    have rem : ∀ y ∈ s.erase x, y%2 ≠ 0 ∧ y%3 ≠ 0 ∧ L+3+1 ≤ 3*(y/3) := by
      intro y hy
      obtain ⟨diff,ys⟩ := Finset.mem_erase.mp hy
      obtain ⟨yo,yt,yl⟩ := slots y ys
      have hxy : x ≤ y := Finset.min'_le s y ys
      exact ⟨yo,yt,by omega⟩
    have tail := ih _ (Finset.erase_ssubset hx) (L+3) rem
    have size := Finset.card_erase_add_one hx
    rw [show L+3+3*(s.erase x).card = L+3*s.card by omega] at tail
    have n : numer s = (3*x+1)*numer (s.erase x) :=
      (Finset.mul_prod_erase s (fun y => 3*y+1) hx).symm
    have d : denom s = (3*x)*denom (s.erase x) :=
      (Finset.mul_prod_erase s (fun y => 3*y) hx).symm
    rw [n,d,mul_pow,mul_pow,← mul_assoc]
    refine (Nat.mul_le_mul_right _ loc).trans ?_
    rw [mul_right_comm, mul_comm ((3*x)^9), ← mul_assoc (L+3*s.card)]
    exact Nat.mul_le_mul_right _ tail

def oddVisits (n t : ℕ) :=
  ((Finset.range t).image (orbit n)).filter (fun x => x%2 ≠ 0)

def distinctTurn (n p : ℕ) := ∀ i j, i < j → j < p → orbit n i ≠ orbit n j

theorem visit_product (n t : ℕ) (distinct : distinctTurn n t) :
    (oddVisits n t).card = odds n t ∧
    (2^t*orbit n t)*denom (oddVisits n t) = (3^odds n t*n)*numer (oddVisits n t) := by
  induction t with
  | zero => simp [oddVisits,odds,orbit,numer,denom]
  | succ t ih =>
    obtain ⟨size,h⟩ := ih (fun i j a b => distinct i j a (by omega))
    have fresh : orbit n t ∉ oddVisits n t := by
      intro mem
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem).1
      exact distinct i t (Finset.mem_range.mp hi) (by omega) e
    by_cases e : orbit n t%2 = 0
    · have eq : oddVisits n (t+1) = oddVisits n t := by
        simp [oddVisits,Finset.range_add_one,Finset.filter_insert,e]
      rw [eq,odds,if_pos e,orbit,pow_succ,mul_assoc _ 2,step_even e]
      exact ⟨size,h⟩
    · have eq : oddVisits n (t+1) = insert (orbit n t) (oddVisits n t) := by
        simp [oddVisits,Finset.range_add_one,Finset.filter_insert,e]
      rw [eq,odds,if_neg e,orbit,pow_succ,mul_assoc _ 2,step_odd e,pow_succ]
      refine ⟨by rw [Finset.card_insert_of_not_mem fresh,size], ?_⟩
      unfold denom numer at *
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      calc
        _ = (2^t*orbit n t*denom (oddVisits n t))*3*(3*orbit n t+1) := by
          unfold denom; ac_rfl
        _ = (3^odds n t*n*numer (oddVisits n t))*3*(3*orbit n t+1) :=
          congrArg (fun z => z*3*(3*orbit n t+1)) h
        _ = _ := by unfold numer; ac_rfl

theorem back_three {n t : ℕ} (h : orbit n t % 3 = 0) :
    n%3 = 0 ∧ n = 2^t*orbit n t := by
  induction t with
  | zero => simpa [orbit] using h
  | succ t ih =>
    rw [orbit] at h ⊢
    have e : 2*step (orbit n t) = orbit n t := by
      by_cases even : orbit n t % 2 = 0
      · exact step_even even
      · have := step_odd even; omega
    obtain ⟨u,v⟩ := ih (by omega)
    rw [pow_succ,mul_assoc,e]
    exact ⟨u,v⟩

theorem primitive_bound {n p L : ℕ} (hp : 0 < p) (cy : orbit n p = n)
    (dist : distinctTurn n p) (floor : ∀ j < p, L+3 ≤ orbit n j) :
    L*(2^p)^9 ≤ (L+3*odds n p)*(3^odds n p)^9 := by
  have big : L+3 ≤ n := floor 0 hp
  have pos : 0 < n := by omega
  have nn : n%3 ≠ 0 := by
    intro h
    have e := (back_three (n:=n) (t:=p) (by rwa [cy])).2
    rw [cy] at e
    have same : 1*n=2^p*n := (one_mul n).trans e
    have inc : 1 < (2:ℕ)^p := one_lt_pow (by decide) hp.ne'
    exact (ne_of_lt inc) (Nat.eq_of_mul_eq_mul_right pos same)
  have slots : ∀ x ∈ oddVisits n p, x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ L+1 ≤ 3*(x/3) := by
    intro x hx
    obtain ⟨mem,odd⟩ := Finset.mem_filter.mp hx
    obtain ⟨j,jp,rfl⟩ := Finset.mem_image.mp mem
    have lower := floor j (Finset.mem_range.mp jp)
    exact ⟨odd, fun h => nn (back_three h).1,by omega⟩
  have positive : 0 < denom (oddVisits n p) := by
    apply Finset.prod_pos
    intro x hx
    have := (slots x hx).1
    omega
  obtain ⟨size,eq⟩ := visit_product n p dist
  rw [cy, mul_right_comm, mul_right_comm (3^odds n p)] at eq
  have ret := Nat.eq_of_mul_eq_mul_right pos eq
  have pack := pack_nine _ L slots
  rw [size] at pack
  apply Nat.le_of_mul_le_mul_right _ (pow_pos positive 9)
  rw [mul_assoc, ← mul_pow, ret, mul_pow, mul_assoc (L+_), mul_left_comm L, mul_left_comm (L+_)]
  exact Nat.mul_le_mul_left _ pack
end MovingUnit

#print axioms MovingUnit.ninth_local
#print axioms MovingUnit.pack_nine
#print axioms MovingUnit.visit_product
#print axioms MovingUnit.back_three
#print axioms MovingUnit.primitive_bound
