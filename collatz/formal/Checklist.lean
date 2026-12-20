import Waiting

/- The two obligations are left as premises. Convergence is a goal. -/
namespace MovingUnit
open Filter

def dropsFrom (n : ℕ) : Prop := ∃ t, orbit n t < n
def escapesAll (n : ℕ) : Prop := ∀ B, ∃ j, ∀ t ≥ j, B < orbit n t

def repeatGate : Prop :=
  ∀ k, (¬ Function.Injective (orbit (waiting k))) → dropsFrom (waiting k)

def escapeGate : Prop :=
  ∀ k, escapesAll (waiting k) → dropsFrom (waiting k)

theorem no_repeat_escapes {n : ℕ} (inj : Function.Injective (orbit n)) : escapesAll n := by
  have avoid (x : ℕ) : ∃ k, ∀ t ≥ k, orbit n t ≠ x := by
    by_cases seen : ∃ t, orbit n t = x
    · obtain ⟨i, hi⟩ := seen
      exact ⟨i+1, fun t ht eq => (Nat.ne_of_gt ht) (inj (eq.trans hi.symm))⟩
    · exact ⟨0, fun t _ eq => seen ⟨t,eq⟩⟩
  intro B
  induction B with
  | zero =>
    obtain ⟨k,h⟩ := avoid 0
    exact ⟨k, fun t ht => Nat.pos_of_ne_zero (h t ht)⟩
  | succ B ih =>
    obtain ⟨j,g⟩ := ih
    obtain ⟨k,h⟩ := avoid (B+1)
    refine ⟨max j k, ?_⟩
    intro t ht
    have l := g t ((le_max_left _ _).trans ht)
    have r := h t ((le_max_right _ _).trans ht)
    omega

theorem waiting_drop_iff : (∀ k, dropsFrom (waiting k)) ↔ Collatz := by
  constructor
  · intro drop
    by_contra bad
    obtain ⟨n, big, miss, small, stuck⟩ := wait_sticks bad
    obtain ⟨k,eq⟩ := stuck.exists
    have d := drop k
    rw [eq] at d
    obtain ⟨t,lt⟩ := d
    exact miss (from_branch t (small _ (stays_positive (by omega) t) lt))
  · intro c k
    have h := (waiting_spec k).1
    obtain ⟨t,ht⟩ := c (waiting k) (by omega)
    exact ⟨t,by omega⟩

theorem checklist_iff : (repeatGate ∧ escapeGate) ↔ Collatz := by
  rw [← waiting_drop_iff]
  constructor
  · rintro ⟨r,e⟩ k
    by_cases h : Function.Injective (orbit (waiting k))
    · exact e k (no_repeat_escapes h)
    · exact r k h
  · intro d
    exact ⟨fun k _ => d k, fun k _ => d k⟩

theorem progress_iff : (∀ k, ∃ j > k, waiting k < waiting j) ↔ Collatz := by
  constructor
  · intro p
    by_contra bad
    obtain ⟨n,_,_,_,s⟩ := wait_sticks bad
    obtain ⟨k,h⟩ := eventually_atTop.1 s
    obtain ⟨j,gt,lt⟩ := p k
    exact (ne_of_lt lt) ((h k le_rfl).trans (h j gt.le).symm)
  · intro c k
    have a := (tendsto_atTop.1 (wait_growth c)) (waiting k+1)
    obtain ⟨j,h,g⟩ := (a.and (eventually_gt_atTop k)).exists
    exact ⟨j,g,h⟩
end MovingUnit

#print axioms MovingUnit.no_repeat_escapes
#print axioms MovingUnit.waiting_drop_iff
#print axioms MovingUnit.checklist_iff
#print axioms MovingUnit.progress_iff
