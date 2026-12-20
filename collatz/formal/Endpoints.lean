import Waiting
import Mathlib.Data.Real.Hyperreal

/- Exact reciprocal scales in Mathlib's hyperreal field, for any base b ≥ 2.
   These are represented by sequences of integer powers and their inverses. -/
noncomputable section
namespace MovingUnit
open Filter Hyperreal

def topUnit (b : ℕ) : ℝ* := ofSeq (fun k => (b:ℝ)^horizon k)
def won (b : ℕ) : ℝ* := ofSeq (fun k => tailUnit b (horizon k))
def firstMark (b : ℕ) : ℝ* :=
  ofSeq (fun k => (waiting k:ℝ)*tailUnit b (horizon k))
def firstIndex : ℝ* := ofSeq (fun k => (waiting k:ℝ))

theorem seq_equal {f g : ℕ → ℝ} (h : ∀ᶠ k in atTop, f k = g k) :
    ofSeq f = ofSeq g :=
  Germ.coe_eq.mpr (h.filter_mono Nat.hyperfilter_le_atTop)

theorem flip {b : ℕ} (hb : 2 ≤ b) : topUnit b * won b = 1 := by
  change ofSeq (fun k => (b:ℝ)^horizon k * tailUnit b (horizon k)) =
    ofSeq (fun _ => 1)
  apply seq_equal
  exact eventually_of_forall fun k => by rw [tailUnit,weighted_tail hb,reciprocal_scale hb]

theorem upper_infinite {b : ℕ} (hb : 2 ≤ b) : InfinitePos (topUnit b) := by
  have l : Tendsto horizon atTop atTop :=
    tendsto_atTop_mono (f:=fun k : ℕ => k) (fun k => by change k ≤ horizon k; unfold horizon; omega) tendsto_id
  exact infinitePos_of_tendsto_top ((tendsto_pow_atTop_atTop_of_one_lt (radix_gt hb)).comp l)

theorem lower_tiny {b : ℕ} (hb : 2 ≤ b) : Infinitesimal (won b) ∧ 0 < won b := by
  have eq : (topUnit b)⁻¹ = won b := inv_eq_of_mul_eq_one_right (flip hb)
  rw [← eq]
  exact infinitePos_iff_infinitesimal_inv_pos.mp (upper_infinite hb)

theorem recover_index {b : ℕ} (hb : 2 ≤ b) : topUnit b * firstMark b = firstIndex := by
  change ofSeq (fun k => (b:ℝ)^horizon k * ((waiting k:ℝ)*tailUnit b (horizon k))) = firstIndex
  apply seq_equal
  exact eventually_of_forall fun k => by
    rw [mul_left_comm,tailUnit,weighted_tail hb,reciprocal_scale hb,mul_one]

theorem mark_bound {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (waiting k:ℝ)*tailUnit b (horizon k) ≤ place 2 k := by
  have h := waiting_min (lateSeed_pending k)
  have hn : waiting k * 2^k ≤ b^horizon k := by
    refine le_trans (Nat.mul_le_mul_right (2^k)
      (le_trans h (Nat.sub_le (2^(6*k+3)) 1))) ?_
    rw [← pow_add, show 6*k+3+k = horizon k by unfold horizon; omega]
    exact Nat.pow_le_pow_left hb _
  rw [tailUnit,weighted_tail hb,place_fraction,place_fraction,mul_one_div,
    div_le_div_iff (pow_pos (by exact_mod_cast (show 0 < b by omega)) _) (by norm_num),one_mul]
  exact_mod_cast hn

theorem mark_tiny {b : ℕ} (hb : 2 ≤ b) : Infinitesimal (firstMark b) := by
  apply infinitesimal_of_tendsto_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (place_zero_limit (x:=2) (by decide)) _ (mark_bound hb)
  intro k
  change 0 ≤ (waiting k:ℝ)*tailUnit b (horizon k)
  rw [tailUnit, weighted_tail hb]
  exact mul_nonneg (Nat.cast_nonneg _) (place_positive hb _).le

theorem fixed_failure (bad : ¬Collatz) : ∃ n : ℕ, 2 ≤ n ∧ ¬ReachesOne n ∧
    (∀ m, 0 < m → m < n → ReachesOne m) ∧ firstIndex = ((n:ℝ):ℝ*) := by
  obtain ⟨n,h,a,p,s⟩ := wait_sticks bad
  refine ⟨n,h,a,p,?_⟩
  change ofSeq (fun k => (waiting k:ℝ)) = ofSeq (fun _ => (n:ℝ))
  exact seq_equal (s.mono fun k e => by rw [e])

theorem endpoint_iff {b : ℕ} (hb : 2 ≤ b) :
    InfinitePos (topUnit b * firstMark b) ↔ Collatz := by
  rw [recover_index hb]
  constructor
  · intro inf
    by_contra bad
    obtain ⟨n,_,_,_,eq⟩ := fixed_failure bad
    exact (ne_of_lt (inf (n:ℝ))) eq.symm
  · intro c
    exact infinitePos_of_tendsto_top (tendsto_natCast_atTop_atTop.comp (wait_growth c))

end MovingUnit

#print axioms MovingUnit.seq_equal
#print axioms MovingUnit.flip
#print axioms MovingUnit.upper_infinite
#print axioms MovingUnit.lower_tiny
#print axioms MovingUnit.recover_index
#print axioms MovingUnit.mark_bound
#print axioms MovingUnit.mark_tiny
#print axioms MovingUnit.fixed_failure
#print axioms MovingUnit.endpoint_iff
