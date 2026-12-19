import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Trevor Ponto's minimum and false descent question. Codex.
   An exact quotient of nonnegative converging readings with stable positivity. -/
open Filter Topology
noncomputable section
namespace Won
abbrev Stream := ℕ → ℝ

structure Reads (f : Stream) (r : ℝ) (b : Prop) : Prop where
  lim : Tendsto f atTop (𝓝 r)
  nn : ∀ᶠ n in atTop, 0 ≤ f n
  live : ∀ᶠ n in atTop, (0 < f n ↔ b)

def admitted (f : Stream) := ∃ r b, Reads f r b
def Possible (r : ℝ) (b : Prop) := 0 ≤ r ∧ (0 < r → b)
def dec : Stream := fun n => ((1:ℝ)/10)^n

variable {f g : Stream} {r s : ℝ} {b c : Prop}

theorem decimal : Reads dec 0 True := by
  refine ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_, ?_⟩
  · exact eventually_of_forall fun n => (pow_pos (by norm_num : (0:ℝ)<1/10) n).le
  · exact eventually_of_forall fun n => iff_true_intro (pow_pos (by norm_num : (0:ℝ)<1/10) n)

theorem constant (r : ℝ) (h : 0 ≤ r) : Reads (fun _ => r) r (0 < r) :=
  ⟨tendsto_const_nhds,eventually_of_forall fun _ => h,eventually_of_forall fun _ => Iff.rfl⟩

theorem unique (x : Reads f r b) (y : Reads f s c) : r = s ∧ b = c := by
  obtain ⟨_,h,k⟩ := (x.live.and y.live).exists
  exact ⟨tendsto_nhds_unique x.lim y.lim,propext (h.symm.trans k)⟩

theorem image (r : ℝ) (b : Prop) : (∃ f, Reads f r b) ↔ Possible r b := by
  constructor
  · rintro ⟨f,x⟩
    refine ⟨ge_of_tendsto x.lim x.nn, ?_⟩
    intro h
    obtain ⟨_,h1,h2⟩ := (x.live.and (x.lim.eventually (lt_mem_nhds h))).exists
    exact h1.mp h2
  · rintro ⟨h,k⟩
    by_cases e : 0 < r
    · have t := propext (iff_of_true e (k e))
      exact ⟨_,t ▸ constant r h⟩
    · have z : r = 0 := by linarith
      subst r
      by_cases hb : b
      · rw [propext (iff_true_intro hb)]
        exact ⟨_,decimal⟩
      · have t : (0:ℝ) < 0 ↔ b := iff_of_false (lt_irrefl _) hb
        rw [← propext t]
        exact ⟨_,constant 0 le_rfl⟩

theorem add (x : Reads f r b) (y : Reads g s c) :
    Reads (fun n => f n + g n) (r+s) (b ∨ c) := by
  refine ⟨x.lim.add y.lim,?_,?_⟩
  · filter_upwards [x.nn,y.nn] with n u v using add_nonneg u v
  · filter_upwards [x.nn,y.nn,x.live,y.live] with n u v h k
    rw [← h,← k]
    constructor
    · intro t
      by_cases e : 0 < f n
      · exact Or.inl e
      · exact Or.inr (by linarith)
    · rintro (t|t) <;> linarith

theorem mul (x : Reads f r b) (y : Reads g s c) :
    Reads (fun n => f n * g n) (r*s) (b ∧ c) := by
  refine ⟨x.lim.mul y.lim,?_,?_⟩
  · filter_upwards [x.nn,y.nn] with n u v using mul_nonneg u v
  · filter_upwards [x.nn,y.nn,x.live,y.live] with n u v h k
    rw [← h,← k]
    exact ⟨fun p => ⟨pos_of_mul_pos_left p v,pos_of_mul_pos_right p u⟩,
      fun p => mul_pos p.1 p.2⟩

theorem least (x : Reads f r b) (nz : ¬(r = 0 ∧ b = False)) :
    (r = 0 ∧ b = True) ∨ 0 < r := by
  have h := ((image r b).mp ⟨f,x⟩).1
  rcases h.eq_or_lt with he|hp
  · refine Or.inl ⟨he.symm,?_⟩
    by_cases hb : b
    · exact propext (iff_true_intro hb)
    · exact False.elim (nz ⟨he.symm,propext (iff_false_intro hb)⟩)
  · exact Or.inr hp

theorem scale (r : ℝ) (h : 0 < r) : Reads (fun n => r * dec n) 0 True := by
  simpa [h] using mul (constant r h.le) decimal

theorem shift : Reads (fun n => dec (n+1)) 0 True := by
  simpa [dec,pow_succ,mul_comm] using scale (1/10) (by norm_num)

theorem strict (n : ℕ) : 0 < dec (n+1) ∧ dec (n+1) < dec n := by
  have p := pow_pos (by norm_num : (0:ℝ)<1/10) n
  unfold dec
  rw [pow_succ]
  constructor <;> linarith

def weave (f g : Stream) : Stream :=
  fun n => if n%2 = 0 then f (n/2) else g (n/2)

theorem weave_even (f g : Stream) : (fun n => weave f g (2*n)) = f := by
  funext n
  unfold weave
  rw [if_pos (by omega : 2*n%2 = 0),show 2*n/2 = n by omega]

theorem weave_odd (f g : Stream) : (fun n => weave f g (2*n+1)) = g := by
  funext n
  unfold weave
  rw [if_neg (by omega : ¬(2*n+1)%2 = 0),show (2*n+1)/2 = n by omega]

theorem sampled (x : Reads f r b) (u : ℕ → ℕ) (h : Tendsto u atTop atTop) :
    Reads (fun n => f (u n)) r b :=
  ⟨x.lim.comp h,h.eventually x.nn,h.eventually x.live⟩

theorem merge (x : Reads f r b) (y : Reads g r b) : Reads (weave f g) r b := by
  have t : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with n hn
    omega
  have a := sampled x _ t
  have d := sampled y _ t
  refine ⟨?_,?_,?_⟩
  · intro U hu
    have ha : ∀ᶠ n : ℕ in atTop, f (n/2) ∈ U := a.lim hu
    have hd : ∀ᶠ n : ℕ in atTop, g (n/2) ∈ U := d.lim hu
    change ∀ᶠ n in atTop, weave f g n ∈ U
    filter_upwards [ha,hd] with n h k
    unfold weave
    split <;> assumption
  · filter_upwards [a.nn,d.nn] with n h k
    unfold weave
    split <;> assumption
  · filter_upwards [a.live,d.live] with n h k
    unfold weave
    split <;> assumption

variable {Y : Type}
def Blind (v : Stream → Y) :=
  ∀ h, admitted h → v (fun n => h (2*n)) = v (fun n => h (2*n+1))

theorem forced {v : Stream → Y} (law : Blind v) (x : Reads f r b) (y : Reads g r b) :
    v f = v g := by
  have e := law (weave f g) ⟨r,b,merge x y⟩
  rwa [weave_even,weave_odd] at e

theorem forced_descent {v : Stream → Y} (law : Blind v) (x : Reads f 0 True) :
    v f = v dec := forced law x decimal

theorem no_alternation {v : Stream → Y}
    (allStreams : ∀ h : Stream, v (fun n => h (2*n)) = v (fun n => h (2*n+1))) :
    v dec = v (fun _ => 0) := by
  have e := allStreams (weave dec (fun _ => 0))
  rwa [weave_even,weave_odd] at e

theorem idempotent {v : Stream → Y} (law : Blind v) :
    v (fun n => dec n + dec n) = v dec ∧ v (fun n => dec n * dec n) = v dec := by
  constructor
  · exact forced_descent law (by simpa using add decimal decimal)
  · exact forced_descent law (by simpa using mul decimal decimal)

theorem no_cancel {v : Stream → Y} (law : Blind v)
    (cancel : ∀ x y z : Stream, admitted x → admitted y → admitted z →
      v (fun n => x n + z n) = v (fun n => y n + z n) → v x = v y) :
    v dec = v (fun _ => 0) := by
  have h : admitted dec := ⟨_,_,decimal⟩
  apply cancel _ _ dec h ⟨_,_,constant 0 le_rfl⟩ h
  simpa only [zero_add] using (idempotent law).1

def value (f : Stream) : ℝ × Prop := (limUnder atTop f, ∀ᶠ n in atTop, 0 < f n)

theorem eval (x : Reads f r b) : value f = (r,b) := by
  apply Prod.ext
  · exact x.lim.limUnder_eq
  · apply propext
    change (∀ᶠ n in atTop, 0 < f n) ↔ b
    constructor
    · intro p
      obtain ⟨_,h,k⟩ := (x.live.and p).exists
      exact h.mp k
    · intro h
      filter_upwards [x.live] with n hn using hn.mpr h

theorem invariance : Blind value := by
  rintro f ⟨r,b,h⟩
  have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by dsimp; omega) tendsto_id
  have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by dsimp; omega) tendsto_id
  exact (eval (sampled h _ he)).trans (eval (sampled h _ ho)).symm

theorem finest {v : Stream → Y} (law : Blind v) (x : admitted f) (y : admitted g)
    (same : value f = value g) : v f = v g := by
  obtain ⟨r,b,h⟩ := x
  obtain ⟨s,c,k⟩ := y
  rw [eval h,eval k,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  exact forced law h k

theorem genuine : value dec ≠ value (fun _ => 0) := by
  rw [eval decimal,eval (constant 0 le_rfl)]
  simp

theorem separated (r : ℝ) (hr : 0 ≤ r) : value dec ≠ value (fun _ => r) := by
  rw [eval decimal,eval (constant r hr)]
  intro h
  have e : (0:ℝ) = r := congrArg Prod.fst h
  subst r
  simp at h

theorem min_value (x : admitted f) (nz : value f ≠ value (fun _ => 0)) :
    value dec ≤ value f := by
  obtain ⟨r,b,h⟩ := x
  rw [eval h,eval (constant 0 le_rfl)] at nz
  rw [eval decimal,eval h]
  have p := (image r b).mp ⟨_,h⟩
  refine ⟨p.1,fun _ => ?_⟩
  by_cases e : 0 < r
  · exact p.2 e
  have z : r = 0 := le_antisymm (le_of_not_gt e) p.1
  subst r
  by_contra hn
  exact nz (Prod.ext rfl (propext (iff_of_false hn (lt_irrefl _))))

theorem decimal_place (n : ℕ) : value dec ≤ value (fun _ => dec n) := by
  have pos : 0 < dec n := pow_pos (by norm_num : (0:ℝ)<1/10) n
  rw [eval decimal,eval (constant _ pos.le)]
  exact ⟨pos.le,fun _ => pos⟩

theorem greatest_lower (a : ℝ × Prop)
    (h : ∀ n, a ≤ value (fun _ => dec n)) : a ≤ value dec := by
  rw [eval decimal]
  refine ⟨ge_of_tendsto decimal.lim (eventually_of_forall fun n => ?_),fun _ => trivial⟩
  have e := h n
  have pos : 0 < dec n := pow_pos (by norm_num : (0:ℝ)<1/10) n
  rw [eval (constant _ pos.le)] at e
  exact e.1

-- Only translation by one has to respect equality to force the real part.
def RealFaithful (v : Stream → Y) : Prop :=
  ∀ a d : ℝ, 0 ≤ a → 0 ≤ d → v (fun _ => a) = v (fun _ => d) → a = d

def PlusOne (v : Stream → Y) : Prop :=
  ∀ x y, admitted x → admitted y → v x = v y →
    v (fun n => x n + 1) = v (fun n => y n + 1)

theorem translated {v : Stream → Y} (law : Blind v) (x : Reads f r b) :
    v (fun n => f n + 1) = v (fun _ => r+1) := by
  have h := ((image r b).mp ⟨_,x⟩).1
  have hp : 0 < r+1 := by linarith
  apply forced law (add x (constant 1 zero_le_one))
  simpa only [hp,zero_lt_one,or_true] using constant (r+1) hp.le

theorem recover {v : Stream → Y} (law : Blind v) (faith : RealFaithful v)
    (plus : PlusOne v) (x : Reads f r b) (y : Reads g s c)
    (same : v f = v g) : r = s := by
  have e := plus _ _ ⟨_,_,x⟩ ⟨_,_,y⟩ same
  rw [translated law x,translated law y] at e
  have h := ((image r b).mp ⟨_,x⟩).1
  have k := ((image s c).mp ⟨_,y⟩).1
  have := faith (r+1) (s+1) (by linarith) (by linarith) e
  linarith

open Classical in
theorem normal_zero {v : Stream → Y} (law : Blind v) (x : Reads f 0 b) :
    v f = if b then v dec else v (fun _ => 0) := by
  split
  · next hb => exact forced_descent law (by simpa only [hb] using x)
  · next hb =>
      apply forced law x
      simpa [hb] using constant 0 le_rfl

theorem dichotomy {v : Stream → Y} (law : Blind v) (faith : RealFaithful v)
    (plus : PlusOne v) (x : Reads f r b) (y : Reads g s c) :
    v f = v g ↔ r = s ∧ (b = c ∨ v dec = v (fun _ => 0)) := by
  have h := (image r b).mp ⟨_,x⟩
  have k := (image s c).mp ⟨_,y⟩
  constructor
  · intro same
    have e := recover law faith plus x y same
    subst s
    refine ⟨rfl,?_⟩
    rcases h.1.eq_or_lt with he|hp
    · subst r
      rw [normal_zero law x,normal_zero law y] at same
      by_cases hb : b <;> by_cases hc : c <;> simp [hb,hc] at same ⊢
      · exact same
      · exact same.symm
    · exact Or.inl (propext (iff_of_true (h.2 hp) (k.2 hp)))
  · rintro ⟨e,eq|eq⟩
    · subst s
      subst c
      exact forced law x y
    · subst s
      rcases h.1.eq_or_lt with he|hp
      · subst r
        rw [normal_zero law x,normal_zero law y,eq]
        simp
      · have e := propext (iff_of_true (h.2 hp) (k.2 hp))
        subst c
        exact forced law x y

theorem value_faithful : RealFaithful value := by
  intro a d ha hd e
  rw [eval (constant a ha),eval (constant d hd)] at e
  exact congrArg Prod.fst e

theorem value_plus_one : PlusOne value := by
  rintro x y ⟨r,b,h⟩ ⟨s,c,k⟩ e
  rw [eval h,eval k,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  exact forced invariance (add h (constant 1 zero_le_one)) (add k (constant 1 zero_le_one))

theorem terminal_digit (k n : ℕ) (kn : k ≤ n) :
    dec (n+1) < ((1:ℝ)/10)^k := by
  exact pow_lt_pow_right_of_lt_one (by norm_num) (by norm_num) (by omega : k < n+1)

theorem no_inverse (x : admitted f) :
    value (fun n => f n * dec n) ≠ value (fun _ => 1) := by
  obtain ⟨r,b,h⟩ := x
  rw [eval (mul h decimal),eval (constant 1 zero_le_one)]
  simp

theorem tenth (x : admitted f) :
    value (fun n => 10 * f n) = value dec ↔ value f = value dec := by
  obtain ⟨r,b,h⟩ := x
  rw [eval (mul (constant 10 (by norm_num)) h),eval decimal,eval h]
  simp [show (0:ℝ) < 10 by norm_num]

theorem absorbed (r : ℝ) (h : 0 < r) :
    value (fun n => r + dec n) = value (fun _ => r) := by
  rw [eval (add (constant r h.le) decimal),eval (constant r h.le)]
  simp [h]

theorem no_field_minimum {K : Type*} [LinearOrderedField K]
    (w : K) (hw : 0 < w) (floor : ∀ x : K, 0 < x → w ≤ x) : False :=
  (not_lt_of_ge (floor (w/2) (half_pos hw))) (half_lt_self hw)

end Won
#print axioms Won.decimal
#print axioms Won.constant
#print axioms Won.unique
#print axioms Won.image
#print axioms Won.add
#print axioms Won.mul
#print axioms Won.least
#print axioms Won.scale
#print axioms Won.shift
#print axioms Won.strict
#print axioms Won.weave_even
#print axioms Won.weave_odd
#print axioms Won.sampled
#print axioms Won.merge
#print axioms Won.forced
#print axioms Won.forced_descent
#print axioms Won.no_alternation
#print axioms Won.idempotent
#print axioms Won.no_cancel
#print axioms Won.eval
#print axioms Won.invariance
#print axioms Won.finest
#print axioms Won.genuine
#print axioms Won.separated
#print axioms Won.min_value
#print axioms Won.decimal_place
#print axioms Won.greatest_lower
#print axioms Won.translated
#print axioms Won.recover
#print axioms Won.normal_zero
#print axioms Won.dichotomy
#print axioms Won.value_faithful
#print axioms Won.value_plus_one
#print axioms Won.terminal_digit
#print axioms Won.no_inverse
#print axioms Won.tenth
#print axioms Won.absorbed
#print axioms Won.no_field_minimum
