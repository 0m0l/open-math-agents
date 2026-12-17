import OMAStatements.S_mo_389307

/-!
# Fixed-point-free words of chord involutions

Source: https://mathoverflow.net/questions/389307
Credit: @Cameron-Lyons

We induct on dimension using a closed chord relation. A step on a
supporting line may move arbitrarily along the boundary on that line.

* In a planar section, sweep directions A+tB with a fine even mesh.
  Turning a line about one end of its chord changes the cap area at
  the opposite rate to turning about the other end. Integrate in the
  limiting plane, clip away both extreme areas, and bound the drift
  of each successive pair uniformly. Thus even sweeps preserve cap
  area and the orientation of proper chords in the limit.
* Lift each letter of a word on a projection by two sweeps, from the
  projection axis to the letter and then to the negative axis, followed
  by an axis step. Limiting paths above the boundary project to runs of
  the old word. Those above the interior preserve the choice of endpoint
  of a fiber. One final axis step excludes closure in the latter case.
* A packing of small symmetric regions in a thin shell proves the
  measure-zero statement on segment directions needed here (compare
  Ewald, Larman and Rogers). Perturbing all letters by compactness gives
  actual admissibility, with a finite intersection on each line.

No regularity or strict convexity is assumed. Central symmetry is used
only to locate the origin in the interior for the packing argument.
-/

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- A closed relation allowing tangencies. At a line through the interior this
requires going to the opposite endpoint. On a supporting line it allows any
boundary point on that line. -/
def Step (K : Set X) (d x y : X) : Prop :=
  x ∈ frontier K ∧ y ∈ frontier K ∧ ∃ s : ℝ, y = x + s • d ∧
    ∀ t : ℝ, x + t • d ∈ interior K → |t| ≤ |s|

def Run (K : Set X) : List X → X → X → Prop
  | [], x, y => x ∈ frontier K ∧ y = x
  | d :: w, x, y => ∃ z, Step K d x z ∧ Run K w z y

structure Body (K : Set X) : Prop where
  co : Convex ℝ K
  cp : IsCompact K
  thick : (interior K).Nonempty

variable {x y z d : X} {w v : List X}

lemma Body.cl (H : Body K) : IsClosed K := H.cp.isClosed

lemma Body.mem (H : Body K) (hx : x ∈ frontier K) : x ∈ K :=
  H.cl.frontier_subset hx

lemma Body.compact (H : Body K) : IsCompact (frontier K) := H.cp.of_isClosed_subset isClosed_frontier H.cl.frontier_subset

lemma Run.ends (r : Run K w x y) : x ∈ frontier K ∧ y ∈ frontier K := by
  induction w generalizing x with
  | nil => exact ⟨r.1, r.2.symm ▸ r.1⟩
  | cons d w ih =>
    obtain ⟨u,h,s⟩ := r
    exact ⟨h.1,(ih s).2⟩

lemma run_append : Run K (w ++ v) x y ↔ ∃ z, Run K w x z ∧ Run K v z y := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x, ⟨h.ends.1,rfl⟩,h⟩
    · rintro ⟨z,⟨_,rfl⟩,h⟩
      exact h
  | cons d w ih =>
    simp only [List.cons_append, Run, ih]
    constructor
    · rintro ⟨u,a,z,b,c⟩
      exact ⟨z,⟨u,a,b⟩,c⟩
    · rintro ⟨z,⟨u,a,b⟩,c⟩
      exact ⟨u,a,z,b,c⟩


omit [NormedSpace ℝ X] in
lemma notInside (hx : x ∈ frontier K) : x ∉ interior K := hx.2

lemma dual {d : X} (hd : d ≠ 0) : ∃ f : X →L[ℝ] ℝ, f d = 1 := by
  obtain ⟨f,_,hf⟩ := exists_dual_vector ℝ d (norm_ne_zero_iff.mpr hd)
  exact ⟨‖d‖⁻¹ • f, by simp [hf, norm_ne_zero_iff.mpr hd]⟩

lemma Body.lerp (H : Body K) {a b c : ℝ}
    (ha : x + a • d ∈ K) (hb : x + b • d ∈ interior K)
    (hc : (a < c ∧ c ≤ b) ∨ (b ≤ c ∧ c < a)) :
    x + c • d ∈ interior K := by
  have hn : b - a ≠ 0 := by rcases hc with hc|hc <;> linarith
  have ht : (c - a) / (b - a) ∈ Ioc (0 : ℝ) 1 := by
    rcases hc with h|h
    · exact ⟨div_pos (by linarith) (by linarith), (div_le_iff₀ (by linarith : 0 < b-a)).2 (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        (div_le_iff_of_neg (by linarith : b-a < 0)).2 (by linarith)⟩
  have e := H.co.add_smul_sub_mem_interior ha hb ht
  rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, div_mul_cancel₀ _ hn] at e
  convert e using 1
  module

/-- Moving from a boundary point into the interior orients the whole chord. -/
lemma Body.order (H : Body K) {a b c : ℝ}
    (ha : x + a • d ∈ frontier K) (hb : x + b • d ∈ interior K) (hc : x + c • d ∈ K) :
    (a < b ∧ a ≤ c) ∨ (b < a ∧ c ≤ a) := by
  rcases lt_trichotomy a b with h|h|h
  · exact .inl ⟨h, le_of_not_gt fun e => notInside ha (H.lerp hc hb (.inl ⟨e,h.le⟩))⟩
  · subst b; exact (notInside ha hb).elim
  · exact .inr ⟨h, le_of_not_gt fun e => notInside ha (H.lerp hc hb (.inr ⟨h.le,e⟩))⟩

def Forward (K : Set X) (d x : X) : Prop := ∃ r : ℝ, 0 < r ∧ x + r • d ∈ interior K

def Through (K : Set X) (d x : X) : Prop := ∃ r : ℝ, x + r • d ∈ interior K

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {x y z d : X} {s : ℝ}

lemma Body.bracket (H : Body K) (hx : x ∈ frontier K)
    (hy : x + s • d ∈ frontier K) (hs : s ≠ 0)
    {b : ℝ} (hb : x + b • d ∈ interior K) :
    (0 < b ∧ b < s) ∨ (s < b ∧ b < 0) := by
  have h₀ : x + (0:ℝ) • d ∈ frontier K := by simpa
  rcases H.order h₀ hb (H.mem hy) with h|h <;>
    rcases H.order hy hb (H.mem h₀) with g|g <;>
    first | exact .inl ⟨by linarith,by linarith⟩ | exact .inr ⟨by linarith,by linarith⟩ |
      exfalso; apply hs; linarith

lemma Body.interval (H : Body K) (hx : x ∈ frontier K)
    (hy : x + s • d ∈ frontier K) (hs : s ≠ 0) (hit : Through K d x)
    (b : ℝ) :
    x + b • d ∈ interior K ↔ ((0 < b ∧ b < s) ∨ (s < b ∧ b < 0)) := by
  refine ⟨H.bracket hx hy hs,fun h => ?_⟩
  obtain ⟨r,hr⟩ := hit
  have h₀ : x + (0:ℝ) • d ∈ K := by simpa using H.mem hx
  have h₁ := H.mem hy
  rcases H.bracket hx hy hs hr with hb|hb <;> rcases h with h|h
  · rcases le_total b r with h|h
    · exact H.lerp h₀ hr (.inl ⟨by linarith,h⟩)
    · exact H.lerp h₁ hr (.inr ⟨h,by linarith⟩)
  · linarith
  · linarith
  · rcases le_total b r with h|h
    · exact H.lerp h₁ hr (.inl ⟨by linarith,h⟩)
    · exact H.lerp h₀ hr (.inr ⟨h,by linarith⟩)

lemma Step.ne (h : Step K d x y) (hit : Through K d x) : y ≠ x := by
  obtain ⟨hx,_,s,rfl,hs⟩ := h
  obtain ⟨r,hr⟩ := hit
  have h1 : r ≠ 0 := by rintro rfl; exact notInside hx (by simpa using hr)
  have h2 : d ≠ 0 := by rintro rfl; exact notInside hx (by simpa using hr)
  have hp := (abs_pos.mpr h1).trans_le (hs _ hr)
  simpa using smul_ne_zero (abs_pos.mp hp) h2

lemma Body.step (H : Body K) (hx : x ∈ frontier K) (hy : y ∈ frontier K)
    (e : y = x + s • d) (hne : Through K d x → y ≠ x) : Step K d x y := by
  refine ⟨hx,hy,s,e,fun r hr => ?_⟩
  have hs : s ≠ 0 := by rintro rfl; exact hne ⟨r,hr⟩ (by simpa using e)
  rcases H.bracket hx (e ▸ hy : x + s • d ∈ frontier K) hs hr with h|h
  · rw [abs_of_pos h.1, abs_of_pos (h.1.trans h.2)]
    exact h.2.le
  · rw [abs_of_neg h.2, abs_of_neg (h.1.trans h.2)]
    exact neg_le_neg h.1.le

lemma Step.flip (H : Body K) (h : Step K d x y) (hit : Through K d x) :
    Through K d y ∧ (Forward K d y ↔ ¬ Forward K d x) := by
  have hn := h.ne hit
  obtain ⟨hx,hy,s,rfl,_⟩ := h
  have hs : s ≠ 0 := by rintro rfl; simp at hn
  have shift (r : ℝ) : x+s•d+(r-s)•d = x+r•d := by module
  obtain ⟨r,hr⟩ := hit
  refine ⟨⟨r-s,by rw [shift]; exact hr⟩,?_,?_⟩
  · rintro ⟨a,ha,h⟩ ⟨b,hb,g⟩
    rw [add_assoc, ← add_smul] at h
    rcases H.bracket hx hy hs h with u|u <;>
      rcases H.bracket hx hy hs g with v|v <;> linarith
  · intro h
    rcases H.bracket hx hy hs hr with u|u
    · exact (h ⟨_,u.1,hr⟩).elim
    · exact ⟨r-s,by linarith,by rw [shift];exact hr⟩

lemma Step.limit {ι : Type} {l : Filter ι} [l.NeBot] {D F G : ι → X}
    (hd : d ≠ 0) (td : Tendsto D l (𝓝 d)) (tx : Tendsto F l (𝓝 x))
    (ty : Tendsto G l (𝓝 y)) (h : ∀ᶠ i in l, Step K (D i) (F i) (G i)) :
    Step K d x y := by
  obtain ⟨p,hp⟩ := dual hd
  let R (i : ι) := (p (G i) - p (F i)) / (p (D i))
  have ht := ((p.continuous.continuousAt.tendsto.comp ty).sub
    (p.continuous.continuousAt.tendsto.comp tx)).div (p.continuous.continuousAt.tendsto.comp td)
      (show p d ≠ 0 by rw [hp]; norm_num)
  have tr : Tendsto R l (𝓝 (p y-p x)) := by rw [hp,div_one] at ht; exact ht
  have aux : ∀ᶠ i in l, G i = F i + R i • D i ∧
      ∀ t : ℝ, F i + t • D i ∈ interior K → |t| ≤ |R i| := by
    filter_upwards [h, (p.continuous.continuousAt.tendsto.comp td).eventually_ne
      (show p d ≠ 0 by rw [hp]; norm_num)] with i hi hn
    change p (D i) ≠ 0 at hn
    obtain ⟨s,eq,hb⟩ := hi.2.2
    have he : R i = s := by simp [R,eq,smul_eq_mul,mul_div_cancel_right₀ _ hn]
    rw [he]
    exact ⟨eq,hb⟩
  refine ⟨isClosed_frontier.mem_of_tendsto tx (h.mono fun _ a => a.1),
    isClosed_frontier.mem_of_tendsto ty (h.mono fun _ a => a.2.1), p y - p x,
    tendsto_nhds_unique_of_eventuallyEq ty (tx.add (tr.smul td)) (aux.mono fun _ a => a.1),
    fun t hi => ?_⟩
  apply ge_of_tendsto tr.abs
  filter_upwards [aux,(tx.add (tendsto_const_nhds.smul td)).eventually_mem
    (isOpen_interior.mem_nhds hi)] with i h1 h2
  exact h1.2 _ h2

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {d x : X}

lemma orient (H : Body K) (hx : x ∈ frontier K) (hit : Through K d x) :
    Forward K (-d) x ↔ ¬ Forward K d x := by
  have h₀ : x + (0 : ℝ) • d ∈ frontier K := by simpa
  constructor
  · rintro ⟨s,hs,hm⟩ ⟨r,hr,hn⟩
    rw [smul_neg,← neg_smul] at hm
    rcases H.order h₀ hn (interior_subset hm) with h|h <;> linarith
  · intro h
    obtain ⟨s,hs⟩ := hit
    have hp : s < 0 := by
      rcases lt_trichotomy s 0 with a|a|a
      · exact a
      · subst s; exact (notInside hx (by simpa using hs)).elim
      · exact (h ⟨s,a,hs⟩).elim
    exact ⟨-s,neg_pos.mpr hp,by simpa using hs⟩

lemma faces_open {ι : Type} {l : Filter ι} {D g : ι → X}
    (td : Tendsto D l (𝓝 d)) (tg : Tendsto g l (𝓝 x))
    (h : Forward K d x) : ∀ᶠ i in l, Forward K (D i) (g i) := by
  obtain ⟨s,hs,hm⟩ := h
  exact ((tg.add (tendsto_const_nhds.smul td)).eventually_mem
    (isOpen_interior.mem_nhds hm)).mono fun _ a => ⟨s,hs,a⟩

lemma faces_stable {ι : Type} {l : Filter ι} {D g : ι → X} (H : Body K)
    (td : Tendsto D l (𝓝 d)) (tg : Tendsto g l (𝓝 x))
    (h : ∀ᶠ i in l, g i ∈ frontier K) (hx : x ∈ frontier K) (hit : Through K d x) :
    ∀ᶠ i in l, Forward K (D i) (g i) ↔ Forward K d x := by
  by_cases h0 : Forward K d x
  · exact (faces_open td tg h0).mono fun _ a => iff_of_true a h0
  filter_upwards [h,faces_open td.neg tg ((orient H hx hit).2 h0)] with i hi hf
  refine iff_of_false ?_ h0
  refine (orient H hi ?_).1 hf
  obtain ⟨s,_,hm⟩ := hf
  exact ⟨-s,by simpa using hm⟩

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval

abbrev XY := ℝ × ℝ

structure Patch (D : Set XY) : Prop where
  op : IsOpen D
  box : ∃ M : ℝ, D ⊆ Icc (-M) M ×ˢ Icc (-M) M

def below (D : Set XY) (t h : ℝ) := D ∩ {p | p.2 < t * p.1 + h}
def cap (D : Set XY) (t h : ℝ) : ℝ := volume.real (below D t h)
def column (D : Set XY) (r y : ℝ) : ℝ := D.indicator 1 (r,y)
def height (D : Set XY) (r b : ℝ) : ℝ := ∫ y in Iic b, column D r y
def strip (D : Set XY) (t h r : ℝ) : ℝ := height D r (t*r+h)

variable {D : Set XY}
namespace Patch

lemma cut (P : Patch D) (t h : ℝ) : Patch (below D t h) := by
  obtain ⟨M,hM⟩ := P.box
  exact ⟨P.op.inter (isOpen_lt continuous_snd (by fun_prop)), M, fun p hp => hM hp.1⟩

lemma fin (P : Patch D) : volume D ≠ ⊤ := by
  obtain ⟨_,hM⟩ := P.box
  exact ne_of_lt ((measure_mono hM).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top)

lemma pos (P : Patch D) (h : D.Nonempty) : 0 < volume.real D :=
  ENNReal.toReal_pos (P.op.measure_pos volume h).ne' P.fin

lemma intcol (P : Patch D) (r : ℝ) : Integrable (column D r) := by
  obtain ⟨M,hM⟩ := P.box
  have hm : MeasurableSet {y : ℝ | (r,y) ∈ D} :=
    (P.op.preimage (show Continuous (fun y : ℝ => (r,y)) by fun_prop)).measurableSet
  have h : column D r = {y : ℝ | (r,y) ∈ D}.indicator (fun _ => (1:ℝ)) := by
    ext y
    simp [column,indicator]
  rw [h,integrable_indicator_iff hm]
  exact (integrableOn_const (C := (1:ℝ)) isCompact_Icc.measure_ne_top).mono_set
    (fun _ hy => (hM (show (r,_) ∈ D from hy)).2)

lemma height_sub (P : Patch D) (r a b : ℝ) :
    height D r b - height D r a = ∫ y in a..b, column D r y :=
  intervalIntegral.integral_Iic_sub_Iic (P.intcol r).integrableOn (P.intcol r).integrableOn

lemma lipschitz (P : Patch D) (r a b : ℝ) :
    |height D r b - height D r a| ≤ |b-a| := by
  rw [P.height_sub, ← Real.norm_eq_abs]
  have h : ∀ y ∈ Ι a b, ‖column D r y‖ ≤ 1 := by
    intro y _
    by_cases e : (r,y) ∈ D <;> simp [column,e]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const h

lemma ind_int (P : Patch D) : Integrable (D.indicator (1 : XY → ℝ)) volume :=
  (integrable_indicator_iff P.op.measurableSet).mpr (integrableOn_const P.fin)

lemma col_eq (D : Set XY) (t h r : ℝ) :
    (∫ y, ((below D t h).indicator (1 : XY → ℝ)) (r,y)) = strip D t h r := by
  unfold strip height
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  congr 1
  ext y
  by_cases hd : (r,y) ∈ D <;> by_cases hl : y < t*r+h <;> simp [column,below,hd,hl]

lemma intstrip (P : Patch D) (t h : ℝ) : Integrable (strip D t h) := by
  have hi : Integrable ((below D t h).indicator (1 : XY → ℝ)) (volume.prod volume) :=
    (P.cut t h).ind_int
  simpa only [col_eq] using hi.integral_prod_left

lemma area (P : Patch D) (t h : ℝ) : cap D t h = ∫ r, strip D t h r := by
  unfold cap
  rw [← integral_indicator_one (P.cut t h).op.measurableSet]
  change (∫ p, (below D t h).indicator (1 : XY → ℝ) p ∂volume.prod volume) = _
  rw [integral_prod _ (P.cut t h).ind_int]
  simp only [col_eq]

end Patch

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}

lemma Patch.cont (P : Patch D) : Continuous (fun p : XY => cap D p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro f hf
  let g (r : ℝ) := ∫ y, column D r y
  have gi : Integrable g := P.ind_int.integral_prod_left
  simp only [P.area,Function.comp_def]
  apply tendsto_integral_of_dominated_convergence g
    (fun n => (P.intstrip _ _).aestronglyMeasurable) gi
  · intro n
    refine Eventually.of_forall fun r => ?_
    have h : ∀ y, 0 ≤ column D r y := by
      intro y
      by_cases hy : (r,y) ∈ D <;> simp [column,hy]
    unfold strip height
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg h)]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall h) (P.intcol r)
  · refine Eventually.of_forall fun r => ?_
    have e := tendsto_iff_norm_sub_tendsto_zero.mp
      ((hf.fst_nhds.mul_const r).add hf.snd_nhds)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) _ e
    exact Eventually.of_forall fun i => by
      simp only [Real.norm_eq_abs]
      exact P.lipschitz _ _ _

def rate (D : Set XY) (t h p : ℝ) : ℝ :=
  ∫ r, (r - p) * column D r (t*r+h)

def diffCol (D : Set XY) (t h p δ r : ℝ) : ℝ :=
  (strip D (t+δ) (h-δ*p) r - strip D t h r) / δ

lemma Patch.diff_limit_col (P : Patch D) {u b x δ : ℕ → ℝ} {t h p : ℝ}
    (tu : Tendsto u atTop (𝓝 t)) (tb : Tendsto b atTop (𝓝 h))
    (tx : Tendsto x atTop (𝓝 p)) (td : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n, 0 < δ n) (r : ℝ)
    (hr : ∀ᶠ y in 𝓝 (t*r+h), column D r y = column D r (t*r+h)) :
    Tendsto (fun n => diffCol D (u n) (b n) (x n) (δ n) r) atTop
      (𝓝 ((r-p)*column D r (t*r+h))) := by
  have t₁ : Tendsto (fun n => u n * r + b n) atTop (𝓝 (t*r+h)) :=
    (tu.mul_const _).add tb
  have t₂ : Tendsto (fun n => (u n + δ n)*r+(b n - δ n*x n)) atTop (𝓝 (t*r+h)) := by
    simpa using ((tu.add td).mul_const r).add (tb.sub (td.mul tx))
  have e := (t₁.uIcc t₂).eventually (eventually_smallSets_subset.mpr hr)
  refine ((tendsto_const_nhds.sub tx).mul_const _).congr' ?_
  filter_upwards [e] with n hn
  have ic : EqOn (column D r) (fun _ => column D r (t*r+h))
      (uIcc (u n*r+b n) ((u n+δ n)*r+(b n-δ n*x n))) := fun _ hy => hn hy
  unfold diffCol strip
  rw [P.height_sub,intervalIntegral.integral_congr ic,intervalIntegral.integral_const,
    smul_eq_mul]
  have := (hd n).ne'
  field_simp
  ring

lemma Patch.diff_int (P : Patch D) (t h p δ : ℝ) :
    Integrable (diffCol D t h p δ) :=
  ((P.intstrip _ _).sub (P.intstrip _ _)).div_const _

/-- First variation of the area on turning the cutting line about a moving pivot. -/
lemma Patch.turn (P : Patch D) {u b x δ : ℕ → ℝ} {t h p : ℝ}
    (tu : Tendsto u atTop (𝓝 t)) (tb : Tendsto b atTop (𝓝 h))
    (tx : Tendsto x atTop (𝓝 p)) (td : Tendsto δ atTop (𝓝 0))
    (hd : ∀ n, 0 < δ n)
    (hr : ∀ᵐ r : ℝ, ∀ᶠ y in 𝓝 (t*r+h), column D r y = column D r (t*r+h)) :
    Tendsto (fun n => (cap D (u n+δ n) (b n-δ n*x n) - cap D (u n) (b n)) / δ n)
      atTop (𝓝 (rate D t h p)) := by
  obtain ⟨M,hM⟩ := P.box
  obtain ⟨B,hB⟩ := tx.abs.bddAbove_range
  have ge (n : ℕ) : |x n| ≤ B := hB (mem_range_self n)
  simp only [P.area,← integral_sub (P.intstrip _ _) (P.intstrip _ _),← integral_div]
  apply tendsto_integral_of_dominated_convergence
    ((Icc (-M) M).indicator fun _ => M+B)
    (fun n => (P.diff_int _ _ _ _).aestronglyMeasurable)
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const isCompact_Icc.measure_ne_top))
  · intro n
    refine Eventually.of_forall fun r => ?_
    by_cases h : r ∈ Icc (-M) M
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      unfold diffCol strip
      rw [abs_div, abs_of_pos (hd n),div_le_iff₀ (hd n)]
      apply (P.lipschitz _ _ _).trans
      rw [show (u n + δ n)*r + (b n - δ n*x n) - (u n*r+b n) = (r-x n)*δ n by ring,
        abs_mul,abs_of_pos (hd n)]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add (abs_le.mpr h) (ge n))) (hd n).le
    · have e : column D r = 0 := funext fun y => indicator_of_notMem
        (show (r,y) ∉ D from fun hy => h (hM hy).1) _
      simp [diffCol,strip,height,e,h]
  · exact hr.mono fun r h => P.diff_limit_col tu tb tx td hd r h

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- Coordinates in parallel two-planes. The line direction is A + t B. -/
structure Frame (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  A : X
  B : X
  u : X →L[ℝ] ℝ
  v : X →L[ℝ] ℝ
  ua : u A = 1
  ub : u B = 0
  va : v A = 0
  vb : v B = 1

def Side (K : Set X) (d b x : X) : Prop :=
  ∃ r s : ℝ, 0 < s ∧ x + r • d + s • b ∈ interior K

namespace Frame

variable (F : Frame X) {x y d o : X} {t h : ℝ}

def dir (t : ℝ) := F.A + t • F.B
def rem (x : X) := x - (F.u x) • F.A - (F.v x) • F.B
def off (t : ℝ) (x : X) := F.v x - t * F.u x
def pt (o : X) (r s : ℝ) := o + r • F.A + s • F.B
def patch (K : Set X) (o : X) : Set (ℝ × ℝ) := {p | F.pt o p.1 p.2 ∈ interior K}

@[simp] lemma udir (t : ℝ) : F.u (F.dir t) = 1 := by simp [dir,F.ua,F.ub]
@[simp] lemma vdir (t : ℝ) : F.v (F.dir t) = t := by simp [dir,F.va,F.vb]
lemma nz (t : ℝ) : F.dir t ≠ 0 := by
  intro h
  simpa [h] using F.udir t
@[simp] lemma urem (x : X) : F.u (F.rem x) = 0 := by simp [rem,F.ua,F.ub]
@[simp] lemma vrem (x : X) : F.v (F.rem x) = 0 := by simp [rem,F.va,F.vb]
lemma dir_cont : Continuous F.dir := by unfold dir; fun_prop
lemma rem_cont : Continuous F.rem := by unfold rem; fun_prop
lemma lift (ho : F.rem x = o) (r b t : ℝ) :
    F.pt o r (t*r+F.off t x+b) = x + (r-F.u x) • F.dir t + b • F.B := by
  rw [← ho]
  unfold pt rem off dir
  module

lemma point (ho : F.rem x = o) (r t : ℝ) :
    F.pt o r (t*r+F.off t x) = x + (r-F.u x) • F.dir t := by
  simpa using F.lift ho r 0 t

lemma rem_step (g : Step K (F.dir t) x y) : F.rem y = F.rem x := by
  obtain ⟨s,rfl,_⟩ := g.2.2
  simp only [rem,map_add,map_smul,udir,vdir,smul_eq_mul]
  unfold dir
  module

lemma off_step (g : Step K (F.dir t) x y) : F.off t y = F.off t x := by
  obtain ⟨s,rfl,_⟩ := g.2.2
  simp only [off,map_add,map_smul,udir,vdir,smul_eq_mul]
  ring

lemma coord_shift (e : F.rem y = F.rem x) :
    y = x + (F.u y-F.u x) • F.A + (F.v y-F.v x) • F.B := by
  calc
    y = F.rem y + F.u y • F.A + F.v y • F.B := by unfold rem; abel
    _ = _ := by rw [e]; unfold rem; module

lemma open_patch (o : X) (K : Set X) : IsOpen (F.patch K o) := by
  exact isOpen_interior.preimage
    (show Continuous (fun p : ℝ × ℝ => F.pt o p.1 p.2) by unfold pt; fun_prop)

lemma through_iff (ho : F.rem x = o) (t : ℝ) :
    Through K (F.dir t) x ↔ ∃ r, (r,t*r + F.off t x) ∈ F.patch K o := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s+F.u x,?_⟩
    change F.pt o _ _ ∈ interior K
    rwa [F.point ho,add_sub_cancel_right]
  · rintro ⟨r,hr⟩
    exact ⟨_, F.point ho r t ▸ (show F.pt o r (t*r + F.off t x) ∈ interior K from hr)⟩

lemma above_iff (ho : F.rem x = o) (t : ℝ) :
    Side K (F.dir t) F.B x ↔
      ∃ p ∈ F.patch K o, t*p.1 + F.off t x < p.2 := by
  constructor
  · rintro ⟨r,s,hs,hm⟩
    refine ⟨(r+F.u x,t*(r+F.u x)+F.off t x+s),?_,lt_add_of_pos_right _ hs⟩
    change F.pt o _ _ ∈ interior K
    rwa [F.lift ho,add_sub_cancel_right]
  · rintro ⟨⟨r,s⟩,hp,hl⟩
    change t*r + F.off t x < s at hl
    refine ⟨r-F.u x, _,sub_pos.mpr hl,?_⟩
    rwa [← F.lift ho, add_sub_cancel]

lemma below_iff (ho : F.rem x = o) (t : ℝ) :
    Side K (F.dir t) (-F.B) x ↔
      ∃ p ∈ F.patch K o, p.2 < t*p.1 + F.off t x := by
  constructor
  · rintro ⟨r,s,hs,hm⟩
    refine ⟨(r+F.u x,t*(r+F.u x)+F.off t x+(-s)),?_,add_lt_of_neg_right _ (neg_neg_of_pos hs)⟩
    change F.pt o _ _ ∈ interior K
    rwa [F.lift ho,add_sub_cancel_right,neg_smul,← smul_neg]
  · rintro ⟨⟨r,s⟩,hp,hl⟩
    change s < t*r + F.off t x at hl
    refine ⟨r-F.u x, _,sub_pos.mpr hl,?_⟩
    rw [smul_neg,← neg_smul,← F.lift ho,neg_sub,add_sub_cancel]
    exact hp

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}

lemma Patch.strict (P : Patch D) (t h : ℝ) :
    0 < cap D t h ↔ ∃ p ∈ D, p.2 < t*p.1+h := by
  constructor
  · intro he
    by_contra! hn
    have emp : below D t h = ∅ := eq_empty_iff_forall_notMem.mpr
      fun p hp => (hn p hp.1).not_gt hp.2
    simp [cap,emp] at he
  · rintro ⟨p,hp,hl⟩; exact (P.cut t h).pos ⟨p,hp,hl⟩

lemma Patch.gap (P : Patch D) (t h : ℝ) (r : ℝ) (hr : (r,t*r+h) ∈ D) :
    (∃ p ∈ D, p.2 < t*p.1+h) ∧ (∃ p ∈ D, t*p.1+h < p.2) := by
  have o := (P.op.preimage (show Continuous (fun s : ℝ => (r,s)) by fun_prop))
  obtain ⟨δ,hd,hb⟩ := Metric.isOpen_iff.mp o _ (show t*r+h ∈ (fun s => (r,s)) ⁻¹' D from hr)
  refine ⟨⟨(r,t*r+h-δ/2),hb ?_,by simp;linarith⟩,⟨(r,t*r+h+δ/2),hb ?_,by simp;linarith⟩⟩
  all_goals rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith

lemma Patch.rest (P : Patch D) (t h : ℝ) :
    cap D t h < volume.real D ↔ ∃ p ∈ D, t*p.1+h < p.2 := by
  constructor
  · intro he
    by_contra! hn
    have emp : below D t h = D := by
      refine Subset.antisymm inter_subset_left fun p hp => ⟨hp,?_⟩
      rcases (hn p hp).eq_or_lt with e|l
      · obtain ⟨q,hq,hg⟩ := (P.gap t h p.1 (by rw [← e]; exact hp)).2
        exact ((hn q hq).not_gt hg).elim
      · exact l
    simp [cap,emp] at he
  · rintro ⟨p,hp,hl⟩
    let U := D ∩ {q | t*q.1+h < q.2}
    have op : IsOpen U := P.op.inter (isOpen_lt (by fun_prop) continuous_snd)
    have inc : U ⊆ D := inter_subset_left
    have fin := ne_of_lt ((measure_mono (μ:=volume) inc).trans_lt (lt_top_iff_ne_top.mpr P.fin))
    have pos : 0 < volume.real U :=
      ENNReal.toReal_pos (op.measure_pos volume ⟨p,hp,hl⟩).ne' fin
    have dis : Disjoint (below D t h) U := disjoint_left.mpr fun q a b =>
      lt_asymm (show q.2 < t*q.1+h from a.2) (show t*q.1+h < q.2 from b.2)
    have le := measureReal_mono (union_subset (show below D t h ⊆ D from inter_subset_left) inc) P.fin
    rw [measureReal_union dis op.measurableSet (P.cut t h).fin fin] at le
    exact lt_of_lt_of_le (lt_add_of_pos_right _ pos) le

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame

variable (F : Frame X) {x y z o : X} {t : ℝ}

lemma bounded_patch (H : Body K) (o : X) : Patch (F.patch K o) := by
  obtain ⟨a,ha⟩ := H.cp.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => F.u x - F.u o) K by fun_prop)
  obtain ⟨b,hb⟩ := H.cp.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => F.v x - F.v o) K by fun_prop)
  refine ⟨F.open_patch o K,max a b,?_⟩
  rintro ⟨r,s⟩ hp
  have hm := interior_subset (show F.pt o r s ∈ interior K from hp)
  have h1 := (ha _ hm).trans (le_max_left a b)
  have h2 := (hb _ hm).trans (le_max_right a b)
  simp [pt,F.ua,F.ub,F.va,F.vb] at h1 h2
  exact ⟨abs_le.mp (le_max_iff.mpr h1),abs_le.mp (le_max_iff.mpr h2)⟩

lemma pc (H : Body K) (o : X) : Convex ℝ (F.patch K o) := by
  rintro ⟨r,s⟩ hr ⟨p,q⟩ hp a b ha hb hab
  have hc := H.co.interior (show F.pt o r s ∈ interior K from hr)
    (show F.pt o p q ∈ interior K from hp) ha hb hab
  change F.pt o (a*r+b*p) (a*s+b*q) ∈ interior K
  convert hc using 1
  unfold pt
  rw [show b = 1-a by linarith]
  module

def value (D : Set XY) (t : ℝ) (x : X) := cap D t (F.off t x)

set_option maxHeartbeats 600000 in
lemma val_lim {ι : Type} {l : Filter ι} {u : ι → ℝ} {g : ι → X} (P : Patch D)
    (tu : Tendsto u l (𝓝 t)) (tg : Tendsto g l (𝓝 x)) :
    Tendsto (fun i => F.value D (u i) (g i)) l (𝓝 (F.value D t x)) :=
  by
    have e : Tendsto (fun i => F.off (u i) (g i)) l (𝓝 (F.off t x)) :=
      ((F.v.continuous.tendsto x).comp tg).sub (tu.mul ((F.u.continuous.tendsto x).comp tg))
    have p := P.cont.tendsto (t,F.off t x)
    simpa only [value,Function.comp_def] using p.comp (tu.prodMk_nhds e)

lemma interior_cut (H : Body K) (ho : F.rem x = o) :
    Through K (F.dir t) x ↔ 0 < F.value (F.patch K o) t x ∧
      F.value (F.patch K o) t x < volume.real (F.patch K o) := by
  have P := F.bounded_patch H o
  unfold value
  rw [F.through_iff ho,P.strict,P.rest]
  constructor
  · rintro ⟨r,h⟩; exact P.gap _ _ r h
  · rintro ⟨⟨p,hp,lp⟩,⟨q,hq,lq⟩⟩
    obtain ⟨⟨r,s⟩,hm,he⟩ := (F.pc H o).isPreconnected.intermediate_value hp hq
      (show ContinuousOn (fun a : XY => a.2-t*a.1) (F.patch K o) by fun_prop)
      (show F.off t x ∈ Icc (p.2-t*p.1) (q.2-t*q.1) from ⟨by linarith,by linarith⟩)
    change s-t*r = F.off t x at he
    exact ⟨r,by rw [show t*r+F.off t x=s by linarith];exact hm⟩

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame
variable (F : Frame X) {x y z o : X} {t : ℝ}

lemma crossing (H : Body K) (ho : F.rem x = o) (g : Step K (F.dir t) x y)
    (hit : Through K (F.dir t) x) (r : ℝ) :
    (r,t*r+F.off t x) ∈ F.patch K o ↔
      ((F.u x < r ∧ r < F.u y) ∨ (F.u y < r ∧ r < F.u x)) := by
  have hn := g.ne hit
  obtain ⟨hx,hy,s,rfl,_⟩ := g
  have hs : s ≠ 0 := by rintro rfl; simp at hn
  change F.pt o r _ ∈ interior K ↔ _
  rw [F.point ho,H.interval hx hy hs hit,map_add,map_smul,F.udir,smul_eq_mul,mul_one]
  constructor <;> rintro (h|h)
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- Only the two ends of a genuine chord can meet the boundary. -/
lemma line_regular (H : Body K) (ho : F.rem x = o) (g : Step K (F.dir t) x y)
    (hit : Through K (F.dir t) x) :
    ∀ᵐ r : ℝ, ∀ᶠ s in 𝓝 (t*r+F.off t x),
      column (F.patch K o) r s = column (F.patch K o) r (t*r+F.off t x) := by
  have ne (p : ℝ) : ∀ᵐ r : ℝ, r ≠ p := by simp [ae_iff]
  filter_upwards [ne (F.u x),ne (F.u y)] with r rx ry
  have ce : Continuous (F.pt o r) := by unfold pt;fun_prop
  by_cases h : (r,t*r+F.off t x) ∈ F.patch K o
  · filter_upwards [(ce.tendsto _).eventually_mem
      (isOpen_interior.mem_nhds (show F.pt o r (t*r+F.off t x) ∈ interior K from h))] with s hs
    simp only [column,indicator_of_mem h,indicator_of_mem
      (show (r,s) ∈ F.patch K o from hs)]
    rfl
  have out : F.pt o r (t*r+F.off t x) ∉ K := by
    intro he
    apply h
    rw [F.crossing H ho g hit]
    rw [F.point ho] at he
    have hn := g.ne hit
    obtain ⟨hx,hy,s,rfl,_⟩ := g
    have hs : s ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨b,hb⟩ := hit
    have h₀ : x + (0:ℝ) • F.dir t ∈ frontier K := by simpa
    have o₁ := H.order h₀ hb he
    have o₂ := H.order hy hb he
    simp only [map_add,map_smul,udir,smul_eq_mul,mul_one] at ry ⊢
    rcases H.bracket hx hy hs hb with h1|h1
    · have := o₁.resolve_right (by rintro ⟨l,_⟩;linarith)
      have := o₂.resolve_left (by rintro ⟨l,_⟩;linarith)
      left; constructor <;> grind
    · have := o₁.resolve_left (by rintro ⟨l,_⟩;linarith)
      have := o₂.resolve_right (by rintro ⟨l,_⟩;linarith)
      right; constructor <;> grind
  filter_upwards [(ce.tendsto _).eventually_mem
    (H.cl.isOpen_compl.mem_nhds (show F.pt o r (t*r+F.off t x) ∈ Kᶜ from out))] with s hs
  have n : (r,s) ∉ F.patch K o := fun e => hs (interior_subset (show F.pt o r s ∈ interior K from e))
  simp [column,h,n]

lemma cancel (H : Body K) (ho : F.rem x = o) (g : Step K (F.dir t) x y)
    (hit : Through K (F.dir t) x) :
    rate (F.patch K o) t (F.off t x) (F.u x) =
      - rate (F.patch K o) t (F.off t x) (F.u y) := by
  let M := F.u x + F.u y
  have e (r : ℝ) : column (F.patch K o) (M-r) (t*(M-r)+F.off t x) =
      column (F.patch K o) r (t*r+F.off t x) := by
    have eq : (M-r,t*(M-r)+F.off t x) ∈ F.patch K o ↔
        (r,t*r+F.off t x) ∈ F.patch K o := by
      rw [F.crossing H ho g hit,F.crossing H ho g hit]
      unfold M
      constructor <;> rintro (h|h)
      · left; constructor <;> linarith
      · right; constructor <;> linarith
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    by_cases h : (r,t*r+F.off t x) ∈ F.patch K o
    · simp only [column,indicator_of_mem h,indicator_of_mem (eq.mpr h),Pi.one_apply]
    · simp only [column,indicator_of_notMem h,indicator_of_notMem (mt eq.mp h)]
  unfold rate
  rw [← integral_sub_left_eq_self _ volume M, ← integral_neg]
  congr 1
  ext r
  rw [e r]
  unfold M
  ring

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame
variable (F : Frame X) {x y z o : X} {t : ℝ}

lemma off_delta (t h : ℝ) (x : X) : F.off (t+h) x = F.off t x - h * F.u x := by
  unfold off; ring

lemma turnover (H : Body K) (ho : F.rem x = o) (hit : Through K (F.dir t) x)
    (g : Step K (F.dir t) x y) {p : ℕ → X} {s h : ℕ → ℝ}
    (tp : Tendsto p atTop (𝓝 x)) (ts : Tendsto s atTop (𝓝 t))
    (th : Tendsto h atTop (𝓝 0)) (hp : ∀ n, 0 < h n) :
    Tendsto (fun n => (F.value (F.patch K o) (s n+h n) (p n) -
      F.value (F.patch K o) (s n) (p n)) / h n) atTop
      (𝓝 (rate (F.patch K o) t (F.off t x) (F.u x))) := by
  have a : Tendsto (fun n => F.off (s n) (p n)) atTop (𝓝 (F.off t x)) :=
    ((F.v.continuous.tendsto x).comp tp).sub (ts.mul ((F.u.continuous.tendsto x).comp tp))
  have b : Tendsto (fun n => F.u (p n)) atTop (𝓝 (F.u x)) := (F.u.continuous.tendsto x).comp tp
  simp only [value,off_delta]
  exact (F.bounded_patch H o).turn ts a b th hp (F.line_regular H ho g hit)

lemma reverse_step (H : Body K) {v : X} (g : Step K v y z) : Step K v z y := by
  obtain ⟨s,he,hl⟩ := g.2.2
  refine H.step g.2.1 g.1 (s:=-s) (by rw [he,neg_smul,add_neg_cancel_right]) ?_
  rintro ⟨r,hr⟩
  rw [he,add_assoc,← add_smul] at hr
  exact (g.ne ⟨_,hr⟩).symm

def Pair (K : Set X) (t h : ℝ) (x y z : X) : Prop :=
  Step K (F.dir t) x y ∧ Step K (F.dir (t+h)) y z

def Control (K : Set X) (o : X) (a b ε t h : ℝ) (x z : X) : Prop :=
  let v := F.value (F.patch K o) t x
  let w := F.value (F.patch K o) (t+h+h) z
  (v ≤ a ∧ w ≤ a) ∨ (b ≤ v ∧ b ≤ w) ∨
    (|w-v| ≤ ε*h ∧ (Forward K (F.dir t) x ↔ Forward K (F.dir (t+h+h)) z))

set_option maxHeartbeats 900000 in
lemma pair_control (H : Body K) {p q r : ℕ → X} {s h : ℕ → ℝ} {a b ε : ℝ}
    (ha : 0 < a) (hb : b < volume.real (F.patch K o)) (he : 0 < ε)
    (ho : F.rem x = o) (tp : Tendsto p atTop (𝓝 x)) (tq : Tendsto q atTop (𝓝 y))
    (tr : Tendsto r atTop (𝓝 z)) (ts : Tendsto s atTop (𝓝 t))
    (th : Tendsto h atTop (𝓝 0)) (hp : ∀ n, 0 < h n)
    (pairs : ∀ n, F.Pair K (s n) (h n) (p n) (q n) (r n)) :
    ∀ᶠ n in atTop, F.Control K o a b ε (s n) (h n) (p n) (r n) := by
  have t₁ : Tendsto (fun n => s n+h n) atTop (𝓝 t) := by simpa using ts.add th
  have t₂ : Tendsto (fun n => s n+h n+h n) atTop (𝓝 t) := by simpa using t₁.add th
  have g := Step.limit (F.nz t) ((F.dir_cont.tendsto _).comp ts) tp tq
    (Eventually.of_forall fun n => (pairs n).1)
  have j := Step.limit (F.nz t) ((F.dir_cont.tendsto _).comp t₁) tq tr
    (Eventually.of_forall fun n => (pairs n).2)
  have pe := F.off_step g
  have qe := F.off_step j
  let D := F.patch K o
  have P := F.bounded_patch H o
  have ev : F.value D t z = F.value D t x := by unfold value;rw [qe,pe]
  have vp := F.val_lim P ts tp
  have vr := F.val_lim P t₂ tr
  rw [ev] at vr
  by_cases low : F.value D t x < a
  · exact ((vp.eventually (gt_mem_nhds low)).and (vr.eventually (gt_mem_nhds low))).mono
      fun n hn => Or.inl ⟨le_of_lt hn.1,le_of_lt hn.2⟩
  by_cases high : b < F.value D t x
  · exact ((vp.eventually (lt_mem_nhds high)).and (vr.eventually (lt_mem_nhds high))).mono
      fun n hn => Or.inr (Or.inl ⟨le_of_lt hn.1,le_of_lt hn.2⟩)
  have hx := (F.interior_cut (t:=t) H ho).2
    ⟨ha.trans_le (le_of_not_gt low),(le_of_not_gt high).trans_lt hb⟩
  obtain ⟨hy,hxy⟩ := g.flip H hx
  obtain ⟨hz,hyz⟩ := j.flip H hy
  have sx := faces_stable H ((F.dir_cont.tendsto _).comp ts) tp
    (Eventually.of_forall fun n => (pairs n).1.1) g.1 hx
  have sz := faces_stable H ((F.dir_cont.tendsto _).comp t₂) tr
    (Eventually.of_forall fun n => (pairs n).2.2.1) j.2.1 hz
  have yo := (F.rem_step g).trans ho
  have zo := (F.rem_step j).trans yo
  have c₁ := F.turnover H yo hy j tq ts th hp
  have c₂ := F.turnover H zo hz (reverse_step H j) tr t₁ th hp
  have c := c₂.add c₁
  rw [qe,F.cancel H yo j hy,add_neg_cancel] at c
  filter_upwards [c.abs.eventually (gt_mem_nhds (by simpa using he : |(0:ℝ)| < ε)),
    sx,sz] with n hn hsn hzn
  refine Or.inr (Or.inr ⟨?_,hsn.trans (Iff.trans ?_ hzn.symm)⟩)
  · change |(F.value D (s n + h n + h n) (r n) - F.value D (s n+h n) (r n)) / h n +
        (F.value D (s n+h n) (q n)-F.value D (s n) (q n)) / h n| < ε at hn
    unfold value at hn ⊢
    rw [F.off_step (pairs n).2,F.off_step (pairs n).1,← add_div,sub_add_sub_cancel,
      abs_div,abs_of_pos (hp n)] at hn
    exact ((div_lt_iff₀ (hp n)).mp hn).le
  · exact (hyz.trans (not_congr hxy) |>.trans not_not).symm

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame
variable (F : Frame X) {x y z o : X} {t : ℝ}

lemma uniform (H : Body K) {a b ε : ℝ}
    (ha : 0 < a) (hb : b < volume.real (F.patch K o)) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ h : ℝ, 0 < h → h < η →
      ∀ x y z, dist (F.rem x) o < η → F.Pair K t h x y z → F.Control K o a b ε t h x z := by
  by_contra! hn
  let R (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have hr : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose s hs h hp ht p q r ho step bad using fun n => hn (R n) (by unfold R; positivity)
  let f (n : ℕ) := (s n,p n,q n,r n)
  have cf := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod
    (H.compact.prod (H.compact.prod H.compact))
  obtain ⟨⟨u,x,y,z⟩,_,φ,hφ,tf⟩ := cf.tendsto_subseq (x:=f)
    fun n => ⟨hs n,(step n).1.1,(step n).1.2.1,(step n).2.2.1⟩
  have tx : Tendsto (p ∘ φ) atTop (𝓝 x) := tf.snd_nhds.fst_nhds
  have th : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (hp n).le) (fun n => (ht n).le) hr
  have tpos : Tendsto (F.rem ∘ p) atTop (𝓝 o) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (ho n).le) hr)
  have e : F.rem x = o := tendsto_nhds_unique
    ((F.rem_cont.tendsto x).comp tx) (tpos.comp hφ.tendsto_atTop)
  have c := F.pair_control H ha hb he e tx
    (show Tendsto (q ∘ φ) atTop (𝓝 y) from tf.snd_nhds.snd_nhds.fst_nhds)
    (show Tendsto (r ∘ φ) atTop (𝓝 z) from tf.snd_nhds.snd_nhds.snd_nhds)
    (show Tendsto (s ∘ φ) atTop (𝓝 u) from tf.fst_nhds)
    (th.comp hφ.tendsto_atTop) (fun n => hp (φ n)) (fun n => step (φ n))
  obtain ⟨n,cn⟩ := c.exists
  exact bad (φ n) cn

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- Approximation by finite words, with a one-sided limit requirement on
their graphs. It is immaterial how a generalized step acts in a flat face. -/
def Approx (K : Set X) (ok : X → Prop) (R : X → X → Prop) : Prop :=
  ∃ W : ℕ → List X, (∀ n, ∀ d ∈ W n, ok d) ∧
    ∀ {φ : ℕ → ℕ}, Tendsto φ atTop atTop →
    ∀ {p q : ℕ → X} {x y : X}, Tendsto p atTop (𝓝 x) → Tendsto q atTop (𝓝 y) →
    (∀ i, Run K (W (φ i)) (p i) (q i)) → R x y

def Escapes (K : Set X) (ok : X → Prop) : Prop :=
  ∃ w : List X, (∀ d ∈ w, ok d) ∧ ∀ x, ¬ Run K w x x

def Free (K : Set X) := Escapes K (fun d => d ≠ 0)

namespace Approx

variable {ok : X → Prop} {R S T : X → X → Prop}

lemma nil (h : ∀ x ∈ frontier K, R x x) : Approx K ok R := by
  refine ⟨fun _ => [],by simp,?_⟩
  intro φ _ p q x y tx ty r
  have e : y = x := tendsto_nhds_unique_of_eventuallyEq ty tx
    (Eventually.of_forall fun i => (r i).2)
  subst y
  exact h _ (isClosed_frontier.mem_of_tendsto tx (Eventually.of_forall fun i => (r i).1))

lemma single {d : X} (hd : d ≠ 0) {v : ℕ → X} (tv : Tendsto v atTop (𝓝 d))
    (hv : ∀ n, ok (v n)) : Approx K ok (Step K d) := by
  refine ⟨fun i => [v i],by simpa using hv,?_⟩
  intro φ ht p q x y tx ty r
  refine Step.limit hd (tv.comp ht) tx ty (Eventually.of_forall fun n => ?_)
  obtain ⟨a,h,g⟩ := r n
  exact (show q n = a from g.2).symm ▸ h

lemma step {d : X} (hd : d ≠ 0) : Approx K (fun v => v ≠ 0) (Step K d) :=
  single (v:= fun _ => d) hd tendsto_const_nhds (fun _ => hd)

lemma comp (hR : Approx K ok R) (hS : Approx K ok S) (H : Body K)
    (h : ∀ x y z, R x y → S y z → T x z) : Approx K ok T := by
  obtain ⟨U,hu,a⟩ := hR
  obtain ⟨V,hv,b⟩ := hS
  refine ⟨fun n => U n ++ V n,fun n d hm =>
    (List.mem_append.mp hm).elim (hu n d) (hv n d),?_⟩
  intro φ hf p q x z tx tz r
  choose f h₁ h₂ using fun i => run_append.mp (r i)
  obtain ⟨y,_,ψ,hψ,ty⟩ := H.compact.tendsto_subseq (x:=f) fun i => (h₁ i).ends.2
  have s := hψ.tendsto_atTop
  exact h x y z
    (a (hf.comp s) (tx.comp s) ty (fun i => h₁ (ψ i)))
    (b (hf.comp s) ty (tz.comp s) (fun i => h₂ (ψ i)))

lemma escape (h : Approx K ok R) (H : Body K) (no : ∀ x, ¬ R x x) : Escapes K ok := by
  obtain ⟨W,hw,a⟩ := h
  unfold Escapes
  by_contra bad
  push Not at bad
  choose f r using fun n => bad (W n) (hw n)
  obtain ⟨x,_,φ,hφ,tx⟩ := H.compact.tendsto_subseq (x:=f) fun i => (r i).ends.1
  exact no x (a hφ.tendsto_atTop tx tx fun i => r (φ i))

end Approx

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame
variable (F : Frame X) {x y z o : X} {t : ℝ}

def clip (a b v : ℝ) := max a (min b v)

lemma clip_bound {a b ε v w : ℝ} (h : |w-v| ≤ ε) :
    |clip a b w - clip a b v| ≤ ε := by
  rw [abs_le] at *
  unfold clip
  grind

lemma Control.use {F : Frame X} {h a b ε : ℝ} (c : F.Control K o a b ε t h x z)
    (hh : 0 < h) (he : 0 < ε) :
    let v := clip a b (F.value (F.patch K o) t x)
    let w := clip a b (F.value (F.patch K o) (t+h+h) z)
    |w - v| ≤ ε*h ∧ (a < v → v < b →
      (Forward K (F.dir t) x ↔ Forward K (F.dir (t+h+h)) z)) := by
  have h0 := (mul_pos he hh).le
  rcases c with ⟨l,r⟩ | ⟨l,r⟩ | ⟨l,r⟩
  · simp only [clip,max_eq_left ((min_le_right _ _).trans l),
      max_eq_left ((min_le_right _ _).trans r), sub_self,abs_zero]
    exact ⟨h0,fun hl => (lt_irrefl _ hl).elim⟩
  · simp only [clip,min_eq_left l,min_eq_left r,sub_self,abs_zero]
    exact ⟨h0,fun _ h => ((le_max_right _ _).not_gt h).elim⟩
  · exact ⟨clip_bound l,fun _ _ => r⟩

def turns : ℕ → ℝ → ℝ → List X
  | 0, _, _ => []
  | n+1,t,h => F.dir t :: F.dir (t+h) :: turns n (t+h+h) h

lemma turns_nonzero (n : ℕ) (t h : ℝ) : ∀ d ∈ F.turns n t h, d ≠ 0 := by
  induction n generalizing t with
  | zero => simp [turns]
  | succ n ih => simp [turns,F.nz];exact ih _

lemma rem_turns {n : ℕ} {h : ℝ} (r : Run K (F.turns n t h) x z) : F.rem z = F.rem x := by
  induction n generalizing t x with
  | zero => rw [turns,Run] at r; rw [r.2]
  | succ n ih =>
    rw [turns,Run] at r
    obtain ⟨y,u,w,v,r⟩ := r
    exact (ih r).trans ((F.rem_step v).trans (F.rem_step u))

lemma total_time (n : ℕ) (t h : ℝ) :
    t + 2 * ((n+1 : ℕ) : ℝ) * h = t + h + h + 2 * (n:ℝ) * h := by
  push_cast
  ring

set_option maxHeartbeats 500000 in
lemma sweep_bound {n : ℕ} {h a b ε η : ℝ} (hh : 0 < h) (he : 0 < ε)
    (bound : ∀ s ∈ Icc (0:ℝ) 1, ∀ x y z, dist (F.rem x) o < η → F.Pair K s h x y z →
      F.Control K o a b ε s h x z)
    (ht : 0 ≤ t) (hs : t + 2*(n:ℝ)*h ≤ 1)
    (hd : dist (F.rem x) o < η) (rn : Run K (F.turns n t h) x z) :
    let s := t + 2*(n:ℝ)*h
    let v := clip a b (F.value (F.patch K o) t x)
    let w := clip a b (F.value (F.patch K o) s z)
    let e := ε*((n:ℝ)*h)
    |w-v| ≤ e ∧ (a+e < v → v+e < b → (Forward K (F.dir t) x ↔ Forward K (F.dir s) z)) := by
  induction n generalizing t x with
  | zero =>
    rw [turns,Run] at rn
    simp [rn.2]
  | succ n ih =>
    rw [turns,Run] at rn
    obtain ⟨y,g,w,j,rn⟩ := rn
    rw [total_time] at hs
    have lt : t ≤ 1 := by linarith [mul_nonneg (show 0 ≤ 2*(n:ℝ) by positivity) hh.le]
    have c := (bound t ⟨ht,lt⟩ x y w hd ⟨g,j⟩).use hh he
    have e := ih (t:=t+h+h) (by linarith) hs (by rw [F.rem_step j,F.rem_step g]; exact hd) rn
    dsimp only
    rw [total_time]
    obtain ⟨h1,h2⟩ := c
    obtain ⟨h3,h4⟩ := e
    have h0 : 0 ≤ ε * ((n:ℝ)*h) := by positivity
    have h0' : 0 ≤ ε*h := (mul_pos he hh).le
    rw [abs_le] at h1 h3
    rw [show ε * (((n+1:ℕ):ℝ)*h) = ε*h + ε*((n:ℝ)*h) by push_cast;ring]
    constructor
    · rw [abs_le];constructor <;> linarith
    · intro ha hb
      exact (h2 (by linarith) (by linarith)).trans (h4 (by linarith) (by linarith))

def mesh (n : ℕ) : ℝ := (1/((n:ℝ)+1))/2

lemma mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

lemma mesh_zero : Tendsto mesh atTop (𝓝 0) := by
  have e : Tendsto (fun i : ℕ => 1 / ((i:ℝ)+1)) atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold mesh
  simpa only [zero_div] using e.div_const 2

lemma mesh_span (n : ℕ) : (((n+1:ℕ):ℝ)*mesh n) = 1/2 := by
  unfold mesh
  push_cast
  field_simp

def sweep (n : ℕ) := F.turns (n+1) 0 (mesh n)

lemma sweep_ne (n : ℕ) : ∀ d ∈ F.sweep n, d ≠ 0 := F.turns_nonzero _ _ _

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame
variable (F : Frame X) {x y z o : X} {t : ℝ}

lemma clip_lim {a b v : ℝ} {f : ℕ → ℝ} (t : Tendsto f atTop (𝓝 v)) :
    Tendsto (fun n => clip a b (f n)) atTop (𝓝 (clip a b v)) :=
  tendsto_const_nhds.max (tendsto_const_nhds.min t)

lemma clips_equal {T v w : ℝ} (hv : v ∈ Icc (0:ℝ) T) (hw : w ∈ Icc (0:ℝ) T)
    (e : ∀ a b : ℝ, 0 < a → b < T → clip a b v = clip a b w) : v = w := by
  have aux (p q : ℝ) (hp : 0 ≤ p) (hq : q ≤ T) (hl : p < q)
      (he : ∀ a b : ℝ, 0 < a → b < T → clip a b p = clip a b q) : False := by
    obtain ⟨a,pa,aq⟩ := exists_between hl
    obtain ⟨b,ab,bq⟩ := exists_between aq
    have eq := he a b (hp.trans_lt pa) (bq.trans_le hq)
    rw [clip,clip,min_eq_right (pa.le.trans ab.le),max_eq_left pa.le,
      min_eq_left bq.le,max_eq_right ab.le] at eq
    exact ab.ne eq
  exact le_antisymm (le_of_not_gt fun h => aux _ _ hw.1 hv.2 h fun a b ha hb => (e a b ha hb).symm)
    (le_of_not_gt fun h => aux _ _ hv.1 hw.2 h e)

variable {φ : ℕ → ℕ} {p q : ℕ → X}

lemma track (H : Body K) {a b ε : ℝ} (ha : 0 < a) (hb : b < volume.real (F.patch K o))
    (he : 0 < ε) (hφ : Tendsto φ atTop atTop) (ho : F.rem x = o)
    (tx : Tendsto p atTop (𝓝 x)) (r : ∀ n, Run K (F.sweep (φ n)) (p n) (q n)) :
    ∀ᶠ n in atTop,
      let v := clip a b (F.value (F.patch K o) 0 (p n))
      let w := clip a b (F.value (F.patch K o) 1 (q n))
      |w-v| ≤ ε*(1/2) ∧ (a+ε*(1/2) < v → v+ε*(1/2) < b →
        (Forward K (F.dir 0) (p n) ↔ Forward K (F.dir 1) (q n))) := by
  obtain ⟨η,hη,h⟩ := F.uniform H ha hb he
  have m : Tendsto (fun n => F.rem (p n)) atTop (𝓝 o) := ho ▸ (F.rem_cont.tendsto x).comp tx
  filter_upwards [(mesh_zero.comp hφ).eventually (gt_mem_nhds hη),
    (Metric.tendsto_nhds.mp m) η hη] with n hl hn
  have e : (0:ℝ) + 2*(((φ n)+1:ℕ):ℝ)*mesh (φ n) = 1 := by
    rw [mul_assoc,mesh_span];norm_num
  have z := F.sweep_bound (n:=φ n+1) (mesh_pos (φ n)) he
    (fun t ht => h t ht _ (mesh_pos (φ n)) hl) le_rfl e.le hn (r n)
  dsimp only at z
  rw [e,mesh_span] at z
  exact z

lemma conserve (H : Body K) (hφ : Tendsto φ atTop atTop)
    (ho : F.rem x = o) (tx : Tendsto p atTop (𝓝 x)) (ty : Tendsto q atTop (𝓝 y))
    (r : ∀ n, Run K (F.sweep (φ n)) (p n) (q n)) :
    F.value (F.patch K o) 0 x = F.value (F.patch K o) 1 y := by
  have P := F.bounded_patch H o
  have bnd (t : ℝ) (z : X) : F.value (F.patch K o) t z ∈ Icc (0:ℝ) (volume.real (F.patch K o)) :=
    ⟨measureReal_nonneg,measureReal_mono (show below _ t (F.off t z) ⊆ F.patch K o
      from inter_subset_left) P.fin⟩
  apply clips_equal (bnd _ _) (bnd _ _)
  intro a b ha hb
  have hx := clip_lim (a:=a) (b:=b) (F.val_lim P (tendsto_const_nhds (x:=(0:ℝ))) tx)
  have hy := clip_lim (a:=a) (b:=b) (F.val_lim P (tendsto_const_nhds (x:=(1:ℝ))) ty)
  by_contra hn
  have he := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have le := le_of_tendsto (hy.sub hx).abs
    ((F.track H ha hb he hφ ho tx r).mono fun _ hi => hi.1)
  linarith

lemma face_transport (H : Body K) (hφ : Tendsto φ atTop atTop)
    (ho : F.rem x = o) (tx : Tendsto p atTop (𝓝 x)) (ty : Tendsto q atTop (𝓝 y))
    (r : ∀ n, Run K (F.sweep (φ n)) (p n) (q n))
    (hx : x ∈ frontier K) (hy : y ∈ frontier K)
    (g : Through K (F.dir 0) x) (j : Through K (F.dir 1) y) :
    Forward K (F.dir 0) x ↔ Forward K (F.dir 1) y := by
  obtain ⟨l,u⟩ := (F.interior_cut H ho).mp g
  obtain ⟨a,ha,al⟩ := exists_between l
  obtain ⟨b,ub,hb⟩ := exists_between u
  let v := F.value (F.patch K o) 0 x
  let ε := min (v-a) (b-v)
  have he : 0 < ε := lt_min (sub_pos.mpr al) (sub_pos.mpr ub)
  have m := clip_lim (a:=a) (b:=b)
    (F.val_lim (F.bounded_patch H o) (tendsto_const_nhds (x:=(0:ℝ))) tx)
  rw [show clip a b (F.value (F.patch K o) 0 x) = v by
    rw [clip,min_eq_right ub.le,max_eq_right al.le] ] at m
  have lo : a+ε*(1/2) < v := by linarith [show ε ≤ v-a from min_le_left _ _]
  have hi : v < b-ε*(1/2) := by linarith [show ε ≤ b-v from min_le_right _ _]
  have sx := faces_stable H (tendsto_const_nhds (x:=F.dir 0)) tx
    (Eventually.of_forall fun n => (r n).ends.1) hx g
  have sy := faces_stable H (tendsto_const_nhds (x:=F.dir 1)) ty
    (Eventually.of_forall fun n => (r n).ends.2) hy j
  obtain ⟨n,c,pl,pu,h1,h2⟩ := ((F.track H ha hb he hφ ho tx r).and
    ((m.eventually (lt_mem_nhds lo)).and ((m.eventually (gt_mem_nhds hi)).and (sx.and sy)))).exists
  exact h1.symm.trans ((c.2 pl (lt_sub_iff_add_lt.mp pu)).trans h2)

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

open MeasureTheory
open scoped Interval
variable {D : Set XY}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

namespace Frame
variable (F : Frame X) {x y z o : X} {t : ℝ}

structure Effect (K : Set X) (x y : X) : Prop where
  start : x ∈ frontier K
  finish : y ∈ frontier K
  plane : F.rem y = F.rem x
  passes : Through K (F.dir 0) x ↔ Through K (F.dir 1) y
  sign : Forward K (F.dir 0) x ↔ Forward K (F.dir 1) y
  up : Side K (F.dir 0) F.B x ↔ Side K (F.dir 1) F.B y
  down : Side K (F.dir 0) (-F.B) x ↔ Side K (F.dir 1) (-F.B) y

/-- A sweep of even length through one affine chart transports the side of
support, and also the direction into the interior on a proper chord. -/
lemma transport (H : Body K) : Approx K (fun d => d ≠ 0) (F.Effect K) := by
  refine ⟨F.sweep,F.sweep_ne,?_⟩
  intro φ hφ p q x y tp tq run
  have hx := isClosed_frontier.mem_of_tendsto tp (Eventually.of_forall fun i => (run i).ends.1)
  have hy := isClosed_frontier.mem_of_tendsto tq (Eventually.of_forall fun i => (run i).ends.2)
  have e : F.rem y = F.rem x :=
    tendsto_nhds_unique_of_eventuallyEq ((F.rem_cont.tendsto y).comp tq)
      ((F.rem_cont.tendsto x).comp tp) (Eventually.of_forall fun i => F.rem_turns (run i))
  have P := F.bounded_patch H (F.rem x)
  have c := F.conserve H hφ rfl tp tq run
  have passes : Through K (F.dir 0) x ↔ Through K (F.dir 1) y := by
    rw [F.interior_cut H (rfl : F.rem x = _),F.interior_cut H e,c]
  refine ⟨hx,hy,e,passes,?_,?_,?_⟩
  · by_cases h : Through K (F.dir 0) x
    · exact F.face_transport H hφ rfl tp tq run hx hy h (passes.mp h)
    · constructor
      · rintro ⟨s,_,hs⟩;exact (h ⟨s,hs⟩).elim
      · rintro ⟨s,_,hs⟩;exact (h (passes.mpr ⟨s,hs⟩)).elim
  · rw [F.above_iff (rfl : F.rem x = _), F.above_iff e, ← P.rest, ← P.rest]
    exact iff_of_eq (congrArg (fun v => v < volume.real (F.patch K (F.rem x))) c)
  · rw [F.below_iff (rfl : F.rem x = _), F.below_iff e, ← P.strict, ← P.strict]
    exact iff_of_eq (congrArg (fun v => 0 < v) c)

end Frame

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set (ℝ × V)}
variable {x y z : ℝ × V} {d : V}

def shadow (K : Set (ℝ × V)) : Set V := Prod.snd '' K
def axis : ℝ × V := (1,0)

omit [NormedSpace ℝ V] in
lemma axis_ne : (axis : ℝ × V) ≠ 0 := by simp [axis]

lemma Body.shadow (H : Body K) : Body (ChordSweep.shadow K) := by
  obtain ⟨x,hx⟩ := H.thick
  exact ⟨H.co.linear_image (LinearMap.snd ℝ ℝ V), H.cp.image continuous_snd,
    x.2,isOpenMap_snd.image_interior_subset K ⟨x,hx,rfl⟩⟩

lemma interior_shadow (H : Body K) {v : V} :
    v ∈ interior (shadow K) ↔ ∃ a : ℝ, (a,v) ∈ interior K := by
  constructor
  · intro hv
    obtain ⟨w,hw⟩ := H.thick
    have cont : Continuous (fun t : ℝ => v + t • (v-w.2)) := by fun_prop
    have e : ∀ᶠ t : ℝ in 𝓝[>] 0, v+t•(v-w.2) ∈ shadow K :=
      ((cont.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_mem
        (by simpa using mem_interior_iff_mem_nhds.mp hv)
    obtain ⟨t,ht,⟨u,hu,hp⟩⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) e).exists
    change 0 < t at ht
    let a : ℝ := 1 / (1+t)
    let b : ℝ := t / (1+t)
    have he : a+b=1 := by unfold a b;field_simp
    have hm := H.co.combo_self_interior_mem_interior hu hw
      (show 0 ≤ a by unfold a; positivity) (show 0 < b by unfold b; positivity) he
    have key : (a • u + b • w).2 = v := by
      change u.2 = _ at hp
      rw [Prod.snd_add,Prod.smul_snd,Prod.smul_snd,hp,smul_add,smul_smul,
        show a*t=b by unfold a b;ring,smul_sub,add_assoc,sub_add_cancel,← add_smul,he,one_smul]
    exact ⟨(a • u + b • w).1, by rw [← key];exact hm⟩
  · rintro ⟨a,ha⟩
    exact isOpenMap_snd.image_interior_subset K ⟨(a,v),ha,rfl⟩

lemma vertical (H : Body K) : Through K axis x ↔ x.2 ∈ interior (shadow K) := by
  rw [interior_shadow H]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨x.1+t,by rwa [show (x.1+t,x.2) = x+t•axis by ext <;> simp [axis]]⟩
  · rintro ⟨a,ha⟩
    refine ⟨a-x.1,?_⟩
    rwa [show x + (a-x.1) • axis = (a,x.2) by ext <;> simp [axis]]

lemma looking (H : Body K) (b : ℝ × V) :
    Side K axis b x ↔ Forward (shadow K) b.2 x.2 := by
  constructor
  · rintro ⟨r,s,hs,hm⟩
    refine ⟨s,hs,(interior_shadow H).2 ⟨(x + r • axis + s • b).1,?_⟩⟩
    convert hm using 1
    ext <;> simp [axis]
  · rintro ⟨s,hs,hm⟩
    obtain ⟨a,ha⟩ := (interior_shadow H).1 hm
    refine ⟨a-x.1-s*b.1,s,hs,?_⟩
    rwa [show x + (a-x.1-s*b.1) • axis + s • b = (a,x.2+s • b.2) by
      ext <;> simp [axis]
      ring]

lemma axis_proj (r : Step K axis x y) : y.2 = x.2 := by
  obtain ⟨s,rfl,_⟩ := r.2.2
  simp [axis]

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

lemma side_change {d b c x : X} (t : ℝ) (e : b = c + t • d) :
    Side K d b x ↔ Side K d c x := by
  subst b
  constructor
  · rintro ⟨r,s,h,g⟩
    exact ⟨r+s*t,s,h,by convert g using 1;module⟩
  · rintro ⟨r,s,h,g⟩
    exact ⟨r-s*t,s,h,by convert g using 1;module⟩

lemma side_neg {d b x : X} : Side K (-d) b x ↔ Side K d b x := by
  constructor <;> rintro ⟨r,s,h,g⟩ <;> exact ⟨-r,s,h,by simpa using g⟩

lemma through_neg {d x : X} : Through K (-d) x ↔ Through K d x := by
  constructor <;> rintro ⟨r,g⟩ <;> exact ⟨-r,by simpa using g⟩

namespace Lift
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set (ℝ × V)}
variable {x y z : ℝ × V} {d : V}

variable (f : V →L[ℝ] ℝ) (hf : f d = 1)

def first (hf : f d = 1) : Frame (ℝ × V) where
  A := axis
  B := (-1,d)
  u := ContinuousLinearMap.fst ℝ ℝ V + f.comp (ContinuousLinearMap.snd ℝ ℝ V)
  v := f.comp (ContinuousLinearMap.snd ℝ ℝ V)
  ua := by simp [axis]
  ub := by simp [hf]
  va := by simp [axis]
  vb := by simp [hf]

def second (hf : f d = 1) : Frame (ℝ × V) where
  A := (0,d)
  B := (-1,-d)
  u := f.comp (ContinuousLinearMap.snd ℝ ℝ V) - ContinuousLinearMap.fst ℝ ℝ V
  v := -ContinuousLinearMap.fst ℝ ℝ V
  ua := by simp [hf]
  ub := by simp [hf]
  va := by simp
  vb := by simp

@[simp] lemma start : (first f hf).dir 0 = axis := by simp [Frame.dir,first]
@[simp] lemma join₁ : (first f hf).dir 1 = (0,d) := by
  ext <;> simp [Frame.dir,first,axis]
@[simp] lemma join₂ : (second f hf).dir 0 = (0,d) := by simp [Frame.dir,second]
@[simp] lemma finish : (second f hf).dir 1 = -axis := by
  ext <;> simp [Frame.dir,second,axis]

lemma rem₁ (x : ℝ × V) : ((first f hf).rem x).2 = x.2 - f x.2 • d := by
  simp [Frame.rem,first,axis]
lemma rem₂ (x : ℝ × V) : ((second f hf).rem x).2 = x.2 - f x.2 • d := by
  simp [Frame.rem,second]
  module

lemma up_join : Side K (0,d) (first f hf).B x ↔ Side K (0,d) (second f hf).B x := by
  apply side_change 2
  ext <;> simp [first,second,two_smul]

lemma down_join : Side K (0,d) (-(first f hf).B) x ↔ Side K (0,d) (-(second f hf).B) x := by
  apply side_change (-2)
  ext <;> simp [first,second,two_smul]

lemma up_step (H : Body K) (l : (first f hf).Effect K x y) (r : (second f hf).Effect K y z) :
    Forward (shadow K) d x.2 ↔ Forward (shadow K) (-d) z.2 := by
  have a := l.up
  have b := r.up
  rw [start,join₁,looking H,up_join f hf] at a
  rw [join₂,finish,side_neg,looking H] at b
  exact a.trans b

lemma down_step (H : Body K) (l : (first f hf).Effect K x y) (r : (second f hf).Effect K y z) :
    Forward (shadow K) (-d) x.2 ↔ Forward (shadow K) d z.2 := by
  have a := l.down
  have b := r.down
  rw [start,join₁,looking H,down_join f hf] at a
  rw [join₂,finish,side_neg,looking H] at b
  simpa only [first,second,Prod.snd_neg,neg_neg] using a.trans b

end Lift

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

namespace Lift
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set (ℝ × V)}
variable {x y z : ℝ × V} {d : V}

/-- The half rotation sends a shadow point along a projected chord. Away
from the shadow it exchanges the two endpoints of the vertical fibers. -/
structure Half (K : Set (ℝ × V)) (d : V) (x z : ℝ × V) : Prop where
  left : x ∈ frontier K
  right : z ∈ frontier K
  equiv : x.2 ∈ interior (shadow K) ↔ z.2 ∈ interior (shadow K)
  sheet : x.2 ∈ interior (shadow K) → (Forward K axis z ↔ ¬ Forward K axis x)
  rim : x.2 ∉ interior (shadow K) → Step (shadow K) d x.2 z.2

lemma half_turn (H : Body K) (f : V →L[ℝ] ℝ) (hf : f d = 1)
    (l : (first f hf).Effect K x y) (r : (second f hf).Effect K y z) :
    Half K d x z := by
  have e : Through K ((first f hf).dir 0) x ↔ Through K ((second f hf).dir 1) z := by
    have a := l.passes
    have b := r.passes
    rw [join₁] at a
    rw [join₂] at b
    exact a.trans b
  rw [start, finish,through_neg,vertical H,vertical H] at e
  refine ⟨l.start,r.finish,e,?_,?_⟩
  · intro hi
    have a := l.sign
    have b := r.sign
    rw [start,join₁] at a
    rw [join₂,finish,orient H r.finish ((vertical H).mpr (e.mp hi))] at b
    have w := a.trans b
    exact (not_not.symm.trans (not_congr w.symm))
  · intro hn
    have p : x.2 ∈ frontier (shadow K) := ⟨subset_closure ⟨_,H.mem l.start,rfl⟩,hn⟩
    have q : z.2 ∈ frontier (shadow K) :=
      ⟨subset_closure ⟨_,H.mem r.finish,rfl⟩,mt e.mpr hn⟩
    have eq1 := congrArg Prod.snd l.plane
    have eq2 := congrArg Prod.snd r.plane
    rw [rem₁,rem₁] at eq1
    rw [rem₂,rem₂] at eq2
    have eq : z.2 = x.2 + (f z.2-f x.2) • d := by
      have h := eq2.trans eq1
      rw [sub_smul,add_comm (x.2)]
      exact (sub_eq_iff_eq_add.mp h).trans (by abel)
    refine H.shadow.step p q eq ?_
    intro hit same
    have a := up_step f hf H l r
    rw [same,orient H.shadow p hit] at a
    exact (iff_not_self a)

/-- Adding the vertical reflection preserves the sheet for a lifted word. -/
structure Layer (K : Set (ℝ × V)) (w : List V) (x z : ℝ × V) : Prop where
  left : x ∈ frontier K
  right : z ∈ frontier K
  equiv : x.2 ∈ interior (shadow K) ↔ z.2 ∈ interior (shadow K)
  sheet : x.2 ∈ interior (shadow K) → (Forward K axis x ↔ Forward K axis z)
  rim : x.2 ∉ interior (shadow K) → Run (shadow K) w x.2 z.2

lemma half_approx (H : Body K) (hd : d ≠ 0) : Approx K (fun v => v ≠ 0) (Half K d) := by
  obtain ⟨f,hf⟩ := dual hd
  exact ((first f hf).transport H).comp ((second f hf).transport H) H
    fun _ _ _ => half_turn H f hf

lemma word_approx (H : Body K) {w : List V} (hw : ∀ d ∈ w, d ≠ 0) :
    Approx K (fun v => v ≠ 0) (Layer K w) := by
  induction w with
  | nil =>
    refine Approx.nil fun x hx => ⟨hx,hx,Iff.rfl,fun _ => Iff.rfl,fun he => ?_⟩
    exact ⟨⟨subset_closure ⟨x,H.mem hx,rfl⟩,he⟩,rfl⟩
  | cons d w ih =>
    have hd := hw d List.mem_cons_self
    have g : Approx K (fun v => v ≠ 0) (Layer K [d]) := by
      apply (half_approx H hd).comp (Approx.step axis_ne) H
      intro x y z a b
      have e := axis_proj b
      refine ⟨a.left,b.2.1,by rw [e,a.equiv],?_,?_⟩
      · intro hi
        have ht := (b.flip H ((vertical H).2 (a.equiv.mp hi))).2
        exact (ht.trans (not_congr (a.sheet hi)) |>.trans not_not).symm
      · intro hn
        have k := a.rim hn
        exact ⟨_,k,k.2.1,e⟩
    apply g.comp (ih (fun v h => hw v (List.mem_cons_of_mem _ h))) H
    intro x y z a b
    refine ⟨a.left,b.right,a.equiv.trans b.equiv,
      fun hi => (a.sheet hi).trans (b.sheet (a.equiv.mp hi)),?_⟩
    intro hn
    exact (run_append (w:=[d]) (v:=w)).mpr ⟨_,a.rim hn,b.rim (mt a.equiv.mpr hn)⟩

lemma lift (H : Body K) (h : Free (shadow K)) : Free K := by
  obtain ⟨w,hw,hn⟩ := h
  have a : Approx K (fun v => v ≠ 0)
      (fun x z => ∃ y, Layer K w x y ∧ Step K axis y z) :=
    (word_approx H hw).comp (Approx.step axis_ne) H fun _ y _ h j => ⟨y,h,j⟩
  refine a.escape H ?_
  rintro x ⟨y,h,j⟩
  by_cases hi : x.2 ∈ interior (shadow K)
  · have b := (j.flip H ((vertical H).2 (h.equiv.mp hi))).2
    exact iff_not_self ((h.sheet hi).symm.trans b)
  · exact hn _ (by simpa only [← axis_proj j] using h.rim hi)

end Lift

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y)

lemma interior_map (K : Set X) : e '' interior K = interior (e '' K) :=
  e.toHomeomorph.image_interior K

lemma boundary_map {x : X} (h : x ∈ frontier K) : e x ∈ frontier (e '' K) := by
  rw [← show e '' frontier K = frontier (e '' K) from e.toHomeomorph.image_frontier K]
  exact mem_image_of_mem _ h

lemma image_body (H : Body K) : Body (e '' K) :=
  ⟨H.co.linear_image e.toLinearEquiv.toLinearMap,H.cp.image e.continuous,
    by rw [← interior_map];exact H.thick.image e⟩

lemma map_run {w : List Y} {x y : X} (run : Run K (w.map e.symm) x y) :
    Run (e '' K) w (e x) (e y) := by
  induction w generalizing x with
  | nil => exact ⟨boundary_map e run.1,congrArg e run.2⟩
  | cons d w ih =>
    obtain ⟨z,⟨hx,hz,s,he,ht⟩,r⟩ := run
    refine ⟨_,⟨boundary_map e hx,boundary_map e hz,s,by rw [he];simp,?_⟩,ih r⟩
    intro t hh
    apply ht
    rw [← interior_map] at hh
    obtain ⟨a,ha,hm⟩ := hh
    rwa [show x+t • e.symm d = a by apply e.injective; simpa using hm.symm]

lemma pull_free (h : Free (e '' K)) : Free K := by
  obtain ⟨w,hw,esc⟩ := h
  refine ⟨w.map e.symm,?_,fun x run => esc (e x) (map_run e run)⟩
  intro a ha
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  simpa using hw d hd

end

/-- No symmetry is needed in the induction. We work with all supporting
segments allowed until after obtaining a word without closed trajectories. -/
theorem general [FiniteDimensional ℝ X] (H : Body K) : Free K := by
  generalize hn : Module.finrank ℝ X = n
  induction n generalizing X with
  | zero =>
    have : Subsingleton X := Module.finrank_zero_iff.mp hn
    obtain ⟨p,hp⟩ := H.thick
    exact ⟨[],by simp,fun x hx => notInside hx.1 (Subsingleton.elim p x ▸ hp)⟩
  | succ n ih =>
    let e : X ≃L[ℝ] (ℝ × (Fin n → ℝ)) :=
      ContinuousLinearEquiv.ofFinrankEq (by
        rw [Module.finrank_prod,Module.finrank_self,Module.finrank_fin_fun,hn,Nat.add_comm])
    have G := image_body e H
    apply pull_free e
    exact Lift.lift G (ih G.shadow (Module.finrank_fin_fun _))

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

namespace Packing

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {c d a p x v : X} {t : ℝ}

/-- Half-differences of boundary segments. -/
def flat (K : Set X) : Set X :=
  {v | ∃ x ∈ frontier K, x + v ∈ K ∧ x - v ∈ K}

/-- One third of the open symmetric region around c, recentered at zero. -/
def radii (K : Set X) (c : X) : Set X :=
  {a | c + (3:ℝ) • a ∈ interior K ∧ c - (3:ℝ) • a ∈ interior K}

def tile (K : Set X) (c : X) : Set X := {p | p - c ∈ radii K c}

lemma tile_open (K : Set X) (c : X) : IsOpen (tile K c) := by
  exact (isOpen_interior.preimage (show Continuous (fun p : X => c + (3:ℝ) • (p-c)) by fun_prop)).inter
    (isOpen_interior.preimage (show Continuous (fun p : X => c - (3:ℝ) • (p-c)) by fun_prop))

lemma tile_self (hc : c ∈ interior K) : c ∈ tile K c := by
  simp [tile,radii,hc]

lemma small (H : Body K) (hc : c ∈ interior K) (ha : c + (3:ℝ) • a ∈ interior K) :
    c + a ∈ interior K := by
  convert H.co.interior hc ha (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num) using 1
  module

lemma tile_bounds (H : Body K) (hc : c ∈ interior K) (h : p ∈ tile K c) :
    p ∈ interior K ∧ (2:ℝ) • c - p ∈ interior K := by
  constructor
  · simpa using small H hc h.1
  · have hp := small H hc (a := -(p-c)) (by rw [smul_neg,← sub_eq_add_neg]; exact h.2)
    convert hp using 1
    module

/-- Intersecting tiles have comparable radii, uniformly in the body. -/
lemma overlap (H : Body K) (hd : d ∈ interior K)
    (hp : p ∈ tile K c) (hq : p ∈ tile K d) (ha : a ∈ radii K c) :
    (1/3:ℝ) • a ∈ radii K d := by
  have hr : (2:ℝ) • d - c ∈ interior K := by
    convert H.co.interior hp.1 hq.2 (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    module
  have hm := H.co.interior hr hd (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  constructor
  · convert H.co.interior ha.1 hm (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) using 1
    module
  · convert H.co.interior ha.2 hm (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) using 1
    module

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma maximal_family {ι : Type} (U : ι → Set X) (ne : ∀ i, (U i).Nonempty) :
    ∃ S : Set ι, S.PairwiseDisjoint U ∧ ∀ i, ∃ j ∈ S, (U i ∩ U j).Nonempty := by
  obtain ⟨S,hs,hm⟩ := zorn_subset {s : Set ι | s.PairwiseDisjoint U}
    (fun c sub chain => ⟨⋃₀ c,(chain.pairwiseDisjoint_sUnion U).2
      (fun _ h => sub h),fun _ h => subset_sUnion_of_mem h⟩)
  refine ⟨S,hs,fun i => ?_⟩
  by_contra! hn
  have hi : i ∈ S := hm (y := insert i S) (pairwiseDisjoint_insert.mpr
    ⟨hs,fun j hj _ => by
      rw [Set.disjoint_iff_inter_eq_empty]
      simpa using hn j hj⟩) (subset_insert _ _) (mem_insert _ _)
  simpa [(ne i).ne_empty] using hn i hi

end Packing

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

namespace Packing

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {c d a p x v : X} {t : ℝ}

lemma inside (H : Body K) (h0 : 0 ∈ interior K) (hx : x ∈ K) (ht : t ∈ Ico (0:ℝ) 1) :
    t • x ∈ interior K := by
  simpa using H.co.combo_self_interior_mem_interior hx h0 ht.1
    (sub_pos.mpr ht.2) (by ring)

lemma stays_out (H : Body K) (hx : x ∈ frontier K) (ht : t ∈ Ioo (1/2:ℝ) 1)
    (hr : (2:ℝ) • (t • x) - p ∈ interior K) : p ∉ (2*t-1) • K := by
  obtain ⟨hl,_⟩ := ht
  rintro ⟨q,hq,rfl⟩
  apply notInside hx
  have hn : 0 < 2*t := by linarith
  have he := H.co.combo_self_interior_mem_interior hq hr
    (show 0 ≤ (2*t-1)/(2*t) by exact div_nonneg (by linarith) hn.le)
    (one_div_pos.mpr hn) (by field_simp; ring)
  convert he using 1
  apply (smul_right_injective X hn.ne')
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hn.ne',mul_one_div_cancel hn.ne']
  module

lemma captures (H : Body K) (h0 : 0 ∈ interior K) (hx : x ∈ frontier K)
    (ht : t ∈ Ioo (1/2:ℝ) 1) (hp : x+v ∈ K) (hm : x-v ∈ K) :
    (1/6:ℝ) • v ∈ radii K (t • x) := by
  obtain ⟨hl,hu⟩ := ht
  have hc := inside H h0 (H.mem hx) (t := 2*t-1) ⟨by linarith,by linarith⟩
  constructor
  · convert H.co.combo_self_interior_mem_interior hp hc (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) using 1
    module
  · convert H.co.combo_self_interior_mem_interior hm hc (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num) using 1
    module

lemma origin (H : Body K) (sym : ∀ x ∈ K, -x ∈ K) : 0 ∈ interior K := by
  obtain ⟨p,hp⟩ := H.thick
  convert H.co.combo_self_interior_mem_interior (sym p (interior_subset hp)) hp
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num) using 1
  module

end Packing

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

namespace Packing

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {c d a p x v : X} {t : ℝ}

open MeasureTheory
variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

/-- A maximal disjoint packing in a thin shell controls all flat directions.
Recenter the tiles at the origin: after that operation they need not be
disjoint, but subadditivity is in the useful direction. -/
lemma shell_volume (H : Body K) (h0 : 0 ∈ interior K) (ht : t ∈ Ioo (1/2:ℝ) 1) :
    μ ((1/18:ℝ) • flat K) + μ ((2*t-1) • K) ≤ μ K := by
  let c : frontier K → X := fun x => t • (x:X)
  let U := fun i => tile K (c i)
  let V := fun i => radii K (c i)
  have hc (i) : c i ∈ interior K :=
    inside H h0 (H.mem i.property) ⟨by linarith [ht.1],ht.2⟩
  have ne (i) : (U i).Nonempty := ⟨_,tile_self (hc i)⟩
  have op (i) : IsOpen (U i) := tile_open K (c i)
  obtain ⟨S,dis,meet⟩ := maximal_family U ne
  have cnt := dis.countable_of_isOpen (fun i _ => op i) (fun i _ => ne i)
  have sub : (1/18:ℝ) • flat K ⊆ ⋃ i ∈ S, V i := by
    rintro _ ⟨v,⟨x,hx,hp,hm⟩,rfl⟩
    obtain ⟨j,hj,p,hi,hj'⟩ := meet ⟨x,hx⟩
    refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
    convert overlap H (hc j) hi hj' (captures H h0 hx ht hp hm) using 1
    module
  have tr (i) : μ (V i) = μ (U i) := by
    rw [← measure_preimage_add_right μ (-(c i)) (V i)]
    simp only [U,V,tile,sub_eq_add_neg]
    rfl
  have bound : μ ((1/18:ℝ) • flat K) ≤ μ (⋃ i ∈ S, U i) := by
    rw [measure_biUnion cnt dis (fun i _ => (op i).measurableSet)]
    exact ((measure_mono sub).trans (measure_biUnion_le μ cnt V)).trans_eq
      (tsum_congr (fun i => tr i))
  have hd : Disjoint (⋃ i ∈ S, U i) ((2*t-1) • K) := by
    apply Set.disjoint_left.mpr
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hp
    exact stays_out H i.property ht (tile_bounds H (hc i) hi).2
  refine (add_le_add bound le_rfl).trans ?_
  rw [← measure_union hd ((H.cp.smul _).measurableSet)]
  apply measure_mono
  rintro p (h|⟨q,hq,rfl⟩)
  · obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
    exact interior_subset (tile_bounds H (hc i) hi).1
  · exact H.co.smul_mem_of_zero_mem (interior_subset h0) hq
      ⟨by linarith [ht.1],by linarith [ht.2]⟩

/-- The measure-zero conclusion on segments needed from the
Ewald–Larman–Rogers theorem, here proved by the shell estimate. -/
lemma flat_null (H : Body K) (h0 : 0 ∈ interior K) : μ (flat K) = 0 := by
  have hf : μ K ≠ ⊤ := H.cp.measure_lt_top.ne
  let n := Module.finrank ℝ X
  have hc : Continuous (fun t : ℝ => ENNReal.ofReal ((2*t-1)^n) * μ K) :=
    (ENNReal.continuous_mul_const hf).comp (ENNReal.continuous_ofReal.comp (by fun_prop))
  have lim : Tendsto (fun t : ℝ => ENNReal.ofReal ((2*t-1)^n) * μ K) (𝓝[<] 1) (𝓝 (μ K)) := by
    simpa [show (2:ℝ)-1=1 by norm_num] using hc.continuousWithinAt (s := Iio (1:ℝ)) (x := 1) |>.tendsto
  have h : μ ((1/18:ℝ) • flat K) + μ K ≤ μ K := by
    apply le_of_tendsto (tendsto_const_nhds.add lim)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1/2:ℝ) < 1)] with t ht
    have g := shell_volume μ H h0 ht
    rw [μ.addHaar_smul_of_nonneg (show 0 ≤ 2*t-1 by linarith [ht.1])] at g
    exact g
  have hz : μ ((1/18:ℝ) • flat K) = 0 :=
    nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_right hf (by rwa [zero_add]))
  rw [μ.addHaar_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/18)] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end Packing

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

variable {x d : X}

def Clean (K : Set X) (d : X) : Prop :=
  d ≠ 0 ∧ ∀ x ∈ frontier K, {y ∈ frontier K | ∃ t : ℝ, y = x + t • d}.ncard ≤ 2

namespace Packing

/-- No boundary line in a direction outside the integer dilates can have
three points. This proves genuine finiteness before using ncard. -/
lemma no_middle (H : Body K) (h : ∀ n : ℕ, d ∉ ((n:ℝ)+1) • flat K)
    {r s t : ℝ} (hr : x+r • d ∈ frontier K) (hs : x+s • d ∈ frontier K)
    (ht : x+t • d ∈ frontier K) (a : r < s) (b : s < t) : False := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr a) (sub_pos.mpr b))
  let z : ℝ := 1 / ((n:ℝ)+1)
  have hz : 0 < z := by unfold z; positivity
  apply h n
  rw [Set.mem_smul_set]
  refine ⟨z • d,⟨_,hs,?_,?_⟩,by rw [smul_smul,show ((n:ℝ)+1)*z = 1 by
    unfold z; field_simp,one_smul]⟩
  · have he := H.co.add_smul_sub_mem (H.mem hs) (H.mem ht) (t := z/(t-s))
      ⟨(div_pos hz (by linarith)).le,(div_le_one (by linarith)).mpr (lt_min_iff.mp hn).2.le⟩
    rwa [add_sub_add_left_eq_sub,← sub_smul,smul_smul,div_mul_cancel₀ _ (sub_ne_zero.mpr b.ne')] at he
  · have he := H.co.add_smul_sub_mem (H.mem hs) (H.mem hr) (t := z/(s-r))
      ⟨(div_pos hz (by linarith)).le,(div_le_one (by linarith)).mpr (lt_min_iff.mp hn).1.le⟩
    rwa [add_sub_add_left_eq_sub,← sub_smul,← neg_sub s r,smul_smul,mul_neg,
      div_mul_cancel₀ _ (sub_ne_zero.mpr a.ne'),neg_smul,← sub_eq_add_neg] at he

lemma clean (H : Body K) (hd : d ≠ 0) (h : ∀ n : ℕ, d ∉ ((n:ℝ)+1) • flat K) :
    Clean K d := by
  refine ⟨hd,fun x hx => ?_⟩
  let S := {y ∈ frontier K | ∃ t : ℝ, y = x + t • d}
  change S.ncard ≤ 2
  by_cases e : ∀ y ∈ S, y = x
  · have hsub : S ⊆ {x} := fun y hy => e y hy
    exact (ncard_le_ncard hsub).trans (by simp)
  push Not at e
  obtain ⟨y,⟨hy,s,rfl⟩,hne⟩ := e
  rw [← Set.ncard_pair hne.symm]
  refine ncard_le_ncard ?_
  rintro _ ⟨hz,t,rfl⟩
  simp only [mem_insert_iff,mem_singleton_iff]
  have hx' : x+(0:ℝ) • d ∈ frontier K := by simpa
  have en : s ≠ 0 := by rintro rfl; simp at hne
  by_cases h₀ : t = 0
  · exact .inl (by rw [h₀,zero_smul,add_zero])
  by_cases he : t = s
  · exact .inr (by rw [he])
  exfalso
  rcases lt_or_gt_of_ne h₀ with h₁|h₁ <;>
    rcases lt_or_gt_of_ne he with h₂|h₂ <;>
    rcases lt_or_gt_of_ne en with h₃|h₃
  all_goals first
        | linarith
        | exact no_middle H h hz hx' hy h₁ h₃
        | exact no_middle H h hz hy hx' h₂ h₃
        | exact no_middle H h hx' hz hy h₁ h₂
        | exact no_middle H h hx' hy hz h₃ h₂
        | exact no_middle H h hy hx' hz h₃ h₁
        | exact no_middle H h hy hz hx' h₂ h₁

end Packing

end
end ChordSweep

open Set Filter Topology
open scoped Pointwise
namespace ChordSweep
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}


open MeasureTheory
open Packing

lemma clean_dense [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsAddHaarMeasure] [NullSingletonClass μ]
    (H : Body K) (h0 : 0 ∈ interior K) : Dense {d | Clean K d} := by
  have hv (n : ℕ) : ∀ᵐ d ∂μ, d ∉ ((n:ℝ)+1) • flat K := by
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    rw [μ.addHaar_smul_of_nonneg (by positivity),flat_null μ H h0,mul_zero]
  have nz : ∀ᵐ d ∂μ, d ≠ 0 := by
    simp [ae_iff]
  apply Measure.dense_of_ae (μ := μ)
  filter_upwards [nz,ae_all_iff.mpr hv] with d hd hn
  exact clean H hd hn

lemma perturb (H : Body K) (h : Dense {d | Clean K d})
    {w : List X} (hw : ∀ d ∈ w, d ≠ 0) : Approx K (Clean K) (Run K w) := by
  induction w with
  | nil => exact Approx.nil (fun _ hx => ⟨hx,rfl⟩)
  | cons d w ih =>
    obtain ⟨v,hv,tv⟩ := mem_closure_iff_seq_limit.mp (h d)
    exact (Approx.single (ok := Clean K) (hw d (by simp)) tv hv).comp
      (ih fun a ha => hw a (by simp [ha])) H (fun _ y _ hr hs => ⟨y,hr,hs⟩)

/-- The positive half-line reaches the other end of the section. -/
lemma Body.far (H : Body K) {x d : X} (hd : d ≠ 0) (hx : x+d ∈ K) :
    ∃ s : ℝ, 1 ≤ s ∧ x+s • d ∈ frontier K := by
  obtain ⟨f,hf⟩ := dual hd
  let L := fun t : ℝ => x+t • d
  have ct : Continuous L := by unfold L; fun_prop
  have cp : IsCompact (L ⁻¹' K) := by
    apply (H.cp.image (show Continuous (fun p => f p - f x) by fun_prop)).of_isClosed_subset
      (H.cl.preimage ct)
    intro t ht
    exact ⟨L t,ht,by simp [L,hf]⟩
  have hi : 1 ∈ L ⁻¹' K := by simpa [L]
  obtain ⟨s,hs,hm⟩ := cp.exists_isMaxOn ⟨_,hi⟩ continuousOn_id
  refine ⟨s,hm hi,subset_closure hs,fun hb => ?_⟩
  have he : ∀ᶠ t in 𝓝[>] s, L t ∈ interior K :=
    nhdsWithin_le_nhds ((isOpen_interior.preimage ct).mem_nhds hb)
  obtain ⟨t,ht,ht'⟩ := (he.and eventually_mem_nhdsWithin).exists
  have hbnd : t ≤ s := hm (show L t ∈ K from interior_subset ht)
  exact (not_lt_of_ge hbnd) ht'

lemma Body.endpoint (H : Body K) {x d : X} (hd : d ≠ 0) (hx : x ∈ frontier K)
    (hit : Through K d x) : ∃ z ∈ frontier K, (∃ t : ℝ, z = x + t • d) ∧ z ≠ x := by
  obtain ⟨r,hr⟩ := hit
  have hr0 : r ≠ 0 := by rintro rfl; exact notInside hx (by simpa using hr)
  obtain ⟨s,hs,hz⟩ := H.far (smul_ne_zero hr0 hd) (interior_subset hr)
  refine ⟨_,hz,⟨s*r,by rw [smul_smul]⟩,?_⟩
  exact (add_ne_left.mpr (smul_ne_zero (by linarith : s ≠ 0) (smul_ne_zero hr0 hd)))

theorem word [FiniteDimensional ℝ X] [Nontrivial X] (H : Body K)
    (h : Dense {d | Clean K d}) :
    ∃ w : List X, 1 ≤ w.length ∧ (∀ d ∈ w, Clean K d) ∧ ∀ x, ¬ Run K w x x := by
  obtain ⟨w,hw,no⟩ := general H
  obtain ⟨v,hv,esc⟩ := (perturb H h hw).escape H no
  refine ⟨v,?_,hv,esc⟩
  cases v with
  | cons => simp
  | nil =>
    obtain ⟨d,hd⟩ := exists_ne (0:X)
    obtain ⟨x,hx⟩ := H.thick
    obtain ⟨s,_,hs⟩ := H.far (x := x-d) hd (by simpa using interior_subset hx)
    exact (esc _ ⟨hs,rfl⟩).elim

end
end ChordSweep


open OMA.S_mo_389307 MeasureTheory ChordSweep

namespace ChordSweep

/-- A path in the statement is a generalized run. In the stationary
case the compact line section rules out an interior crossing. -/
lemma path_run {n : ℕ} {K : Set (E n)} (H : Body K)
    {w : List (E n)} (hw : ∀ d ∈ w, Clean K d)
    (x : Fin (w.length + 1) → E n) (hx : x 0 ∈ frontier K)
    (ht : ∀ i : Fin w.length, Theta K (w.get i) (x i.castSucc) (x i.succ)) :
    Run K w (x 0) (x (Fin.last w.length)) := by
  induction w with
  | nil => exact ⟨hx,rfl⟩
  | cons d w ih =>
    have first : Theta K d (x 0) (x (Fin.succ 0)) := ht 0
    obtain ⟨hy,⟨s,he⟩,h⟩ := first
    refine ⟨x (Fin.succ 0),H.step hx hy he ?_,
      ih (fun a ha => hw a (by simp [ha])) (fun i => x i.succ) hy (fun i => ht i.succ)⟩
    intro hit
    rcases h with h|h
    · exact h
    obtain ⟨z,hz,hline,hne⟩ := H.endpoint (hw d (by simp)).1 hx hit
    exact (hne (h z hz hline)).elim

end ChordSweep

theorem OMA.solution : type_of% @OMA.S_mo_389307.main := by
  intro n K hn co cp thick sym
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have H : Body K := ⟨co,cp,thick⟩
  have hd := clean_dense volume H (Packing.origin H sym)
  obtain ⟨w,hw,hc,esc⟩ := word H hd
  refine ⟨w.length,w.get,hw,fun i => hc _ (List.get_mem w i),?_⟩
  intro x hx ht he
  have run := path_run H hc x hx ht
  rw [he] at run
  exact esc _ run
