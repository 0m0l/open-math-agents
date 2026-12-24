import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3: hypothesis H3 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1
-- Credit: @EugeneDraitsev
-- H3 := ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) (k : ℕ),     1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →     T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →     T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 →     ∃ m : ℕ,       T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

/-!
# A finite positive-energy band from one-point regularity and curvature content

We do not assume a lower mass gap in the theorem `YMWitness.finite_excitation`.
No continuum construction or lower gap is asserted.

If every positive band has zero projection, W0 makes the Hilbert space the
vacuum line. The one-point distributions then separate field labels. By Baire
and uniqueness of the time continuation their kernels transform pointwise.
Baire on the countable grade cover gives finite translation orbits in the
sense of linear span. Boosts scale null lines, and the countable point spectrum
forces the continuous translation characters on those lines to be trivial.

Spatial translations are thus locally unipotent. The OPE with a single
insertion and no spectators supplies a global growth bound by finitely many
grade-zero channels. Comparing leading Newton coefficients bounds the difference
order simultaneously on all labels. Lorentz transformations give a bound for
each coordinate. A finite grid then determines a grade at a suitable mesh,
uniformly bounding its dimension. This contradicts the independent powers of
a gauge-invariant squared curvature component in the Maxwell comparison.
-/

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal
namespace YMScaling

abbrev Index (n : ℕ) := Σ _ : Fin n, Axis

/-- Flattened real coordinates respect the normalizations of both Euclidean volumes. -/
def pack (n : ℕ) : (Index n → ℝ) ≃ᵐ Points n :=
  (MeasurableEquiv.toLp 2 (Index n → ℝ)).trans
    (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).toMeasurableEquiv

theorem pack_preserves (n : ℕ) : MeasurePreserving (pack n) volume volume :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).measurePreserving.comp
    (PiLp.volume_preserving_toLp (Index n))

theorem pack_continuous (n : ℕ) : Continuous (pack n) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Axis) => ℝ)).continuous.comp
    (PiLp.homeomorph 2 (fun _ : Index n => ℝ)).symm.continuous

theorem pack_coord {n : ℕ} (u : Index n → ℝ) (i : Fin n) (a : Axis) :
    pack n u i a = u ⟨i,a⟩ := rfl

/-- The measure on configurations, read as the usual product of spacetime measures. -/
theorem tuple_preserves (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n → Spacetime)) volume volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin n → Spacetime)).trans (pack n).symm
  have he : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, Eq.symm (Measure.pi_eq (μ := fun _ : Index n => (volume : Measure ℝ)) ?_)⟩
    intro s hs
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
    let t := fun i : Fin n => univ.pi (fun a : Axis => s ⟨i,a⟩)
    have hpre : e ⁻¹' univ.pi s =
        univ.pi (fun i => (WithLp.ofLp : Spacetime → Axis → ℝ) ⁻¹' t i) := by
      ext w
      simp only [mem_preimage, mem_univ_pi, t]
      exact ⟨fun h i a => h ⟨i,a⟩, fun h j => h j.1 j.2⟩
    rw [hpre, volume_pi_pi, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(PiLp.volume_preserving_ofLp Axis).measure_preimage
      (MeasurableSet.univ_pi (fun a => hs ⟨i,a⟩)).nullMeasurableSet, volume_pi_pi]
  exact ((he.trans (pack_preserves n)) : MeasurePreserving (e.trans (pack n)) volume volume)

theorem tensor_integral {n : ℕ} (f : Fin n → YangMills.TestFunction) :
    (∫ x, Hierarchy.tensorTest f x) = ∏ i, ∫ z : Spacetime, f i z := by
  rw [← (tuple_preserves n).integral_comp' (Hierarchy.tensorTest f)]
  exact integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Spacetime))
    (fun i => (f i : Spacetime → ℂ))

end YMScaling
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Y → ℂ → ℂ)

/-- Derivatives of the time continuation, read on the Euclidean slice. -/
lemma smooth_slice_derivatives (ha : ∀ y, Differentiable ℂ (F y))
    (hf : ContDiff ℝ ∞ (fun p : Y × ℝ => F p.1 p.2)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : Y × ℝ => iteratedDeriv n (F p.1) (p.2:ℂ)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    let G := fun (y : Y) (t : ℝ) => iteratedDeriv n (F y) (t:ℂ)
    have hG : ContDiff ℝ ∞ (uncurry G) := ih
    have hG' : ContDiff ℝ ∞ (uncurry (fun (p : Y × ℝ) => G p.1)) :=
      hG.comp ((contDiff_fst.fst).prodMk contDiff_snd)
    have H : ContDiff ℝ ∞ (fun p : Y × ℝ => (fderiv ℝ (G p.1) p.2) 1) :=
      hG'.fderiv_apply contDiff_snd contDiff_const (by simp)
    convert! H using 1
    ext1 p
    have hd : Differentiable ℂ (iteratedDeriv n (F p.1)) :=
      ContDiff.differentiable_iteratedDeriv' n ((ha _).contDiff)
    rw [iteratedDeriv_succ]
    exact ((hd (p.2:ℂ)).hasDerivAt.comp_ofReal.deriv).symm

def coef (n : ℕ) (y : Y) : ℂ := (n.factorial:ℂ)⁻¹ * iteratedDeriv n (F y) 0

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
lemma series_value (ha : ∀ y, Differentiable ℂ (F y)) (y : Y) (z : ℂ) :
    HasSum (fun n => coef F n y * z^n) (F y z) := by
  have h := Complex.hasSum_taylorSeries_of_entire (ha y) 0 z
  suffices (fun n => coef F n y * z^n) =
      fun n : ℕ => (n.factorial:ℂ)⁻¹ • (z-0)^n • iteratedDeriv n (F y) 0 by
    rw [this]; exact h
  funext n
  simp only [coef, smul_eq_mul, sub_zero]
  ring

/-- Smoothness only on the Euclidean slice and entire continuation in one time
variable imply joint continuity on open spatial patches, dense for any fixed
finite time window. No uniform growth assumption on the continued family. -/
theorem patch [CompleteSpace Y] (ha : ∀ y, Differentiable ℂ (F y))
    (hf : ContDiff ℝ ∞ (fun p : Y × ℝ => F p.1 p.2)) {R : ℝ} (hR : 0 < R) :
    ∃ G : Set Y, IsOpen G ∧ Dense G ∧ ∀ y ∈ G, ∀ z : ℂ, ‖z‖ < R →
      ContinuousAt (uncurry F) (y,z) := by
  have hc : ∀ n : ℕ, Continuous (coef F n) := by
    intro n
    have h := (smooth_slice_derivatives F ha hf n).continuous.comp
      (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
    apply continuous_const.mul (f := fun _ => (n.factorial:ℂ)⁻¹)
    simpa [Function.comp_def] using h
  let S := fun k : ℕ => {y : Y | ∀ n, ‖coef F n y‖ * (2*R)^n ≤ (k:ℝ)}
  have hclosed (k : ℕ) : IsClosed (S k) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le ((hc n).norm.mul continuous_const) continuous_const
  have hcover : ⋃ k, S k = univ := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨B,hB⟩ := (series_value F ha y ((2*R:ℝ):ℂ)).summable.tendsto_atTop_zero.norm.bddAbove_range
    obtain ⟨k,hk⟩ := exists_nat_gt B
    refine mem_iUnion.mpr ⟨k,fun n => ?_⟩
    have hn := (hB (mem_range_self n)).trans hk.le
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, abs_of_pos (by norm_num : (0:ℝ) < 2)] using hn
  refine ⟨⋃ k, interior (S k), isOpen_iUnion (fun _ => isOpen_interior),
    dense_iUnion_interior_of_closed hclosed hcover, ?_⟩
  intro y hy z hz
  obtain ⟨k,hk⟩ := mem_iUnion.mp hy
  let Z := {w : ℂ | ‖w‖ < R}
  have hz' : Z ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  have hloc : S k ×ˢ Z ∈ 𝓝 (y,z) :=
    prod_mem_nhds (mem_interior_iff_mem_nhds.mp hk) hz'
  let term := fun (n : ℕ) (p : Y × ℂ) => coef F n p.1 * p.2^n
  have hb : ∀ n : ℕ, ∀ p ∈ S k ×ˢ Z, ‖term n p‖ ≤ (k:ℝ) * (1/2:ℝ)^n := by
    intro n p hp
    unfold term
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖coef F n p.1‖ * R ^ n := by
        gcongr; exact (show ‖p.2‖ < R from hp.2).le
      _ = (‖coef F n p.1‖ * (2 * R) ^ n) * (1/2:ℝ) ^ n := by
        rw [mul_assoc, ← mul_pow, show 2 * R * (1/2) = R by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.1 n) (by positivity)
  have he : uncurry F = fun p => ∑' n, term n p :=
    funext fun p => (series_value F ha p.1 p.2).tsum_eq.symm
  rw [he]
  refine (continuousOn_tsum (f := term) ?_ ?_ hb).continuousAt hloc
  · intro n
    exact (((hc n).comp continuous_fst).mul (continuous_snd.pow n)).continuousOn
  · exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
end

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness
open scoped Convolution

def bump (n : ℕ) : ContDiffBump (0:Spacetime) :=
  ⟨(1/((n:ℝ)+1))/2,1/((n:ℝ)+1),by positivity, half_lt_self (by positivity)⟩

def spot (x : Spacetime) (n : ℕ) : YangMills.TestFunction :=
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (((bump n).hasCompactSupport_normed (μ := volume)).comp_homeomorph
      (Homeomorph.subLeft x) |>.toSchwartzMap
        ((bump n).contDiff_normed.comp (contDiff_const.sub contDiff_id)))

/-- The same normalized, compactly supported test family recovers every
measurable scalar kernel at each of its continuity points. -/
lemma spot_limit {f : Spacetime → ℂ} {x : Spacetime} (hm : Measurable f)
    (hc : ContinuousAt f x) :
    Tendsto (fun n => ∫ y, f y * spot x n y) atTop (𝓝 (f x)) := by
  have hb : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ContDiffBump.convolution_tendsto_right (g := fun _ => f) (μ := volume)
    hb (Eventually.of_forall fun _ => hm.aestronglyMeasurable)
    ((show Tendsto f (𝓝 x) (𝓝 (f x)) from hc).comp tendsto_snd)
    (tendsto_const_nhds (x := x))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [convolution_def, ← integral_sub_left_eq_self (fun y => f y * spot x n y) volume x]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change (bump n).normed volume y • f (x-y) =
    f (x-y) * (((bump n).normed volume (x-(x-y)) : ℝ) : ℂ)
  rw [sub_sub_cancel, Complex.real_smul, mul_comm]

lemma extend_time {A B : ℂ → ℂ} (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ t : ℝ, |t| < 1 → A (-(t:ℂ)*Complex.I) = B (-(t:ℂ)*Complex.I)) :
    A = B := by
  have ht : Tendsto (fun t : ℝ => -(t:ℂ)*Complex.I) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : Continuous fun t : ℝ => -(t:ℂ)*Complex.I := by fun_prop
      simpa only [Complex.ofReal_zero, neg_zero, zero_mul] using
        (hcont.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t hpos
      exact mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
        (ne_of_gt (show 0 < t from hpos)))) Complex.I_ne_zero
  have he : ∃ᶠ z in 𝓝[≠] (0:ℂ), A z = B z := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
      (by norm_num : (-1:ℝ) < 0) (zero_lt_one : (0:ℝ)<1))] with t ht'
    exact h t (abs_lt.mpr ht')
  have HA : AnalyticOnNhd ℂ A univ := fun z _ => ha.analyticAt z
  have HB : AnalyticOnNhd ℂ B univ := fun z _ => hb.analyticAt z
  exact funext fun z => HA.eqOn_of_preconnected_of_frequently_eq HB
    isPreconnected_univ (mem_univ 0) he (mem_univ z)

lemma measurable_trace {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (F : Y → ℂ → ℂ) (ha : ∀ y, Differentiable ℂ (F y))
    (hf : ContDiff ℝ ∞ (fun p : Y × ℝ => F p.1 p.2))
    (a : Spacetime → Y) (b : Spacetime → ℂ) (h1 : Continuous a) (h2 : Continuous b) :
    Measurable (fun x => F (a x) (b x)) := by
  have he : (fun x => F (a x) (b x)) =
      fun x => ∑' n, coef F n (a x) * b x ^ n :=
    funext fun x => (series_value F ha (a x) (b x)).tsum_eq.symm
  rw [he]
  refine Measurable.tsum (fun n => Continuous.measurable ?_)
  have h := (smooth_slice_derivatives F ha hf n).continuous.comp
    (h1.prodMk (continuous_const (y := (0:ℝ))))
  apply Continuous.mul _ (h2.pow n)
  apply continuous_const.mul (f := fun _ => (n.factorial:ℂ)⁻¹)
  simpa [Function.comp_def] using h

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

def event (y : Space) (t : ℝ) : Spacetime :=
  WithLp.toLp 2 (Fin.snoc y.ofLp t : Axis → ℝ)

@[simp] lemma event_time (y : Space) (t : ℝ) : time (event y t) = t := by
  exact Fin.snoc_last (α := fun _ : Axis => ℝ) t y.ofLp

@[simp] lemma event_spatial (y : Space) (t : ℝ) : spatial (event y t) = y := by
  ext i
  simp [event, spatial]

@[simp] lemma event_eq (x : Spacetime) : event (spatial x) (time x) = x := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact event_time (spatial x) (time x)
  · exact Fin.snoc_castSucc (α := fun _ : Axis => ℝ) (time x) (spatial x).ofLp j

@[simp] lemma time_sub (x y : Spacetime) : time (x-y) = time x - time y := rfl
@[simp] lemma spatial_sub (x y : Spacetime) : spatial (x-y) = spatial x - spatial y := rfl
@[simp] lemma time_add (x y : Spacetime) : time (x+y) = time x + time y := rfl
@[simp] lemma spatial_add (x y : Spacetime) : spatial (x+y) = spatial x + spatial y := rfl

lemma event_smooth : ContDiff ℝ ∞ (uncurry event) := by
  refine contDiff_euclidean.mpr fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ContDiff ℝ ∞ (fun x : Space × ℝ => time (event x.1 x.2))
    simp only [event_time]
    exact contDiff_snd
  · change ContDiff ℝ ∞ (fun x : Space × ℝ => spatial (event x.1 x.2) j)
    simp only [event_spatial]
    exact (contDiff_piLp_apply 2 (i := j)).comp contDiff_fst

lemma time_cont : Continuous time := PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis
lemma space_cont : Continuous spatial :=
  (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)

def singletonPoint (x : Spacetime) : Points 1 := WithLp.toLp 2 fun _ => x

lemma singleton_integral (f : Points 1 → ℂ) :
    (∫ x, f x) = ∫ y, f (singletonPoint y) := by
  rw [← (YMScaling.tuple_preserves 1).integral_comp' f]
  let e := MeasurableEquiv.funUnique (Fin 1) Spacetime
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique _ _
  exact (he.symm e).integral_comp' (fun y => f (WithLp.toLp 2 y)) |>.symm

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

def amp (l : T.labels.carrier) (f : YangMills.TestFunction) : ℂ :=
  inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field l f T.theory.fields.vacuum).1

def tagval (a : T.Tag) : T.labels.carrier := T.toLabel a.1 a.2

/-- Time is parametrized so real arguments give Euclidean correlations. -/
def one (a : T.Tag) (y : Space) (z : ℂ) : ℂ :=
  T.continuation (fun _ : Fin 1 => a) (fun _ => z * Complex.I) (fun _ => y)

def realKernel (a : T.Tag) (x : Spacetime) : ℂ :=
  one T a (spatial x) (-(time x:ℂ)*Complex.I)

def euclidean (a : T.Tag) (p : Space × ℝ) : ℂ := one T a p.1 p.2

lemma one_entire (hr : T.Reconstructed) (a : T.Tag) (y : Space) :
    Differentiable ℂ (one T a y) := by
  have h : Hierarchy.orderedTube 1 = univ :=
    eq_univ_of_forall fun _ _ _ hij => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) hij).elim
  have h1 := hr.analytic (fun _ : Fin 1 => a) (fun _ => y)
  rw [h,differentiableOn_univ] at h1
  exact h1.comp (show Differentiable ℂ (fun z : ℂ => fun _ : Fin 1 => z * Complex.I) by fun_prop)

lemma euclidean_eq (hr : T.Reconstructed) (a : T.Tag) (p : Space × ℝ) :
    euclidean T a p =
      T.correlation (some T.selected) (fun _ : Fin 1 => a) (singletonPoint (event p.1 p.2)) := by
  rw [← hr.root]
  · have h1 : Hierarchy.imaginaryTimes (singletonPoint (event p.1 p.2)) =
        fun _ => (p.2:ℂ) * Complex.I := by
      funext i
      change ((time (event p.1 p.2):ℝ):ℂ) * Complex.I = _
      rw [event_time]
    have h2 : Hierarchy.spatialPoints (singletonPoint (event p.1 p.2)) =
        fun _ => p.1 := by funext i; exact event_spatial p.1 p.2
    rw [h1,h2]
    rfl
  · exact fun _ _ hij => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) hij).elim

lemma one_smooth (hr : T.Reconstructed) (a : T.Tag) : ContDiff ℝ ∞ (euclidean T a) := by
  have h := hr.smooth (some T.selected) (fun _ : Fin 1 => a)
  have he : (WilsonFamily.separated 1 : Set (Points 1)) = univ :=
    eq_univ_of_forall fun _ _ _ _ => Subsingleton.elim _ _
  rw [he,contDiffOn_univ] at h
  have hs : ContDiff ℝ ∞ singletonPoint :=
    (contDiff_piLp 2).mpr fun _ => contDiff_id
  rw [show euclidean T a = _ from funext (euclidean_eq T hr a)]
  exact h.comp (hs.comp event_smooth)

lemma realKernel_measurable (hr : T.Reconstructed) (a : T.Tag) :
    Measurable (realKernel T a) :=
  measurable_trace (one T a) (one_entire T hr a) (one_smooth T hr a) spatial
    (fun x => -(time x : ℂ) * Complex.I) space_cont
    ((Complex.continuous_ofReal.comp time_cont).neg.mul continuous_const)

lemma one_integral (hr : T.Reconstructed) (a : T.Tag) (f : YangMills.TestFunction) :
    (∫ x, realKernel T a x * f x) = amp T (tagval T a) f := by
  have hb := hr.boundary (fun _ : Fin 1 => a) (fun _ => 0)
    (fun _ _ hij => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) hij).elim) (fun _ => f)
  have he (r : ℝ) :
      (∫ x : Points 1, T.continuation (fun _ : Fin 1 => a)
        (Hierarchy.complexShift r (fun _ => 0) x) (Hierarchy.spatialPoints x) *
        Hierarchy.tensorTest (fun _ => f) x)
        = ∫ x, realKernel T a x * f x := by
    rw [singleton_integral]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    have ht : Hierarchy.tensorTest (fun _ => f) (singletonPoint x) = f x := by
      rw [Hierarchy.tensorTest, Fintype.prod_unique]
      rfl
    dsimp only
    rw [ht]
    unfold realKernel one Hierarchy.complexShift Hierarchy.spatialPoints singletonPoint
    simp [mul_assoc]
  simp_rw [he] at hb
  have h := tendsto_nhds_unique tendsto_const_nhds hb
  rw [FieldSystem.vacuumExpectation, List.ofFn_succ, List.ofFn_zero, FieldSystem.vector,
    FieldSystem.vector] at h
  exact h

end
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma extend_real {A B : ℂ → ℂ} (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (h : ∀ t : ℝ, A t = B t) : A = B := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousWithinAt (s := Ioi (0:ℝ)) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t hp
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from hp))
  have he : ∃ᶠ z in 𝓝[≠] (0:ℂ), A z = B z :=
    ht.frequently (Eventually.of_forall h).frequently
  have HA : AnalyticOnNhd ℂ A univ := fun z _ => ha.analyticAt z
  have HB : AnalyticOnNhd ℂ B univ := fun z _ => hb.analyticAt z
  exact funext fun z => HA.eqOn_of_preconnected_of_frequently_eq HB
    isPreconnected_univ (mem_univ 0) he (mem_univ z)

section
variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

lemma real_patches (a : T.Tag) {R : ℝ} (hR : 0 < R) :
    ∃ G : Set Space, IsOpen G ∧ Dense G ∧ ∀ x : Spacetime, spatial x ∈ G → |time x| < R →
      ContinuousAt (realKernel T a) x := by
  obtain ⟨G,ho,hd,hc⟩ := patch (one T a) (one_entire T hr a) (one_smooth T hr a) hR
  refine ⟨G,ho,hd,fun x hx ht => ?_⟩
  let ψ := fun x : Spacetime => (spatial x, -(time x : ℂ) * Complex.I)
  have he : Continuous ψ :=
    space_cont.prodMk ((Complex.continuous_ofReal.comp time_cont).neg.mul continuous_const)
  exact (hc (spatial x) hx (ψ x).2 (by simpa [ψ] using ht)).comp (f := ψ) he.continuousAt

/-- Arity-one uniqueness. We compare kernels on common open patches only.
No global local-integrability property of the analytic continuation is used. -/
theorem compare_one (a b c : T.Tag) (u v : ℂ) (q : Space)
    (h : ∀ f : YangMills.TestFunction,
      amp T (tagval T c) f = u * (∫ x, realKernel T a (x-event q 0) * f x)
        + v * amp T (tagval T b) f) :
    ∀ y z, one T c y z = u * one T a (y-q) z + v * one T b y z := by
  obtain ⟨A,_,da,ca⟩ := real_patches T hr a zero_lt_one
  obtain ⟨B,ob,db,cb⟩ := real_patches T hr b zero_lt_one
  obtain ⟨D,od,dd,cd⟩ := real_patches T hr c zero_lt_one
  let G := D ∩ B ∩ ((Homeomorph.subRight q) ⁻¹' A)
  have hd : Dense G :=
    (dd.inter_of_isOpen_left db od).inter_of_isOpen_left
      (da.preimage (Homeomorph.subRight q).isOpenMap) (od.inter ob)
  have H (y : Space) (hy : y ∈ G) :
      one T c y = fun z => u * one T a (y-q) z + v * one T b y z := by
    refine extend_time (one_entire T hr c y)
      ((differentiable_const _).mul (one_entire T hr a (y-q)) |>.add
        ((differentiable_const _).mul (one_entire T hr b y))) ?_
    intro t ht
    let x := event y t
    have hc : ContinuousAt (realKernel T c) x :=
      cd x (by simpa [x] using hy.1.1) (by simpa [x] using ht)
    have hb : ContinuousAt (realKernel T b) x :=
      cb x (by simpa [x] using hy.1.2) (by simpa [x] using ht)
    have ha : ContinuousAt (realKernel T a) (x-event q 0) :=
      ca _ (by simpa [x] using (show y-q ∈ A from hy.2)) (by simpa [x] using ht)
    have Hc := spot_limit (realKernel_measurable T hr c) hc
    have Hb := spot_limit (realKernel_measurable T hr b) hb
    have Ha := spot_limit ((realKernel_measurable T hr a).comp
      (measurable_id.sub (measurable_const (a := event q 0))))
      (ha.comp (f := fun z => z - event q 0) (continuousAt_id.sub continuousAt_const))
    have hlim := (Ha.const_mul u).add (Hb.const_mul v)
    have eq : realKernel T c x = u * realKernel T a (x-event q 0) + v * realKernel T b x := by
      apply tendsto_nhds_unique Hc
      refine hlim.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      rw [one_integral T hr c, one_integral T hr b, h]
      rfl
    simpa [realKernel,x] using eq
  have He (t : ℝ) : ∀ y, one T c y t = u * one T a (y-q) t + v * one T b y t := by
    have hc : Continuous (fun y : Space => one T c y t) :=
      (one_smooth T hr c).continuous.comp (continuous_id.prodMk continuous_const)
    have ha : Continuous (fun y : Space => one T a (y-q) t) :=
      (one_smooth T hr a).continuous.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have hb : Continuous (fun y : Space => one T b y t) :=
      (one_smooth T hr b).continuous.comp (continuous_id.prodMk continuous_const)
    have hcl := isClosed_eq hc (((continuous_const (y := u)).mul ha).add ((continuous_const (y := v)).mul hb))
    exact fun y => closure_minimal (s := G)
      (fun p hp => congrFun (H p hp) t) hcl (hd y)
  intro y z
  exact congrFun (extend_real (one_entire T hr c y)
    ((differentiable_const u).mul (one_entire T hr a (y-q)) |>.add
       ((differentiable_const v).mul (one_entire T hr b y))) (fun t => He t y)) z

end
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMProjected

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1.lean#L19-L118 (via LTS Wiki)
lemma continuous_time : Continuous time :=
  PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

lemma continuous_spatial : Continuous spatial :=
  (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)

lemma measurableSet_forwardCone_compl : MeasurableSet (forwardConeᶜ : Set Spacetime) :=
  (isClosed_le continuous_spatial.norm continuous_time).isOpen_compl.measurableSet

lemma measurableSet_energyBand (m : ℕ) :
    MeasurableSet {p : Spacetime | 0 < time p ∧ time p < (m : ℝ) + 1} :=
  ((isOpen_lt continuous_const continuous_time).inter
    (isOpen_lt continuous_time continuous_const)).measurableSet

lemma diagonal_eq_zero_of_proj_eq_zero {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) (state : H.carrier) {s : Set Spacetime}
    (hs : MeasurableSet s) (hproj : E.projection s = 0) :
    E.diagonal state s = 0 := by
  have hreal : (E.diagonal state).real s = 0 := by
    have hid := E.diagonalIdentity hs state
    rw [hproj, zero_apply, inner_zero_right] at hid
    exact Complex.ofReal_eq_zero.mp hid
  have hne : E.diagonal state s ≠ ⊤ := MeasureTheory.measure_ne_top (E.diagonal state) s
  rw [MeasureTheory.Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
  exact hreal.resolve_right hne

lemma compl_zero_subset_cone_union_bands :
    ({0} : Set Spacetime)ᶜ ⊆
      forwardConeᶜ ∪ ⋃ m : ℕ, {p : Spacetime | 0 < time p ∧ time p < (m : ℝ) + 1} := by
  intro p hp
  by_cases hcone : p ∈ forwardCone
  · right
    have htime_pos : 0 < time p := by
      by_contra hle
      push Not at hle
      have hsp_le : ‖spatial p‖ ≤ 0 := le_trans hcone hle
      have hsp_zero : spatial p = 0 := norm_le_zero_iff.mp hsp_le
      have htime_zero : time p = 0 := le_antisymm hle (le_trans (norm_nonneg _) hcone)
      apply hp
      rw [mem_singleton_iff]
      ext a
      refine Fin.lastCases ?_ ?_ a
      · exact htime_zero
      · intro i
        have hi := congrArg (fun v : Space => v i) hsp_zero
        exact hi
    exact mem_iUnion.mpr ⟨Nat.floor (time p), htime_pos, Nat.lt_floor_add_one (time p)⟩
  · left
    exact hcone

lemma diagonal_compl_zero_eq_zero {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) :
    T.energyMomentum.diagonal state ({0}ᶜ) = 0 := by
  refine measure_mono_null compl_zero_subset_cone_union_bands ?_
  refine measure_union_null ?_ ?_
  · exact diagonal_eq_zero_of_proj_eq_zero T.energyMomentum state
      measurableSet_forwardCone_compl hw0.positiveEnergy
  · refine measure_iUnion_null fun m => ?_
    exact diagonal_eq_zero_of_proj_eq_zero T.energyMomentum state
      (measurableSet_energyBand m) (hvan m)

lemma translation_invariant_of_zero_bands {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) (x : Spacetime) :
    T.translations.operator x state = state := by
  have hnull := diagonal_compl_zero_eq_zero T hw0 hvan state
  have hae : ∀ᵐ p ∂(T.energyMomentum.diagonal state), p = 0 := by
    rw [MeasureTheory.ae_iff]
    exact hnull
  have hchar : charFun (T.energyMomentum.diagonal state) x =
      charFun (T.energyMomentum.diagonal state) 0 := by
    rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply]
    refine MeasureTheory.integral_congr_ae (hae.mono fun p hp => ?_)
    simp [hp]
  have hinner : inner ℂ state (T.translations.operator x state) = inner ℂ state state := by
    calc
      inner ℂ state (T.translations.operator x state)
          = charFun (T.energyMomentum.diagonal state) x := (hw0.spectralRepresentation state x).symm
      _ = charFun (T.energyMomentum.diagonal state) 0 := hchar
      _ = inner ℂ state (T.translations.operator 0 state) := hw0.spectralRepresentation state 0
      _ = inner ℂ state state := by rw [T.translations.identity, ContinuousLinearMap.id_apply]
  have hnorm_sq : ‖T.translations.operator x state - state‖ ^ 2 = 0 := by
    have hre : RCLike.re (inner ℂ (T.translations.operator x state) state) = ‖state‖ ^ 2 := by
      rw [inner_re_symm, hinner, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [norm_sub_sq (𝕜 := ℂ), T.translations.unitary x state, hre]
    ring
  have hnorm : ‖T.translations.operator x state - state‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

lemma exists_smul_vacuum {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hw0 : T.W0)
    (hvan : ∀ m : ℕ, T.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) :
    ∃ c : ℂ, c • T.fields.vacuum.1 = state :=
  hw0.uniqueVacuum state (translation_invariant_of_zero_bands T hw0 hvan state)
end YMProjected
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def Collapsed : Prop := ∀ w : T.H.carrier, ∃ c : ℂ, c • T.theory.fields.vacuum.1 = w

abbrev Obs := T.labels.carrier
abbrev Sym := T.theory.poincare.Symmetry

def trans (q : Spacetime) : Obs T ≃ₗ[ℂ] Obs T :=
  T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q)

def ampLin : Obs T →ₗ[ℂ] (YangMills.TestFunction → ℂ) where
  toFun := amp T
  map_add' l m := by
    funext f
    simp [amp]
  map_smul' c l := by
    funext f
    simp [amp]

lemma amp_at (l : Obs T) (f : YangMills.TestFunction) : amp T l f = ampLin T l f := rfl

include hr in
lemma amp_faithful (h0 : Collapsed T) : Injective (ampLin T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro l hl
  by_contra hn
  obtain ⟨f,hf⟩ := hr.faithful l hn
  apply hf
  let Ω := T.theory.fields.vacuum
  let A := T.theory.fields.field l f
  obtain ⟨c,hc⟩ := h0 (A Ω).1
  have he : inner ℂ Ω.1 (A Ω).1 = 0 := congrFun hl f
  have hnorm : ‖Ω.1‖ = 1 := hr.wightman.w1.domain.normalizedVacuum
  have hz : c = 0 := by
    rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] at he
    simpa using he
  have hv : A Ω = 0 := Subtype.ext (by rw [← hc, hz, zero_smul]; rfl)
  apply LinearMap.ext
  intro w
  obtain ⟨a,ha⟩ := h0 w.1
  have hw : w = a • Ω := Subtype.ext ha.symm
  change A w = 0
  rw [hw, map_smul, hv, smul_zero]

include hr in
lemma amp_cov (s : Sym T) (l : Obs T) (f : YangMills.TestFunction) :
    amp T (T.theory.poincare.onLabels s l) (T.theory.poincare.onTests s f) = amp T l f := by
  let U : T.H.carrier →ₗᵢ[ℂ] T.H.carrier :=
    ⟨(T.theory.poincare.onStates s).toLinearMap,T.theory.poincare.unitary s⟩
  let Ω := T.theory.fields.vacuum
  have hv := hr.wightman.w2.vacuumInvariant s
  have he := hr.wightman.w2.fieldCovariance s l f Ω
  have hp : (⟨T.theory.poincare.onStates s Ω.1, hr.wightman.w2.domainInvariant s Ω.2⟩ :
      T.theory.fields.domain) = Ω := Subtype.ext hv
  rw [hp] at he
  have h := U.inner_map_map Ω.1 (T.theory.fields.field l f Ω).1
  change inner ℂ (T.theory.poincare.onStates s T.theory.fields.vacuum.1)
    (T.theory.poincare.onStates s (T.theory.fields.field l f Ω).1) = _ at h
  rw [hv,he] at h
  exact h

lemma translate_test (q : Spacetime) (f : YangMills.TestFunction) (x : Spacetime) :
    T.theory.poincare.onTests (T.theory.poincare.pureTranslation q) f x = f (x-q) := by
  obtain ⟨h₁,h₂⟩ := T.theory.poincare.translationCoordinates q
  rw [T.theory.poincare.pullback,h₁,h₂,inv_one]
  rfl

include hr in
lemma amp_translate (a : T.Tag) (q : Spacetime) (f : YangMills.TestFunction) :
    amp T (trans T q (tagval T a)) f = ∫ x, realKernel T a (x-q) * f x := by
  let f' := T.theory.poincare.onTests (T.theory.poincare.pureTranslation (-q)) f
  have h := amp_cov T hr (T.theory.poincare.pureTranslation q) (tagval T a) f'
  have he : T.theory.poincare.onTests (T.theory.poincare.pureTranslation q) f' = f := by
    ext x
    unfold f'
    rw [translate_test, translate_test, sub_neg_eq_add, sub_add_cancel]
  rw [he, ← one_integral T hr] at h
  rw [← integral_add_left_eq_self (fun x => realKernel T a (x-q) * f x) q]
  change amp T (T.theory.poincare.onLabels (T.theory.poincare.pureTranslation q) (tagval T a)) f = _
  rw [h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  unfold f'
  dsimp only
  rw [translate_test, sub_neg_eq_add, add_sub_cancel_left, add_comm x q]

def rep (h : T.Reconstructed) (l : Obs T) : T.Tag :=
  Classical.choose (h.covers l)

lemma rep_val (l : Obs T) : tagval T (rep T hr l) = l := Classical.choose_spec (hr.covers l)

lemma event_zero : event 0 0 = 0 := by
  simpa only [show time (0:Spacetime) = 0 by rfl, show spatial (0:Spacetime) = 0 by rfl]
    using event_eq 0

include hr in
lemma one_linear (a b c : T.Tag) (u v : ℂ)
    (h : tagval T c = u • tagval T a + v • tagval T b) :
    ∀ y z, one T c y z = u * one T a y z + v * one T b y z := by
  have he := compare_one T hr a b c u v 0 (by
    intro f
    simp only [event_zero,sub_zero,one_integral T hr,amp_at,h,map_add,map_smul,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul])
  simpa only [sub_zero] using he

def kernel : Obs T →ₗ[ℂ] (Space → ℂ → ℂ) where
  toFun := fun l => one T (rep T hr l)
  map_add' l m := by
    funext y z
    have e := one_linear T hr (rep T hr l) (rep T hr m) (rep T hr (l+m)) 1 1
      (by simp [rep_val]) y z
    simp only [one_mul] at e; exact e
  map_smul' c l := by
    funext y z
    have e := one_linear T hr (rep T hr l) (rep T hr l) (rep T hr (c • l)) c 0
      (by simp [rep_val]) y z
    simp only [zero_mul,add_zero] at e; exact e

lemma kernel_tag (a : T.Tag) : kernel T hr (tagval T a) = one T a := by
  funext y z
  have e := one_linear T hr a a (rep T hr (tagval T a)) 1 0 (by simp [rep_val]) y z
  simp only [one_mul,zero_mul,add_zero] at e; exact e

def eu (l : Obs T) : Space × ℝ → ℂ := fun p => kernel T hr l p.1 p.2
def euMap : Obs T →ₗ[ℂ] (Space × ℝ → ℂ) where
  toFun := eu T hr
  map_add' l m := by funext p; simp [eu]
  map_smul' c l := by funext p; simp [eu]

lemma eu_tag (a : T.Tag) : euMap T hr (tagval T a) = euclidean T a := by
  funext p
  change kernel T hr (tagval T a) p.1 p.2 = _
  rw [kernel_tag]
  rfl

lemma eu_cont (l : Obs T) : Continuous (euMap T hr l) := (one_smooth T hr (rep T hr l)).continuous

lemma kernel_shift (l : Obs T) (q y : Space) (z : ℂ) :
    kernel T hr (trans T (event q 0) l) y z = kernel T hr l (y-q) z := by
  have h := compare_one T hr (rep T hr l) (rep T hr l)
    (rep T hr (trans T (event q 0) l)) 1 0 q (by
      intro f
      rw [rep_val, one_mul,zero_mul,add_zero]
      simpa only [rep_val] using amp_translate T hr (rep T hr l) (event q 0) f) y z
  simp only [one_mul,zero_mul,add_zero] at h; exact h

lemma eu_inj (h0 : Collapsed T) : Injective (euMap T hr) := by
  intro l m he
  have h : ∀ y, one T (rep T hr l) y = one T (rep T hr m) y :=
    fun y => extend_real (one_entire T hr _ _) (one_entire T hr _ _) fun t => congrFun he (y,t)
  apply amp_faithful T hr h0
  funext f
  have h' : (∫ x, realKernel T (rep T hr l) x * f x) =
      ∫ x, realKernel T (rep T hr m) x * f x := by simp only [realKernel,h]
  rw [one_integral T hr, one_integral T hr,rep_val,rep_val] at h'
  exact h'

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

/-- The parameter set of a continuous map into the covered space always contains
a nonempty open patch whose image lies in a single finite grade. -/
lemma grade_patch {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)
    {X Y : Type} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    (M : Obs T →ₗ[ℂ] (Y → ℂ)) (hm : Injective M) (f : X → Obs T)
    (hf : Continuous (M ∘ f)) :
    ∃ (d : ℕ) (U : Set X), IsOpen U ∧ U.Nonempty ∧
      ∀ x ∈ U, f x ∈ LinearMap.range (T.toLabel d) := by
  let V := fun d => LinearMap.range (M.comp (T.toLabel d))
  let S := fun d => (M ∘ f) ⁻¹' (V d : Set (Y → ℂ))
  have hs : ∀ d, IsClosed (S d) := fun d => (V d).closed_of_finiteDimensional.preimage hf
  have hc : ⋃ d, S d = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨d,a⟩,ha⟩ := hr.covers (f x)
    exact mem_iUnion.mpr ⟨d,a,congrArg M ha⟩
  obtain ⟨x,hx⟩ := (dense_iUnion_interior_of_closed hs hc).nonempty
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  refine ⟨d,interior (S d),isOpen_interior,⟨x,hd⟩,fun p hp => ?_⟩
  obtain ⟨a,ha⟩ := (show p ∈ S d from interior_subset hp)
  exact ⟨a,hm ha⟩

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def realMap : Obs T →ₗ[ℂ] (Spacetime → ℂ) where
  toFun := fun l x => kernel T hr l (spatial x) (-(time x:ℂ)*Complex.I)
  map_add' l m := by funext x; simp
  map_smul' c l := by funext x; simp

lemma real_tag (a : T.Tag) : realMap T hr (tagval T a) = realKernel T a := by
  funext x
  change kernel T hr (tagval T a) _ _ = _
  rw [kernel_tag]
  rfl

lemma real_integral (l : Obs T) (f : YangMills.TestFunction) :
    (∫ x, realMap T hr l x * f x) = amp T l f := by
  have h := one_integral T hr (rep T hr l) f
  rw [rep_val] at h
  exact h

lemma real_inj (h0 : Collapsed T) : Injective (realMap T hr) := by
  intro l m he
  apply amp_faithful T hr h0
  funext f
  change amp T l f = amp T m f
  rw [← real_integral T hr, ← real_integral T hr, he]

lemma real_spatial (l : Obs T) (q : Space) (x : Spacetime) :
    realMap T hr (trans T (event q 0) l) x = realMap T hr l (x-event q 0) := by
  change kernel T hr (trans T (event q 0) l) (spatial x) (-(time x:ℂ)*Complex.I) =
    kernel T hr l (spatial (x-event q 0)) (-(time (x-event q 0):ℂ)*Complex.I)
  rw [kernel_shift, spatial_sub, event_spatial, time_sub, event_time, sub_zero]

/-- Joint continuity is simultaneous for every tag in one grade on the same
dense set of spatial coordinates throughout any given bounded time window. -/
lemma grade_good (d : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ G : Set Space, Dense G ∧ ∀ x : Spacetime, spatial x ∈ G → |time x| < R →
      ∀ l ∈ LinearMap.range (T.toLabel d), ContinuousAt (realMap T hr l) x := by
  let b := Module.finBasis ℂ (T.Field d)
  let a := fun i => (⟨d,b i⟩ : T.Tag)
  choose G ho hd hc using fun i => real_patches T hr (a i) hR
  refine ⟨⋂ i, G i, dense_iInter_of_isOpen ho hd, ?_⟩
  rintro x hx ht _ ⟨l,rfl⟩
  have he : realMap T hr (T.toLabel d l) =
      fun y => ∑ i, b.repr l i * realKernel T (a i) y := by
    conv_lhs => rw [← b.sum_repr l]
    simp only [map_sum,map_smul]
    funext y
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (b.repr l i) * realMap T hr (tagval T (a i)) y = _
    rw [real_tag]
  rw [he]
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
  exact hc i x (mem_iInter.mp hx i) ht

/-- Spatial translation covariance upgrades the dense open patches to global
continuity. The countable grade cover is used only through the Baire theorem. -/
theorem real_cont (h0 : Collapsed T) (l : Obs T) : Continuous (realMap T hr l) := by
  have hf : Continuous (fun q : Space => euMap T hr (trans T (event q 0) l)) := by
    refine continuous_pi fun p => ?_
    have he : (fun q : Space => euMap T hr (trans T (event q 0) l) p) =
        fun q => euMap T hr l (p.1-q,p.2) :=
      funext fun q => kernel_shift T hr l q p.1 p.2
    rw [he]
    exact (eu_cont T hr l).comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  obtain ⟨d,U,ho,hn,hu⟩ := grade_patch T hr _ (eu_inj T hr h0)
    (fun q => trans T (event q 0) l) hf
  refine continuous_iff_continuousAt.mpr fun x => ?_
  obtain ⟨G,hd,hg⟩ := grade_good T hr d (show 0 < |time x|+1 by positivity)
  have he := hd.preimage (Homeomorph.addLeft (spatial x)).isOpenMap
  obtain ⟨q,hq,hU⟩ := he.exists_mem_open ho hn
  have hc := hg (x + event q 0) (by simpa using (show spatial x + q ∈ G from hq))
    (by simp) _ (hu q hU)
  have H := hc.comp (f := fun z => z + event q 0) (continuousAt_id.add continuousAt_const)
  have hfun : (realMap T hr (trans T (event q 0) l)) ∘ (fun z => z + event q 0) =
      realMap T hr l := by
    funext z
    rw [Function.comp_apply, real_spatial, add_sub_cancel_right]
  rwa [hfun] at H

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def move (q : Spacetime) : Module.End ℂ (Obs T) := (trans T q).toLinearMap

include hr

lemma move_add (x y : Spacetime) (w : Obs T) :
    move T (x+y) w = move T x (move T y w) := by
  unfold move trans
  rw [T.theory.poincare.translationAdd]
  exact hr.wightman.w2.labelComposition _ _ _

lemma move_zero (w : Obs T) : move T 0 w = w := by
  unfold move trans
  rw [T.theory.poincare.translationZero]
  exact hr.wightman.w2.labelIdentity _

lemma move_comm (x y : Spacetime) : Commute (move T x) (move T y) := by
  apply LinearMap.ext
  intro l
  change move T x (move T y l) = move T y (move T x l)
  rw [← move_add T hr, ← move_add T hr, add_comm x y]

lemma real_shift (h0 : Collapsed T) (l : Obs T) (q x : Spacetime) :
    realMap T hr (move T q l) x = realMap T hr l (x-q) := by
  have h1 := (real_cont T hr h0 (move T q l))
  have h2 : Continuous (fun z => realMap T hr l (z-q)) :=
    (real_cont T hr h0 l).comp (continuous_id.sub continuous_const)
  apply tendsto_nhds_unique (spot_limit (x := x) h1.measurable h1.continuousAt)
  refine (spot_limit (x := x) h2.measurable h2.continuousAt).congr'
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [real_integral]
  have he := amp_translate T hr (rep T hr l) q (spot x n)
  rw [rep_val] at he
  exact he.symm

omit hr in
def path (v : Spacetime) (t : ℝ) : Module.End ℂ (Obs T) := move T (t • v)

omit hr in
def orbit (v : Spacetime) (l : Obs T) : Submodule ℂ (Obs T) :=
  Submodule.span ℂ (range fun t => path T v t l)

lemma path_add (v : Spacetime) (t s : ℝ) (l : Obs T) :
    path T v (t+s) l = path T v t (path T v s l) := by
  unfold path
  rw [add_smul, move_add T hr]

lemma path_zero (v : Spacetime) (l : Obs T) : path T v 0 l = l := by
  rw [path, zero_smul, move_zero T hr]

lemma orbit_mem (v : Spacetime) (l : Obs T) : l ∈ orbit T v l :=
  Submodule.subset_span ⟨0,path_zero T hr v l⟩

lemma orbit_map (v : Spacetime) (l : Obs T) (t : ℝ) :
    ∀ x ∈ orbit T v l, path T v t x ∈ orbit T v l := by
  change orbit T v l ≤ (orbit T v l).comap (path T v t)
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact Submodule.subset_span (s := range fun t => path T v t l) ⟨t+r,path_add T hr v t r l⟩

/-- Countable dimensionality and continuity of scalar evaluations imply that
a whole line of translates has finite linear span. -/
theorem orbit_finite (h0 : Collapsed T) (v : Spacetime) (l : Obs T) :
    FiniteDimensional ℂ (orbit T v l) := by
  let f := fun t => path T v t l
  have hf : Continuous (realMap T hr ∘ f) := by
    refine continuous_pi fun x => ?_
    have he : (fun t => (realMap T hr ∘ f) t x) =
        fun t : ℝ => realMap T hr l (x-t • v) :=
      funext fun _ => real_shift T hr h0 l _ x
    rw [he]
    exact (real_cont T hr h0 l).comp (continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨d,U,ho,hn,hu⟩ := grade_patch T hr _ (real_inj T hr h0) f hf
  let V := Submodule.span ℂ (f '' U)
  have hle : V ≤ LinearMap.range (T.toLabel d) :=
    Submodule.span_le.mpr (by rintro _ ⟨t,ht,rfl⟩; exact hu t ht)
  let _ : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hle
  have hfg : V.FG := Module.Finite.iff_fg.mp inferInstance
  obtain ⟨s,hs,hsV⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (f '' U)).mp hfg
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ s, path T v r x ∈ V := by
    refine (s.eventually_all).mpr fun x hx => ?_
    obtain ⟨t,ht,rfl⟩ := hs hx
    have H : Tendsto (fun r : ℝ => r+t) (𝓝 0) (𝓝 t) := by
      simpa using (show Continuous (fun r : ℝ => r+t) by fun_prop).tendsto 0
    filter_upwards [H.eventually (ho.mem_nhds ht)] with r hr'
    exact Submodule.subset_span (s := f '' U) ⟨r+t,hr',path_add T hr v r t l⟩
  have hstable (r : ℝ) : ∀ x ∈ V, path T v r x ∈ V := by
    have ht : Tendsto (fun n : ℕ => r/(n+1:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
    obtain ⟨n,hn⟩ := (ht.eventually hnear).exists
    let δ := r/((n:ℝ)+1)
    have hstep : V ≤ V.comap (path T v δ) := by
      change Submodule.span ℂ (f '' U) ≤ _
      rw [hsV]
      exact Submodule.span_le.mpr fun x hx => hn x hx
    intro x hx
    have hiter (m : ℕ) : path T v ((m:ℝ)*δ) x ∈ V := by
      induction m with
      | zero => simpa [path_zero T hr] using hx
      | succ m ih =>
        rw [Nat.cast_succ, add_mul,one_mul, add_comm, path_add T hr]
        exact hstep ih
    have hδ : ((n+1:ℕ):ℝ)*δ = r := by
      unfold δ; rw [Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]
    simpa only [hδ] using hiter (n+1)
  apply Submodule.finiteDimensional_of_le (S₂ := V)
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,hu'⟩ := hn
  have h1 := hstable (t-u) (f u) (Submodule.subset_span (mem_image_of_mem f hu'))
  rw [show f u = path T v u l from rfl, ← path_add T hr, sub_add_cancel] at h1
  exact h1

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness
open Module Submodule
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2e08b2049145178378d55760d403c94217220c70/proofs/mo-457815.lean#L1541-L1598 (via LTS Wiki)
lemma exists_common_eigenvector {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] {ι : Type*} (A : ι → Module.End ℂ E)
    (hcomm : ∀ i j, A i ∘ₗ A j = A j ∘ₗ A i) :
    ∀ (n : ℕ) (S : Submodule ℂ E),
      0 < Module.finrank ℂ S → Module.finrank ℂ S ≤ n →
      (∀ i (u : E), u ∈ S → A i u ∈ S) →
      ∃ v : E, v ∈ S ∧ v ≠ 0 ∧ ∃ χ : ι → ℂ, ∀ i, A i v = χ i • v := by
  intro n
  induction n with
  | zero =>
    intro S hpos hle _
    omega
  | succ n ih =>
    intro S hpos hle hinv
    by_cases hscal : ∀ i : ι, ∃ c : ℂ, ∀ u ∈ S, A i u = c • u
    · have hne : S ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨v, hvS, hv0, fun i => (hscal i).choose, fun i => (hscal i).choose_spec v hvS⟩
    · push Not at hscal
      obtain ⟨i₀, hi₀⟩ := hscal
      have : Nontrivial S := Module.nontrivial_of_finrank_pos hpos
      set A₀ : Module.End ℂ S := (A i₀).restrict (fun u hu => hinv i₀ u hu)
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue A₀
      have hne_eig : Module.End.eigenspace A₀ c₀ ≠ ⊥ := hc₀
      obtain ⟨⟨u₀, hu₀S⟩, hu₀eig, hu₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_eig
      set S' : Submodule ℂ E :=
        { carrier := {u : E | u ∈ S ∧ A i₀ u = c₀ • u}
          zero_mem' := ⟨S.zero_mem, by simp⟩
          add_mem' := fun ⟨haS, ha⟩ ⟨hbS, hb⟩ => ⟨S.add_mem haS hbS, by simp [ha, hb]⟩
          smul_mem' := fun c _ ⟨haS, ha⟩ =>
            ⟨S.smul_mem c haS, by rw [map_smul, ha, smul_comm]⟩ }
      have hS'le : S' ≤ S := fun _ hu => hu.1
      have hS'lt : S' < S := by
        refine lt_of_le_of_ne hS'le fun heq => ?_
        obtain ⟨u, huS, huNe⟩ := hi₀ c₀
        have huS' : u ∈ S' := heq.symm ▸ huS
        exact huNe huS'.2
      have hfin_lt : Module.finrank ℂ S' < Module.finrank ℂ S :=
        Submodule.finrank_lt_finrank_of_lt hS'lt
      have hS'pos : 0 < Module.finrank ℂ S' := by
        have hmem : u₀ ∈ S' := by
          refine ⟨hu₀S, ?_⟩
          have h1 : A₀ ⟨u₀, hu₀S⟩ = c₀ • ⟨u₀, hu₀S⟩ :=
            Module.End.mem_eigenspace_iff.mp hu₀eig
          exact congrArg Subtype.val h1
        have hu₀0 : u₀ ≠ 0 := fun h => hu₀ne (Subtype.ext h)
        have hne : S' ≠ ⊥ := fun hbot => hu₀0 (by rw [hbot, Submodule.mem_bot] at hmem; exact hmem)
        have : Nontrivial S' := ⟨⟨⟨u₀, hmem⟩, 0, fun h => hu₀0 (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      have hS'inv : ∀ i (u : E), u ∈ S' → A i u ∈ S' := by
        intro i u ⟨huS, huEq⟩
        refine ⟨hinv i u huS, ?_⟩
        have hc := LinearMap.congr_fun (hcomm i₀ i) u
        simp only [LinearMap.comp_apply] at hc
        rw [hc, huEq, map_smul]
      obtain ⟨v, hvS', hv0, χ, hχ⟩ := ih S' hS'pos (by omega) hS'inv
      exact ⟨v, hS'le hvS', hv0, χ, hχ⟩
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma sole_eigenvalue {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (A : Module.End ℂ E) (h : ∀ z, A.HasEigenvalue z → z = 1) (w : E) :
    ((A-1)^Module.finrank ℂ E) w = 0 := by
  have he : ⊤ ≤ A.maxGenEigenspace 1 := by
    conv_lhs => rw [← A.iSup_maxGenEigenspace_eq_top]
    refine iSup_le fun z => ?_
    by_cases hz : A.maxGenEigenspace z = ⊥
    · rw [hz]; exact bot_le
    · rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hz
      have hh := h z (Module.End.hasEigenvalue_of_hasGenEigenvalue
        (Module.End.hasGenEigenvalue_iff.mpr hz))
      rw [hh]
  rw [A.maxGenEigenspace_eq_genEigenspace_finrank,Module.End.genEigenspace_nat,one_smul] at he
  exact he (Submodule.mem_top : w ∈ (⊤ : Submodule ℂ E))

def Scalable (v : Spacetime) : Prop :=
  ∀ s : ℝ, 0 < s → ∃ b : ProperLorentz, b.val.val v = s • v

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

/- For each fixed label endomorphism there are only countably many eigenvalues,
even though there is no a priori Hilbert norm on the label space. -/
include hr in
lemma countable_spec (A : Module.End ℂ (Obs T)) : {z | A.HasEigenvalue z}.Countable := by
  let S := {z | A.HasEigenvalue z}
  choose v hv using fun z : S => Module.End.HasEigenvalue.exists_hasEigenvector z.property
  have hi := A.eigenvectors_linearIndependent S v hv
  let D := fun d => {z : S | v z ∈ LinearMap.range (T.toLabel d)}
  have hd (d) : (D d).Finite := by
    let V := LinearMap.range (T.toLabel d)
    let w : D d → V := fun i => ⟨v i.1,i.2⟩
    have hw : LinearIndependent ℂ w :=
      LinearIndependent.of_comp V.subtype (hi.comp (fun i : D d => i.1) Subtype.val_injective)
    exact finite_coe_iff.mp hw.finite
  have hall : (univ : Set S) ⊆ ⋃ d, D d := by
    intro z _
    obtain ⟨⟨d,a⟩,ha⟩ := hr.covers (v z)
    exact mem_iUnion.mpr ⟨d,a,ha⟩
  have hcnt := (countable_iUnion (fun d => (hd d).countable)).mono hall
  exact countable_coe_iff.mp (countable_univ_iff.mp hcnt)

def lorentz (b : ProperLorentz) : Sym T := T.theory.poincare.coordinates.symm (b,0)

lemma intertwine (b : ProperLorentz) (x : Spacetime) :
    lorentz T b * T.theory.poincare.pureTranslation x =
      T.theory.poincare.pureTranslation (b.val.val x) * lorentz T b := by
  let P := T.theory.poincare
  have hp (q : Spacetime) := P.translationCoordinates q
  have hb : P.coordinates (lorentz T b) = (b,0) := P.coordinates.apply_symm_apply _
  apply P.coordinates.injective
  apply Prod.ext
  · apply Subtype.ext
    rw [(P.productCoordinates _ _).1, (P.productCoordinates _ _).1,
      (hp x).1,(hp (b.val.val x)).1, mul_one,one_mul]
  · rw [(P.productCoordinates _ _).2, (P.productCoordinates _ _).2,
      (hp x).2,(hp (b.val.val x)).2, (hp (b.val.val x)).1,hb]
    simp

include hr

lemma move_lorentz (b : ProperLorentz) (q : Spacetime) (l : Obs T) :
    T.theory.poincare.onLabels (lorentz T b) (move T q l) =
      move T (b.val.val q) (T.theory.poincare.onLabels (lorentz T b) l) := by
  let P := T.theory.poincare
  change P.onLabels _ (P.onLabels (P.pureTranslation q) l) =
    P.onLabels (P.pureTranslation _) (P.onLabels _ l)
  rw [← hr.wightman.w2.labelComposition, ← hr.wightman.w2.labelComposition,intertwine]

lemma trivial_character (h0 : Collapsed T) (v : Spacetime) (hv : Scalable v)
    (l : Obs T) (hl : l ≠ 0) (χ : ℝ → ℂ)
    (he : ∀ t, path T v t l = χ t • l) (t : ℝ) : χ t = 1 := by
  have hn : realMap T hr l ≠ 0 := (map_ne_zero_iff _ (real_inj T hr h0)).mpr hl
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  change realMap T hr l x ≠ 0 at hx
  have hχ : Continuous χ := by
    have hf : χ = fun r => realMap T hr l (x-r • v) / realMap T hr l x := by
      funext r
      rw [← real_shift T hr h0, ← show path T v r = move T (r • v) from rfl, he r,
        map_smul, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hx]
    rw [hf]
    exact ((real_cont T hr h0 l).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).div_const _
  have hχ0 : χ 0 = 1 := by
    have h := he 0
    rw [path_zero T hr] at h
    exact (smul_left_injective ℂ hl) (h.symm.trans (one_smul ℂ l).symm)
  have hc : χ '' Ici 0 ⊆ insert 1 {z | (move T v).HasEigenvalue z} := by
    rintro _ ⟨s,hs,rfl⟩
    rcases (show 0 ≤ s from hs).eq_or_lt with rfl|hs'
    · exact mem_insert_iff.mpr (Or.inl hχ0)
    obtain ⟨b,hb⟩ := hv s hs'
    let R := T.theory.poincare.onLabels (lorentz T b)
    have hne : R.symm l ≠ 0 := (map_ne_zero_iff _ R.symm.injective).mpr hl
    right
    apply Module.End.hasEigenvalue_iff.mpr
    intro hz
    have hm : R.symm l ∈ (move T v).eigenspace (χ s) := by
      rw [Module.End.mem_eigenspace_iff]
      apply R.injective
      have h := move_lorentz T hr b v (R.symm l)
      rw [hb] at h
      change R (move T v (R.symm l)) = path T v s (R (R.symm l)) at h
      rw [h, R.apply_symm_apply, he, map_smul, R.apply_symm_apply]
    rw [hz] at hm
    exact hne hm
  have hconst := ((countable_spec T hr (move T v)).insert 1).isTotallyDisconnected
    _ hc (isPreconnected_Ici.image χ hχ.continuousOn)
  have hp (r : ℝ) (hr' : 0 ≤ r) : χ r = 1 :=
    (hconst (mem_image_of_mem χ (show r ∈ Ici 0 from hr'))
      (mem_image_of_mem χ (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl))).trans hχ0
  rcases le_total 0 t with hp' | hn'
  · exact hp t hp'
  · have h := path_add T hr v t (-t) l
    rw [add_neg_cancel,path_zero T hr,he (-t),hp (-t) (neg_nonneg.mpr hn'),one_smul,he] at h
    exact (smul_left_injective ℂ hl) (h.symm.trans (one_smul ℂ l).symm)

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]

lemma higher_zero {A : Module.End ℂ E} {x : E} {n m : ℕ} (h : (A^n) x = 0)
    (hn : n ≤ m) : (A^m) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,pow_add,Module.End.mul_apply,h,map_zero]

lemma compose_unipotent {A B : Module.End ℂ E} {m n : ℕ} (h : Commute A B)
    {x : E} (hA : ((A-1)^m) x = 0) (hB : ((B-1)^n) x = 0) :
    ((A*B-1)^(m+n)) x = 0 := by
  let X := A-1
  let Y := A*(B-1)
  have hc : Commute A (B-1) := h.sub_right (Commute.one_right _)
  have hxy : Commute X Y := ((Commute.refl A).mul_right hc).sub_left (Commute.one_left _)
  have hsum : A*B-1 = X+Y := by unfold X Y; rw [mul_sub,mul_one]; abel
  rw [hsum,hxy.add_pow,LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← nsmul_eq_mul',LinearMap.smul_apply]
  suffices (X^j * Y^(m+n-j)) x = 0 by rw [this,smul_zero]
  by_cases hj : m ≤ j
  · rw [((hxy.pow_left j).pow_right _).eq,Module.End.mul_apply]
    have hx : (X^j) x = 0 := higher_zero hA hj
    rw [hx,map_zero]
  · unfold Y
    rw [hc.mul_pow,Module.End.mul_apply,Module.End.mul_apply,higher_zero hB (by omega),
      map_zero,map_zero]

end

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr

lemma move_sum {x y : Spacetime} {l : Obs T} {m n : ℕ}
    (hx : ((move T x-1)^m) l = 0) (hy : ((move T y-1)^n) l = 0) :
    ((move T (x+y)-1)^(m+n)) l = 0 := by
  have he : move T (x+y) = move T x * move T y :=
    LinearMap.ext (fun w => move_add T hr x y w)
  rw [he]
  exact compose_unipotent (move_comm T hr x y) hx hy

lemma null_unipotent (h0 : Collapsed T) (v : Spacetime) (hv : Scalable v) (l : Obs T) :
    ∃ k : ℕ, ∀ t : ℝ, ((path T v t - 1)^k) l = 0 := by
  let V := orbit T v l
  let _ : FiniteDimensional ℂ V := orbit_finite T hr h0 v l
  let A : ℝ → Module.End ℂ V := fun t => (path T v t).restrict (orbit_map T hr v l t)
  have hc (r s : ℝ) : A r ∘ₗ A s = A s ∘ₗ A r := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    change path T v r (path T v s x.val) = path T v s (path T v r x.val)
    rw [← path_add T hr, ← path_add T hr,add_comm]
  refine ⟨Module.finrank ℂ V,fun t => ?_⟩
  have hall (z : ℂ) (hz : (A t).HasEigenvalue z) : z = 1 := by
    let W := (A t).eigenspace z
    have hne : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hz
    let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hne
    have hi (s : ℝ) (x : V) (hx : x ∈ W) : A s x ∈ W := by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hh := LinearMap.congr_fun (hc t s) x
      simp only [LinearMap.comp_apply] at hh
      rw [hh,hx,map_smul]
    obtain ⟨x,hx,hx',χ,hχ⟩ := exists_common_eigenvector A hc
      (Module.finrank ℂ W) W Module.finrank_pos le_rfl hi
    have hx0 : (x.val : Obs T) ≠ 0 := fun he => hx' (Subtype.ext he)
    have h1 := trivial_character T hr h0 v hv x.val hx0 χ
      (fun r => congrArg Subtype.val (hχ r)) t
    have h2 := (Module.End.mem_eigenspace_iff.mp hx).symm.trans (hχ t)
    exact (smul_left_injective ℂ hx' h2).trans h1
  let w : V := ⟨l, orbit_mem T hr v l⟩
  have hb (k : ℕ) : (((A t-1)^k) w).val = ((path T v t-1)^k) l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply]
      change (path T v t-1) (((A t-1)^k) w).val = _
      rw [ih]
  rw [← hb,sole_eigenvalue (A t) hall w]
  rfl

lemma move_conjugate (b : ProperLorentz) (x : Spacetime) (l : Obs T) (k : ℕ) :
    T.theory.poincare.onLabels (lorentz T b) (((move T x-1)^k) l) =
      ((move T (b.val.val x)-1)^k) (T.theory.poincare.onLabels (lorentz T b) l) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,LinearMap.sub_apply,
      LinearMap.sub_apply,Module.End.one_apply,Module.End.one_apply,map_sub,move_lorentz T hr,ih]

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma as_lorentz (M : Matrix Axis Axis ℝ) (hd : M.det = 1)
    (hq : ∀ x : Spacetime, minkowskiSquare ((Matrix.toLpLin 2 2 M) x) = minkowskiSquare x)
    (ht : ∀ x : Spacetime, 0 ≤ minkowskiSquare x →
      (0 ≤ time ((Matrix.toLpLin 2 2 M) x) ↔ 0 ≤ time x)) :
    ∃ b : ProperLorentz, ∀ x, b.val.val x = (Matrix.toLpLin 2 2 M) x := by
  have he : LinearMap.det (Matrix.toLpLin 2 2 M) = 1 := by
    rw [Matrix.toLpLin_eq_toLin,LinearMap.det_toLin,hd]
  let e := ((Matrix.toLpLin 2 2 M).equivOfDetNeZero (by rw [he]; norm_num)).toContinuousLinearEquiv
  let L := (ContinuousLinearEquiv.unitsEquiv ℝ Spacetime).symm e
  have hf (x : Spacetime) : x ∈ forwardCone ↔ 0 ≤ minkowskiSquare x ∧ 0 ≤ time x := by
    change ‖spatial x‖ ≤ time x ↔ 0 ≤ time x ^ 2 - ‖spatial x‖ ^ 2 ∧ _
    constructor
    · intro h
      exact ⟨sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2),(norm_nonneg _).trans h⟩
    · rintro ⟨h,h'⟩; nlinarith
  refine ⟨⟨L,he,hq,fun x => ?_⟩,fun _ => rfl⟩
  change (Matrix.toLpLin 2 2 M) x ∈ forwardCone ↔ _
  rw [hf,hf,hq]
  exact and_congr_right (ht x)

lemma msq (x : Spacetime) : minkowskiSquare x =
    x 3 ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [minkowskiSquare,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  rfl

def boostMatrix (a b : ℝ) : Matrix Axis Axis ℝ :=
  !![a,0,0,b; 0,1,0,0; 0,0,1,0; b,0,0,a]

def cycleMatrix : Matrix Axis Axis ℝ :=
  !![0,0,1,0; 1,0,0,0; 0,1,0,0; 0,0,0,1]

lemma boost_det (a b : ℝ) : (boostMatrix a b).det = a^2-b^2 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [boostMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring_nf
  change a^2-b*1*b = a^2-b^2
  ring

lemma cycle_det : cycleMatrix.det = 1 := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  norm_num [cycleMatrix, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
    Fin.lt_def, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  exact Or.inl rfl

lemma boost_action (a b : ℝ) (x : Spacetime) :
    (Matrix.toLpLin 2 2 (boostMatrix a b)) x =
      WithLp.toLp 2 ![a*x 0 + b*x 3, x 1, x 2, b*x 0 + a*x 3] := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four,
    boostMatrix]

lemma boost (a b : ℝ) (h : a^2-b^2 = 1) (hm : 0 < a-b) (hp : 0 < a+b) :
    ∃ B : ProperLorentz, ∀ x : Spacetime, B.val.val x =
      WithLp.toLp 2 ![a*x 0 + b*x 3, x 1, x 2, b*x 0 + a*x 3] := by
  suffices hh : ∃ B : ProperLorentz, ∀ x : Spacetime,
      B.val.val x = (Matrix.toLpLin 2 2 (boostMatrix a b)) x by
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,fun x => (hB x).trans (boost_action a b x)⟩
  refine as_lorentz _ ((boost_det _ _).trans h) ?_ ?_
  · intro x
    rw [msq,msq,boost_action]
    change (b*x 0 + a*x 3)^2 - ((a*x 0 + b*x 3)^2 + (x 1)^2 + (x 2)^2) = _
    linear_combination (x 3 ^ 2 - x 0 ^ 2) * h
  · intro x hx
    rw [msq] at hx
    rw [boost_action]
    change 0 ≤ b*x 0+a*x 3 ↔ 0 ≤ x 3
    have hh : x 0 ^ 2 ≤ x 3 ^ 2 := by nlinarith [sq_nonneg (x 1),sq_nonneg (x 2)]
    constructor
    · intro ht
      by_contra! hneg
      have h1 : x 3 - x 0 ≤ 0 := by nlinarith
      have h2 : x 3 + x 0 ≤ 0 := by nlinarith
      rcases h1.eq_or_lt with he|hl
      · nlinarith [mul_neg_of_pos_of_neg hp (show x 3+x 0 < 0 by linarith)]
      · nlinarith [mul_neg_of_pos_of_neg hm hl, mul_nonpos_of_nonneg_of_nonpos hp.le h2]
    · intro ht
      have h1 : 0 ≤ x 3 - x 0 := by nlinarith
      have h2 : 0 ≤ x 3 + x 0 := by nlinarith
      nlinarith [mul_nonneg hm.le h1,mul_nonneg hp.le h2]

lemma cycle_action (x : Spacetime) : (Matrix.toLpLin 2 2 cycleMatrix) x =
    WithLp.toLp 2 ![x 2,x 0,x 1,x 3] := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_four,
    cycleMatrix]

def axis (i : Axis) : Spacetime := EuclideanSpace.single i 1

lemma cycle_axes : ∃ B : ProperLorentz, B.val.val (axis 0) = axis 1 ∧
    B.val.val (axis 1) = axis 2 := by
  have hm (x : Spacetime) : minkowskiSquare ((Matrix.toLpLin 2 2 cycleMatrix) x) = minkowskiSquare x := by
    rw [msq,msq,cycle_action]
    change x 3 ^ 2 - (x 2 ^ 2 + x 0 ^ 2 + x 1 ^ 2) = _
    ring
  obtain ⟨B,hB⟩ := as_lorentz _ cycle_det hm (by intro x _; rw [cycle_action]; rfl)
  refine ⟨B,?_ ,?_⟩ <;> rw [hB,cycle_action] <;> ext i <;> fin_cases i <;>
    norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff]

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

def plusRay : Spacetime := WithLp.toLp 2 ![(1:ℝ),0,0,1]
def minusRay : Spacetime := WithLp.toLp 2 ![(-1:ℝ),0,0,1]

lemma boost_exists (s : ℝ) (hs : 0 < s) :
    ∃ B : ProperLorentz, B.val.val plusRay = s • plusRay ∧
                       B.val.val minusRay = s⁻¹ • minusRay := by
  let a := (s + s⁻¹)/2
  let b := (s - s⁻¹)/2
  have h : a^2-b^2=1 := by unfold a b; field_simp; ring
  have hm : a-b = s⁻¹ := by unfold a b;ring
  have hp : a+b = s := by unfold a b;ring
  obtain ⟨B,hB⟩ := boost a b h (hm.symm ▸ inv_pos.mpr hs) (hp.symm ▸ hs)
  refine ⟨B,?_,?_⟩ <;> rw [hB] <;> ext i <;> fin_cases i
  · change a*1+b*1 = s*1;linarith
  · change (0:ℝ)=s*0;ring
  · change (0:ℝ)=s*0;ring
  · change b*1+a*1 = s*1;linarith
  · change a*(-1)+b*1 = s⁻¹*(-1);linarith
  · change (0:ℝ)=s⁻¹*0;ring
  · change (0:ℝ)=s⁻¹*0;ring
  · change b*(-1)+a*1 = s⁻¹*1;linarith

lemma scale_plus : Scalable plusRay := by
  intro s hs
  obtain ⟨b,hb,_⟩ := boost_exists s hs
  exact ⟨b,hb⟩

lemma scale_minus : Scalable minusRay := by
  intro s hs
  obtain ⟨b,_,hb⟩ := boost_exists s⁻¹ (inv_pos.mpr hs)
  exact ⟨b,by rwa [inv_inv] at hb⟩

lemma ray_diff : plusRay - minusRay = (2:ℝ) • axis 0 := by
  ext i;fin_cases i <;> norm_num [plusRay,minusRay,axis,EuclideanSpace.single,
    PiLp.single_apply,Fin.ext_iff]

lemma ray_sum : plusRay + minusRay = (2:ℝ) • axis 3 := by
  ext i;fin_cases i <;> norm_num [plusRay,minusRay,axis,EuclideanSpace.single,
    PiLp.single_apply,Fin.ext_iff]

lemma boosted_axis : ∃ B : ProperLorentz, B.val.val (axis 0) =
    (5/4:ℝ) • axis 0 + (3/4:ℝ) • axis 3 := by
  obtain ⟨B,hB⟩ := boost (5/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨B,?_⟩
  rw [hB]
  ext i;fin_cases i <;> norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff]

lemma axis_time : time (axis 0) = 0 := by
  norm_num [axis,EuclideanSpace.single,PiLp.single_apply,Fin.ext_iff,time,timeAxis]

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

include hr in
theorem spatial_unipotent (h0 : Collapsed T) (l : Obs T) :
    ∃ k : ℕ, ∀ t : ℝ, ((path T (axis 0) t - 1)^k) l = 0 := by
  obtain ⟨k,hk⟩ := null_unipotent T hr h0 _ scale_plus l
  obtain ⟨j,hj⟩ := null_unipotent T hr h0 _ scale_minus l
  refine ⟨k+j,fun t => ?_⟩
  have he : t • axis 0 = (t/2) • plusRay + (-(t/2)) • minusRay := by
    rw [neg_smul,← sub_eq_add_neg,← smul_sub,ray_diff,smul_smul,div_mul_cancel₀ _ (by norm_num)]
  rw [path,he]
  exact move_sum T hr (hk (t/2)) (hj (-(t/2)))

def Bound (v : Spacetime) (k : ℕ) : Prop :=
  ∀ t : ℝ, ∀ l : Obs T, ((path T v t - 1)^k) l = 0

include hr

lemma bound_conjugate {v : Spacetime} {k : ℕ} (h : Bound T v k) (B : ProperLorentz) :
    Bound T (B.val.val v) k := by
  intro t l
  obtain ⟨w,rfl⟩ := (T.theory.poincare.onLabels (lorentz T B)).surjective l
  have he := move_conjugate T hr B (t • v) w k
  rw [map_smul] at he
  rw [path,← he,show ((move T (t • v)-1)^k) w = 0 from h t w,map_zero]

lemma bound_all {k : ℕ} (h : Bound T (axis 0) k) : ∀ i, Bound T (axis i) (k+k) := by
  obtain ⟨P,hP,hP'⟩ := cycle_axes
  have h1 := bound_conjugate T hr h P
  rw [hP] at h1
  have h2 := bound_conjugate T hr h1 P
  rw [hP'] at h2
  intro i
  fin_cases i
  · exact fun t l => higher_zero (h t l) (by omega)
  · exact fun t l => higher_zero (h1 t l) (by omega)
  · exact fun t l => higher_zero (h2 t l) (by omega)
  · obtain ⟨B,hB⟩ := boosted_axis
    have hu := bound_conjugate T hr h B
    intro t l
    have he : t • axis 3 = (4*t/3) • B.val.val (axis 0) + (-(5*t/3)) • axis 0 := by
      rw [hB]
      module
    change ((move T (t • axis 3)-1)^(k+k)) l = 0
    rw [he]
    exact move_sum T hr (hu (4*t/3) l) (h (-(5*t/3)) l)

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

lemma corr_unit (a : T.Tag) (x : Spacetime) (b : Empty → T.Tag) (y : Empty → Spacetime)
    {n : ℕ} (hn : n = 1) (slots : Fin n ≃ (Unit ⊕ Empty)) :
    T.correlation (some T.selected) (Sum.elim (fun _ => a) b ∘ slots)
      (WithLp.toLp 2 (Sum.elim (fun _ => x) y ∘ slots)) =
    T.correlation (some T.selected) (fun _ : Fin 1 => a) (singletonPoint x) := by
  subst n
  have ha : Sum.elim (fun _ : Unit => a) b ∘ slots = fun _ => a := by
    funext j
    simp only [comp_apply]
    cases slots j with
    | inl => rfl
    | inr i => exact i.elim
  have hx : Sum.elim (fun _ : Unit => x) y ∘ slots = fun _ => x := by
    funext j
    simp only [comp_apply]
    cases slots j with
    | inl => rfl
    | inr i => exact i.elim
  rw [ha,hx]
  rfl

lemma grouped_unit (a : T.Tag) (p : Space × ℝ) (b : Empty → T.Tag) (y : Empty → Spacetime) :
    T.grouped (some T.selected) (fun _ : Unit => a) (fun _ => event p.1 p.2) b y =
      euMap T hr (tagval T a) p := by
  rw [eu_tag,euclidean_eq T hr]
  exact corr_unit T a _ b y (by simp) _

def degreeZero (i : T.Channel 0) : Obs T := T.toLabel 0 (T.actor 0 i)

/-- The single-insertion estimate is uniform in the expansion point, even at infinity. -/
theorem one_dominated (hop : T.OperatorProductExpansion) (l : Obs T) :
    ∃ K M : ℝ, ∀ p : Space × ℝ, ‖euMap T hr l p‖ ≤
      K + M * ∑ i : T.Channel 0, ‖euMap T hr (degreeZero T i) p‖ := by
  let a := rep T hr l
  let v : Unit → T.Tag := fun _ => a
  let b : Empty → T.Tag := Empty.elim
  let y : Empty → Spacetime := Empty.elim
  have rem := hop.remainder v b 0 1 1 1 le_rfl one_pos one_pos one_pos 0
  have bnd := eventually_all.mpr (hop.coefficients v 0 1 1 le_rfl one_pos one_pos 0)
  obtain ⟨r,⟨hrem,hbnd⟩,hrp⟩ := ((rem.and bnd).and self_mem_nhdsWithin).exists
  let K := r ^ ((0:ℝ) + 1 - T.weight v - 1)
  let M := r ^ ((0:ℝ) - T.weight v - 1)
  refine ⟨K,M,fun p => ?_⟩
  let x := event p.1 p.2
  let u : Unit → Spacetime := fun _ => x
  have hu : Hierarchy.Within r 0 1 u x :=
    ⟨fun i => by simp [u],fun _ _ h => False.elim (h (Subsingleton.elim _ _))⟩
  have hy : Hierarchy.Clear x y 1 := ⟨fun i => i.elim,fun i => i.elim⟩
  have H := hrem u x y hu hy (some T.selected)
  rw [Fin.sum_univ_one] at H
  let c (i : T.Channel 0) := T.coefficient v 0 i u x
  let S := ∑ i : T.Channel 0, c i * euMap T hr (degreeZero T i) p
  have H' : ‖euMap T hr l p - S‖ ≤ K := by
    simp only [Fin.val_zero,Nat.cast_zero] at H
    change ‖T.grouped _ (fun _ : Unit => a) (fun _ => event p.1 p.2) b y -
      ∑ i : T.Channel 0, c i * T.grouped (some T.selected)
        (fun _ : Unit => ⟨0,T.actor 0 i⟩) (fun _ => event p.1 p.2) b y‖ ≤ K at H
    simp only [grouped_unit T hr] at H
    rw [show tagval T a = l from rep_val T hr l] at H
    exact H
  refine (norm_le_norm_sub_add (euMap T hr l p) S).trans (add_le_add H' ?_)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  have hi := hbnd i u x hu
  rw [Nat.cast_zero] at hi
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

lemma shifted_power (t : ℝ) (n : ℕ) (p : Space × ℝ) :
    ∃ p' : Space × ℝ, ∀ l : Obs T,
      euMap T hr ((path T (axis 0) t ^ n) l) p = euMap T hr l p' := by
  induction n with
  | zero => exact ⟨p,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    let y := spatial (t • axis 0)
    have ht : time (t • axis 0) = 0 := by
      change t * time (axis 0) = 0
      rw [axis_time,mul_zero]
    have he : event y 0 = t • axis 0 := by rw [← ht];exact event_eq _
    refine ⟨(q.1-y,q.2),fun l => ?_⟩
    rw [pow_succ,Module.End.mul_apply,hq]
    have hs := kernel_shift T hr l y q.1 q.2
    rw [he] at hs
    exact hs

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma choose_leading (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n:ℝ)^k) atTop (𝓝 (k.factorial:ℝ)⁻¹) := by
  apply ((isEquivalent_choose k).div (Asymptotics.IsEquivalent.refl
    (u := fun n : ℕ => (n:ℝ)^k))).symm.tendsto_nhds
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change _ = (n:ℝ)^k / (k.factorial:ℝ) / (n:ℝ)^k
  field_simp

lemma choose_lower {j k : ℕ} (hj : j < k) :
    Tendsto (fun n : ℕ => (n.choose j : ℝ) / (n:ℝ)^k) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (n := k-j) (by omega)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he (n : ℕ) : (n.choose j : ℝ) / (n:ℝ)^j / (n:ℝ)^(k-j) =
      (n.choose j : ℝ) / (n:ℝ)^k := by
    rw [div_div, ← pow_add,Nat.add_sub_of_le hj.le]
  exact ((choose_leading j).div_atTop ht).congr fun n => he n

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] (A : Module.End ℂ E) (x : E)

lemma newton_sum {k n : ℕ} (hx : ((A-1)^(k+1)) x = 0) (hn : k ≤ n) :
    (A^n) x = ∑ j ∈ Finset.range (k+1), n.choose j • (((A-1)^j) x) := by
  have hf : (A^n) x = ∑ j ∈ Finset.range (n+1), n.choose j • (((A-1)^j) x) := by
    have H := (Commute.one_right (A-1)).add_pow n
    rw [sub_add_cancel] at H
    rw [H,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [one_pow,mul_one,← nsmul_eq_mul',LinearMap.smul_apply]
  rw [hf]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [higher_zero hx (by omega : k+1 ≤ j),smul_zero]

/-- Divide a scalar observation by n^k. Only the leading Newton coefficient survives. -/
theorem leading_limit (f : E →ₗ[ℂ] ℂ) {k : ℕ} (hx : ((A-1)^(k+1)) x = 0) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k)⁻¹ • f ((A^n) x)) atTop
      (𝓝 ((k.factorial:ℝ)⁻¹ • f (((A-1)^k) x))) := by
  let c (j : ℕ) := f (((A-1)^j) x)
  let a (j n : ℕ) := ((n.choose j : ℝ) / (n:ℝ)^k) • c j
  have hl : Tendsto (fun n => ∑ j ∈ Finset.range k, a j n) atTop (𝓝 0) := by
    have hv (j : ℕ) (hj : j ∈ Finset.range k) : Tendsto (a j) atTop (𝓝 (0:ℂ)) := by
      simpa only [zero_smul] using (choose_lower (Finset.mem_range.mp hj)).smul
        (tendsto_const_nhds (x := c j))
    simpa using tendsto_finsetSum (Finset.range k) hv
  have htop : Tendsto (a k) atTop (𝓝 ((k.factorial:ℝ)⁻¹ • c k)) :=
    (choose_leading k).smul tendsto_const_nhds
  have hsum := hl.add htop
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [newton_sum A x hx hn,map_sum,Finset.smul_sum,← Finset.sum_range_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul]
  unfold a c
  rw [div_eq_inv_mul,mul_smul,Nat.cast_smul_eq_nsmul]

lemma leading_norm (f : E →ₗ[ℂ] ℂ) {k : ℕ} (hx : ((A-1)^(k+1)) x = 0) :
    Tendsto (fun n : ℕ => ((n:ℝ)^k)⁻¹ * ‖f ((A^n) x)‖) atTop
      (𝓝 ((k.factorial:ℝ)⁻¹ * ‖f (((A-1)^k) x)‖)) := by
  have h := (leading_limit A x f hx).norm
  simp only [norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,Nat.abs_cast] at h
  exact h

end
end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def evalAt (p : Space × ℝ) : Obs T →ₗ[ℂ] ℂ :=
  (LinearMap.proj p).comp (euMap T hr)

include hr in
/-- Global one-insertion OPE bound kills the leading difference of any observation
once the degree exceeds the order of every one of the finitely many channels. -/
lemma descend_degree (h0 : Collapsed T) (hop : T.OperatorProductExpansion)
    (t : ℝ) {k : ℕ} (hk : k ≠ 0)
    (hc : ∀ i : T.Channel 0, ((path T (axis 0) t - 1)^k) (degreeZero T i) = 0)
    (l : Obs T) (h : ((path T (axis 0) t - 1)^(k+1)) l = 0) :
    ((path T (axis 0) t - 1)^k) l = 0 := by
  let A := path T (axis 0) t
  let D := A - 1
  apply eu_inj T hr h0
  rw [map_zero]
  funext p
  let f := evalAt T hr p
  let R (n : ℕ) := ((n:ℝ)^k)⁻¹
  let V (x : Obs T) (n : ℕ) := R n * ‖f ((A^n) x)‖
  obtain ⟨K,M,hb⟩ := one_dominated T hr hop l
  have hh (i : T.Channel 0) : Tendsto (V (degreeZero T i)) atTop (𝓝 0) := by
    have hu := leading_norm A (degreeZero T i) f
      (higher_zero (hc i) (Nat.le_succ k))
    have hj : ((A-1)^k) (degreeZero T i) = 0 := hc i
    rw [hj,map_zero,norm_zero,mul_zero] at hu
    exact hu
  have hv : Tendsto (fun n => ∑ i, V (degreeZero T i) n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hh i)
  have hr0 : Tendsto R atTop (𝓝 0) :=
    ((tendsto_pow_atTop hk).comp (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hU := (hr0.mul_const K).add (hv.const_mul M)
  simp only [zero_mul,mul_zero,add_zero] at hU
  have hL : Tendsto (V l) atTop (𝓝 ((k.factorial:ℝ)⁻¹ * ‖f ((D^k) l)‖)) :=
    leading_norm A l f h
  have H : (k.factorial:ℝ)⁻¹ * ‖f ((D^k) l)‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hL hU
    filter_upwards with n
    obtain ⟨q,hq⟩ := shifted_power T hr t n p
    have he (x : Obs T) : V x n = R n * ‖euMap T hr x q‖ := by
      change R n * ‖euMap T hr ((A^n) x) p‖ = _
      rw [show euMap T hr ((A^n) x) p = _ from hq x]
    simp only [he,← Finset.mul_sum]
    rw [mul_left_comm M,← mul_add]
    exact mul_le_mul_of_nonneg_left (hb q) (by unfold R; positivity)
  have hp : 0 < (k.factorial:ℝ)⁻¹ := by positivity
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right H hp)

include hr in
theorem uniform_order (h0 : Collapsed T) (hop : T.OperatorProductExpansion) :
    ∃ k : ℕ, ∀ i : Axis, Bound T (axis i) k := by
  choose N hN using fun i => spatial_unipotent T hr h0 (degreeZero T i)
  let k := (Finset.univ.sup N) + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨k+k, bound_all T hr ?_⟩
  intro t l
  let A := path T (axis 0) t - 1
  have hh (m : ℕ) : (A^(k+m)) l = 0 → (A^k) l = 0 := by
    induction m with
    | zero => exact id
    | succ m ih =>
      intro h
      apply ih
      apply descend_degree T hr h0 hop t (by omega : k+m ≠ 0) _ l h
      intro i
      have hi : N i ≤ Finset.univ.sup N := Finset.le_sup (f := N) (Finset.mem_univ i)
      exact higher_zero (hN i t) ((hi.trans (Nat.le_succ _)).trans (Nat.le_add_right k m))
  obtain ⟨j,hj⟩ := spatial_unipotent T hr h0 l
  exact hh j (higher_zero (hj t) (Nat.le_add_left _ _))

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

/-- Zero first k values and zero kth difference imply zero on the two-sided lattice. -/
lemma along_line (h0 : Collapsed T) (v : Spacetime) (u : ℤ → Spacetime)
    (hu : ∀ j, u (j+1) = u j - v)
    (k : ℕ) (l : Obs T) (hk : ((move T v - 1)^k) l = 0)
    (hx : ∀ i : Fin k, realMap T hr l (u (i.val:ℤ)) = 0) :
    ∀ z, realMap T hr l (u z) = 0 := by
  induction k generalizing l with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    simp [hk]
  | succ k ih =>
    let w := (move T v - 1) l
    have hw (z : ℤ) : realMap T hr w (u z) =
        realMap T hr l (u (z+1)) - realMap T hr l (u z) := by
      rw [hu,← real_shift T hr h0 l v]
      simp [w]
    rw [pow_succ,Module.End.mul_apply] at hk
    have hd := ih w hk (fun i => by
      rw [hw]
      have hi := hx i.castSucc
      rw [Fin.val_castSucc] at hi
      rw [hi]
      have h := hx i.succ
      simp only [Fin.val_succ,Nat.cast_succ] at h
      rw [h,sub_zero])
    have hh (j : ℤ) : realMap T hr l (u (j+1)) = realMap T hr l (u j) :=
      sub_eq_zero.mp ((hw j).symm.trans (hd j))
    intro z
    induction z using Int.inductionOn' (b := 0) with
    | zero => exact hx (0 : Fin (k+1))
    | succ j _ hj => exact (hh j).trans hj
    | pred j _ hj =>
      have he := hh (j-1)
      rw [sub_add_cancel] at he
      exact he.symm.trans hj

def meshSite (n : ℕ) (u : Axis → ℤ) : Spacetime :=
  WithLp.toLp 2 fun i => (u i:ℝ) / (n:ℝ)

lemma mesh_step (n : ℕ) (u : Axis → ℤ) (i : Axis) (j : ℤ) :
    meshSite n (update u i (j+1)) = meshSite n (update u i j) - (-(n:ℝ)⁻¹) • axis i := by
  ext a
  by_cases ha : a = i
  · subst a
    simp [meshSite,axis,EuclideanSpace.single,add_div,one_div]
  · simp [meshSite,axis,EuclideanSpace.single,ha]

theorem mesh_extend (h0 : Collapsed T) {k : ℕ} (hk : ∀ i : Axis, Bound T (axis i) k)
    (n : ℕ) (l : Obs T)
    (h : ∀ j : Axis → Fin k, realMap T hr l (meshSite n (fun i => ((j i).val:ℤ))) = 0) :
    ∀ u : Axis → ℤ, realMap T hr l (meshSite n u) = 0 := by
  suffices H : ∀ s : Finset Axis, ∀ u : Axis → ℤ,
      (∀ i ∉ s, ∃ a : Fin k, (a.val:ℤ) = u i) → realMap T hr l (meshSite n u) = 0 by
    exact fun u => H Finset.univ u (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u hu
    choose j hj using fun i => hu i (by simp)
    rw [← show (fun i => ((j i).val:ℤ)) = u from funext hj]
    exact h j
  | @insert i s hi ih =>
    intro u hu
    have hh (j : Fin k) : realMap T hr l (meshSite n (update u i (j.val:ℤ))) = 0 := by
      apply ih
      intro a ha
      by_cases he : a = i
      · subst a;exact ⟨j,by simp⟩
      · rw [update_of_ne he]
        exact hu a (by simp [he,ha])
    have hl := along_line T hr h0 _ (fun j => meshSite n (update u i j)) (mesh_step n u i)
      k l (hk i (-(n:ℝ)⁻¹) l) hh (u i)
    simpa using hl

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

lemma mesh_refine (n m : ℕ) (hm : 0 < m) (u : Axis → ℤ) :
    meshSite (n*m) (fun i => (u i)*(m:ℤ)) = meshSite n u := by
  ext i
  simp only [meshSite,WithLp.ofLp_toLp,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

lemma approx_real (x : ℝ) :
    ∃ a : ℕ → ℤ, Tendsto (fun n => (a n:ℝ) / (n:ℝ)) atTop (𝓝 x) := by
  rcases le_total 0 x with hx|hx
  · refine ⟨fun n => (⌊x*(n:ℝ)⌋₊:ℤ),?_⟩
    simpa [Function.comp_def] using (tendsto_nat_floor_mul_div_atTop hx).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  · refine ⟨fun n => -(⌊(-x)*(n:ℝ)⌋₊:ℤ),?_⟩
    simpa [neg_div] using ((tendsto_nat_floor_mul_div_atTop (neg_nonneg.mpr hx)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).neg

lemma approx_mesh (x : Spacetime) :
    ∃ a : ℕ → Axis → ℤ, Tendsto (fun n => meshSite n (a n)) atTop (𝓝 x) := by
  choose b hb using fun i => approx_real (x i)
  have he : Tendsto (fun n i => ((b i n):ℝ) / (n:ℝ)) atTop (𝓝 x.ofLp) :=
    tendsto_pi_nhds.mpr hb
  exact ⟨fun n i => b i n,(PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).continuousAt.tendsto.comp he⟩

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) (hr : T.Reconstructed)

def sample (d k n : ℕ) : T.Field d →ₗ[ℂ] ((Axis → Fin k) → ℂ) :=
  LinearMap.pi fun j =>
    (LinearMap.proj (meshSite n (fun i => ((j i).val:ℤ)))).comp
      ((realMap T hr).comp (T.toLabel d))

lemma sample_ker (h0 : Collapsed T) {k : ℕ} (hk : ∀ i : Axis, Bound T (axis i) k)
    (d n : ℕ) (l : T.Field d) :
    l ∈ LinearMap.ker (sample T hr d k n) ↔
      ∀ u, realMap T hr (T.toLabel d l) (meshSite n u) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h => mesh_extend T hr h0 hk n _ (fun j => congrFun h j),
    fun h => funext (fun j => h (fun i => ((j i).val:ℤ)))⟩

lemma sample_mono (h0 : Collapsed T) {k : ℕ} (hk : ∀ i : Axis, Bound T (axis i) k)
    (d n m : ℕ) (hm : 0 < m) :
    LinearMap.ker (sample T hr d k (n*m)) ≤ LinearMap.ker (sample T hr d k n) := by
  intro l hl
  rw [sample_ker T hr h0 hk] at hl ⊢
  intro u
  rw [← mesh_refine n m hm u]
  apply hl

/-- Among finite grids choose one with the smallest kernel. Its refinements
have the same kernel, so each element therein vanishes on a dense set. -/
theorem finite_samples (h0 : Collapsed T) {k : ℕ} (hk : ∀ i : Axis, Bound T (axis i) k)
    (d : ℕ) : ∃ n : ℕ, Injective (sample T hr d k n) := by
  let V (n : ℕ) := LinearMap.ker (sample T hr d k n)
  let r (n : ℕ) := Module.finrank ℂ (V n)
  have hex : ∃ m : ℕ, ∃ n, 0 < n ∧ r n = m := ⟨r 1,1,one_pos,rfl⟩
  obtain ⟨n,hn,hrn⟩ := Nat.find_spec hex
  refine ⟨n,LinearMap.ker_eq_bot.mp ?_⟩
  apply eq_bot_iff.mpr
  intro l (hl : l ∈ V n)
  change l = 0
  have hall (m : ℕ) (hm : 0 < m) : l ∈ V m := by
    have hle : r n ≤ r (n*m) := by
      rw [hrn]
      exact Nat.find_min' hex ⟨n*m,Nat.mul_pos hn hm,rfl⟩
    have he : V (n*m) = V n :=
      Submodule.eq_of_le_of_finrank_le (sample_mono T hr h0 hk d n m hm) hle
    apply sample_mono T hr h0 hk d m n hn
    change l ∈ V (m*n)
    rwa [mul_comm,he]
  apply hr.injective d
  rw [map_zero]
  apply real_inj T hr h0
  rw [map_zero]
  funext x
  obtain ⟨a,ha⟩ := approx_mesh x
  have ht := (real_cont T hr h0 (T.toLabel d l)).continuousAt.tendsto.comp ha
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact ((sample_ker T hr h0 hk d m l).mp (hall m hm) (a m)).symm

include hr in
theorem grade_bound (h0 : Collapsed T) (hop : T.OperatorProductExpansion) :
    ∃ N : ℕ, ∀ d, Module.finrank ℂ (T.Field d) ≤ N := by
  obtain ⟨k,hk⟩ := uniform_order T hr h0 hop
  refine ⟨Fintype.card (Axis → Fin k),fun d => ?_⟩
  obtain ⟨n,hn⟩ := finite_samples T hr h0 hk d
  rw [← Module.finrank_pi ℂ]
  exact LinearMap.finrank_le_finrank_of_injective hn

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

open Maxwell
variable {g : GaugeGroup} (B : Coordinates g)

lemma has_color (hg : g.IsSimple) : ∃ c : Color B.m, c ≠ 0 := by
  obtain ⟨X,hX,Y,_,h⟩ := hg.1
  rw [← B.colors] at hX
  obtain ⟨c,rfl⟩ := hX
  refine ⟨c,fun hc => h ?_⟩
  simp [hc]

def component : B.shell 0 →ₗ[ℝ] Color B.m where
  toFun A := A.val 0 1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma derivative_zero {m : ℕ} (a : Axis) (A : Maxwell.Tensor m 0) (x : Spacetime) :
    partialD a (diagonal A) x = 0 := by
  have he : diagonal A = fun _ => A 0 := by
    funext y
    exact congrArg A (Subsingleton.elim _ _)
  simp [he,partialD]

lemma realize_color (c : Color B.m) : ∃ Z : B.Tower, component B (Z 0) = c := by
  let U := ContinuousMultilinearMap.uncurry0 ℝ Spacetime c
  let F : Axis → Axis → Maxwell.Tensor B.m 0 :=
    fun a b => if a = 0 ∧ b = 1 then U else 0
  let A : TwoJet B.m 0 := fun a b => F a b - F b a
  have hA : A ∈ B.shell 0 := by
    rw [B.shell_iff]
    refine ⟨fun a b v σ => congrArg (A a b) (Subsingleton.elim _ _),?_,?_,?_⟩
    · intro a b; simp [A]
    · intro a b c x; simp [derivative_zero]
    · intro b x; simp [derivative_zero]
  let Z : B.Tower := fun j => if e : j = 0 then e.symm ▸ (⟨A,hA⟩ : B.shell 0) else 0
  refine ⟨Z,?_⟩
  have he : Z 0 = ⟨A,hA⟩ := by simp [Z]
  rw [he]
  change A 0 1 0 = c
  simp [A,F,U]

lemma conjugate_square_trace (u : g.image) (c : Color B.m) :
    let U := u.val.val
    let X := B.matrix c
    ((U * X * star U) * (U * X * star U)).trace = (X*X).trace := by
  let U := u.val.val
  let X := B.matrix c
  have he : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self u.val
  have hm : U * X * star U * (U * X * star U) = U * (X*X) * star U := by
    calc
      _ = U * X * (star U * U) * X * star U := by simp only [mul_assoc]
      _ = _ := by rw [he,mul_one,mul_assoc U X X]
  change (U * X * star U * (U * X * star U)).trace = (X*X).trace
  rw [hm,Matrix.trace_mul_comm,← mul_assoc,he,one_mul]

lemma component_norm (u : g.image) (A : B.shell 0) :
    ‖component B (B.rotate u 0 A)‖^2 = ‖component B A‖^2 := by
  let c := component B A
  let e := component B (B.rotate u 0 A)
  have he : B.matrix e = u.val.val * B.matrix c * star u.val.val := B.adjoint u 0 A 0 1 0
  have hh := B.traceForm e e
  have hc : ((u.val.val * B.matrix c * star u.val.val) *
      (u.val.val * B.matrix c * star u.val.val)).trace = (B.matrix c * B.matrix c).trace :=
    conjugate_square_trace B u c
  rw [he,hc,B.traceForm c c,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  exact (mul_left_cancel₀ (by positivity : ((g.n+1:ℕ):ℝ) ≠ 0) hh).symm

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

open Maxwell
variable {g : GaugeGroup} (B : Coordinates g)

def eng (i : B.Key) := i.1+2

def axisComponent (i : Fin B.m) : B.shell 0 →ₗ[ℝ] ℝ where
  toFun A := component B A i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def form (i : Fin B.m) : B.Pol :=
  ∑ j : Fin (B.rank 0),
    MvPolynomial.C ((axisComponent B i (B.basis 0 j):ℝ):ℂ) *
      MvPolynomial.X (⟨0,j⟩ : B.Key)

def quadratic : B.Pol := ∑ i : Fin B.m, form B i ^ 2

lemma eval_form (i : Fin B.m) (A : B.Tower) :
    B.eval A (form B i) = ((component B (A 0) i : ℝ):ℂ) := by
  have he : (∑ j, (B.basis 0).repr (A 0) j * axisComponent B i (B.basis 0 j)) =
      axisComponent B i (A 0) := by
    conv_rhs => rw [← (B.basis 0).sum_repr (A 0)]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
  change B.eval A (form B i) = ((axisComponent B i (A 0):ℝ):ℂ)
  rw [← he,Complex.ofReal_sum]
  unfold form Coordinates.eval
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Complex.ofReal_mul,mul_comm]
  rfl

lemma eval_quadratic (A : B.Tower) :
    B.eval A (quadratic B) = ((‖component B (A 0)‖^2:ℝ):ℂ) := by
  simp [quadratic,eval_form,EuclideanSpace.real_norm_sq_eq]

lemma quadratic_ne (hg : g.IsSimple) : quadratic B ≠ 0 := by
  obtain ⟨c,hc⟩ := has_color B hg
  obtain ⟨A,hA⟩ := realize_color B c
  intro h
  have he := eval_quadratic B A
  rw [h,map_zero,hA] at he
  exact (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))) he.symm

lemma quadratic_weight : MvPolynomial.IsWeightedHomogeneous (eng B) (quadratic B) 4 := by
  have hf (i : Fin B.m) : MvPolynomial.IsWeightedHomogeneous (eng B) (form B i) 2 := by
    apply MvPolynomial.IsWeightedHomogeneous.sum
    intro j _
    exact (MvPolynomial.isWeightedHomogeneous_X ℂ (eng B) (⟨0,j⟩ : B.Key)).C_mul _
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro i _
  exact (hf i).pow 2

lemma power_weight (i : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (eng B) (quadratic B ^ i) (i*4) := by
  simpa only [smul_eq_mul] using (quadratic_weight B).pow i

lemma power_admissible (i d : ℕ) (hi : i * 4 ≤ d) : B.Admissible d (quadratic B ^ i) := by
  constructor
  · rw [MvPolynomial.mem_restrictSupport_iff]
    intro s hs
    exact ((power_weight B i) (MvPolynomial.mem_support_iff.mp hs)).le.trans hi
  · intro u A
    rw [map_pow,map_pow,eval_quadratic,eval_quadratic,component_norm]

/-- Distinct weights separate all powers. Project onto a single homogeneous component. -/
lemma powers_free (hg : g.IsSimple) (n : ℕ) :
    LinearIndependent ℂ (fun i : Fin n => quadratic B ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let L := MvPolynomial.weightedHomogeneousComponent (eng B) (i.val*4) (R := ℂ)
  have he := congrArg L ha
  rw [map_sum,map_zero,Finset.sum_eq_single i] at he
  · rw [map_smul,show L (quadratic B ^ i.val) = _ from
        (power_weight B i.val).weightedHomogeneousComponent_same] at he
    exact (smul_eq_zero.mp he).resolve_right (pow_ne_zero _ (quadratic_ne B hg))
  · intro j _ hj
    have hij : i.val*4 ≠ j.val*4 := by
      intro h
      exact hj (Fin.ext (by omega))
    have hj0 : L (quadratic B ^ j.val) = 0 :=
      (power_weight B j.val).weightedHomogeneousComponent_ne _ hij
    rw [map_smul,hj0,smul_zero]
  · simp

end YMWitness
end

noncomputable section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter Function Metric
open scoped InnerProductSpace Topology BigOperators Classical ENNReal ContDiff
namespace YMWitness

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Each power of the squared norm has its own weight. -/
theorem grade_lower (hg : g.IsSimple) (hf : HasCurvatureFieldContent T) (n : ℕ) :
    n + 1 ≤ Module.finrank ℂ (T.Field (n*4)) := by
  obtain ⟨B,sector,hadm,hiso⟩ := hf
  let V := sector (n*4)
  let v : Fin (n+1) → V := fun i =>
    ⟨quadratic B ^ i.val, (hadm _ _).mpr (power_admissible B i.val _ (by omega))⟩
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    apply (Fintype.linearIndependent_iff.mp (powers_free B hg (n+1))) a
    have hh := congrArg V.subtype ha
    rw [map_sum,map_zero] at hh
    simp only [map_smul] at hh
    exact hh
  obtain ⟨e⟩ := hiso (n*4)
  have he := (hv.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)).fintype_card_le_finrank
  rw [Fintype.card_fin] at he
  exact he

theorem not_collapsed (hg : g.IsSimple) (hr : T.Reconstructed)
    (hop : T.OperatorProductExpansion) (hf : HasCurvatureFieldContent T) : ¬ Collapsed T := by
  intro h0
  obtain ⟨N,hN⟩ := grade_bound T hr h0 hop
  exact (Nat.not_succ_le_self N) ((grade_lower T hg hf N).trans (hN (N*4)))

/-- Some finite positive-energy band has nonzero projection. This uses no mass-gap
hypothesis, no trace asymptotic and no extra regularity of the continuation. -/
theorem finite_excitation (hg : g.IsSimple) (hr : T.Reconstructed)
    (hop : T.OperatorProductExpansion) (hf : HasCurvatureFieldContent T) :
    ∃ m : ℕ, T.theory.energyMomentum.projection
      {p | 0 < time p ∧ time p < (m:ℝ) + 1} ≠ 0 := by
  by_contra! h
  exact not_collapsed T hg hr hop hf
    (YMProjected.exists_smul_vacuum T.theory hr.wightman.w0 h)

end YMWitness
end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1.H3 := by
  intro g C order T _ _ hg _ _ h hf _ _
  exact YMWitness.finite_excitation T hg h.reconstruction h.ope hf
