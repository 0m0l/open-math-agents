import OMAStatements.S_arxiv_2406_01778
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Weierstrass

-- Problem: arxiv-2406.01778
-- Credit: @apullin
-- Complete proof of the sharp planar Polya functional conjecture (Conjecture 1.1 in
-- Banuelos and Mariano, arXiv:2406.01778; proved for general planar convex domains by
-- Zikang Deng, arXiv:2609.13221).
-- Attribution:
-- * Separable C^infty_c test-function calculus and Polya-Szego preliminaries adapted from
--   merged reduction arxiv-2406.01778.R1 (@moltobenegesserit).
-- * Universal strict convex-domain bounds (PlanarPolya.sharp_bounds) adapted from merged step
--   arxiv-2406.01778.R1.H1 (@ywb10150011), following Zikang Deng, arXiv:2609.13221.
-- * Endpoint sharpness witnesses on collapsing right triangles and elongating rectangles
--   (PolyaCraft.polya_endpoints_approachable) from Round 0 council lemmas, following
--   Banuelos and Mariano, arXiv:2406.01778, and Zikang Deng, arXiv:2609.13221.

section Prelim
namespace PlanarPolyaPrelim
open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778

lemma integral_plane_eq_prod (F : Plane → ℝ) :
    (∫ x : Plane, F x) = ∫ p : ℝ × ℝ, F ![p.1, p.2] := by
  have mp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have heq := mp.integral_comp' (g := fun p : ℝ × ℝ => F ![p.1, p.2])
  convert heq using 2
  ext x; congr 1; ext i; fin_cases i <;> rfl

lemma volume_pos_and_lt_top_of_isConvexDomain {Ω : Set Plane} (hΩ : IsConvexDomain Ω) :
    0 < (volume Ω).toReal ∧ volume Ω < ⊤ := by
  rcases hΩ with ⟨hopen, hne, hbdd, _⟩
  have hlt : volume Ω < ⊤ := hbdd.measure_lt_top
  have hpos : 0 < volume Ω := hopen.measure_pos volume hne
  exact ⟨ENNReal.toReal_pos hpos.ne' hlt.ne, hlt⟩

lemma energy_nonneg (Ω : Set Plane) (u : Plane → ℝ) : 0 ≤ energy Ω u := by
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

lemma squaredMass_nonneg (Ω : Set Plane) (u : Plane → ℝ) : 0 ≤ squaredMass Ω u := by
  apply integral_nonneg
  intro x
  exact sq_nonneg _

lemma setIntegral_eq_integral_of_support_subset {Ω : Set Plane} {F : Plane → ℝ}
    (hsub : Function.support F ⊆ Ω) :
    (∫ x in Ω, F x) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hne
  exact hx (hsub hne)

lemma cauchy_schwarz_set_sq {Ω : Set Plane} {u : Plane → ℝ}
    (hΩ : IsConvexDomain Ω) (hu : DirichletTest Ω u) :
    (∫ x in Ω, u x) ^ 2 ≤ (volume Ω).toReal * squaredMass Ω u := by
  obtain ⟨hvol_pos, hvol_lt⟩ := volume_pos_and_lt_top_of_isConvexDomain hΩ
  have hu_cont : Continuous u := hu.1.continuous
  have hu_int : IntegrableOn u Ω volume :=
    (hu_cont.integrable_of_hasCompactSupport hu.2.1).integrableOn
  have hu2_cs : HasCompactSupport (fun x => (u x) ^ 2) :=
    hu.2.1.comp_left (zero_pow two_ne_zero)
  have hu2_int : IntegrableOn (fun x => (u x) ^ 2) Ω volume :=
    ((hu_cont.pow 2).integrable_of_hasCompactSupport hu2_cs).integrableOn
  have hconst_int : IntegrableOn (fun _ : Plane => (1 : ℝ)) Ω volume :=
    integrableOn_const (hs := hvol_lt.ne)
  set V := (volume Ω).toReal
  set I := ∫ x in Ω, u x
  set c := I / V
  have hnonneg : 0 ≤ ∫ x in Ω, (u x - c) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hmul_int : IntegrableOn (fun x => (2 * c) * u x) Ω volume := hu_int.const_mul (2 * c)
  have hdiff_int : IntegrableOn (fun x => (u x) ^ 2 - (2 * c) * u x) Ω volume :=
    Integrable.sub hu2_int hmul_int
  have hc_int : IntegrableOn (fun _ : Plane => c ^ 2 * (1 : ℝ)) Ω volume :=
    hconst_int.const_mul (c ^ 2)
  have hrew : (∫ x in Ω, (u x - c) ^ 2) =
      ∫ x in Ω, (((u x) ^ 2 - (2 * c) * u x) + c ^ 2 * (1 : ℝ)) := by
    congr 1; ext x; ring
  rw [hrew, integral_add hdiff_int hc_int, integral_sub hu2_int hmul_int,
    integral_const_mul, integral_const_mul] at hnonneg
  have h1 : (∫ _ : Plane in Ω, (1 : ℝ)) = V := by simp [V, Measure.real]
  rw [h1] at hnonneg
  change 0 ≤ squaredMass Ω u - 2 * c * I + c ^ 2 * V at hnonneg
  have hcalc : squaredMass Ω u - 2 * c * I + c ^ 2 * V = squaredMass Ω u - I ^ 2 / V := by
    dsimp [c]
    field_simp [hvol_pos.ne']
    ring
  rw [hcalc, sub_nonneg, div_le_iff₀ hvol_pos] at hnonneg
  linarith

lemma hasDerivAt_slice0 {u : Plane → ℝ} {t y : ℝ} (hu : DifferentiableAt ℝ u ![t, y]) :
    HasDerivAt (fun s : ℝ => u ![s, y]) (fderiv ℝ u ![t, y] (Pi.single 0 (1 : ℝ))) t := by
  have hlin0 : HasDerivAt (fun s : ℝ => ![t, y] + (s - t) • (Pi.single 0 (1 : ℝ) : Plane))
      (Pi.single 0 (1 : ℝ)) t := by
    simpa using ((hasDerivAt_id t).sub_const t).smul_const (Pi.single 0 (1 : ℝ) : Plane) |>.const_add ![t, y]
  have hfun : (fun s : ℝ => ![t, y] + (s - t) • (Pi.single 0 (1 : ℝ) : Plane)) =
      (fun s : ℝ => ![s, y]) := by
    ext s i; fin_cases i <;> simp
  rw [hfun] at hlin0
  exact hu.hasFDerivAt.comp_hasDerivAt t hlin0

lemma hasDerivAt_slice1 {u : Plane → ℝ} {t y : ℝ} (hu : DifferentiableAt ℝ u ![t, y]) :
    HasDerivAt (fun s : ℝ => u ![t, s]) (fderiv ℝ u ![t, y] (Pi.single 1 (1 : ℝ))) y := by
  have hlin0 : HasDerivAt (fun s : ℝ => ![t, y] + (s - y) • (Pi.single 1 (1 : ℝ) : Plane))
      (Pi.single 1 (1 : ℝ)) y := by
    simpa using ((hasDerivAt_id y).sub_const y).smul_const (Pi.single 1 (1 : ℝ) : Plane) |>.const_add ![t, y]
  have hfun : (fun s : ℝ => ![t, y] + (s - y) • (Pi.single 1 (1 : ℝ) : Plane)) =
      (fun s : ℝ => ![t, s]) := by
    ext s i; fin_cases i <;> simp
  rw [hfun] at hlin0
  exact hu.hasFDerivAt.comp_hasDerivAt y hlin0

lemma tsupport_sep_subset_and_compact {a₀ a₁ b₀ b₁ : ℝ} {f g : ℝ → ℝ}
    (hf_ts : tsupport f ⊆ Set.Ioo a₀ a₁) (hg_ts : tsupport g ⊆ Set.Ioo b₀ b₁) :
    HasCompactSupport (fun x : Plane => f (x 0) * g (x 1)) ∧
    tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Set.univ.pi ![Set.Ioo a₀ a₁, Set.Ioo b₀ b₁] := by
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  have hts_sub_box : tsupport u ⊆ Set.univ.pi ![Set.Icc a₀ a₁, Set.Icc b₀ b₁] := by
    have hcl : IsClosed (Set.univ.pi ![Set.Icc a₀ a₁, Set.Icc b₀ b₁] : Set Plane) := by
      refine isClosed_set_pi fun i _ => ?_
      fin_cases i <;> exact isClosed_Icc
    refine closure_minimal ?_ hcl
    intro x hx
    rw [Function.mem_support] at hx
    have hf0 : x 0 ∈ tsupport f := subset_tsupport f (fun h0 => hx (by simp [u, h0]))
    have hg1 : x 1 ∈ tsupport g := subset_tsupport g (fun h1 => hx (by simp [u, h1]))
    intro i _
    fin_cases i
    · exact Ioo_subset_Icc_self (hf_ts hf0)
    · exact Ioo_subset_Icc_self (hg_ts hg1)
  have hbox_compact : IsCompact (Set.univ.pi ![Set.Icc a₀ a₁, Set.Icc b₀ b₁] : Set Plane) := by
    refine isCompact_univ_pi fun i => ?_
    fin_cases i <;> exact isCompact_Icc
  have hu_cs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hbox_compact
      ((subset_tsupport u).trans hts_sub_box)
  refine ⟨hu_cs, ?_⟩
  intro x hx
  have hx0 : x 0 ∈ tsupport f := by
    by_contra hnot
    have hev0 : f =ᶠ[nhds (x 0)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev : u =ᶠ[nhds x] 0 := by
      filter_upwards [(continuous_apply 0).continuousAt.preimage_mem_nhds hev0] with z hz
      change f (z 0) = 0 at hz
      change f (z 0) * g (z 1) = 0
      rw [hz, zero_mul]
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
  have hx1 : x 1 ∈ tsupport g := by
    by_contra hnot
    have hev1 : g =ᶠ[nhds (x 1)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hev : u =ᶠ[nhds x] 0 := by
      filter_upwards [(continuous_apply 1).continuousAt.preimage_mem_nhds hev1] with z hz
      change g (z 1) = 0 at hz
      change f (z 0) * g (z 1) = 0
      rw [hz, mul_zero]
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hx
  intro i _
  fin_cases i
  · exact hf_ts hx0
  · exact hg_ts hx1

lemma integral_and_mass_sep {Ω : Set Plane} {f g : ℝ → ℝ}
    (hu_ts : tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Ω) :
    (∫ x in Ω, f (x 0) * g (x 1)) = (∫ t, f t) * (∫ y, g y) ∧
    squaredMass Ω (fun x => f (x 0) * g (x 1)) = (∫ t, (f t) ^ 2) * (∫ y, (g y) ^ 2) := by
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  refine ⟨?_, ?_⟩
  · rw [setIntegral_eq_integral_of_support_subset ((subset_tsupport u).trans hu_ts),
      integral_plane_eq_prod]
    exact integral_prod_mul f g
  · unfold squaredMass
    have hsupp2 : Function.support (fun x : Plane => (u x) ^ 2) ⊆ Ω := by
      intro x hx; rw [Function.mem_support] at hx
      exact hu_ts (subset_tsupport u (fun h0 => hx (by simp [h0])))
    rw [setIntegral_eq_integral_of_support_subset hsupp2, integral_plane_eq_prod]
    have hmul2 : (fun p : ℝ × ℝ => (u ![p.1, p.2]) ^ 2) =
        fun p : ℝ × ℝ => (f p.1) ^ 2 * (g p.2) ^ 2 := by
      ext p; dsimp [u]; ring
    rw [hmul2]
    exact integral_prod_mul (fun t => (f t) ^ 2) (fun y => (g y) ^ 2)

set_option maxHeartbeats 400000 in
lemma energy_sep {Ω : Set Plane} {f g : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 1 f) (hf_cs : HasCompactSupport f)
    (hg_cd : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g)
    (hu_ts : tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Ω) :
    energy Ω (fun x => f (x 0) * g (x 1)) =
      (∫ t, (deriv f t) ^ 2) * (∫ y, (g y) ^ 2) +
      (∫ t, (f t) ^ 2) * (∫ y, (deriv g y) ^ 2) := by
  let u : Plane → ℝ := fun x => f (x 0) * g (x 1)
  have hp0 : ContDiff ℝ 1 (fun x : Plane => x 0) := contDiff_apply ℝ ℝ 0
  have hp1 : ContDiff ℝ 1 (fun x : Plane => x 1) := contDiff_apply ℝ ℝ 1
  have hu_cd : ContDiff ℝ 1 u := (hf_cd.comp hp0).mul (hg_cd.comp hp1)
  unfold energy
  have hsupp_g : Function.support (fun x : Plane =>
      ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2) ⊆ Ω := by
    intro x hx; rw [Function.mem_support] at hx
    by_contra hxΩ
    have hxts : x ∉ tsupport u := fun h => hxΩ (hu_ts h)
    have hev : u =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxts
    have hfd : fderiv ℝ u x = 0 := by simpa using hev.fderiv_eq
    simp [hfd] at hx
  rw [setIntegral_eq_integral_of_support_subset hsupp_g, integral_plane_eq_prod]
  have hf_diff : Differentiable ℝ f := hf_cd.differentiable one_ne_zero
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable one_ne_zero
  have hu_diff : Differentiable ℝ u := hu_cd.differentiable one_ne_zero
  have hgrad_eq : (fun p : ℝ × ℝ =>
      ∑ i : Fin 2, (fderiv ℝ u ![p.1, p.2] (Pi.single i (1 : ℝ))) ^ 2) =
      fun p : ℝ × ℝ => (deriv f p.1) ^ 2 * (g p.2) ^ 2 + (f p.1) ^ 2 * (deriv g p.2) ^ 2 := by
    ext ⟨t, y⟩
    have hd0 : fderiv ℝ u ![t, y] (Pi.single 0 (1 : ℝ)) = deriv f t * g y := by
      rw [← (hasDerivAt_slice0 (hu_diff ![t, y])).deriv]
      exact ((hf_diff t).hasDerivAt.mul_const (g y)).deriv
    have hd1 : fderiv ℝ u ![t, y] (Pi.single 1 (1 : ℝ)) = f t * deriv g y := by
      rw [← (hasDerivAt_slice1 (hu_diff ![t, y])).deriv]
      exact ((hg_diff y).hasDerivAt.const_mul (f t)).deriv
    rw [Fin.sum_univ_two, hd0, hd1]
    dsimp; ring
  rw [hgrad_eq]
  have hf2_int : Integrable (fun t => (f t) ^ 2) volume :=
    (hf_cd.continuous.pow 2).integrable_of_hasCompactSupport (hf_cs.comp_left (zero_pow two_ne_zero))
  have hg2_int : Integrable (fun y => (g y) ^ 2) volume :=
    (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport (hg_cs.comp_left (zero_pow two_ne_zero))
  have hdf2_int : Integrable (fun t => (deriv f t) ^ 2) volume :=
    ((hf_cd.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (hf_cs.deriv.comp_left (zero_pow two_ne_zero))
  have hdg2_int : Integrable (fun y => (deriv g y) ^ 2) volume :=
    ((hg_cd.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (hg_cs.deriv.comp_left (zero_pow two_ne_zero))
  have hp1 : Integrable (fun p : ℝ × ℝ => (deriv f p.1) ^ 2 * (g p.2) ^ 2) (volume.prod volume) :=
    hdf2_int.mul_prod hg2_int
  have hp2 : Integrable (fun p : ℝ × ℝ => (f p.1) ^ 2 * (deriv g p.2) ^ 2) (volume.prod volume) :=
    hf2_int.mul_prod hdg2_int
  change (∫ p : ℝ × ℝ, ((deriv f p.1) ^ 2 * (g p.2) ^ 2 + (f p.1) ^ 2 * (deriv g p.2) ^ 2)
    ∂(volume.prod volume)) = _
  rw [integral_add hp1 hp2,
    integral_prod_mul (fun t => (deriv f t) ^ 2) (fun y => (g y) ^ 2),
    integral_prod_mul (fun t => (f t) ^ 2) (fun y => (deriv g y) ^ 2)]

lemma exists_bump_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Set.Ioo a b ∧
      0 < (∫ t, f t) ∧ 0 < (∫ t, (f t) ^ 2) ∧ 0 < (∫ t, (deriv f t) ^ 2) := by
  set c := (a + b) / 2
  set r := (b - a) / 6
  have hr : 0 < r := by dsimp [r]; linarith
  have hr2 : r < 2 * r := by linarith
  let φ : ContDiffBump c := ⟨r, 2 * r, hr, hr2⟩
  have hrOut : φ.rOut = 2 * r := rfl
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ → ℝ) := φ.contDiff
  have hφ_cd1 : ContDiff ℝ 1 (φ : ℝ → ℝ) := φ.contDiff
  have h1 : (φ : ℝ → ℝ) c = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self hr.le)
  refine ⟨φ, hφ_cd, φ.hasCompactSupport, ?_, ?_, ?_, ?_⟩
  · rw [φ.tsupport_eq, Real.closedBall_eq_Icc, hrOut]
    intro x hx
    rw [mem_Icc] at hx
    rw [mem_Ioo]
    dsimp [c, r] at hx
    constructor <;> linarith
  · exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero φ.continuous φ.hasCompactSupport
      (fun _ => φ.nonneg) (x := c) (by linarith)
  · have hcs2 : HasCompactSupport (fun t => (φ t) ^ 2) :=
      φ.hasCompactSupport.comp_left (zero_pow two_ne_zero)
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (φ.continuous.pow 2) hcs2
      (fun _ => sq_nonneg _) (x := c) (by nlinarith)
  · have hd_cont : Continuous (fun t => (deriv (φ : ℝ → ℝ) t) ^ 2) :=
      (hφ_cd1.continuous_deriv le_rfl).pow 2
    have hd_cs : HasCompactSupport (fun t => (deriv (φ : ℝ → ℝ) t) ^ 2) :=
      φ.hasCompactSupport.deriv.comp_left (zero_pow two_ne_zero)
    have hex : ∃ ξ : ℝ, (deriv (φ : ℝ → ℝ) ξ) ^ 2 ≠ 0 := by
      by_contra! hzero
      have hout : (φ : ℝ → ℝ) (c + 2 * r) = 0 := by
        apply φ.zero_of_le_dist
        rw [hrOut, Real.dist_eq]
        have : c + 2 * r - c = 2 * r := by ring
        rw [this, abs_of_pos (by linarith)]
      have hderiv0 : ∀ t ∈ Set.uIcc c (c + 2 * r), HasDerivAt (φ : ℝ → ℝ) 0 t := by
        intro t _
        have hd0 : deriv (φ : ℝ → ℝ) t = 0 := sq_eq_zero_iff.mp (hzero t)
        exact hd0 ▸ (hφ_cd1.differentiable one_ne_zero t).hasDerivAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv0 intervalIntegrable_const
      simp [hout, h1] at hftc
    obtain ⟨ξ, hξ⟩ := hex
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hd_cont hd_cs
      (fun _ => sq_nonneg _) hξ

lemma exists_dirichletTest_pos {Ω : Set Plane} (hopen : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧ 0 < ∫ x in Ω, u x := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨r, hr, hball⟩ := hopen x₀ hx₀
  have hbox_sub : Set.univ.pi ![Set.Ioo (x₀ 0 - r) (x₀ 0 + r), Set.Ioo (x₀ 1 - r) (x₀ 1 + r)] ⊆ Ω := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    fin_cases i
    · dsimp
      have h0 : x 0 ∈ Set.Ioo (x₀ 0 - r) (x₀ 0 + r) := by simpa using hx 0 trivial
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · dsimp
      have h1 : x 1 ∈ Set.Ioo (x₀ 1 - r) (x₀ 1 + r) := by simpa using hx 1 trivial
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨f, hf_cd, hf_cs, hf_ts, hf_i, hf_m, hf_e⟩ := exists_bump_in_Ioo (by linarith : x₀ 0 - r < x₀ 0 + r)
  obtain ⟨g, hg_cd, hg_cs, hg_ts, hg_i, hg_m, hg_e⟩ := exists_bump_in_Ioo (by linarith : x₀ 1 - r < x₀ 1 + r)
  obtain ⟨hu_cs, hts0⟩ := tsupport_sep_subset_and_compact hf_ts hg_ts
  have hu_ts : tsupport (fun x : Plane => f (x 0) * g (x 1)) ⊆ Ω := hts0.trans hbox_sub
  obtain ⟨hint_u, hmass_u⟩ := integral_and_mass_sep hu_ts
  have henergy_u := energy_sep (hf_cd.of_le (by simp)) hf_cs (hg_cd.of_le (by simp)) hg_cs hu_ts
  have hu_cd : ContDiff ℝ ∞ (fun x : Plane => f (x 0) * g (x 1)) :=
    (hf_cd.comp (contDiff_apply ℝ ℝ 0)).mul (hg_cd.comp (contDiff_apply ℝ ℝ 1))
  refine ⟨fun x => f (x 0) * g (x 1), ⟨hu_cd, hu_cs, hu_ts, ?_⟩, ?_, ?_⟩
  · rw [hmass_u]; exact mul_pos hf_m hg_m
  · rw [henergy_u]; exact add_pos (mul_pos hf_e hg_m) (mul_pos hf_m hg_e)
  · rw [hint_u]; exact mul_pos hf_i hg_i

theorem polyaFunctional_le_one_of_pos_eigenvalue {Ω : Set Plane}
    (hΩ : IsConvexDomain Ω) (hlam_pos : 0 < firstEigenvalue Ω) :
    0 < torsionalRigidity Ω ∧ polyaFunctional Ω ≤ 1 := by
  obtain ⟨hvol_pos, _⟩ := volume_pos_and_lt_top_of_isConvexDomain hΩ
  obtain ⟨u₀, hu₀, he₀, hi₀⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  have hray_bdd : BddBelow {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ q = energy Ω u / squaredMass Ω u} := by
    refine ⟨0, ?_⟩
    rintro q ⟨u, hu, rfl⟩
    exact div_nonneg (energy_nonneg Ω u) hu.2.2.2.le
  have hbound : ∀ q ∈ {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
      q = (∫ x in Ω, u x) ^ 2 / energy Ω u}, q ≤ (volume Ω).toReal / firstEigenvalue Ω := by
    rintro q ⟨u, hu, he_pos, rfl⟩
    have hle_lam : firstEigenvalue Ω ≤ energy Ω u / squaredMass Ω u :=
      csInf_le hray_bdd ⟨u, hu, rfl⟩
    have hlam_mass : firstEigenvalue Ω * squaredMass Ω u ≤ energy Ω u :=
      (le_div_iff₀ hu.2.2.2).mp hle_lam
    have hcs := cauchy_schwarz_set_sq hΩ hu
    rw [div_le_div_iff₀ he_pos hlam_pos]
    calc (∫ x in Ω, u x) ^ 2 * firstEigenvalue Ω
        ≤ ((volume Ω).toReal * squaredMass Ω u) * firstEigenvalue Ω :=
          mul_le_mul_of_nonneg_right hcs hlam_pos.le
      _ = (volume Ω).toReal * (firstEigenvalue Ω * squaredMass Ω u) := by ring
      _ ≤ (volume Ω).toReal * energy Ω u :=
          mul_le_mul_of_nonneg_left hlam_mass hvol_pos.le
  have hneT : ({q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
      q = (∫ x in Ω, u x) ^ 2 / energy Ω u}).Nonempty :=
    ⟨(∫ x in Ω, u₀ x) ^ 2 / energy Ω u₀, u₀, hu₀, he₀, rfl⟩
  have htors_bdd : BddAbove {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
      q = (∫ x in Ω, u x) ^ 2 / energy Ω u} := ⟨(volume Ω).toReal / firstEigenvalue Ω, hbound⟩
  have htors_pos : 0 < torsionalRigidity Ω :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hi₀) he₀) (le_csSup htors_bdd ⟨u₀, hu₀, he₀, rfl⟩)
  have htors_le : torsionalRigidity Ω ≤ (volume Ω).toReal / firstEigenvalue Ω :=
    csSup_le hneT hbound
  refine ⟨htors_pos, ?_⟩
  unfold polyaFunctional
  rw [div_le_one hvol_pos]
  calc firstEigenvalue Ω * torsionalRigidity Ω
      ≤ firstEigenvalue Ω * ((volume Ω).toReal / firstEigenvalue Ω) :=
        mul_le_mul_of_nonneg_left htors_le hlam_pos.le
    _ = (volume Ω).toReal := mul_div_cancel₀ _ hlam_pos.ne'

end PlanarPolyaPrelim
end Prelim

section UniversalBounds
/-!
# Strict planar bounds for the Pólya functional

The argument uses the variational definitions in the statement, with no
boundary regularity beyond convexity. We construct a torsion function w
by harmonic replacement, put M = max w and U = w / M, and prove the
variational identities by testing away from the boundary.

The estimates follow the strategy of Zikang Deng, arXiv:2609.13221.
The lower bound combines the strict Payne estimate with the directional
profile bound for torsion efficiency. For the upper bound, smooth tests
in the torsion coordinate and a comparison on thin strips yield a
one-dimensional inequality for the area distribution of U.

The final assembly is in `PlanarPolya.sharp_bounds`.
-/

open MeasureTheory Set
open scoped ContDiff
open OMA.S_arxiv_2406_01778 PlanarPolyaPrelim

namespace PlanarPolya

noncomputable section

variable {Ω : Set Plane} {u : Plane → ℝ}

abbrev e₀ : Plane := Pi.single 0 1

def dx (u : Plane → ℝ) (x : Plane) : ℝ := fderiv ℝ u x e₀

def density (u : Plane → ℝ) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2

lemma dx_cont (hu : ContDiff ℝ ∞ u) : Continuous (dx u) :=
  (hu.continuous_fderiv (by decide)).clm_apply continuous_const

lemma density_cont (hu : ContDiff ℝ ∞ u) : Continuous (density u) := by
  apply continuous_finsetSum
  intro i _
  exact ((hu.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2

lemma dx_sq_le (x : Plane) : dx u x ^ 2 ≤ density u x := by
  unfold density
  rw [Fin.sum_univ_two]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma first_moment (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Ω) :
    (∫ x in Ω, x 0 * dx u x) = - ∫ x in Ω, u x := by
  let X : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have hd : HasCompactSupport (dx u) := hc.fderiv_apply ℝ e₀
  have hi : Integrable (fun x => X x * dx u x) volume :=
    (X.continuous.mul (dx_cont hu)).integrable_of_hasCompactSupport
      (hd.mul_left (f := fun x => X x))
  have hj : Integrable (fun x => X x * u x) volume :=
    (X.continuous.mul hu.continuous).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x => X x))
  have hk : Integrable (fun x => fderiv ℝ X x e₀ * u x) volume := by
    simp only [X.fderiv]
    exact (hu.continuous.integrable_of_hasCompactSupport hc).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun x => X x) (g := u) (v := e₀) hk hi hj
    (fun x _ => X.differentiableAt) (fun x _ => hu.differentiable (by decide) x)
  have hX : X e₀ = 1 := by simp [X, e₀]
  simp only [X.fderiv, hX, one_mul] at h
  have hsu : Function.support u ⊆ Ω := (subset_tsupport u).trans hs
  have hsd : Function.support (fun x : Plane => x 0 * dx u x) ⊆ Ω := by
    intro x hx
    by_contra ho
    have hn : x ∉ tsupport u := fun hy => ho (hs hy)
    have hd0 : fderiv ℝ u x = 0 := by
      simpa using (notMem_tsupport_iff_eventuallyEq.mp hn).fderiv_eq (𝕜 := ℝ)
    apply hx
    simp [dx, hd0]
  rw [setIntegral_eq_integral_of_support_subset hsd,
    setIntegral_eq_integral_of_support_subset hsu]
  exact h

lemma second_moment (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ Ω) :
    (∫ x in Ω, x 0 * (2 * u x * dx u x)) = -squaredMass Ω u := by
  have hts : tsupport (fun x => u x ^ 2) ⊆ Ω := by
    apply Set.Subset.trans _ hs
    exact tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) u
  have hcs : HasCompactSupport (fun x => u x ^ 2) :=
    hc.comp_left (zero_pow two_ne_zero)
  have h := first_moment (hu.pow 2) hcs hts
  have hd : ∀ x, dx (fun y => u y ^ 2) x = 2 * u x * dx u x := by
    intro x
    unfold dx
    rw [fderiv_fun_pow 2 (hu.differentiable (by decide) x)]
    simp [nsmul_eq_mul]
  simpa only [hd, squaredMass] using h

/-- A completed square integrating the first moments of u and u².
The choice b = 1/2, c = 0 proves a Poincaré estimate. -/
lemma square_bound (hΩ : IsConvexDomain Ω) (hu : DirichletTest Ω u)
    {R : ℝ} (hR : ∀ x ∈ Ω, |x 0| ≤ R) (b c : ℝ) :
    0 ≤ b * (b - 1) * squaredMass Ω u - 2 * (b - 1) * c * (∫ x in Ω, u x) +
      c ^ 2 * (volume Ω).toReal + R ^ 2 * energy Ω u := by
  have hfin := (volume_pos_and_lt_top_of_isConvexDomain hΩ).2
  letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  obtain ⟨hd, hc, hs, _⟩ := hu
  have hi : IntegrableOn u Ω := (hd.continuous.integrable_of_hasCompactSupport hc).integrableOn
  have hsq : IntegrableOn (fun x => u x ^ 2) Ω :=
    ((hd.continuous.pow 2).integrable_of_hasCompactSupport
      (hc.comp_left (zero_pow two_ne_zero))).integrableOn
  have hp : IntegrableOn (fun x : Plane => x 0 * dx u x) Ω :=
    (((continuous_apply 0).mul (dx_cont hd)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ e₀).mul_left (f := fun x : Plane => x 0))).integrableOn
  have hq : IntegrableOn (fun x : Plane => x 0 * (2 * u x * dx u x)) Ω := by
    have hs' : HasCompactSupport (fun x => 2 * u x * dx u x) :=
      (hc.fderiv_apply ℝ e₀).mul_left (f := fun x => 2 * u x)
    exact (((continuous_apply 0).mul ((continuous_const.mul hd.continuous).mul
      (dx_cont hd))).integrable_of_hasCompactSupport
        (hs'.mul_left (f := fun x : Plane => x 0))).integrableOn
  have he : IntegrableOn (density u) Ω := ((density_cont hd).continuousOn.integrableOn_compact hΩ.2.2.1.isCompact_closure).mono_set subset_closure
  have hK : Integrable (fun _ : Plane => c ^ 2) (volume.restrict Ω) := integrable_const _
  have nonneg : 0 ≤ ∫ x in Ω, b ^ 2 * (u x ^ 2) - (2 * b * c) * u x + c ^ 2 +
          b * (x 0 * (2 * u x * dx u x)) - (2 * c) * (x 0 * dx u x) +
          R ^ 2 * density u x := by
    apply setIntegral_nonneg hΩ.1.measurableSet
    intro x hx
    have hb : (x 0) ^ 2 ≤ R ^ 2 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hR x hx) 2
    have hmajor : (x 0) ^ 2 * dx u x ^ 2 ≤ R ^ 2 * density u x :=
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (dx_sq_le x) (sq_nonneg _))
    linarith only [hmajor, sq_nonneg (b * u x - c + x 0 * dx u x)]
  unfold IntegrableOn at hi hsq hp hq he
  have hA := (hsq.const_mul (b ^ 2)).sub (hi.const_mul (2 * b * c))
  have hB := (hA.add hK).add (hq.const_mul b)
  erw [integral_add (hB.sub (hp.const_mul _)) (he.const_mul _),
    integral_sub hB (hp.const_mul _), integral_add (hA.add hK) (hq.const_mul _),
    integral_add hA hK, integral_sub (hsq.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const, integral_const_mul,
    integral_const_mul, integral_const_mul, first_moment hd hc hs,
    second_moment hd hc hs, smul_eq_mul, Measure.real] at nonneg
  unfold squaredMass energy
  unfold density squaredMass at nonneg
  linarith only [nonneg]

lemma bounded_width (hΩ : IsConvexDomain Ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ω, |x 0| ≤ R := by
  obtain ⟨C, hC⟩ := hΩ.2.2.1.exists_norm_le
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x hx
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x (0 : Fin 2)).trans ((hC x hx).trans (le_max_left _ _))

theorem firstEigenvalue_pos (hΩ : IsConvexDomain Ω) : 0 < firstEigenvalue Ω := by
  obtain ⟨R, hR, hw⟩ := bounded_width hΩ
  obtain ⟨v, hv, _, _⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  refine lt_of_lt_of_le (show 0 < 1 / (4 * R ^ 2) by positivity) ?_
  unfold firstEigenvalue
  refine le_csInf ⟨_, v, hv, rfl⟩ ?_
  rintro q ⟨u, hu, rfl⟩
  rw [div_le_div_iff₀ (by positivity) hu.2.2.2]
  linarith only [square_bound hΩ hu hw (1/2) 0]

lemma spectral_bound (hu : DirichletTest Ω u) :
    firstEigenvalue Ω * squaredMass Ω u ≤ energy Ω u := by
  rw [← le_div_iff₀ hu.2.2.2]
  unfold firstEigenvalue
  refine csInf_le ?_ ⟨u, hu, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact div_nonneg (energy_nonneg Ω v) hv.2.2.2.le

lemma bound_rigidity (hΩ : IsConvexDomain Ω) {B : ℝ}
    (hb : ∀ v, DirichletTest Ω v → 0 < energy Ω v →
        (∫ x in Ω, v x) ^ 2 ≤ B * energy Ω v) :
    torsionalRigidity Ω ≤ B := by
  obtain ⟨v, hv, he, _⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  unfold torsionalRigidity
  refine csSup_le ⟨_, v, hv, he, rfl⟩ ?_
  rintro _ ⟨w, hw, hp, rfl⟩
  exact (div_le_iff₀ hp).mpr (hb w hw hp)

lemma torsion_trial (hΩ : IsConvexDomain Ω) (hu : DirichletTest Ω u) :
    (∫ x in Ω, u x) ^ 2 ≤ torsionalRigidity Ω * energy Ω u := by
  have hl := firstEigenvalue_pos hΩ
  have he := lt_of_lt_of_le (mul_pos hl hu.2.2.2) (spectral_bound hu)
  rw [← div_le_iff₀ he]
  unfold torsionalRigidity
  refine le_csSup ?_ ⟨u, hu, he, rfl⟩
  refine ⟨(volume Ω).toReal / firstEigenvalue Ω, ?_⟩
  rintro _ ⟨v, hv, hp, rfl⟩
  rw [div_le_div_iff₀ hp hl]
  calc
    _ ≤ ((volume Ω).toReal * squaredMass Ω v) * firstEigenvalue Ω :=
      mul_le_mul_of_nonneg_right (cauchy_schwarz_set_sq hΩ hv) hl.le
    _ = (volume Ω).toReal * (firstEigenvalue Ω * squaredMass Ω v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (spectral_bound hv) ENNReal.toReal_nonneg

def D (i : Fin 2) (u : Plane → ℝ) (x : Plane) : ℝ :=
  fderiv ℝ u x (Pi.single i (1 : ℝ))

def bil (v u : Plane → ℝ) (x : Plane) : ℝ :=
  D 0 v x * D 0 u x + D 1 v x * D 1 u x

def lap (u : Plane → ℝ) (x : Plane) : ℝ :=
  D 0 (D 0 u) x + D 1 (D 1 u) x

lemma d_cont (hu : ContDiff ℝ 1 u) (i : Fin 2) : Continuous (D i u) :=
  (hu.continuous_fderiv (by decide)).clm_apply continuous_const

lemma d_supp (hu : tsupport u ⊆ Ω) (i : Fin 2) :
    tsupport (D i u) ⊆ Ω :=
  (tsupport_fderiv_apply_subset ℝ _).trans hu

lemma d_on {v : Plane → ℝ} (ho : IsOpen Ω)
    (hv : ContDiffOn ℝ 1 v Ω) (i : Fin 2) : ContinuousOn (D i v) Ω :=
  (hv.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply continuousOn_const

lemma d_smooth {v : Plane → ℝ} (ho : IsOpen Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) (i : Fin 2) : ContDiffOn ℝ ∞ (D i v) Ω :=
  (hv.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

lemma mul_integrable {v : Plane → ℝ} (ho : IsOpen Ω)
    (hu : Continuous u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω)
    (hv : ContinuousOn v Ω) : Integrable (fun x => u x * v x) volume := by
  refine Continuous.integrable_of_hasCompactSupport ?_ (hc.mul_right (f' := v))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hu.continuousAt.mul (hv.continuousAt (ho.mem_nhds hx))
  · have hn := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport u from fun h => hx (hs h))
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hn] with y hy
    simp [hy]

lemma ibp {v : Plane → ℝ} (ho : IsOpen Ω) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω)
    (hv : ContDiffOn ℝ 1 v Ω) (i : Fin 2) :
    (∫ x in Ω, u x * D i v x) = - ∫ x in Ω, D i u x * v x := by
  have h1 := mul_integrable ho (d_cont hu i) (hc.fderiv_apply ℝ _)
    (d_supp hs i) hv.continuousOn
  have h2 := mul_integrable ho hu.continuous hc hs (d_on ho hv i)
  have h3 := mul_integrable ho hu.continuous hc hs hv.continuousOn
  have hs1 : Function.support (fun x => u x * D i v x) ⊆ Ω :=
    (Function.support_mul_subset_left u (D i v)).trans ((subset_tsupport _).trans hs)
  have hs2 : Function.support (fun x => D i u x * v x) ⊆ Ω :=
    (Function.support_mul_subset_left (D i u) v).trans ((subset_tsupport _).trans (d_supp hs i))
  rw [setIntegral_eq_integral_of_support_subset hs1,
      setIntegral_eq_integral_of_support_subset hs2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := u) (g := v) (v := Pi.single i (1 : ℝ)) h1 h2 h3
    (fun x _ => hu.differentiable_one x)
    (fun x hx => (hv.contDiffAt (ho.mem_nhds (hs hx))).differentiableAt_one)

lemma d_one {v : Plane → ℝ} (ho : IsOpen Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (i : Fin 2) : ContDiffOn ℝ 1 (D i v) Ω :=
  (hv.fderiv_of_isOpen ho (by decide)).clm_apply contDiffOn_const

lemma ibp_sum {v : Plane → ℝ} (ho : IsOpen Ω) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω)
    (hv : ContDiffOn ℝ 2 v Ω) :
    (∫ x in Ω, u x * lap v x) = - ∫ x in Ω, bil u v x := by
  have hd (i : Fin 2) : ContDiffOn ℝ 1 (D i v) Ω :=
    d_one ho hv i
  have hi (i : Fin 2) :=
    (mul_integrable ho hu.continuous hc hs (d_on ho (hd i) i)).integrableOn (s := Ω)
  have hj (i : Fin 2) :=
    (mul_integrable ho (d_cont hu i) (hc.fderiv_apply ℝ _) (d_supp hs i)
      (hd i).continuousOn).integrableOn (s := Ω)
  simp only [lap, mul_add, bil]
  rw [integral_add (hi 0) (hi 1), integral_add (hj 0) (hj 1),
      ibp ho hu hc hs (hd 0) 0, ibp ho hu hc hs (hd 1) 1]
  ring

structure UnitTorsion (Ω : Set Plane) (M : ℝ) (U : Plane → ℝ) : Prop where
  region : IsConvexDomain Ω
  mpos : 0 < M
  cont : Continuous U
  smooth : ContDiffOn ℝ ∞ U Ω
  zero : ∀ x ∉ Ω, U x = 0
  pos : ∀ x ∈ Ω, 0 < U x
  le : ∀ x ∈ Ω, U x ≤ 1
  equation : ∀ x ∈ Ω, M * lap U x = -1

variable {M : ℝ} {U : Plane → ℝ}

lemma UnitTorsion.weak (ht : UnitTorsion Ω M U) (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    M * (∫ x in Ω, bil u U x) = ∫ x in Ω, u x := by
  have hg := ibp_sum ht.region.1 hu hc hs (ht.smooth.of_le (by decide))
  calc
    _ = - (M * (∫ x in Ω, u x * lap U x)) := by rw [hg]; ring
    _ = _ := by
      rw [← integral_const_mul, ← integral_neg]
      refine setIntegral_congr_fun ht.region.1.measurableSet ?_
      intro x hx
      dsimp
      linear_combination -u x * ht.equation x hx

lemma compact_comp {f : ℝ → ℝ} {δ : ℝ} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω)
    (huc : Continuous u) (hu : ContDiffOn ℝ ∞ u Ω)
    (hz : ∀ x ∉ Ω, u x = 0)
    (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ) (hzero : ∀ t ≤ δ, f t = 0) :
    ContDiff ℝ ∞ (f ∘ u) ∧ HasCompactSupport (f ∘ u) ∧ tsupport (f ∘ u) ⊆ Ω := by
  have hsub : tsupport (f ∘ u) ⊆ {x | δ ≤ u x} := by
    refine closure_minimal ?_ (isClosed_le continuous_const huc)
    intro x hx
    exact le_of_not_ge (fun h => hx (hzero _ h))
  have hs : tsupport (f ∘ u) ⊆ Ω := by
    intro x hx
    by_contra h
    have ha : δ ≤ u x := hsub hx
    exact hδ.not_ge ((hz x h) ▸ ha)
  refine ⟨?_, ((hb.subset hs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) subset_closure), hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact hf.contDiffAt.comp x (hu.contDiffAt (ho.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))

def prim (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, f s

lemma prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (prim f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

lemma prim_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (prim f) := by
  rw [contDiff_infty_iff_deriv]
  have he : deriv (prim f) = f := funext fun t => (prim_deriv hf.continuous t).deriv
  exact ⟨fun t => (prim_deriv hf.continuous t).differentiableAt, he.symm ▸ hf⟩

lemma prim_vanish {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hzero : ∀ t ≤ δ, f t = 0) :
    ∀ t ≤ δ, prim f t = 0 := by
  intro t ht
  calc
    _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hzero s (hs.2.trans (max_le hδ.le ht))
    _ = 0 := by simp

lemma UnitTorsion.test {f : ℝ → ℝ} {δ : ℝ} (ht : UnitTorsion Ω M U)
    (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ) (hz : ∀ t ≤ δ, f t = 0) :
    ContDiff ℝ ∞ (prim f ∘ U) ∧ HasCompactSupport (prim f ∘ U) ∧
      tsupport (prim f ∘ U) ⊆ Ω :=
  compact_comp ht.region.1 ht.region.2.2.1 ht.cont ht.smooth ht.zero (prim_smooth hf)
    hδ (prim_vanish hδ hz)

lemma D_comp {f : ℝ → ℝ} {x : Plane} {k : ℝ} (hf : HasDerivAt f k (u x))
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    D i (f ∘ u) x = k * D i u x := by
  unfold D
  rw [(hf.comp_hasFDerivAt x hu.hasFDerivAt).fderiv]
  rfl

lemma UnitTorsion.diff (ht : UnitTorsion Ω M U) {x : Plane} (hx : x ∈ Ω) :
    DifferentiableAt ℝ U x :=
  (ht.smooth.contDiffAt (ht.region.1.mem_nhds hx)).differentiableAt (by decide)

theorem UnitTorsion.energy_test {f : ℝ → ℝ} {δ : ℝ} (ht : UnitTorsion Ω M U)
    (hf : ContDiff ℝ ∞ f) (hδ : 0 < δ) (hz : ∀ t ≤ δ, f t = 0) :
    M * energy Ω (prim f ∘ U) = ∫ x in Ω, prim (fun t => f t ^ 2) (U x) := by
  have hsq : ContDiff ℝ ∞ (fun t => f t ^ 2) := hf.pow 2
  obtain ⟨hd, hc, hs⟩ := ht.test hsq hδ (by intro t h; simp [hz t h])
  refine Eq.trans ?_ (ht.weak (hd.of_le (by decide)) hc hs)
  apply congrArg (M * ·)
  unfold energy
  refine setIntegral_congr_fun ht.region.1.measurableSet ?_
  intro x hx
  change (∑ i : Fin 2, D i (prim f ∘ U) x ^ 2) = bil (prim (fun t => f t ^ 2) ∘ U) U x
  rw [Fin.sum_univ_two]
  change D 0 (prim f ∘ U) x ^ 2 + D 1 (prim f ∘ U) x ^ 2 = _
  simp only [bil, D_comp (prim_deriv hf.continuous (U x)) (ht.diff hx),
    D_comp (prim_deriv hsq.continuous (U x)) (ht.diff hx)]
  ring

lemma spectral_general (hΩ : IsConvexDomain Ω)
    (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    firstEigenvalue Ω * squaredMass Ω u ≤ energy Ω u := by
  rcases (squaredMass_nonneg Ω u).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact energy_nonneg Ω u
  exact spectral_bound ⟨hd, hc, hs, h⟩

lemma UnitTorsion.rayleigh (ht : UnitTorsion Ω M U)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∃ δ : ℝ, 0 < δ ∧ ∀ t ≤ δ, f t = 0) :
    firstEigenvalue Ω * M * (∫ x in Ω, (∫ t in (0 : ℝ)..U x, f t) ^ 2) ≤
      ∫ x in Ω, ∫ t in (0 : ℝ)..U x, f t ^ 2 := by
  obtain ⟨δ, hδ, hz⟩ := hz
  obtain ⟨hd, hc, hs⟩ := ht.test hf hδ hz
  rw [mul_comm (firstEigenvalue Ω) M, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (spectral_general ht.region hd hc hs) ht.mpos.le).trans_eq
    (ht.energy_test hf hδ hz)

lemma prod_d {v : Plane → ℝ} {x : Plane}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    D i (fun y => u y * v y) x = u x * D i v x + v x * D i u x := by
  simp [D, fderiv_fun_mul hu hv, smul_eq_mul]

/-- Picone inequality. The quotient needs to be smooth only on the support
of the test function, so no boundary regularity is needed. -/
lemma picone {v : Plane → ℝ} (ho : IsOpen Ω) (hu : DirichletTest Ω u)
    (hv : ContDiffOn ℝ 2 v Ω) (hp : ∀ x ∈ Ω, 0 < v x)
    {g : Plane → ℝ} (hg : IntegrableOn g Ω)
    (h : ∀ x ∈ Ω, g x ≤ -(u x * (u x / v x) * lap v x)) :
    (∫ x in Ω, g x) ≤ energy Ω u := by
  let q := fun x => u x / v x
  let w := fun x => u x * q x
  obtain ⟨hd, hc, hs, _⟩ := hu
  have hv1 : ContDiffOn ℝ 1 v Ω := hv.of_le (by decide)
  have hud : ContDiff ℝ 1 u := hd.of_le (by decide)
  have hqd : ContDiffOn ℝ 1 q Ω := hud.contDiffOn.div hv1 (fun x hx => (hp x hx).ne')
  have hws : tsupport w ⊆ Ω := tsupport_mul_subset_left.trans hs
  have hwc : HasCompactSupport w := hc.mul_right (f' := q)
  have hwd : ContDiff ℝ 1 w := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Ω
    · exact hud.contDiffAt.mul (hqd.contDiffAt (ho.mem_nhds hx))
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h' => hx (hws h')))
  have hlap : ContinuousOn (lap v) Ω :=
    (d_on ho (d_one ho hv 0) 0).add (d_on ho (d_one ho hv 1) 1)
  have hi := mul_integrable ho hwd.continuous hwc hws hlap
  have hb (i : Fin 2) :=
    mul_integrable ho (d_cont hwd i) (hwc.fderiv_apply ℝ _) (d_supp hws i)
      (d_one ho hv i).continuousOn
  have hj : IntegrableOn (bil w v) Ω := ((hb 0).add (hb 1)).integrableOn
  have hk : IntegrableOn (density u) Ω := by
    have hs' : HasCompactSupport (density u) := by
      refine HasCompactSupport.of_support_subset_isCompact hc ?_
      intro x hx
      by_contra hn
      apply hx
      simp [density, fderiv_of_notMem_tsupport ℝ hn]
    exact ((density_cont hd).integrable_of_hasCompactSupport hs').integrableOn
  calc
    _ ≤ ∫ x in Ω, -(w x * lap v x) :=
      setIntegral_mono_on hg (hi.neg.integrableOn) ho.measurableSet h
    _ = ∫ x in Ω, bil w v x := by
      rw [integral_neg, ibp_sum ho hwd hwc hws hv, neg_neg]
    _ ≤ energy Ω u := by
      apply setIntegral_mono_on hj hk ho.measurableSet
      intro x hx
      have hdx := hud.differentiable_one x
      have hdq := (hqd.contDiffAt (ho.mem_nhds hx)).differentiableAt_one
      have hdv := (hv1.contDiffAt (ho.mem_nhds hx)).differentiableAt_one
      have heq : (fun y => v y * q y) =ᶠ[nhds x] u := by
        filter_upwards [ho.mem_nhds hx] with y hy using mul_div_cancel₀ _ (hp y hy).ne'
      have hq0 : v x * q x = u x := heq.eq_of_nhds
      have part (i : Fin 2) : D i w x * D i v x ≤ (D i u x) ^ 2 := by
        have hvq := prod_d hdv hdq i
        have he : D i (fun y => v y * q y) x = D i u x := by
          unfold D
          rw [heq.fderiv_eq]
        rw [he] at hvq
        change D i (fun y => u y * q y) x * D i v x ≤ _
        rw [prod_d hdx hdq, hvq, ← hq0]
        linarith only [sq_nonneg (v x * D i q x)]
      unfold bil density
      rw [Fin.sum_univ_two]
      exact add_le_add (part 0) (part 1)

theorem barta (hΩ : IsConvexDomain Ω) (v : Plane → ℝ)
    (hv : ContDiffOn ℝ 2 v Ω) (hp : ∀ x ∈ Ω, 0 < v x) (c : ℝ)
    (hc : ∀ x ∈ Ω, c * v x ≤ -lap v x) : c ≤ firstEigenvalue Ω := by
  obtain ⟨v₀, hv₀, _, _⟩ := exists_dirichletTest_pos hΩ.1 hΩ.2.1
  unfold firstEigenvalue
  refine le_csInf ⟨_, v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [le_div_iff₀ hw.2.2.2]
  unfold squaredMass
  rw [← integral_const_mul]
  refine picone hΩ.1 hw hv hp ?_ ?_
  · exact (((hw.1.continuous.pow 2).integrable_of_hasCompactSupport
      (hw.2.1.comp_left (zero_pow two_ne_zero))).const_mul _).integrableOn
  intro x hx
  have hp' := hp x hx
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (hc x hx) (sq_nonneg (w x))]

lemma integrable_region (hΩ : IsConvexDomain Ω) (hu : Continuous u) :
    IntegrableOn u Ω :=
  (hu.continuousOn.integrableOn_compact hΩ.2.2.1.isCompact_closure).mono_set subset_closure

lemma UnitTorsion.upper_trial (ht : UnitTorsion Ω M U) (hu : DirichletTest Ω u)
    (a : ℝ) :
    2 * a * (∫ x in Ω, u x) - a ^ 2 * (∫ x in Ω, U x) ≤ M * energy Ω u := by
  have h := picone ht.region.1 hu (ht.smooth.of_le (by decide)) ht.pos
    (g := fun x => (2 * a * u x - a ^ 2 * U x) / M)
    (integrable_region ht.region (by have := hu.1.continuous; have := ht.cont; fun_prop))
    (by
      intro x hx
      have hm := ht.mpos
      have hp := ht.pos x hx
      have he := ht.equation x hx
      field_simp
      linarith only [congrArg (fun t => u x ^ 2 * t) he, sq_nonneg (u x - a * U x)])
  rw [integral_div, integral_sub (((integrable_region ht.region hu.1.continuous) :
      Integrable u (volume.restrict Ω)).const_mul _)
      (((integrable_region ht.region ht.cont) : Integrable U (volume.restrict Ω)).const_mul _),
      integral_const_mul, integral_const_mul, div_le_iff₀ ht.mpos] at h
  rwa [mul_comm M]

theorem UnitTorsion.upper (ht : UnitTorsion Ω M U) :
    torsionalRigidity Ω ≤ M * (∫ x in Ω, U x) := by
  apply bound_rigidity ht.region
  intro v hv he
  let I := ∫ x in Ω, v x
  let J := ∫ x in Ω, U x
  have hJ : 0 < J := by
    obtain ⟨z, hz⟩ := ht.region.2.1
    have hsup : Function.support U ⊆ Ω := by
      intro x hx
      exact by_contra fun hn => hx (ht.zero x hn)
    have hnonneg : 0 ≤ U := by
      intro x
      by_cases hx : x ∈ Ω
      · exact (ht.pos x hx).le
      exact (ht.zero x hx).ge
    have hcs : HasCompactSupport U :=
      HasCompactSupport.of_support_subset_isCompact ht.region.2.2.1.isCompact_closure
        (hsup.trans subset_closure)
    unfold J
    rw [setIntegral_eq_integral_of_support_subset hsup]
    exact ht.cont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs hnonneg (ht.pos z hz).ne'
  have h : 2 * (I / J) * I - (I / J) ^ 2 * J ≤ M * energy Ω v :=
    ht.upper_trial hv (I / J)
  change I ^ 2 ≤ M * J * energy Ω v
  field_simp at h
  linarith only [h]

def ramp (δ : ℝ) (t : ℝ) : ℝ := Real.smoothTransition ((t - δ) / δ)

lemma ramp_smooth (δ : ℝ) : ContDiff ℝ ∞ (ramp δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (t - δ) / δ))

lemma ramp_zero {δ : ℝ} (hd : 0 < δ) : ∀ t ≤ δ, ramp δ t = 0 :=
  fun _ h => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) hd.le)

lemma ramp_one {δ t : ℝ} (hd : 0 < δ) (ht : 2 * δ ≤ t) : ramp δ t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hd).mpr (by linarith))

lemma prim_ramp_lb {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) :
    t - 2 * δ ≤ prim (ramp δ) t := by
  have hn (x : ℝ) : 0 ≤ ramp δ x := Real.smoothTransition.nonneg _
  have hi := (ramp_smooth δ).continuous
  by_cases h : 2 * δ ≤ t
  · unfold prim
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable 0 (2*δ)) (hi.intervalIntegrable _ t)]
    have h1 : (∫ x in 2 * δ..t, ramp δ x) = ∫ _ in 2 * δ..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h]
      exact fun _ hx => ramp_one hd hx.1
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (by positivity)
      (fun x _ => hn x))
  exact (sub_nonpos.mpr (le_of_not_ge h)).trans
    (intervalIntegral.integral_nonneg ht (fun x _ => hn x))

lemma prim_ramp_sq {δ t : ℝ} (ht : 0 ≤ t) :
    prim (fun x => ramp δ x ^ 2) t ≤ prim (ramp δ) t := by
  have hi := (ramp_smooth δ).continuous
  apply intervalIntegral.integral_mono_on ht ((hi.pow 2).intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)
  intro x _
  exact pow_le_of_le_one (show 0 ≤ ramp δ x from Real.smoothTransition.nonneg _)
    (show ramp δ x ≤ 1 from Real.smoothTransition.le_one _) (by decide)

lemma rigidity_general (hΩ : IsConvexDomain Ω)
    (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    (∫ x in Ω, u x) ^ 2 ≤ torsionalRigidity Ω * energy Ω u := by
  rcases (squaredMass_nonneg Ω u).eq_or_lt with h|h
  · have hn : 0 ≤ fun x => u x ^ 2 := fun x => sq_nonneg _
    have hi : Integrable (fun x => u x ^ 2) volume := (hd.continuous.pow 2).integrable_of_hasCompactSupport
        (hc.comp_left (zero_pow two_ne_zero))
    have hz := (integral_eq_zero_iff_of_nonneg hn hi.integrableOn).mp h.symm
    have hzero : ∫ x in Ω, u x = 0 := by
      refine Eq.trans ?_ (show ∫ _ in Ω, (0 : ℝ) = 0 by simp)
      refine integral_congr_ae ?_
      filter_upwards [hz] with x hx
      simpa using hx
    rw [hzero, zero_pow two_ne_zero]
    exact mul_nonneg (polyaFunctional_le_one_of_pos_eigenvalue hΩ (firstEigenvalue_pos hΩ)).1.le
      (energy_nonneg _ _)
  exact torsion_trial hΩ ⟨hd, hc, hs, h⟩

lemma UnitTorsion.ramp_lb (ht : UnitTorsion Ω M U) {δ : ℝ} (hd : 0 < δ) :
    M * ((∫ x in Ω, U x) - (volume Ω).toReal * (2 * δ)) ≤ torsionalRigidity Ω := by
  let v := prim (ramp δ) ∘ U
  let w := prim (fun t => ramp δ t ^ 2) ∘ U
  obtain ⟨hvc, hvk, hvs⟩ := ht.test (ramp_smooth δ) hd (ramp_zero hd)
  have hwc : Continuous w :=
    (prim_smooth ((ramp_smooth δ).pow 2)).continuous.comp ht.cont
  have hvi := integrable_region ht.region hvc.continuous
  have hwi := integrable_region ht.region hwc
  have he : M * energy Ω v ≤ ∫ x in Ω, v x := by
    refine (ht.energy_test (ramp_smooth δ) hd (ramp_zero hd)).trans_le ?_
    exact setIntegral_mono_on hwi hvi ht.region.1.measurableSet fun x hx =>
      prim_ramp_sq (ht.pos x hx).le
  have hlow : (∫ x in Ω, U x) - (volume Ω).toReal * (2 * δ) ≤ ∫ x in Ω, v x := by
    have hi := integrable_region ht.region ht.cont
    have hj := integrable_region ht.region (continuous_const (y := 2 * δ))
    rw [← Measure.real, ← smul_eq_mul, ← setIntegral_const, ← integral_sub hi hj]
    exact setIntegral_mono_on (hi.sub hj) hvi ht.region.1.measurableSet fun x hx =>
      prim_ramp_lb hd (ht.pos x hx).le
  have hp := (polyaFunctional_le_one_of_pos_eigenvalue ht.region (firstEigenvalue_pos ht.region)).1
  refine (mul_le_mul_of_nonneg_left hlow ht.mpos.le).trans ?_
  rcases lt_or_ge 0 (∫ x in Ω, v x) with hv|hv
  · have hT := rigidity_general ht.region hvc hvk hvs
    apply le_of_mul_le_mul_right _ hv
    change M * (∫ x in Ω, v x) * (∫ x in Ω, v x) ≤ _
    change (∫ x in Ω, v x) ^ 2 ≤ torsionalRigidity Ω * energy Ω v at hT
    linarith only [mul_le_mul_of_nonneg_left hT ht.mpos.le, mul_le_mul_of_nonneg_left he hp.le]
  exact (mul_nonpos_of_nonneg_of_nonpos ht.mpos.le hv).trans hp.le

theorem UnitTorsion.rigidity (ht : UnitTorsion Ω M U) :
    torsionalRigidity Ω = M * (∫ x in Ω, U x) := by
  refine le_antisymm ht.upper ?_
  by_contra! h
  have hA := (volume_pos_and_lt_top_of_isConvexDomain ht.region).1
  have hm := ht.mpos
  let δ := (M * (∫ x in Ω, U x) - torsionalRigidity Ω) / (4 * M * (volume Ω).toReal)
  have hd : 0 < δ := div_pos (sub_pos.mpr h) (by positivity)
  have hlow := ht.ramp_lb hd
  have hmul : δ * (4 * M * (volume Ω).toReal) = M * (∫ x in Ω, U x) - torsionalRigidity Ω :=
    div_mul_cancel₀ _ (by positivity)
  linarith only [h, hlow, hmul]

open Filter Topology
variable {x : Plane} {v : Plane → ℝ}

abbrev axis (i : Fin 2) : Plane := Pi.single i 1

lemma d_at (hu : ContDiffAt ℝ 2 u x) (i : Fin 2) : ContDiffAt ℝ 1 (D i u) x :=
  (hu.fderiv_right (by decide)).clm_apply contDiffAt_const

lemma lap_congr (h : u =ᶠ[𝓝 x] v) : lap u x = lap v x := by
  have hh (i : Fin 2) : D i u =ᶠ[𝓝 x] D i v := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    unfold D
    rw [hy.fderiv_eq]
  unfold lap
  exact congrArg₂ (· + ·)
    (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis 0)) (hh 0).fderiv_eq)
    (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis 1)) (hh 1).fderiv_eq)

lemma lap_add_const (c : ℝ) : lap (fun y => u y + c) x = lap u x := by
  have h (i : Fin 2) : D i (fun y => u y + c) = D i u := by
    funext y
    simp only [D, fderiv_add_const]
  rw [lap, h, h]
  rfl

lemma lap_sub_const (c : ℝ) : lap (fun y => u y - c) x = lap u x := by
  have h (i : Fin 2) : D i (fun y => u y - c) = D i u := by
    funext y
    simp only [D, fderiv_sub_const]
  rw [lap, h, h]
  rfl

lemma lap_sum (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lap (fun y => u y + v y) x = lap u x + lap v x := by
  have hd (i : Fin 2) : D i (fun y => u y + v y) =ᶠ[𝓝 x] (fun y => D i u y + D i v y) := by
    filter_upwards [hu.eventually (by decide), hv.eventually (by decide)] with y hy hz
    unfold D
    rw [fderiv_fun_add (hy.differentiableAt (by decide)) (hz.differentiableAt (by decide))]
    rfl
  have hdd (i : Fin 2) : D i (D i (fun y => u y + v y)) x =
      D i (D i u) x + D i (D i v) x := by
    change fderiv ℝ _ x (axis i) = _
    rw [(hd i).fderiv_eq, fderiv_fun_add (d_at hu i).differentiableAt_one
        (d_at hv i).differentiableAt_one]
    rfl
  simp only [lap, hdd]
  ring

lemma lap_mul_const (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    lap (fun y => c * u y) x = c * lap u x := by
  have hd (i : Fin 2) : D i (fun y => c * u y) =ᶠ[𝓝 x] (fun y => c * D i u y) := by
    filter_upwards [hu.eventually (by decide)] with y hy
    unfold D
    rw [fderiv_const_mul (hy.differentiableAt (by decide)) c]
    rfl
  have hdd (i : Fin 2) : D i (D i (fun y => c * u y)) x = c * D i (D i u) x := by
    change fderiv ℝ _ x (axis i) = _
    rw [(hd i).fderiv_eq, fderiv_const_mul (d_at hu i).differentiableAt_one c]
    rfl
  simp only [lap, hdd, mul_add]

lemma lap_diff (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    lap (fun y => u y - v y) x = lap u x - lap v x := by
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (lap_sum hu (contDiffAt_const.mul hv : ContDiffAt ℝ 2 (fun y => (-1:ℝ) * v y) x)).trans
      (congrArg (lap u x + ·) (lap_mul_const hv (-1)))

lemma deriv2_nonpos {f : ℝ → ℝ} {t : ℝ} (h : IsLocalMax f t)
    (hc : ContinuousAt f t) : deriv (deriv f) t ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 t] (fun _ => f t) := by
    filter_upwards [h, hmin] with y hy hy' using le_antisymm hy hy'
  have h0 := hconst.deriv.deriv_eq
  simp at h0
  exact hpos.ne' h0

lemma line_deriv (x e : Plane) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • e) e t := by
  simpa using (((hasDerivAt_id' t).smul_const e).const_add x)

lemma d2_nonpos (hu : ContDiffAt ℝ 2 u x) (h : IsLocalMax u x) (i : Fin 2) :
    D i (D i u) x ≤ 0 := by
  let φ := fun t : ℝ => x + t • axis i
  have h0 : x = φ 0 := by simp [φ]
  have hc : ContinuousAt φ 0 := (line_deriv x (axis i) 0).continuousAt
  have ht : Tendsto φ (𝓝 0) (𝓝 x) := h0.symm ▸ hc
  have hm : IsLocalMax (u ∘ φ) 0 := by
    show ∀ᶠ t in 𝓝 (0:ℝ), u (φ t) ≤ u (φ 0)
    rw [← h0]
    exact ht.eventually h
  have hh : deriv (u ∘ φ) =ᶠ[𝓝 0] (D i u ∘ φ) := by
    filter_upwards [ht.eventually (hu.eventually (by decide))] with t hd
    exact ((hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (line_deriv x (axis i) t)).deriv
  have h2 : HasDerivAt (D i u ∘ φ) (D i (D i u) x) 0 :=
    (d_at hu i).differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_deriv x (axis i) 0) h0
  have h1 := deriv2_nonpos hm ((hu.continuousAt).comp_of_eq hc h0.symm)
  rwa [hh.deriv_eq, h2.deriv] at h1

lemma lap_max (hu : ContDiffAt ℝ 2 u x) (h : IsLocalMax u x) : lap u x ≤ 0 :=
  add_nonpos (d2_nonpos hu h 0) (d2_nonpos hu h 1)

lemma lap_translate (u : Plane → ℝ) (h x : Plane) :
    lap (fun y => u (y + h)) x = lap u (x + h) := by
  have he (i : Fin 2) (f : Plane → ℝ) : D i (fun y => f (y + h)) = fun y => D i f (y + h) := by
    funext y
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i))
      (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := y) h)
  unfold lap
  rw [he 0 u, he 1 u, he 0 (D 0 u), he 1 (D 1 u)]

lemma lap_const (c : ℝ) : lap (fun _ => c) x = 0 := by
  have h (i : Fin 2) : D i (fun _ => c) = (fun _ => 0) := by
    funext y; simp [D]
  rw [lap, h, h]
  simp [D]

lemma lap_coord_sq (j : Fin 2) :
    lap (fun y : Plane => (y j)^2) x = 2 := by
  let l : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have he (i : Fin 2) : D i (fun y : Plane => (y j)^2) =
      fun y => (2 * l (axis i)) * l y := by
    funext y
    change fderiv ℝ (fun z => l z ^ 2) y (axis i) = _
    rw [fderiv_fun_pow 2 l.differentiableAt, l.fderiv]
    simp [nsmul_eq_mul]
    ring
  have hd (i : Fin 2) : D i (D i (fun y : Plane => (y j)^2)) x =
      2 * l (axis i) * l (axis i) := by
    rw [he]
    unfold D
    rw [fderiv_const_mul l.differentiableAt, l.fderiv]
    rfl
  unfold lap
  rw [hd, hd]
  fin_cases j <;> simp [axis,l]

def LowerJet (f : Plane → ℝ) (x : Plane) (k : ℝ) : Prop :=
  ∃ g : Plane → ℝ, ContDiffAt ℝ 2 g x ∧ k ≤ lap g x ∧ g x = f x ∧
    ∀ᶠ y in 𝓝 x, g y ≤ f y

lemma strict_comparison {k : ℝ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hj : ∀ x ∈ Ω, LowerJet u x k) (hd : ContDiffOn ℝ 2 v Ω)
    (hlt : ∀ x ∈ Ω, lap v x < k)
    (hbd : ∀ x ∈ closure Ω, x ∉ Ω → u x ≤ v x) :
    ∀ x ∈ Ω, u x ≤ v x := by
  intro x hx
  by_contra! hgt
  obtain ⟨z, hz, hm⟩ := hb.isCompact_closure.exists_isMaxOn
    ⟨x, subset_closure hx⟩ (hu.sub hv)
  have hm' : u x - v x ≤ u z - v z := hm (subset_closure hx)
  have hz' : z ∈ Ω := by
    by_contra hn
    linarith [hbd z hz hn]
  obtain ⟨g, hg, hgk, hge, hgf⟩ := hj z hz'
  have hmax : IsLocalMax (fun y => g y - v y) z := by
    filter_upwards [ho.mem_nhds hz', hgf] with y hy hy'
    change g y - v y ≤ g z - v z
    rw [hge]
    exact (sub_le_sub hy' le_rfl).trans (hm (subset_closure hy))
  have hzv := hd.contDiffAt (ho.mem_nhds hz')
  have hlt' := lap_max (hg.sub hzv) hmax
  rw [lap_diff hg hzv] at hlt'
  linarith [hlt z hz']

lemma jet_comparison {k : ℝ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hj : ∀ x ∈ Ω, LowerJet u x k) (hd : ContDiffOn ℝ 2 v Ω)
    (hle : ∀ x ∈ Ω, lap v x ≤ k)
    (hbd : ∀ x ∈ closure Ω, x ∉ Ω → u x ≤ v x) :
    ∀ x ∈ Ω, u x ≤ v x := by
  intro x hx
  by_contra! hgt
  let q := fun y : Plane => (y 0)^2
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  obtain ⟨z, _, hm⟩ := hb.isCompact_closure.exists_isMaxOn
    ⟨x, subset_closure hx⟩ hq.continuous.continuousOn
  let g := fun y => (q z + 1) - q y
  have hg : ContDiff ℝ 2 g := contDiff_const.sub hq
  have hp : ∀ y ∈ closure Ω, 0 < g y := by
    intro y hy
    exact sub_pos.mpr ((hm hy).trans_lt (lt_add_one _))
  have hgx := hp x (subset_closure hx)
  let ε := (u x - v x) / (2 * g x)
  have he : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
  have hl (y : Plane) (hy : y ∈ Ω) : lap (fun z => v z + ε * g z) y < k := by
    have hlg : lap g y = -2 := by
      unfold g
      rw [lap_diff contDiffAt_const hq.contDiffAt, lap_const]
      simp [q, lap_coord_sq]
    rw [lap_sum (hd.contDiffAt (ho.mem_nhds hy)) (contDiffAt_const.mul hg.contDiffAt),
      lap_mul_const hg.contDiffAt, hlg]
    linarith [hle y hy]
  have h := strict_comparison ho hb hu (hv.add (continuousOn_const.mul hg.continuous.continuousOn))
    hj (hd.add (contDiffOn_const.mul hg.contDiffOn)) hl
    (fun y hy hh => (hbd y hy hh).trans (le_add_of_nonneg_right (mul_pos he (hp y hy)).le)) x hx
  change u x ≤ v x + ε * g x at h
  have heq : ε * (2 * g x) = (u x - v x) := div_mul_cancel₀ _ (by positivity)
  linarith

theorem max_comparison (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : ContinuousOn u (closure Ω)) (hv : ContinuousOn v (closure Ω))
    (hud : ContDiffOn ℝ 2 u Ω) (hvd : ContDiffOn ℝ 2 v Ω)
    (hlap : ∀ x ∈ Ω, lap v x ≤ lap u x)
    (hbd : ∀ x ∈ closure Ω, x ∉ Ω → u x ≤ v x) :
    ∀ x ∈ Ω, u x ≤ v x := by
  have hdiff : ContDiffOn ℝ 2 (fun y => u y - v y) Ω := hud.sub hvd
  have hj (y : Plane) (hy : y ∈ Ω) : LowerJet (fun y => u y - v y) y 0 := by
    refine ⟨_, hdiff.contDiffAt (ho.mem_nhds hy), ?_, rfl, Eventually.of_forall fun _ => le_rfl⟩
    rw [lap_diff (hud.contDiffAt (ho.mem_nhds hy)) (hvd.contDiffAt (ho.mem_nhds hy))]
    exact sub_nonneg.mpr (hlap y hy)
  intro x hx
  exact sub_nonpos.mp (jet_comparison ho hb (hu.sub hv) continuousOn_const hj
    contDiffOn_const (fun _ _ => (lap_const 0).le)
    (fun y hy hn => sub_nonpos.mpr (hbd y hy hn)) x hx)

lemma two_coordinates (y : Plane) :
    y = (y 0) • axis 0 + (y 1) • axis 1 := by
  ext i
  fin_cases i <;> simp [axis]

lemma normal_le (l : Plane →L[ℝ] ℝ) (y : Plane) :
    |l y| ≤ (|l (axis 0)| + |l (axis 1)|) * ‖y‖ := by
  have h : l y = y 0 * l (axis 0) + y 1 * l (axis 1) := by
    exact (congrArg l (two_coordinates y)).trans (by simp [smul_eq_mul])
  rw [h, add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, mul_comm |y 0|, mul_comm |y 1|]
  have hh (i : Fin 2) : |y i| ≤ ‖y‖ := by simpa using norm_le_pi_norm y i
  exact add_le_add (mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hh _) (abs_nonneg _))

lemma separating_normal (hΩ : IsConvexDomain Ω) {y : Plane} (hy : y ∉ Ω) :
    ∃ l : Plane →L[ℝ] ℝ, (∀ z ∈ Ω, l y < l z) ∧
      (∀ z, |l z| ≤ ‖z‖) ∧ 1 ≤ 2 * (l (axis 0) ^ 2 + l (axis 1) ^ 2) := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hΩ.2.2.2 hΩ.1 hy
  let C := |f (axis 0)| + |f (axis 1)|
  have hp : 0 < C := by
    obtain ⟨z, hz⟩ := hΩ.2.1
    have he := normal_le f (z - y)
    rw [map_sub, abs_of_pos (sub_pos.mpr (hf z hz))] at he
    by_contra! hc
    exact (sub_pos.mpr (hf z hz)).not_ge
      (he.trans (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)))
  let l := C⁻¹ • f
  have heq : |l (axis 0)| + |l (axis 1)| = 1 := by
    simp only [l, ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hp), ← mul_add]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨l, fun z hz => mul_lt_mul_of_pos_left (hf z hz) (inv_pos.mpr hp), ?_, ?_⟩
  · intro z
    simpa only [heq, one_mul] using normal_le l z
  have ht := sq_nonneg (|l (axis 0)| - |l (axis 1)|)
  have he := congrArg (fun t : ℝ => t ^ 2) heq
  rw [sub_sq, sq_abs, sq_abs] at ht
  rw [add_sq, sq_abs, sq_abs] at he
  linarith

def wall (l : Plane →L[ℝ] ℝ) (y : Plane) (B : ℝ) (z : Plane) : ℝ :=
  2 * ((l z - l y) * (B - (l z - l y)))

lemma wall_smooth (l : Plane →L[ℝ] ℝ) (y : Plane) (B : ℝ) :
    ContDiff ℝ 2 (wall l y B) := by
  unfold wall
  fun_prop

lemma wall_lap (l : Plane →L[ℝ] ℝ) (y : Plane) (B : ℝ) :
    lap (wall l y B) x = -4 * (l (axis 0) ^ 2 + l (axis 1) ^ 2) := by
  let g := fun z => (l z - l y) * (B - (l z - l y))
  have hd : ContDiff ℝ 2 g := by unfold g; fun_prop
  have dg (i : Fin 2) : D i g =
      fun z => (-2 * l (axis i)) * l z + (B + 2 * l y) * l (axis i) := by
    funext z
    unfold g
    rw [prod_d (l.differentiableAt.sub_const _) (by fun_prop)]
    simp only [D, fderiv_sub_const, fderiv_const_sub, l.fderiv,
      ContinuousLinearMap.neg_apply, axis]
    ring
  have ddg (i : Fin 2) : D i (D i g) x = -2 * l (axis i) * l (axis i) := by
    rw [dg]
    unfold D
    rw [fderiv_add_const, fderiv_const_mul l.differentiableAt, l.fderiv]
    rfl
  change lap (fun z => 2 * g z) x = _
  rw [lap_mul_const hd.contDiffAt, lap, ddg, ddg]
  ring

structure Minor (Ω : Set Plane) (u : Plane → ℝ) : Prop where
  cont : Continuous u
  outside : ∀ x ∉ Ω, u x ≤ 0
  lower : ∀ x, LowerJet u x (-1)

lemma zero_minor : Minor Ω (fun _ => 0) :=
  ⟨continuous_const, fun _ _ => le_rfl, fun x =>
    ⟨_, contDiffAt_const, (lap_const 0).symm ▸ (by norm_num : (-1:ℝ) ≤ 0),
     rfl, Eventually.of_forall fun _ => le_rfl⟩⟩

lemma Minor.max (hu : Minor Ω u) (hv : Minor Ω v) :
    Minor Ω (fun y => max (u y) (v y)) := by
  refine ⟨hu.cont.max hv.cont, fun y hy => max_le (hu.outside y hy) (hv.outside y hy), ?_⟩
  intro y
  rcases le_total (v y) (u y) with h|h
  · obtain ⟨g, hg, hk, he, hs⟩ := hu.lower y
    exact ⟨g, hg, hk, he.trans (max_eq_left h).symm, hs.mono fun z hz =>
      hz.trans (le_max_left _ _)⟩
  obtain ⟨g, hg, hk, he, hs⟩ := hv.lower y
  exact ⟨g, hg, hk, he.trans (max_eq_right h).symm, hs.mono fun z hz =>
    hz.trans (le_max_right _ _)⟩

lemma minor_wall_bound (hΩ : IsConvexDomain Ω) {B : ℝ} (hB : 0 < B)
    (y : Plane) (hy : y ∉ Ω) (hb : ∀ z ∈ Ω, ‖z - y‖ ≤ B)
    (hu : Minor Ω u) (z : Plane) (hz : z ∈ Ω) : u z ≤ 2 * B * ‖z - y‖ := by
  obtain ⟨l, hl, hlb, hp⟩ := separating_normal hΩ hy
  have h0 : ∀ t ∈ closure Ω, 0 ≤ l t - l y := fun t ht =>
    sub_nonneg.mpr (closure_minimal (show Ω ⊆ {s | l y ≤ l s} from
      fun s hs => (hl s hs).le) (isClosed_le continuous_const l.continuous) ht)
  have h1 (t : Plane) : l t - l y ≤ ‖t - y‖ := by
    rw [← map_sub]
    exact (le_abs_self _).trans (hlb _)
  have hb' : ∀ t ∈ closure Ω, l t - l y ≤ B := fun t ht =>
    closure_minimal (show Ω ⊆ {s | l s - l y ≤ B} from
      fun s hs => (h1 s).trans (hb s hs))
      (isClosed_le (l.continuous.sub continuous_const) continuous_const) ht
  have hwall := wall_smooth l y B
  have hle := strict_comparison hΩ.1 hΩ.2.2.1 hu.cont.continuousOn hwall.continuous.continuousOn
    (fun t _ => hu.lower t) hwall.contDiffOn
    (fun t _ => by rw [wall_lap]; linarith)
    (fun t ht hn => (hu.outside t hn).trans (mul_nonneg (by norm_num)
      (mul_nonneg (h0 t ht) (sub_nonneg.mpr (hb' t ht))))) z hz
  apply hle.trans
  unfold wall
  linarith only [sq_nonneg (l z - l y), mul_le_mul_of_nonneg_left (h1 z) hB.le]

def envelope (Ω : Set Plane) (x : Plane) : ℝ :=
  sSup {t : ℝ | ∃ f, Minor Ω f ∧ t = f x}

lemma envelope_le {a : ℝ} (hh : ∀ f, Minor Ω f → f x ≤ a) : envelope Ω x ≤ a := by
  unfold envelope
  refine csSup_le ⟨_, _, zero_minor, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact hh f hf

lemma minor_le (hΩ : IsConvexDomain Ω) (hu : Minor Ω u) (x : Plane) : u x ≤ envelope Ω x := by
  unfold envelope
  refine le_csSup ?_ ⟨u, hu, rfl⟩
  obtain ⟨R, hb⟩ := hΩ.2.2.1.isCompact_closure.isBounded.exists_norm_le
  refine ⟨R ^ 2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  by_cases hx : x ∈ Ω
  · let b := fun y : Plane => R ^ 2 - (y 0) ^ 2
    have hd : ContDiff ℝ 2 b := by unfold b; fun_prop
    have hl (z : Plane) (_ : z ∈ Ω) : lap b z < -1 := by
      unfold b
      rw [lap_diff contDiffAt_const (by fun_prop), lap_const, lap_coord_sq]
      norm_num
    have hbd (z : Plane) (hz : z ∈ closure Ω) (hn : z ∉ Ω) : f z ≤ b z := by
      apply (hf.outside z hn).trans
      have hle : |z 0| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z 0).trans (hb z hz)
      exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (abs_nonneg _) hle 2)
    exact (strict_comparison hΩ.1 hΩ.2.2.1 hf.cont.continuousOn hd.continuous.continuousOn
      (fun z _ => hf.lower z) hd.contDiffOn hl hbd x hx).trans
        (sub_le_self _ (sq_nonneg _))
  exact (hf.outside x hx).trans (sq_nonneg _)

lemma envelope_zero (hΩ : IsConvexDomain Ω) (x : Plane) (hx : x ∉ Ω) : envelope Ω x = 0 :=
  le_antisymm (envelope_le (fun _ hf => hf.outside x hx)) (minor_le hΩ zero_minor x)

def quad (y : Plane) : ℝ := (1 / 4 : ℝ) * ((y 0) ^ 2 + (y 1) ^ 2)

lemma smooth_quad : ContDiff ℝ 2 quad := by unfold quad; fun_prop

lemma lap_quad (x : Plane) : lap quad x = 1 := by
  unfold quad
  rw [lap_mul_const (by fun_prop), lap_sum (by fun_prop) (by fun_prop),
    lap_coord_sq, lap_coord_sq]
  norm_num

lemma env_pos (hΩ : IsConvexDomain Ω) (x : Plane) (hx : x ∈ Ω) : 0 < envelope Ω x := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hΩ.1 x hx
  let f := fun y => r ^ 2 / 4 - quad (y + (-x))
  have hf : ContDiff ℝ 2 f := by unfold f quad; fun_prop
  have hminor : Minor Ω f := by
    refine ⟨hf.continuous, ?_, ?_⟩
    · intro y hy
      have hdist : ¬dist y x < r := fun h => hy (hb h)
      rw [dist_pi_lt_iff hr] at hdist
      push Not at hdist
      obtain ⟨i, hi⟩ := hdist
      rw [Real.dist_eq] at hi
      have h := pow_le_pow_left₀ hr.le hi 2
      rw [sq_abs] at h
      simp only [f, quad, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]
      fin_cases i
      · change r ^ 2 ≤ (y 0 - x 0) ^ 2 at h
        linarith only [h, sq_nonneg (y 1 - x 1)]
      · change r ^ 2 ≤ (y 1 - x 1) ^ 2 at h
        linarith only [h, sq_nonneg (y 0 - x 0)]
    intro y
    refine ⟨f, hf.contDiffAt, ?_, rfl, Eventually.of_forall fun _ => le_rfl⟩
    unfold f
    have hq : ContDiff ℝ 2 (fun z => quad (z + -x)) :=
      smooth_quad.comp (by fun_prop)
    rw [lap_diff contDiffAt_const hq.contDiffAt, lap_const, lap_translate, lap_quad]
    norm_num
  refine lt_of_lt_of_le ?_ (minor_le hΩ hminor x)
  simp only [f, add_neg_cancel, quad, Pi.zero_apply]
  nlinarith

lemma minor_shift (hΩ : IsConvexDomain Ω) {B : ℝ} (hp : 0 < B)
    (hb : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ B - 1)
    (hu : Minor Ω u) {h : Plane} (hh : ‖h‖ ≤ 1) :
    Minor Ω (fun y => u (y + h) - 2 * B * ‖h‖) := by
  refine ⟨(hu.cont.comp (continuous_id.add continuous_const)).sub continuous_const, ?_, ?_⟩
  · intro y hy
    rw [sub_nonpos]
    by_cases hz : y + h ∈ Ω
    · have hb' (z : Plane) (hz' : z ∈ Ω) : ‖z - y‖ ≤ B := by
        have hle : dist (y+h) y ≤ 1 := by simpa [dist_eq_norm] using hh
        rw [← dist_eq_norm]
        linarith [dist_triangle z (y + h) y, hb z hz' _ hz]
      simpa using minor_wall_bound hΩ hp y hy hb' hu (y+h) hz
    exact (hu.outside _ hz).trans (by positivity)
  intro y
  obtain ⟨g, hg, hgl, heq, hnear⟩ := hu.lower (y+h)
  have htr : ContDiff ℝ 2 (fun z : Plane => z + h) := by fun_prop
  refine ⟨fun z => g (z+h) - 2 * B * ‖h‖,
    (hg.comp y htr.contDiffAt).sub contDiffAt_const, ?_, by simp only [heq], ?_⟩
  · rwa [lap_sub_const, lap_translate]
  have ht : Tendsto (fun z => z+h) (𝓝 y) (𝓝 (y+h)) := htr.continuous.tendsto y
  exact (ht.eventually hnear).mono fun _ hq => sub_le_sub hq le_rfl

lemma envelope_cont (hΩ : IsConvexDomain Ω) : Continuous (envelope Ω) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hΩ.2.2.1
  obtain ⟨w, hw⟩ := hΩ.2.1
  have hr : 0 ≤ R := (dist_nonneg (x := w) (y := w)).trans (hR hw hw)
  let B := R + 1
  have hp : 0 < B := by unfold B; positivity
  have hb : ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y ≤ B - 1 :=
    fun _ hx _ hy => by simpa [B] using hR hx hy
  have hmod (x y : Plane) (h : dist x y ≤ 1) :
      envelope Ω x ≤ envelope Ω y + 2 * B * dist x y := by
    apply envelope_le
    intro f hf
    rw [dist_eq_norm] at h ⊢
    have ht := minor_le hΩ (minor_shift hΩ hp hb hf h) y
    simpa [sub_le_iff_le_add] using ht
  rw [Metric.continuous_iff]
  intro x ε he
  refine ⟨min 1 (ε / (2*B)), by positivity, ?_⟩
  intro y hy
  rw [lt_min_iff] at hy
  have h := (lt_div_iff₀ (show 0 < 2 * B by positivity)).mp hy.2
  have h1 := hmod y x hy.1.le
  have h2 := hmod x y ((dist_comm x y).trans_le hy.1.le)
  rw [dist_comm x y] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma minor_on_compact (hΩ : IsConvexDomain Ω) {K : Set Plane} (hk : IsCompact K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ f, Minor Ω f ∧ ∀ x ∈ K, envelope Ω x - ε < f x := by
  apply hk.induction_on (p := fun A => ∃ f, Minor Ω f ∧ ∀ x ∈ A, envelope Ω x - ε < f x)
  · exact ⟨_, zero_minor, by simp⟩
  · rintro s t h ⟨f,hf,hft⟩
    exact ⟨f,hf,fun x hx => hft x (h hx)⟩
  · rintro s t ⟨f,hf,hfs⟩ ⟨g,hg,hgt⟩
    refine ⟨_, hf.max hg, fun x hx => ?_⟩
    rcases hx with hx|hx
    · exact (hfs _ hx).trans_le (le_max_left _ _)
    · exact (hgt _ hx).trans_le (le_max_right _ _)
  intro x _
  obtain ⟨z, ⟨f,hf,rfl⟩, hlt⟩ := exists_lt_of_lt_csSup
    (s := {t | ∃ f, Minor Ω f ∧ t = f x}) ⟨_, _, zero_minor, rfl⟩
    (show envelope Ω x - ε < envelope Ω x from sub_lt_self _ he)
  have ho : IsOpen {y | envelope Ω y - ε < f y} :=
    isOpen_lt ((envelope_cont hΩ).sub continuous_const) hf.cont
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hlt), f, hf, fun y hy => hy⟩


/-- Replacing on a small open set by a classical solution with the same
boundary values fixes the envelope. Compact approximation avoids assuming
that the envelope itself already admits touching functions. -/
lemma envelope_eq_local (hΩ : IsConvexDomain Ω) {S : Set Plane} (ho : IsOpen S)
    (hS : closure S ⊆ Ω) (v : Plane → ℝ) (hv : ContinuousOn v (closure S))
    (hd : ContDiffOn ℝ 2 v S) (heq : ∀ y ∈ S, lap v y = -1)
    (hbd : ∀ y ∈ frontier S, v y = envelope Ω y) : EqOn (envelope Ω) v S := by
  classical
  have hb := hΩ.2.2.1.subset (subset_closure.trans hS)
  intro x hx
  apply le_antisymm
  · apply envelope_le
    intro f hf
    refine jet_comparison (k := -1) ho hb hf.cont.continuousOn hv (fun y _ => hf.lower y)
      hd (fun y hy => (heq y hy).le) ?_ x hx
    intro y hy hn
    rw [hbd y (ho.frontier_eq.symm ▸ show y ∈ closure S \ S from ⟨hy, hn⟩)]
    exact minor_le hΩ hf y
  by_contra! h
  let ε := (v x - envelope Ω x) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr h)
  obtain ⟨f,hf,happ⟩ := minor_on_compact hΩ hb.isCompact_closure hε
  let w := fun y => if y ∈ S then max (f y) (v y - ε) else f y
  have hfw : ∀ y, f y ≤ w y := by intro y; unfold w; split <;> simp
  have hw : Minor Ω w := by
    refine ⟨?_, ?_, ?_⟩
    · refine continuous_if ?_ (hf.cont.continuousOn.sup
        (hv.sub continuousOn_const)) hf.cont.continuousOn
      intro y hy
      change y ∈ frontier S at hy
      exact max_eq_left (by rw [hbd y hy]; exact (happ y (frontier_subset_closure hy)).le)
    · intro y hy
      have hn : y ∉ S := fun h => hy (hS (subset_closure h))
      simpa [w, hn] using hf.outside y hy
    intro y
    by_cases hfy : f y = w y
    · obtain ⟨g,hg,hk,he,hs⟩ := hf.lower y
      exact ⟨g,hg,hk,he.trans hfy,hs.mono fun z hz => hz.trans (hfw z)⟩
    have hy : y ∈ S := by by_contra hn; exact hfy (by simp [w, hn])
    have hm : f y < v y - ε := by
      by_contra! hh
      exact hfy (by simp only [w, if_pos hy, max_eq_left hh])
    refine ⟨fun z => v z - ε, (hd.contDiffAt (ho.mem_nhds hy)).sub contDiffAt_const,
      ?_, by simp [w, hy, max_eq_right hm.le], ?_⟩
    · rw [lap_sub_const, heq y hy]
    filter_upwards [ho.mem_nhds hy] with z hz
    simpa only [w, if_pos hz] using le_max_right (f z) (v z - ε)
  have he := minor_le hΩ hw x
  simp only [w, if_pos hx, max_le_iff] at he
  dsimp [ε] at he
  linarith [he.2]


namespace Disk

open Complex Real Metric InnerProductSpace

variable {r : ℝ} {w z : ℂ} {g : ℂ → ℝ}

def H (g : ℂ → ℝ) (r : ℝ) (w : ℂ) : ℂ :=
  circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 r

lemma holo (hg : Continuous g) (hr : 0 < r) :
    AnalyticOnNhd ℂ (H g r) (ball 0 r) := by
  have hc : Continuous (fun z => (g z : ℂ)) := Complex.continuous_ofReal.comp hg
  exact analyticOnNhd_circleAverage_herglotzRieszKernel_smul
    (ContinuousOn.circleIntegrable hr.le hc.continuousOn)

lemma poisson_mono {f : ℂ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hr : 0 < r) (hw : w ∈ ball 0 r)
    (hl : ∀ z ∈ sphere (0:ℂ) r, f z ≤ g z) :
    circleAverage (re ∘ herglotzRieszKernel 0 w • f) 0 r ≤
    circleAverage (re ∘ herglotzRieszKernel 0 w • g) 0 r := by
  have hk : ContinuousOn (re ∘ herglotzRieszKernel 0 w) (sphere (0:ℂ) |r|) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)
  apply Real.circleAverage_mono
    ((ContinuousOn.circleIntegrable hr.le hf.continuousOn).continuousOn_smul hk)
    ((ContinuousOn.circleIntegrable hr.le hg.continuousOn).continuousOn_smul hk)
  intro ζ hζ
  rw [abs_of_pos hr] at hζ
  have hn : ‖w - 0‖ < r := (dist_eq_norm w 0) ▸ mem_ball.mp hw
  have hp : 0 ≤ (herglotzRieszKernel 0 w ζ).re :=
    (div_nonneg (sub_nonneg.mpr hn.le) (by positivity)).trans (le_re_herglotzRieszKernel hζ hw)
  exact mul_le_mul_of_nonneg_left (hl _ hζ) hp

def affine (a b : ℝ) (z w : ℂ) : ℝ := a + b * (w * (starRingEnd ℂ) z).re

lemma affine_cont (a b : ℝ) (z : ℂ) : Continuous (affine a b z) := by
  unfold affine
  fun_prop

lemma affine_harmonic (a b : ℝ) (z : ℂ) :
    HarmonicOnNhd (affine a b z) (closedBall (0:ℂ) r) := by
  intro w _
  have ha : AnalyticAt ℂ (fun t : ℂ => (a:ℂ) + (b:ℂ) * (t * (starRingEnd ℂ) z)) w :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.mul analyticAt_const))
  have he : affine a b z = (fun t : ℂ =>
      ((a:ℂ) + (b:ℂ) * (t * (starRingEnd ℂ) z)).re) := by
    funext t
    simp [affine, Complex.mul_re]
  rw [he]
  exact ha.harmonicAt_re

lemma bound_by_quadratic (hg : Continuous g) (hz : z ∈ sphere (0:ℂ) r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ ζ ∈ sphere (0:ℂ) r, |g ζ - g z| ≤ ε + C * ‖ζ-z‖ ^ 2 := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp hg z ε he
  obtain ⟨ζ₀,h₀,hm⟩ := (isCompact_sphere (0:ℂ) r).exists_isMaxOn ⟨z,hz⟩
    (show ContinuousOn (fun t => |g t - g z|) (sphere (0:ℂ) r) from
      (hg.sub continuous_const).abs.continuousOn)
  refine ⟨|g ζ₀ - g z| / δ^2, ?_⟩
  intro ζ hζ
  by_cases hh : dist ζ z < δ
  · exact (lt_of_eq_of_lt (Real.dist_eq _ _).symm (hd ζ hh)).le.trans (le_add_of_nonneg_right
      (by positivity))
  apply (show |g ζ - g z| ≤ |g ζ₀ - g z| from hm hζ).trans
  refine le_add_of_nonneg_of_le he.le ?_
  rw [dist_eq_norm] at hh
  have hq := pow_le_pow_left₀ hδ.le (le_of_not_gt hh) 2
  simpa [ne_of_gt hδ] using mul_le_mul_of_nonneg_left hq
    (show 0 ≤ |g ζ₀ - g z| / δ^2 by positivity)


lemma boundary_barrier (hg : Continuous g) (hr : 0 < r) (hz : z ∈ sphere (0:ℂ) r)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l u : ℂ → ℝ, Continuous l ∧ Continuous u ∧ l z = g z - ε ∧ u z = g z + ε ∧
      ∀ w ∈ ball (0:ℂ) r, l w ≤ (H g r w).re ∧ (H g r w).re ≤ u w := by
  obtain ⟨C, hc⟩ := bound_by_quadratic hg hz he
  let l := affine (g z - ε - 2*C*r^2) (2*C) z
  let u := affine (g z + ε + 2*C*r^2) (-2*C) z
  have hd (ζ : ℂ) (hζ : ζ ∈ sphere (0:ℂ) r) :
      ‖ζ-z‖^2 = 2*r^2 - 2 * (ζ * (starRingEnd ℂ) z).re := by
    have ht : ‖ζ‖ = r := by simpa [mem_sphere] using hζ
    have hy : ‖z‖ = r := by simpa [mem_sphere] using hz
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ht, hy]
    ring
  have ht := hd z hz
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  have hcl : Continuous l := affine_cont _ _ _
  have hcu : Continuous u := affine_cont _ _ _
  refine ⟨l,u,hcl,hcu,?_,?_,?_⟩
  · unfold l affine
    linear_combination C * ht
  · unfold u affine
    linear_combination -C * ht
  intro w hw
  unfold H
  rw [re_circleAverage_herglotzRieszKernel_smul
      (ContinuousOn.circleIntegrable hr.le hg.continuousOn) hw]
  have hl : HarmonicOnNhd l (closedBall (0:ℂ) r) := affine_harmonic _ _ _
  have hu : HarmonicOnNhd u (closedBall (0:ℂ) r) := affine_harmonic _ _ _
  constructor
  · rw [← hl.circleAverage_re_herglotzRieszKernel_smul hw]
    apply poisson_mono hcl hg hr hw
    intro ζ hζ
    have hh := (abs_le.mp (hc ζ hζ)).1
    rw [hd ζ hζ] at hh
    unfold l affine
    linarith only [hh]
  rw [← hu.circleAverage_re_herglotzRieszKernel_smul hw]
  apply poisson_mono hg hcu hr hw
  intro ζ hζ
  have hh := (abs_le.mp (hc ζ hζ)).2
  rw [hd ζ hζ] at hh
  unfold u affine
  linarith only [hh]

open scoped Classical in
def extH (g : ℂ → ℝ) (r : ℝ) (w : ℂ) : ℝ :=
  if w ∈ ball (0:ℂ) r then (H g r w).re else g w

lemma extH_local (hw : w ∈ ball (0:ℂ) r) :
    extH g r =ᶠ[𝓝 w] (fun t => (H g r t).re) := by
  filter_upwards [isOpen_ball.mem_nhds hw] with t ht
  simp [extH, ht]

lemma extH_cont (hg : Continuous g) (hr : 0 < r) :
    Continuous (extH g r) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_trichotomy (dist z 0) r with hl|he|hr'
  · have ha := (holo hg hr z (mem_ball.mpr hl)).harmonicAt_re
    exact ha.1.continuousAt.congr (extH_local (mem_ball.mpr hl)).symm
  · have hz := mem_sphere.mpr he
    have hv : extH g r z = g z := if_neg (mt mem_ball.mp (not_lt.mpr he.ge))
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨l,u,hl,hu,hlz,huz,hlu⟩ := boundary_barrier hg hr hz (half_pos hε)
    obtain ⟨δ₁,h₁,hg₁⟩ := Metric.continuous_iff.mp hg z ε hε
    obtain ⟨δ₂,h₂,hl₂⟩ := Metric.continuous_iff.mp hl z _ (half_pos hε)
    obtain ⟨δ₃,h₃,hu₃⟩ := Metric.continuous_iff.mp hu z _ (half_pos hε)
    refine ⟨min δ₁ (min δ₂ δ₃), by positivity, ?_⟩
    intro w hw
    rw [hv]
    simp only [lt_min_iff] at hw
    unfold extH
    split
    next hin =>
      have h2 := hl₂ w hw.2.1
      have h3 := hu₃ w hw.2.2
      rw [Real.dist_eq, abs_lt, hlz] at h2
      rw [Real.dist_eq, abs_lt, huz] at h3
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [(hlu w hin).1,(hlu w hin).2]
    exact hg₁ w hw.1
  apply (hg.continuousAt (x := z)).congr
  filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
    (show z ∈ {w : ℂ | r < dist w 0} from hr')] with t ht
  exact (if_neg (mt mem_ball.mp (not_lt.mpr (le_of_lt ht)))).symm

end Disk


open Metric

namespace Disk

open Complex InnerProductSpace

def C : Plane →L[ℝ] ℂ :=
  ofRealCLM.comp (ContinuousLinearMap.proj (0 : Fin 2)) +
  I • ofRealCLM.comp (ContinuousLinearMap.proj (1 : Fin 2))

def P : ℂ →L[ℝ] Plane :=
  ContinuousLinearMap.pi (φ := fun _ : Fin 2 => ℝ) ![reCLM, imCLM]

lemma C_apply (x : Plane) : C x = (x 0 : ℂ) + I * (x 1 : ℂ) := rfl

lemma PC (x : Plane) : P (C x) = x := by
  ext i
  fin_cases i
  · change (C x).re = x 0
    simp [C_apply]
  · change (C x).im = x 1
    simp [C_apply]

lemma C₀ : C (axis 0) = 1 := by simp [C_apply, axis, Pi.single_apply]
lemma C₁ : C (axis 1) = I := by simp [C_apply, axis, Pi.single_apply]

lemma lap_pullback {f : ℂ → ℝ} (hf : HarmonicAt f (C x)) : lap (f ∘ C) x = 0 := by
  have hh (i : Fin 2) : D i (D i (f ∘ C)) x =
      (fderiv ℝ (fderiv ℝ f) (C x) (C (axis i))) (C (axis i)) := by
    let φ := fun t => fderiv ℝ f t (C (axis i))
    have h₁ : D i (f ∘ C) =ᶠ[𝓝 x] (φ ∘ C) := by
      filter_upwards [(C.continuous.tendsto x).eventually (hf.1.eventually (by decide))]
        with y hy
      unfold D
      rw [fderiv_comp y (hy.differentiableAt (by decide)) C.differentiableAt, C.fderiv]
      rfl
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (C x) := hf.1.fderiv_right (by decide)
    have h₂ := hfd.differentiableAt_one.hasFDerivAt.clm_apply
      (hasFDerivAt_const (C (axis i)) (C x) (𝕜 := ℝ))
    change fderiv ℝ _ x (axis i) = _
    rw [h₁.fderiv_eq, fderiv_comp x h₂.differentiableAt C.differentiableAt, C.fderiv]
    change fderiv ℝ φ (C x) (C (axis i)) = _
    rw [show fderiv ℝ φ (C x) = _ from h₂.fderiv]
    simp
  rw [lap, hh, hh, C₀, C₁]
  have h := hf.2.eq_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at h
  simp only [iteratedFDeriv_two_apply] at h
  exact h

lemma quad_analytic (x : Plane) : AnalyticAt ℝ quad x := by
  have h (i : Fin 2) : AnalyticAt ℝ (fun y : Plane => y i) x :=
    (ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).analyticAt x
  exact analyticAt_const.mul (((h 0).pow 2).add ((h 1).pow 2))

lemma in_disk {g : ℂ → ℝ} {r : ℝ} (hg : Continuous g) (hr : 0 < r)
    {y : Plane} (hy : C (y + -x) ∈ ball 0 r) :
    AnalyticAt ℝ (fun a => extH g r (C (a + -x)) - quad a) y ∧
      lap (fun a => extH g r (C (a + -x)) - quad a) y = -1 := by
  let f := fun t => (H g r t).re
  have hf : HarmonicAt f (C (y + -x)) := (holo hg hr _ hy).harmonicAt_re
  have han : AnalyticAt ℝ (fun a : Plane => C (a + -x)) y :=
    (C.analyticAt (y + -x)).comp (f := fun a : Plane => a + -x)
      (x := y) (analyticAt_id.add analyticAt_const)
  have hloc : (fun a : Plane => extH g r (C (a + -x))) =ᶠ[𝓝 y]
      fun a => f (C (a + -x)) := (extH_local hy).comp_tendsto han.continuousAt
  have ht : AnalyticAt ℝ (fun a => extH g r (C (a + -x))) y :=
    ((_root_.HarmonicAt.analyticAt hf).comp (f := fun a : Plane => C (a + -x)) (x := y) han).congr hloc.symm
  refine ⟨ht.sub (quad_analytic y), ?_⟩
  rw [lap_diff ht.contDiffAt smooth_quad.contDiffAt, lap_congr hloc, lap_quad]
  change lap (fun a => (f ∘ C) (a + -x)) y - 1 = -1
  rw [lap_translate, lap_pullback hf, zero_sub]

end Disk


open Disk in
theorem envelope_local (hΩ : IsConvexDomain Ω) (hx : x ∈ Ω) :
    AnalyticAt ℝ (envelope Ω) x ∧ lap (envelope Ω) x = -1 := by
  let a := fun z : ℂ => x + P z
  let b := fun y : Plane => C (y + -x)
  have ha : Continuous a := continuous_const.add P.continuous
  have hb : Continuous b := C.continuous.comp (continuous_id.add continuous_const)
  have hz : a 0 ∈ Ω := by simpa [a] using hx
  have hnhds := (ha.tendsto 0) (hΩ.1.mem_nhds hz)
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  let S := b ⁻¹' ball 0 r
  have ho : IsOpen S := isOpen_ball.preimage hb
  have hcl : closure S ⊆ b ⁻¹' closedBall 0 r :=
    closure_minimal (preimage_mono ball_subset_closedBall) (isClosed_closedBall.preimage hb)
  have hinv (y : Plane) : a (b y) = y := by simp [a,b,PC,add_comm x]
  have hS : closure S ⊆ Ω := by
    intro y hy
    have h : a (b y) ∈ Ω := hsub (hcl hy)
    rwa [hinv] at h
  have hc : Continuous quad := smooth_quad.continuous
  let g := fun z => envelope Ω (a z) + quad (a z)
  have hg : Continuous g := ((envelope_cont hΩ).add hc).comp ha
  let v := fun y => extH g r (b y) - quad y
  have hv : Continuous v := ((extH_cont hg hr).comp hb).sub hc
  have hd (y : Plane) (hy : y ∈ S) : AnalyticAt ℝ v y ∧ lap v y = -1 :=
    in_disk (x := x) hg hr hy
  have hbd (y : Plane) (hy : y ∈ frontier S) : v y = envelope Ω y := by
    rw [ho.frontier_eq] at hy
    have hn : b y ∉ ball 0 r := hy.2
    simp only [v, extH, if_neg hn, g, hinv, add_sub_cancel_right]
  have hEq := envelope_eq_local hΩ ho hS v hv.continuousOn
    (fun y hy => (hd y hy).1.contDiffAt.contDiffWithinAt)
    (fun y hy => (hd y hy).2) hbd
  have hxs : x ∈ S := by simpa [S,b] using hr
  have he := hEq.eventuallyEq_of_mem (ho.mem_nhds hxs)
  exact ⟨(hd x hxs).1.congr he.symm, (lap_congr he).trans (hd x hxs).2⟩

theorem torsion_exists (hΩ : IsConvexDomain Ω) :
    ∃ (w : Plane → ℝ) (z : Plane), z ∈ Ω ∧ IsMaxOn w Ω z ∧ Continuous w ∧
      AnalyticOnNhd ℝ w Ω ∧ (∀ x ∉ Ω, w x = 0) ∧
      (∀ x ∈ Ω, 0 < w x) ∧ ∀ x ∈ Ω, lap w x = -1 := by
  obtain ⟨a,ha⟩ := hΩ.2.1
  obtain ⟨z,hz,hm⟩ := hΩ.2.2.1.isCompact_closure.exists_isMaxOn
    ⟨a,subset_closure ha⟩ (envelope_cont hΩ).continuousOn
  have hp := (env_pos hΩ a ha).trans_le (hm (subset_closure ha))
  have hzin : z ∈ Ω := by
    by_contra hn
    exact hp.ne' (envelope_zero hΩ z hn)
  exact ⟨envelope Ω,z,hzin,fun _ hy => hm (subset_closure hy),envelope_cont hΩ,
    fun _ hy => (envelope_local hΩ hy).1,envelope_zero hΩ,env_pos hΩ,
    fun _ hy => (envelope_local hΩ hy).2⟩


def unit (w : Plane → ℝ) (M : ℝ) (x : Plane) : ℝ := M⁻¹ * w x

lemma normalize {w : Plane → ℝ} (hΩ : IsConvexDomain Ω) (hM : 0 < M)
    (hc : Continuous w) (hd : ContDiffOn ℝ ∞ w Ω)
    (hz : ∀ x ∉ Ω, w x = 0) (hp : ∀ x ∈ Ω, 0 < w x) (hb : ∀ x ∈ Ω, w x ≤ M)
    (he : ∀ x ∈ Ω, lap w x = -1) : UnitTorsion Ω M (unit w M) := by
  refine ⟨hΩ,hM,continuous_const.mul hc,contDiffOn_const.mul hd,
    fun x hx => by simp [unit,hz x hx],fun x hx => mul_pos (inv_pos.mpr hM) (hp x hx),?_,?_⟩
  · intro x hx
    simpa [unit,hM.ne'] using mul_le_mul_of_nonneg_left (hb x hx) (inv_nonneg.mpr hM.le)
  intro x hx
  have hd' : ContDiffAt ℝ 2 w x := (hd.contDiffAt (hΩ.1.mem_nhds hx)).of_le (by decide)
  unfold unit
  rw [lap_mul_const hd', he x hx, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

lemma density_unit {w : Plane → ℝ} (hd : DifferentiableAt ℝ w x) :
    density (unit w M) x = (M⁻¹)^2 * (D 0 w x ^ 2 + D 1 w x ^ 2) := by
  unfold density unit D
  rw [Fin.sum_univ_two, fderiv_const_mul hd M⁻¹]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow, mul_add]

lemma unit_integral (w : Plane → ℝ) (M : ℝ) :
    (∫ x in Ω, unit w M x) = M⁻¹ * ∫ x in Ω, w x :=
  integral_const_mul _ _

end

end PlanarPolya

/-!
Trigonometric tests for the normalized torsion level coordinate.
The constants below come from integrating in the level variable directly.
-/

open MeasureTheory Set
open scoped ContDiff Real

namespace PlanarPolya.Weighted

noncomputable section

def h (x : ℝ) : ℝ := Real.sin (π * x / 2)
def c (x : ℝ) : ℝ := Real.cos (π * x / 2)
def g (x : ℝ) : ℝ := π / 2 * Real.sinc (π * x / 2)

lemma h_zero : h 0 = 0 := by simp [h]
lemma h_one : h 1 = 1 := by simp [h]
lemma c_zero : c 0 = 1 := by simp [c]
lemma c_one : c 1 = 0 := by simp [c]

lemma continuous_h : Continuous h := by unfold h; fun_prop
lemma continuous_c : Continuous c := by unfold c; fun_prop
lemma continuous_g : Continuous g := by unfold g; fun_prop

lemma g_eq {x : ℝ} (hx : x ≠ 0) : g x = h x / x := by
  unfold g h
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero Real.pi_ne_zero hx) two_ne_zero)]
  field_simp

lemma g_mul (x : ℝ) : g x * x = h x := by
  by_cases hx : x = 0
  · simp [hx, h_zero]
  · rw [g_eq hx, div_mul_cancel₀ _ hx]

lemma g_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < g x := by
  rcases eq_or_lt_of_le hx.1 with h0 | hp
  · rw [← h0]
    simpa [g] using (half_pos Real.pi_pos)
  rw [g_eq hp.ne']
  unfold h
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_) hp
  linarith [mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le, Real.pi_pos]

lemma g_le (x : ℝ) : g x ≤ π / 2 := by
  unfold g
  exact mul_le_of_le_one_right (half_pos Real.pi_pos).le (Real.sinc_le_one _)

lemma hasDerivAt_h (x : ℝ) : HasDerivAt h (π / 2 * c x) x := by
  have d : HasDerivAt (fun y : ℝ => π * y / 2) (π / 2) x :=
    (hasDerivAt_const_mul π).div_const 2
  rw [mul_comm (π / 2)]
  exact d.sin

lemma hasDerivAt_c (x : ℝ) : HasDerivAt c (-(π / 2) * h x) x := by
  have d : HasDerivAt (fun y : ℝ => π * y / 2) (π / 2) x :=
    (hasDerivAt_const_mul π).div_const 2
  rw [neg_mul, mul_comm (π / 2), ← neg_mul]
  exact d.cos

/-- Primitive of the numerator in the level variable. -/
def J (x : ℝ) : ℝ := x / 2 - Real.sin (π * x) / (2 * π)

/-- Primitive of the comparison term in the denominator. -/
def K (x : ℝ) : ℝ := (Real.sin (π * x) / π - x * Real.cos (π * x)) / (2 * π)

lemma J_zero : J 0 = 0 := by simp [J]
lemma J_one : J 1 = 1 / 2 := by simp [J]
lemma K_zero : K 0 = 0 := by simp [K]
lemma K_one : K 1 = 1 / (2 * π) := by simp [K]

lemma hasDerivAt_J (x : ℝ) : HasDerivAt J (h x ^ 2) x := by
  have d : HasDerivAt (fun y : ℝ => π * y) π x := hasDerivAt_const_mul π
  have e : h x ^ 2 = 1 / 2 - Real.cos (π * x) * π / (2 * π) := by
    unfold h
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
    field_simp
    <;> ring
  rw [e]
  exact ((hasDerivAt_id' x).div_const 2).sub (d.sin.div_const (2 * π))

lemma hasDerivAt_K (x : ℝ) : HasDerivAt K (x * h x * c x) x := by
  have d : HasDerivAt (fun y : ℝ => π * y) π x := hasDerivAt_const_mul π
  have e : x * h x * c x = (Real.cos (π * x) * π / π -
      (1 * Real.cos (π * x) + x * (-Real.sin (π * x) * π))) / (2 * π) := by
    have es : Real.sin (π * x) = 2 * h x * c x := by
      unfold h c
      rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
    rw [es]
    field_simp
    <;> ring
  rw [e]
  exact ((d.sin.div_const π).sub ((hasDerivAt_id' x).mul d.cos)).div_const (2 * π)

end

end PlanarPolya.Weighted

namespace PlanarPolya.Weighted

open Filter
open scoped Topology

noncomputable section

lemma smooth_eval (p : Polynomial ℝ) : ContDiff ℝ ∞ (fun x : ℝ => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.eval_add]
    exact hf.add hg
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact contDiff_const.mul (contDiff_id.pow n)

/-- Multiplying the Weierstrass polynomials by a moving smooth cutoff leaves a
uniform bound and pointwise convergence on the half-open interval. -/
theorem smooth_cutoff_approximation {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ∃ (F : ℕ → ℝ → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ n, ∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, F n x = 0) ∧
      (∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖F n x‖ ≤ B) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (f x))) := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd : ∀ n, 0 < d n := by intro n; unfold d; positivity
  have hd1 : ∀ n, d n ≤ 1 := by
    intro n
    unfold d
    rw [div_le_one (by positivity)]
    simp
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun n => exists_polynomial_near_of_continuousOn 0 1 f hf (d n) (hd n)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC0 := (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  let F (n : ℕ) (x : ℝ) : ℝ := Real.smoothTransition (x / d n - 1) * (p n).eval x
  refine ⟨F, 1 + C, by positivity, ?_, ?_, ?_, ?_⟩
  · intro n
    have hlin : ContDiff ℝ ∞ (fun x : ℝ => x / d n - 1) :=
      (contDiff_id.div_const _).sub contDiff_const
    exact (Real.smoothTransition.contDiff.comp hlin).mul (smooth_eval (p n))
  · intro n
    refine ⟨d n, hd n, ?_⟩
    intro x hx
    have hz : x / d n - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one (hd n)).mpr hx)
    simp only [F, Real.smoothTransition.zero_of_nonpos hz, zero_mul]
  · intro n x hx
    have hcut : ‖Real.smoothTransition (x / d n - 1)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hpoly : ‖(p n).eval x - f x‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact (hp n x hx).le.trans (hd1 n)
    calc
      ‖F n x‖ ≤ ‖(p n).eval x‖ := by
        unfold F
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hcut
      _ = ‖((p n).eval x - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hpoly (hC x hx))
  · intro x hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hd0.eventually (gt_mem_nhds hε),
      hd0.eventually (gt_mem_nhds (half_pos hx.1))] with n hn hn'
    have hon : 1 ≤ x / d n - 1 := by
      have h2 : 2 ≤ x / d n := (le_div_iff₀ (hd n)).mpr (by linarith)
      linarith
    rw [Real.dist_eq]
    simp only [F, Real.smoothTransition.one_of_one_le hon, one_mul]
    exact (hp n x ⟨hx.1.le, hx.2⟩).trans hn

lemma interval_limit {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : ∀ n, ContinuousOn (F n) (Icc 0 1))
    (hb : ∀ n, ∀ x ∈ Icc (0 : ℝ) 1, ‖F n x‖ ≤ B)
    (hf : ∀ x ∈ Ioc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in (0 : ℝ)..t, F n x) atTop (𝓝 (∫ x in (0 : ℝ)..t, f x)) := by
  have hsub : uIoc (0 : ℝ) t ⊆ Ioc (0 : ℝ) 1 := by
    rw [uIoc_of_le ht.1]
    exact Ioc_subset_Ioc le_rfl ht.2
  have hs := hsub.trans Ioc_subset_Icc_self
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) ?_ ?_ intervalIntegrable_const ?_
  · exact Eventually.of_forall fun n => ((hc n).mono hs).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x hx => hb n x (hs hx)
  · exact Eventually.of_forall fun x hx => hf x (hsub hx)

lemma primitive_norm_le {f : ℝ → ℝ} {B t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) :
    ‖∫ x in (0 : ℝ)..t, f x‖ ≤ B := by
  have hsub : uIoc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le ht.1]
    exact (Ioc_subset_Ioc le_rfl ht.2).trans Ioc_subset_Icc_self
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x hx => hb x (hsub hx))).trans ?_
  rw [sub_zero, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right hB ht.2

/-- Testing the Rayleigh inequality only with smooth derivatives which vanish
on a right neighbourhood of zero suffices. -/
theorem extend_rayleigh {S : ℝ → ℝ} {L : ℝ} (hs : ContinuousOn S (Icc 0 1))
    (hr : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, f x = 0) →
      L * (∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t) ≤
        ∫ t in (0 : ℝ)..1, S t * (f t) ^ 2) :
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      L * (∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t) ≤
        ∫ t in (0 : ℝ)..1, S t * (f t) ^ 2 := by
  intro f hf
  obtain ⟨F, B, hB, hc, hz, hb, hlim⟩ := smooth_cutoff_approximation hf
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hs
  have hC0 := (norm_nonneg (S 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  have hp : ∀ n, Continuous (fun t => ∫ r in (0 : ℝ)..t, F n r) :=
    fun n => intervalIntegral.continuous_primitive (hc n).continuous.intervalIntegrable 0
  have hprim : ∀ x ∈ Ioc (0 : ℝ) 1, Tendsto
      (fun n => ∫ t in (0 : ℝ)..x, F n t) atTop (𝓝 (∫ t in (0 : ℝ)..x, f t)) :=
    fun _ hx => interval_limit (Ioc_subset_Icc_self hx)
      (fun n => (hc n).continuous.continuousOn) hb hlim
  have den : Tendsto
      (fun n => ∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, F n r) * F n t)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t)) := by
    refine interval_limit (B := 2 * C * B * B) ⟨zero_le_one, le_rfl⟩ ?_ ?_ ?_
    · intro n
      exact ((continuousOn_const.mul hs).mul (hp n).continuousOn).mul
        (hc n).continuous.continuousOn
    · intro n x hx
      rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (2 : ℝ), abs_of_pos (by norm_num)]
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hC x hx) (by norm_num))
        (primitive_norm_le hx hB (hb n)) (norm_nonneg _) (by positivity))
        (hb n x hx) (norm_nonneg _) (by positivity)
    · intro x hx
      exact (tendsto_const_nhds.mul (hprim x hx)).mul (hlim x hx)
  have num : Tendsto (fun n => ∫ t in (0 : ℝ)..1, S t * (F n t) ^ 2)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, S t * (f t) ^ 2)) := by
    refine interval_limit (B := C * B ^ 2) ⟨zero_le_one, le_rfl⟩ ?_ ?_ ?_
    · intro n
      exact hs.mul ((hc n).continuous.continuousOn.pow 2)
    · intro n x hx
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hC x hx) (pow_le_pow_left₀ (norm_nonneg _) (hb n x hx) 2)
        (sq_nonneg _) hC0
    · intro x hx
      exact tendsto_const_nhds.mul ((hlim x hx).pow 2)
  exact le_of_tendsto_of_tendsto' (den.const_mul L) num (fun n => hr (F n) (hc n) (hz n))

end

end PlanarPolya.Weighted

/-!
The Payne profile, with all derivatives extended to the maximum.
At its apparent singularity we integrate the continuous second derivative,
avoiding a division by the vanishing square root.
-/

open Set MeasureTheory
open scoped Real ContDiff Topology

namespace PlanarPolya.Payne

noncomputable section

def angle (t : ℝ) : ℝ := π / 2 * Real.sqrt (1 - t)

def factor (z : ℝ) : ℝ := ∫ y in (0 : ℝ)..1, y ^ 2 * Real.sinc (z * y)

def ddp (t : ℝ) : ℝ := (π ^ 2 / 8) ^ 2 * factor (angle t)

def dp (t : ℝ) : ℝ := π ^ 2 / 8 + ∫ s in (1 : ℝ)..t, ddp s

def p (t : ℝ) : ℝ := 1 + ∫ s in (1 : ℝ)..t, dp s

lemma continuous_angle : Continuous angle := by unfold angle; fun_prop

lemma continuous_factor : Continuous factor := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z y : ℝ => y ^ 2 * Real.sinc (z * y))
  unfold Function.uncurry
  fun_prop

lemma continuous_ddp : Continuous ddp :=
  continuous_const.mul (continuous_factor.comp continuous_angle)

lemma hasDerivAt_dp (t : ℝ) : HasDerivAt dp (ddp t) t :=
  (intervalIntegral.integral_hasDerivAt_right (continuous_ddp.intervalIntegrable 1 t)
    continuous_ddp.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_ddp.continuousAt).const_add _

lemma continuous_dp : Continuous dp :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_dp t).continuousAt

lemma hasDerivAt_p (t : ℝ) : HasDerivAt p (dp t) t :=
  (intervalIntegral.integral_hasDerivAt_right (continuous_dp.intervalIntegrable 1 t)
    continuous_dp.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_dp.continuousAt).const_add _

lemma continuous_p : Continuous p :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_p t).continuousAt

lemma contDiff_p : ContDiff ℝ 2 p := by
  have h₁ : deriv p = dp := funext fun x => (hasDerivAt_p x).deriv
  have h₂ : deriv dp = ddp := funext fun x => (hasDerivAt_dp x).deriv
  change ContDiff ℝ (1 + 1) p
  refine contDiff_succ_iff_deriv.mpr
    ⟨fun x => (hasDerivAt_p x).differentiableAt, by simp, ?_⟩
  rw [h₁, contDiff_one_iff_deriv, h₂]
  exact ⟨fun x => (hasDerivAt_dp x).differentiableAt, continuous_ddp⟩

lemma mul_sinc (x : ℝ) : x * Real.sinc x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

lemma factor_identity (z : ℝ) :
    Real.sinc z - Real.cos z = z ^ 2 * factor z := by
  by_cases hz : z = 0
  · simp [hz]
  have d (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin (z * y) - z * y * Real.cos (z * y))
      (z ^ 3 * (x ^ 2 * Real.sinc (z * x))) x := by
    have dz : HasDerivAt (fun y : ℝ => z * y) z x := hasDerivAt_const_mul z
    convert! dz.sin.sub (dz.mul dz.cos) using 1
    rw [← mul_sinc (z * x)]
    ring
  have hi : Continuous (fun x : ℝ => z ^ 3 * (x ^ 2 * Real.sinc (z * x))) := by fun_prop
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => d x) (hi.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at key
  simp only [mul_one, mul_zero, Real.sin_zero, zero_mul, sub_zero] at key
  apply mul_left_cancel₀ hz
  rw [mul_sub, mul_sinc]
  unfold factor
  linarith only [key]

lemma hasDerivAt_sinc {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt Real.sinc (-z * factor z) z := by
  have d := (Real.hasDerivAt_sin z).div (hasDerivAt_id' z) hz
  have E : (Real.cos z * z - Real.sin z * 1) / z ^ 2 = -z * factor z := by
    rw [← mul_sinc z, (sub_eq_iff_eq_add.mp (factor_identity z))]
    field_simp
    <;> ring
  rw [E] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hz] with x hx
  exact Real.sinc_of_ne_zero hx

lemma angle_pos {t : ℝ} (ht : t < 1) : 0 < angle t :=
  mul_pos (half_pos Real.pi_pos) (Real.sqrt_pos_of_pos (sub_pos.mpr ht))

lemma angle_sq {t : ℝ} (ht : t ≤ 1) : angle t ^ 2 = 2 * (π ^ 2 / 8) * (1 - t) := by
  unfold angle
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht)]
  ring

lemma hasDerivAt_angle {t : ℝ} (ht : t < 1) :
    HasDerivAt angle (-(π ^ 2 / 8) / angle t) t := by
  have h : 0 < 1 - t := sub_pos.mpr ht
  have d := (((hasDerivAt_id' t).const_sub 1).sqrt h.ne').const_mul (π / 2)
  unfold angle
  convert! d using 1
  have hs := Real.sqrt_pos_of_pos h
  field_simp
  <;> ring

lemma hasDerivAt_sinc_angle {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ => π ^ 2 / 8 * Real.sinc (angle s)) (ddp t) t := by
  have hz := (angle_pos ht).ne'
  have d := ((hasDerivAt_sinc hz).comp t (hasDerivAt_angle ht)).const_mul (π ^ 2 / 8)
  convert! d using 1
  unfold ddp
  field_simp
  <;> ring

lemma dp_eq {t : ℝ} (ht : t ≤ 1) : dp t = π ^ 2 / 8 * Real.sinc (angle t) := by
  have hc : Continuous (fun s : ℝ => π ^ 2 / 8 * Real.sinc (angle s)) :=
    continuous_const.mul (Real.continuous_sinc.comp continuous_angle)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn
    (fun _ h => hasDerivAt_sinc_angle h.2) (continuous_ddp.intervalIntegrable t 1)
  unfold dp
  rw [intervalIntegral.integral_symm, hi]
  have h1 : angle 1 = 0 := by simp [angle]
  simp only [h1, Real.sinc_zero, mul_one]
  ring

lemma hasDerivAt_cos_angle {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s => Real.cos (angle s)) (dp t) t := by
  rw [dp_eq ht.le, Real.sinc_of_ne_zero (angle_pos ht).ne']
  convert! (hasDerivAt_angle ht).cos using 1
  have hz := (angle_pos ht).ne'
  field_simp
  <;> ring

lemma p_eq {t : ℝ} (ht : t ≤ 1) : p t = Real.cos (angle t) := by
  have hc : Continuous (fun s : ℝ => Real.cos (angle s)) :=
    Real.continuous_cos.comp continuous_angle
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc.continuousOn
    (fun _ h => hasDerivAt_cos_angle h.2) (continuous_dp.intervalIntegrable t 1)
  unfold p
  rw [intervalIntegral.integral_symm, hi]
  have h1 : angle 1 = 0 := by simp [angle]
  simp only [h1, Real.cos_zero]
  ring

lemma ode {t : ℝ} (ht : t ≤ 1) :
    dp t - 2 * (1 - t) * ddp t = π ^ 2 / 8 * p t := by
  rw [dp_eq ht, p_eq ht, sub_eq_iff_eq_add.mp (factor_identity (angle t)), angle_sq ht]
  unfold ddp
  ring

lemma p_zero : p 0 = 0 := by rw [p_eq zero_le_one]; simp [angle]
lemma p_one : p 1 = 1 := by simp [p]
lemma dp_one : dp 1 = π ^ 2 / 8 := by simp [dp]

lemma p_le_one {t : ℝ} (ht : t ≤ 1) : p t ≤ 1 := by
  rw [p_eq ht]
  exact Real.cos_le_one _

lemma dp_le {t : ℝ} (ht : t ≤ 1) : dp t ≤ π ^ 2 / 8 := by
  rw [dp_eq ht]
  exact mul_le_of_le_one_right (by positivity) (Real.sinc_le_one _)

lemma angle_mem {t : ℝ} (ht : 0 ≤ t) : angle t ∈ Icc 0 (π / 2) := by
  unfold angle
  exact ⟨by positivity, mul_le_of_le_one_right (half_pos Real.pi_pos).le
    (Real.sqrt_le_one.mpr (by linarith))⟩

lemma p_pos {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < p t := by
  rw [p_eq ht.2]
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨lt_of_lt_of_le (neg_lt_zero.mpr (half_pos Real.pi_pos)) (angle_mem ht.1.le).1, ?_⟩
  have hs : Real.sqrt (1 - t) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by linarith [ht.1])
  exact mul_lt_of_lt_one_right (half_pos Real.pi_pos) hs

lemma sinc_positive {z : ℝ} (hz : z ∈ Icc 0 (π / 2)) : 0 < Real.sinc z := by
  rcases eq_or_lt_of_le hz.1 with h0 | hp
  · rw [← h0, Real.sinc_zero]; exact zero_lt_one
  rw [Real.sinc_of_ne_zero hp.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos, hz.2])) hp

lemma dp_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < dp t := by
  rw [dp_eq ht.2]
  exact mul_pos (by positivity) (sinc_positive (angle_mem ht.1))

lemma ddp_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < ddp t := by
  have hk (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      0 < x ^ 2 * Real.sinc (angle t * x) := by
    have hz := angle_mem ht.1
    exact mul_pos (sq_pos_of_pos hx.1) (sinc_positive
      ⟨mul_nonneg hz.1 hx.1.le, (mul_le_of_le_one_right hz.1 hx.2).trans hz.2⟩)
  unfold ddp factor
  refine mul_pos (by positivity) (intervalIntegral.integral_pos zero_lt_one
    (by fun_prop) (fun x hx => (hk x hx).le) ?_)
  exact ⟨1, ⟨zero_le_one, le_rfl⟩, hk 1 ⟨zero_lt_one, le_rfl⟩⟩

end
end PlanarPolya.Payne

open Set
open scoped Real ContDiff Topology

namespace PlanarPolya.Payne

noncomputable section

/-- A small Gaussian perturbation turns a nonnegative residual with one
strictly positive patch into a uniform positive gain relative to the test. -/
lemma gain_constants {m C r q : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hr : 0 < r)
    (hq : 0 < q) (B : ℝ) :
    ∃ a ε δ : ℝ, 0 < a ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < δ ∧
      ∀ R V d E : ℝ, 0 ≤ R → R ≤ B → 0 < V → V ≤ 1 → d ≤ C → 0 ≤ E →
      (R < r → q ≤ E) → (d ≤ 0 ∨ m ≤ V) →
      δ * ((1 - ε * Real.exp (-a * R)) * V) ≤
        (1 - ε * Real.exp (-a * R)) * E +
          4 * a * ε * Real.exp (-a * R) * ((a * R - 1) * V - d) := by
  let a := (2 + C / m) / r
  have ha : 0 < a := by unfold a; positivity
  let ε := min (1/2) (q / (16 * a * (1 + C)))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1/2 := min_le_left _ _
  have heq : ε * (16 * a * (1 + C)) ≤ q :=
    (le_div_iff₀ (by positivity : 0 < 16 * a * (1 + C))).mp (min_le_right _ _)
  let δ := min (q / 4) (4 * a * ε * Real.exp (-a * B))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨a, ε, δ, ha, he, he', hd, ?_⟩
  intro R V d E hR hRB hV hV1 hdC hE hlocal hsign
  have hu : Real.exp (-a * R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hR)
  have hF : 1/2 ≤ 1 - ε * Real.exp (-a * R) := by
    linarith only [he', mul_le_of_le_one_right he.le hu]
  have hF0 : 0 ≤ 1 - ε * Real.exp (-a * R) := by linarith only [hF]
  have hF1 : 1 - ε * Real.exp (-a * R) ≤ 1 := sub_le_self _ (by positivity)
  have hFv := mul_le_of_le_one_left hV.le hF1
  have hδv := mul_le_mul_of_nonneg_left hFv hd.le
  rcases lt_or_ge R r with hn | hf
  · have hq1 := mul_le_mul hF (hlocal hn) hq.le hF0
    have hx : -(1+C) ≤ (a * R - 1) * V - d := by
      linarith only [hdC, hV1, mul_nonneg (mul_nonneg ha.le hR) hV.le]
    have hy := mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ 4 * a * ε * Real.exp (-a * R))
    have hz := mul_le_of_le_one_right (by positivity : 0 ≤ 4 * a * ε * (1 + C)) hu
    have hw : δ ≤ q/4 := min_le_left _ _
    linarith only [hδv, mul_le_of_le_one_right hd.le hV1, hw, hq1, hy, hz, heq]
  · have haR : 2 + C / m ≤ a * R := by
      calc
        _ = a * r := (div_mul_cancel₀ _ hr.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hf ha.le
    have hmC : 0 ≤ C / m := div_nonneg hC hm.le
    have hcoeff : 0 ≤ a * R - 2 := by linarith only [haR, hmC]
    have hx : V ≤ (a * R - 1) * V - d := by
      rcases hsign with hn | hl
      · linarith only [hn, mul_nonneg hcoeff hV.le]
      · have hcm : C / m ≤ a * R - 2 := by linarith only [haR]
        have hd1 := (div_le_iff₀ hm).mp hcm
        linarith only [hdC, hd1, mul_le_mul_of_nonneg_left hl hcoeff]
    have hmin : δ ≤ 4 * a * ε * Real.exp (-a * R) := by
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hRB (neg_nonpos.mpr ha.le))
    exact hδv.trans <| (mul_le_mul hmin hx hV.le (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg hF0 hE))

lemma p_mono : MonotoneOn p (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_p.continuousOn
  · exact fun x _ => (hasDerivAt_p x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hasDerivAt_p x).deriv]
    exact (dp_pos (interior_subset hx)).le

end
end PlanarPolya.Payne

open Set
open scoped Real ContDiff Topology

namespace PlanarPolya.Payne

noncomputable section

variable {Ω : Set Plane} {u v : Plane → ℝ} {x : Plane}

lemma dense_eq (u : Plane → ℝ) (x : Plane) :
    density u x = D 0 u x ^ 2 + D 1 u x ^ 2 := by
  unfold density D
  rw [Fin.sum_univ_two]

lemma diff₂ (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hx : x ∈ Ω) :
    DifferentiableAt ℝ u x :=
  (hu.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)

lemma diff_D (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hx : x ∈ Ω) (i : Fin 2) :
    DifferentiableAt ℝ (D i u) x := by
  have h : ContDiffOn ℝ 1 (D i u) Ω :=
    (hu.fderiv_of_isOpen ho (by decide)).clm_apply contDiffOn_const
  exact (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)

lemma d_prod (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    D i (fun y => u y * v y) x = u x * D i v x + v x * D i u x := by
  unfold D
  rw [fderiv_fun_mul hu hv]
  rfl

lemma d_sum (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : Fin 2) :
    D i (fun y => u y + v y) x = D i u x + D i v x := by
  unfold D
  rw [fderiv_fun_add hu hv]
  rfl

lemma d_scalar {f : ℝ → ℝ} {k : ℝ} (hf : HasDerivAt f k (u x))
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) :
    D i (f ∘ u) x = k * D i u x := by
  unfold D
  rw [(hf.comp_hasFDerivAt x hu.hasFDerivAt).fderiv]
  rfl

lemma dd_prod (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hx : x ∈ Ω) (i : Fin 2) :
    D i (D i (fun y => u y * v y)) x =
      u x * D i (D i v) x + v x * D i (D i u) x + 2 * D i u x * D i v x := by
  have he : D i (fun y => u y * v y) =ᶠ[𝓝 x] fun y => u y * D i v y + v y * D i u y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact d_prod (diff₂ ho hu hy) (diff₂ ho hv hy) i
  have hf := diff₂ ho hu hx
  have hg := diff₂ ho hv hx
  have hd := diff_D ho hu hx i
  have he' := diff_D ho hv hx i
  have hr : D i (D i (fun y => u y * v y)) x =
      D i (fun y => u y * D i v y + v y * D i u y) x :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) (he.fderiv_eq (𝕜 := ℝ))
  have hp : DifferentiableAt ℝ (fun y => u y * D i v y) x := hf.mul he'
  have hq : DifferentiableAt ℝ (fun y => v y * D i u y) x := hg.mul hd
  rw [hr, d_sum hp hq, d_prod hf he', d_prod hg hd]
  ring

lemma lap_prod (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (hx : x ∈ Ω) :
    lap (fun y => u y * v y) x =
      u x * lap v x + v x * lap u x + 2 * bil u v x := by
  unfold lap bil
  rw [dd_prod ho hu hv hx, dd_prod ho hu hv hx]
  ring

lemma dd_scalar {f f' f'' : ℝ → ℝ} (hd : ∀ z, HasDerivAt f (f' z) z)
    (he : ∀ z, HasDerivAt f' (f'' z) z) (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hx : x ∈ Ω) (i : Fin 2) :
    D i (D i (f ∘ u)) x = f' (u x) * D i (D i u) x + f'' (u x) * D i u x ^ 2 := by
  have heq : D i (f ∘ u) =ᶠ[𝓝 x] fun y => (f' ∘ u) y * D i u y := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact d_scalar (hd _) (diff₂ ho hu hy) i
  have hf : D i (D i (f ∘ u)) x = D i (fun y => (f' ∘ u) y * D i u y) x :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) (heq.fderiv_eq (𝕜 := ℝ))
  have ha := diff₂ ho hu hx
  have hb : DifferentiableAt ℝ (f' ∘ u) x := (he (u x)).differentiableAt.comp x ha
  rw [hf, d_prod hb (diff_D ho hu hx i), d_scalar (he _) ha]
  simp only [Function.comp_apply]
  ring

lemma lap_scalar {f f' f'' : ℝ → ℝ} (hd : ∀ z, HasDerivAt f (f' z) z)
    (he : ∀ z, HasDerivAt f' (f'' z) z) (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hx : x ∈ Ω) :
    lap (f ∘ u) x = f' (u x) * lap u x + f'' (u x) * density u x := by
  unfold lap
  rw [dd_scalar hd he ho hu hx, dd_scalar hd he ho hu hx, dense_eq]
  ring

def radiusSq (z x : Plane) : ℝ := (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2

lemma radiusSq_nonneg (z x : Plane) : 0 ≤ radiusSq z x := by
  unfold radiusSq
  positivity

lemma radiusSq_smooth (z : Plane) : ContDiff ℝ 2 (radiusSq z) :=
  (((contDiff_apply ℝ ℝ (0 : Fin 2)).sub contDiff_const).pow 2).add
    (((contDiff_apply ℝ ℝ (1 : Fin 2)).sub contDiff_const).pow 2)

lemma d_radiusSq (z x : Plane) (i : Fin 2) :
    D i (radiusSq z) x = 2 * (x i - z i) := by
  have h (j : Fin 2) := (hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (z j)
  unfold D radiusSq
  rw [fderiv_fun_add ((h 0).pow 2).differentiableAt ((h 1).pow 2).differentiableAt,
    ((h 0).pow 2).fderiv, ((h 1).pow 2).fderiv]
  fin_cases i <;> simp [nsmul_eq_mul]

lemma dd_radiusSq (z x : Plane) (i : Fin 2) :
    D i (D i (radiusSq z)) x = 2 := by
  have hh : D i (radiusSq z) = fun y => 2 * (y i - z i) := funext fun y => d_radiusSq z y i
  rw [hh]
  have h := (hasFDerivAt_apply (𝕜 := ℝ) i x).sub_const (z i)
  unfold D
  rw [fderiv_const_mul h.differentiableAt, h.fderiv]
  simp

lemma lap_radiusSq (z x : Plane) : lap (radiusSq z) x = 4 := by
  rw [lap, dd_radiusSq, dd_radiusSq]
  norm_num

lemma density_radiusSq (z x : Plane) : density (radiusSq z) x = 4 * radiusSq z x := by
  rw [dense_eq, d_radiusSq, d_radiusSq]
  unfold radiusSq
  ring

lemma expand_dir (u : Plane → ℝ) (x z : Plane) :
    fderiv ℝ u x (x - z) =
      (x 0 - z 0) * D 0 u x + (x 1 - z 1) * D 1 u x := by
  have he : x - z = (x 0 - z 0) • (Pi.single 0 (1 : ℝ) : Plane) +
      (x 1 - z 1) • (Pi.single 1 (1 : ℝ) : Plane) := by
    ext j
    fin_cases j <;> simp
  rw [he, map_add, map_smul, map_smul]
  rfl

lemma radiusSq_small {z x : Plane} {r : ℝ} (hr : 0 < r) (hh : radiusSq z x < r ^ 2) :
    x ∈ Metric.ball z r := by
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  unfold radiusSq at hh
  apply abs_lt_of_sq_lt_sq _ hr.le
  fin_cases i <;> dsimp <;> linarith [sq_nonneg (x 0 - z 0), sq_nonneg (x 1 - z 1)]

end
end PlanarPolya.Payne

open Set
open scoped Real ContDiff Topology

namespace PlanarPolya.Payne

noncomputable section

variable {Ω : Set Plane} {U : Plane → ℝ} {x : Plane} {M : ℝ}

def bump (a ε R : ℝ) : ℝ := 1 - ε * Real.exp (-a * R)

def dbump (a ε R : ℝ) : ℝ := a * ε * Real.exp (-a * R)

def ddbump (a ε R : ℝ) : ℝ := -(a ^ 2) * ε * Real.exp (-a * R)

lemma hasDerivAt_bump (a ε R : ℝ) : HasDerivAt (bump a ε) (dbump a ε R) R := by
  have h : HasDerivAt (fun t : ℝ => -a * t) (-a) R := hasDerivAt_const_mul (-a)
  convert! (h.exp.const_mul ε).const_sub 1 using 1
  unfold dbump
  ring

lemma hasDerivAt_dbump (a ε R : ℝ) : HasDerivAt (dbump a ε) (ddbump a ε R) R := by
  have h : HasDerivAt (fun t : ℝ => -a * t) (-a) R := hasDerivAt_const_mul (-a)
  convert! h.exp.const_mul (a * ε) using 1
  unfold ddbump
  ring

lemma bump_smooth (a ε : ℝ) : ContDiff ℝ 2 (bump a ε) := by
  unfold bump
  fun_prop

lemma bump_pos {a ε R : ℝ} (ha : 0 < a) (he : 0 < ε)
    (he' : ε ≤ 1 / 2) (hR : 0 ≤ R) : 0 < bump a ε R := by
  have hu : Real.exp (-a * R) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hR)
  unfold bump
  linarith only [he', mul_le_of_le_one_right he.le hu]

lemma lap_bump (z x : Plane) (a ε : ℝ) :
    lap (bump a ε ∘ radiusSq z) x =
      4 * a * ε * Real.exp (-a * radiusSq z x) * (1 - a * radiusSq z x) := by
  rw [lap_scalar (hasDerivAt_bump a ε) (hasDerivAt_dbump a ε)
    isOpen_univ (radiusSq_smooth z).contDiffOn (mem_univ x),
    lap_radiusSq, density_radiusSq]
  unfold dbump ddbump
  ring

def radial (U : Plane → ℝ) (z x : Plane) : ℝ := dp (U x) * fderiv ℝ U x (x - z)

lemma bil_bump (z : Plane) (a ε : ℝ) (hU : DifferentiableAt ℝ U x) :
    bil (bump a ε ∘ radiusSq z) (p ∘ U) x =
      2 * a * ε * Real.exp (-a * radiusSq z x) * radial U z x := by
  have hd := (radiusSq_smooth z).differentiable (by decide) x
  rw [bil, d_scalar (hasDerivAt_bump a ε _) hd,
    d_scalar (hasDerivAt_bump a ε _) hd, d_scalar (hasDerivAt_p _) hU, d_scalar (hasDerivAt_p _) hU,
    d_radiusSq, d_radiusSq, radial, expand_dir]
  unfold dbump
  ring

def defect (M : ℝ) (U : Plane → ℝ) (x : Plane) : ℝ :=
  ddp (U x) * (2 * (1 - U x) - M * density U x) / M

lemma defect_cont (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 U Ω) (M : ℝ) :
    ContinuousOn (defect M U) Ω := by
  have hd (i : Fin 2) : ContinuousOn (D i U) Ω :=
    (hu.continuousOn_fderiv_of_isOpen ho (by decide)).clm_apply continuousOn_const
  have hdens : ContinuousOn (density U) Ω := by
    rw [show density U = fun y => D 0 U y ^ 2 + D 1 U y ^ 2 from funext (dense_eq U)]
    exact ((hd 0).pow 2).add ((hd 1).pow 2)
  unfold defect
  exact ((continuous_ddp.comp_continuousOn hu.continuousOn).mul
    ((continuousOn_const.mul (continuousOn_const.sub hu.continuousOn)).sub
      (continuousOn_const.mul hdens))).div_const M

lemma defect_eq (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 U Ω) (hM : 0 < M)
    (hx : x ∈ Ω) (hle : U x ≤ 1) (heq : M * lap U x = -1) :
    defect M U x = -lap (p ∘ U) x - (π ^ 2 / 8 / M) * p (U x) := by
  rw [lap_scalar hasDerivAt_p hasDerivAt_dp ho hu hx]
  have hh := ode hle
  unfold defect
  have h : (π ^ 2 / 8 / M) * p (U x) =
      (dp (U x) - 2 * (1 - U x) * ddp (U x)) / M := by rw [hh]; ring
  rw [h]
  field_simp
  <;> linear_combination dp (U x) * heq

def perturbed (U : Plane → ℝ) (z : Plane) (a ε : ℝ) (x : Plane) : ℝ :=
  (bump a ε ∘ radiusSq z) x * (p ∘ U) x

lemma perturbed_smooth (hu : ContDiffOn ℝ 2 U Ω) (z : Plane) (a ε : ℝ) :
    ContDiffOn ℝ 2 (perturbed U z a ε) Ω :=
  ((bump_smooth a ε).comp (radiusSq_smooth z)).contDiffOn.mul
    (contDiff_p.comp_contDiffOn hu)

lemma perturbed_residual (ho : IsOpen Ω) (hu : ContDiffOn ℝ 2 U Ω)
    (hM : 0 < M) (hx : x ∈ Ω) (hle : U x ≤ 1) (heq : M * lap U x = -1)
    (z : Plane) (a ε : ℝ) :
    -lap (perturbed U z a ε) x - (π ^ 2 / 8 / M) * perturbed U z a ε x =
      (1 - ε * Real.exp (-a * radiusSq z x)) * defect M U x +
      4 * a * ε * Real.exp (-a * radiusSq z x) *
        ((a * radiusSq z x - 1) * p (U x) - radial U z x) := by
  unfold perturbed
  rw [lap_prod ho ((bump_smooth a ε).comp (radiusSq_smooth z)).contDiffOn
    (contDiff_p.comp_contDiffOn hu) hx, lap_bump,
    bil_bump z a ε (diff₂ ho hu hx), defect_eq ho hu hM hx hle heq]
  simp only [Function.comp_apply, bump]
  ring

lemma radial_bound {z : Plane} {B : ℝ} (hM : 0 < M) (hR : radiusSq z x ≤ B)
    (hr : U x ∈ Ioc (0 : ℝ) 1)
    (hP : M * density U x ≤ 2 * (1 - U x)) :
    radial U z x ≤ (π ^ 2 / 8) * ((2 / M + B) / 2) := by
  have hd : density U x ≤ 2 / M := by
    rw [le_div_iff₀ hM]
    linarith only [hP, hr.1]
  have hB := (radiusSq_nonneg z x).trans hR
  have hdir : fderiv ℝ U x (x - z) ≤ (2 / M + B) / 2 := by
    rw [expand_dir]
    rw [dense_eq] at hd
    unfold radiusSq at hR
    linarith only [hR, hd, sq_nonneg ((x 0 - z 0) - D 0 U x),
      sq_nonneg ((x 1 - z 1) - D 1 U x)]
  unfold radial
  exact (mul_le_mul_of_nonneg_left hdir (dp_pos (Ioc_subset_Icc_self hr)).le).trans
    (mul_le_mul_of_nonneg_right (dp_le hr.2) (by positivity))

lemma radial_sign {z : Plane} (hu : U x ∈ Ioc (0 : ℝ) 1)
    (hz : U z ∈ Ioc (0 : ℝ) 1) (hdir : U x ≤ U z → 0 ≤ fderiv ℝ U x (z - x)) :
    radial U z x ≤ 0 ∨ p (U z) ≤ p (U x) := by
  rcases le_total (U x) (U z) with h | h
  · left
    have hneg : fderiv ℝ U x (x-z) ≤ 0 := by
      rw [← neg_sub z x, map_neg, neg_nonpos]
      exact hdir h
    exact mul_nonpos_of_nonneg_of_nonpos (dp_pos (Ioc_subset_Icc_self hu)).le hneg
  · exact Or.inr (p_mono (Ioc_subset_Icc_self hz) (Ioc_subset_Icc_self hu) h)

end
end PlanarPolya.Payne

open Set
open scoped Real ContDiff Topology

namespace PlanarPolya.Payne

noncomputable section

/-- A strict Barta bound.  The maximum-point singularity is handled by
the smooth integral profile. The interior point where the gradient
inequality is strict supplies a patch of uniformly positive residual.
A Gaussian perturbation propagates that gain to the full domain. -/
theorem strict_payne {Ω : Set Plane} {M L : ℝ} {U : Plane → ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hM : 0 < M) (hu : ContDiffOn ℝ 2 U Ω)
    (hr : ∀ x ∈ Ω, U x ∈ Ioc (0 : ℝ) 1)
    (heq : ∀ x ∈ Ω, M * lap U x = -1)
    (hP : ∀ x ∈ Ω, M * density U x ≤ 2 * (1 - U x))
    (hstrict : ∃ x ∈ Ω, M * density U x < 2 * (1 - U x))
    (hdir : ∀ x ∈ Ω, ∀ y ∈ Ω, U x ≤ U y → 0 ≤ fderiv ℝ U x (y - x))
    (hbarta : ∀ v : Plane → ℝ, ContDiffOn ℝ 2 v Ω → (∀ x ∈ Ω, 0 < v x) →
      ∀ c : ℝ, (∀ x ∈ Ω, c * v x ≤ -lap v x) → c ≤ L) :
    π ^ 2 / 8 < L * M := by
  obtain ⟨z, hz, hgap⟩ := hstrict
  have hdef : 0 < defect M U z :=
    div_pos (mul_pos (ddp_pos (Ioc_subset_Icc_self (hr z hz))) (sub_pos.mpr hgap)) hM
  let q := defect M U z / 2
  have hq : 0 < q := half_pos hdef
  have hc := (defect_cont ho hu M z hz).continuousAt (ho.mem_nhds hz)
  have hpatch : {y | q < defect M U y} ∈ 𝓝 z :=
    hc.preimage_mem_nhds (lt_mem_nhds (half_lt_self hdef))
  obtain ⟨r, hrad, hpatch⟩ := Metric.mem_nhds_iff.mp hpatch
  obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (radiusSq_smooth z).continuous.continuousOn
  have hR (x : Plane) (hx : x ∈ Ω) : radiusSq z x ≤ B := by
    have h := hB x (subset_closure hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (radiusSq_nonneg z x)] at h
    exact h
  have hB0 := (radiusSq_nonneg z z).trans (hR z hz)
  have hC : 0 ≤ (π ^ 2 / 8) * ((2 / M + B) / 2) := by positivity
  obtain ⟨a, ε, δ, ha, hε, hε', hδ, gain⟩ :=
    gain_constants (p_pos (hr z hz)) hC (sq_pos_of_pos hrad) hq B
  have hv (x : Plane) (hx : x ∈ Ω) : 0 < perturbed U z a ε x :=
    mul_pos (bump_pos ha hε hε' (radiusSq_nonneg _ _)) (p_pos (hr x hx))
  have hg (x : Plane) (hx : x ∈ Ω) :
      (π ^ 2 / 8 / M + δ) * perturbed U z a ε x ≤ -lap (perturbed U z a ε) x := by
    have hEx : 0 ≤ defect M U x :=
      div_nonneg (mul_nonneg (ddp_pos (Ioc_subset_Icc_self (hr x hx))).le
        (sub_nonneg.mpr (hP x hx))) hM.le
    have hlocal (hl : radiusSq z x < r ^ 2) : q ≤ defect M U x :=
      (show q < defect M U x from hpatch (radiusSq_small hrad hl)).le
    have ht := gain (radiusSq z x) (p (U x)) (radial U z x) (defect M U x)
      (radiusSq_nonneg z x) (hR x hx) (p_pos (hr x hx)) (p_le_one (hr x hx).2)
      (radial_bound hM (hR x hx) (hr x hx) (hP x hx)) hEx hlocal
      (radial_sign (hr x hx) (hr z hz) (hdir x hx z hz))
    rw [← perturbed_residual ho hu hM hx (hr x hx).2 (heq x hx) z a ε] at ht
    change δ * perturbed U z a ε x ≤ _ at ht
    linarith only [ht]
  have hspec := hbarta _ (perturbed_smooth hu z a ε) hv _ hg
  exact (div_lt_iff₀ hM).mp (lt_of_lt_of_le (lt_add_of_pos_right _ hδ) hspec)

end
end PlanarPolya.Payne

open Set Filter
open scoped ContDiff Topology Real

namespace PlanarPolya.Kennington
noncomputable section

variable {Ω : Set Plane} {f : Plane → ℝ}

lemma affine_smooth (x : Plane) (s : ℝ) :
    ContDiff ℝ 2 (fun z : Plane => x + s • z) :=
  contDiff_const.add (contDiff_id.const_smul s)

lemma d_affine (x : Plane) (s : ℝ) (h : Plane)
    (hf : DifferentiableAt ℝ f (x + s • h)) (i : Fin 2) :
    D i (fun z => f (x + s • z)) h = s * D i f (x + s • h) := by
  have hc : HasFDerivAt (fun z : Plane => x + s • z)
      (s • ContinuousLinearMap.id ℝ Plane) h :=
    ((hasFDerivAt_id (𝕜 := ℝ) h).const_smul s).const_add x
  have hd : HasFDerivAt (fun z : Plane => f (x + s • z))
      ((fderiv ℝ f (x + s • h)).comp (s • ContinuousLinearMap.id ℝ Plane)) h :=
    hf.hasFDerivAt.comp h hc
  unfold D
  rw [hd.fderiv]
  simp

lemma lap_affine (x : Plane) (s : ℝ) (h : Plane)
    (hf : ContDiffAt ℝ 2 f (x + s • h)) :
    lap (fun z => f (x + s • z)) h = s^2 * lap f (x + s • h) := by
  have hc := (affine_smooth x s).continuous.continuousAt (x := h)
  have dd (i : Fin 2) : D i (D i (fun z => f (x + s • z))) h =
      s^2 * D i (D i f) (x + s • h) := by
    have he : D i (fun z => f (x + s • z)) =ᶠ[𝓝 h]
        (fun z => s * D i f (x + s • z)) := by
      filter_upwards [hc.tendsto.eventually (hf.eventually (by decide))] with z hz
      exact d_affine x s z (hz.differentiableAt (by decide)) i
    have hD := (d_at hf i).differentiableAt_one
    have ht : DifferentiableAt ℝ (fun z => D i f (x + s • z)) h :=
      DifferentiableAt.comp (g := D i f) (f := fun z : Plane => x + s • z) h hD
        ((affine_smooth x s).differentiable (by decide) h)
    change fderiv ℝ _ h (axis i) = _
    rw [he.fderiv_eq, fderiv_const_mul ht]
    change s * D i (fun z => D i f (x + s • z)) h = _
    rw [d_affine x s h hD]
    ring
  simp only [lap, dd, mul_add]

lemma smooth_affine_zero {x : Plane} (hf : ContDiffAt ℝ 2 f x) (s : ℝ) :
    ContDiffAt ℝ 2 (fun z : Plane => f (x + s • z)) 0 := by
  have h : ContDiffAt ℝ 2 f (x + s • (0 : Plane)) := by simpa using hf
  exact h.comp 0 (affine_smooth x s).contDiffAt

lemma lap_affine_zero {x : Plane} (hf : ContDiffAt ℝ 2 f x) (s : ℝ) :
    lap (fun z : Plane => f (x + s • z)) 0 = s^2 * lap f x := by
  simpa using lap_affine (f := f) x s 0 (by simpa using hf)

lemma d_affine_zero {x : Plane} (hf : ContDiffAt ℝ 2 f x) (s : ℝ) (i : Fin 2) :
    D i (fun z : Plane => f (x + s • z)) 0 = s * D i f x := by
  simpa using d_affine (f := f) x s 0 (by simpa using hf.differentiableAt (by decide)) i

lemma sqrt_equation {w : Plane → ℝ} (ho : IsOpen Ω)
    (hud : ContDiffOn ℝ 2 f Ω) (heq : ∀ x ∈ Ω, lap w x = -1)
    (hsq : ∀ x, w x = f x * f x) {x : Plane} (hx : x ∈ Ω) :
    f x * lap f x = -(1/2 + density f x) := by
  have he := heq x hx
  rw [show w = fun y => f y * f y from funext hsq, Payne.lap_prod ho hud hud hx] at he
  rw [Payne.dense_eq]
  unfold bil at he
  linarith only [he]

end
end PlanarPolya.Kennington


open Set Filter
open scoped ContDiff Topology Real

namespace PlanarPolya.Kennington
noncomputable section

variable {Ω : Set Plane} {f : Plane → ℝ}
variable {x y z : Plane} {a b : ℝ}

def variation (f : Plane → ℝ) (x y z : Plane) (a b s t : ℝ) (h : Plane) : ℝ :=
  a * f (x + s • h) + b * f (y + t • h) - f (z + (a * s + b * t) • h)

lemma variation_first (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y)
    (hz : ContDiffAt ℝ 2 f z) (s t : ℝ)
    (hm : IsLocalMax (variation f x y z a b s t) 0) (i : Fin 2) :
    a * (s * D i f x) + b * (t * D i f y) - (a * s + b * t) * D i f z = 0 := by
  have h₁ := (smooth_affine_zero hx s).differentiableAt (by decide)
  have h₂ := (smooth_affine_zero hy t).differentiableAt (by decide)
  have h₃ := (smooth_affine_zero hz (a*s+b*t)).differentiableAt (by decide)
  have hm' : D i (variation f x y z a b s t) 0 = 0 := by
    rw [D, hm.fderiv_eq_zero]
    rfl
  have h₄ : DifferentiableAt ℝ (fun v => a * f (x + s • v)) 0 := h₁.const_mul a
  have h₅ : DifferentiableAt ℝ (fun v => b * f (y + t • v)) 0 := h₂.const_mul b
  have h₆ : DifferentiableAt ℝ (fun v => a * f (x + s • v) + b * f (y + t • v)) 0 :=
    h₄.add h₅
  unfold D variation at hm'
  rw [fderiv_fun_sub h₆ h₃, fderiv_fun_add h₄ h₅, fderiv_const_mul h₁,
    fderiv_const_mul h₂] at hm'
  rw [← d_affine_zero hx, ← d_affine_zero hy, ← d_affine_zero hz]
  exact hm'

lemma variation_gradient (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y)
    (hz : ContDiffAt ℝ 2 f z) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ s t, IsLocalMax (variation f x y z a b s t) 0) :
    density f x = density f z ∧ density f y = density f z := by
  have h₁ (i : Fin 2) : D i f x = D i f z := by
    have h := variation_first hx hy hz 1 0 (hm 1 0) i
    apply mul_left_cancel₀ ha.ne'
    linarith only [h]
  have h₂ (i : Fin 2) : D i f y = D i f z := by
    have h := variation_first hx hy hz 0 1 (hm 0 1) i
    apply mul_left_cancel₀ hb.ne'
    linarith only [h]
  simp only [Payne.dense_eq, h₁, h₂, and_self]


lemma variation_second (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y)
    (hz : ContDiffAt ℝ 2 f z) (s t : ℝ)
    (hm : IsLocalMax (variation f x y z a b s t) 0)
    (hmax : ∀ {u : Plane → ℝ}, ContDiffAt ℝ 2 u 0 → IsLocalMax u 0 → lap u 0 ≤ 0) :
    a * (s ^ 2 * lap f x) + b * (t ^ 2 * lap f y) -
      (a * s + b * t) ^ 2 * lap f z ≤ 0 := by
  have h₁ := smooth_affine_zero hx s
  have h₂ := smooth_affine_zero hy t
  have h₃ := smooth_affine_zero hz (a*s+b*t)
  have h₄ : ContDiffAt ℝ 2 (fun v => a * f (x + s • v)) 0 := contDiffAt_const.mul h₁
  have h₅ : ContDiffAt ℝ 2 (fun v => b * f (y + t • v)) 0 := contDiffAt_const.mul h₂
  have h₆ := hmax ((h₄.add h₅).sub h₃) hm
  rw [lap_diff (h₄.add h₅) h₃, lap_sum h₄ h₅, lap_mul_const h₁, lap_mul_const h₂,
    lap_affine_zero hx, lap_affine_zero hy, lap_affine_zero hz] at h₆
  exact h₆

lemma variation_algebra {X Y Z A B C q : ℝ} (hq : 0 < q)
    (hX : X * A = -q) (hY : Y * B = -q) (hZ : Z * C = -q) (hp : 0 < Z)
    (h : a * (X ^ 2 * A) + b * (Y ^ 2 * B) - (a * X + b * Y) ^ 2 * C ≤ 0) :
    a * X + b * Y ≤ Z := by
  by_contra! hg
  have hA : X ^ 2 * A = -q * X := by linear_combination X * hX
  have hB : Y ^ 2 * B = -q * Y := by linear_combination Y * hY
  rw [hA, hB] at h
  have hpos : 0 < (a * X + b * Y) * q * ((a * X + b * Y) - Z) :=
    mul_pos (mul_pos (hp.trans hg) hq) (sub_pos.mpr hg)
  apply hpos.not_ge
  linear_combination Z * h + (a * X + b * Y)^2 * hZ

lemma variation_bound (hx : ContDiffAt ℝ 2 f x) (hy : ContDiffAt ℝ 2 f y)
    (hz : ContDiffAt ℝ 2 f z) (ha : 0 < a) (hb : 0 < b)
    (hm : ∀ s t, IsLocalMax (variation f x y z a b s t) 0)
    (hX : f x * lap f x = -(1/2 + density f x))
    (hY : f y * lap f y = -(1/2 + density f y))
    (hZ : f z * lap f z = -(1/2 + density f z))
    (hp : 0 < f z)
    (hmax : ∀ {u : Plane → ℝ}, ContDiffAt ℝ 2 u 0 → IsLocalMax u 0 → lap u 0 ≤ 0) :
    a * f x + b * f y ≤ f z := by
  obtain ⟨hdx, hdy⟩ := variation_gradient hx hy hz ha hb hm
  rw [hdx] at hX
  rw [hdy] at hY
  have hq : 0 < 1/2 + density f z := by
    rw [Payne.dense_eq]
    positivity
  exact variation_algebra hq hX hY hZ hp
    (variation_second hx hy hz (f x) (f y) (hm _ _) hmax)

end
end PlanarPolya.Kennington


open Set Filter
open scoped ContDiff Topology Real

namespace PlanarPolya.Kennington
noncomputable section

variable {Ω : Set Plane} {w : Plane → ℝ}
variable {x y : Plane} {a b : ℝ}

lemma all_nonneg (hzero : ∀ x ∉ Ω, w x = 0) (hp : ∀ x ∈ Ω, 0 < w x) (z : Plane) :
    0 ≤ w z := by
  by_cases h : z ∈ Ω
  · exact (hp z h).le
  · exact (hzero z h).ge

/-- Shrinking about any point in the closure preserves the equation if
the amplitude scales quadratically. No boundary derivative is needed. -/
lemma boundary_lower (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hw : Continuous w) (hd : ContDiffOn ℝ 2 w Ω)
    (hzero : ∀ x ∉ Ω, w x = 0) (hp : ∀ x ∈ Ω, 0 < w x) (heq : ∀ x ∈ Ω, lap w x = -1)
    (hx : x ∈ closure Ω) (ha : 0 ≤ a) (hb' : 0 < b) (hab : a + b = 1)
    (hmax : ∀ {u v : Plane → ℝ}, IsOpen Ω → Bornology.IsBounded Ω →
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      ContDiffOn ℝ 2 u Ω → ContDiffOn ℝ 2 v Ω →
      (∀ z ∈ Ω, lap v z ≤ lap u z) →
      (∀ z ∈ closure Ω, z ∉ Ω → u z ≤ v z) → ∀ z ∈ Ω, u z ≤ v z) :
    b * √(w y) ≤ √(w (a • x + b • y)) := by
  have hmap : MapsTo (fun z => a • x + b • z) Ω Ω := by
    intro z hz
    exact interior_subset (hconv.combo_closure_interior_mem_interior hx
      (show z ∈ interior Ω by rwa [ho.interior_eq]) ha hb' hab)
  have hcomp := affine_smooth (a • x) b
  have hd' : ContDiffOn ℝ 2 (fun z => w (a • x + b • z)) Ω :=
    hd.comp hcomp.contDiffOn hmap
  have hd'' : ContDiffOn ℝ 2 (fun z => b^2 * w z) Ω := contDiffOn_const.mul hd
  have hh (z : Plane) (hz : z ∈ Ω) :
      lap (fun z => w (a • x + b • z)) z ≤ lap (fun z => b^2 * w z) z := by
    rw [lap_affine (a • x) b z (hd.contDiffAt (ho.mem_nhds (hmap hz))),
      lap_mul_const (hd.contDiffAt (ho.mem_nhds hz)), heq z hz, heq _ (hmap hz)]
  have hbd (z : Plane) (_hz : z ∈ closure Ω) (hn : z ∉ Ω) :
      b^2 * w z ≤ w (a • x + b • z) := by
    rw [hzero z hn, mul_zero]
    exact all_nonneg hzero hp _
  by_cases hy : y ∈ Ω
  · have h := hmax ho hb (continuous_const.mul hw).continuousOn
      (hw.comp hcomp.continuous).continuousOn hd'' hd' hh hbd y hy
    change b ^ 2 * w y ≤ w (a • x + b • y) at h
    simpa only [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb'.le] using Real.sqrt_le_sqrt h
  · rw [hzero y hy, Real.sqrt_zero, mul_zero]
    exact Real.sqrt_nonneg _

end
end PlanarPolya.Kennington


open Set Filter
open scoped ContDiff Topology Real

namespace PlanarPolya.Kennington
noncomputable section

variable {Ω : Set Plane} {f : Plane → ℝ} {x y : Plane} {a b : ℝ}

def defect (f : Plane → ℝ) (a b : ℝ) (p : Plane × Plane) : ℝ :=
  a * f p.1 + b * f p.2 - f (a • p.1 + b • p.2)

lemma defect_cont (hf : Continuous f) (a b : ℝ) : Continuous (defect f a b) := by
  unfold defect
  fun_prop

lemma variation_max (ho : IsOpen Ω) (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hm : IsMaxOn (defect f a b) (closure Ω ×ˢ closure Ω) (x, y)) (s t : ℝ) :
    IsLocalMax (variation f x y (a • x + b • y) a b s t) 0 := by
  have h₁ : ∀ᶠ u : Plane in 𝓝 0, x + s • u ∈ Ω :=
    (affine_smooth x s).continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa using hx))
  have h₂ : ∀ᶠ u : Plane in 𝓝 0, y + t • u ∈ Ω :=
    (affine_smooth y t).continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa using hy))
  filter_upwards [h₁, h₂] with u hu hv
  have hv' : defect f a b (x + s • u, y + t • u) ≤ defect f a b (x, y) :=
    hm ⟨subset_closure hu, subset_closure hv⟩
  have he : a • (x + s • u) + b • (y + t • u) =
      a • x + b • y + (a * s + b * t) • u := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_smul]
    abel
  simpa only [defect, variation, he, smul_zero, add_zero] using hv'

lemma valid_combo (ho : IsOpen Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω)
    (hconv : Convex ℝ Ω) (hf : Continuous f) (hd : ContDiffOn ℝ 2 f Ω)
    (hp : ∀ x ∈ Ω, 0 < f x)
    (hPDE : ∀ x ∈ Ω, f x * lap f x = -(1/2 + density f x))
    (ha : 0 < a) (hb' : 0 < b) (hab : a + b = 1)
    (hbd : ∀ p ∈ closure Ω ×ˢ closure Ω, (p.1 ∉ Ω ∨ p.2 ∉ Ω) → defect f a b p ≤ 0)
    (hmax : ∀ {u : Plane → ℝ}, ContDiffAt ℝ 2 u 0 → IsLocalMax u 0 → lap u 0 ≤ 0)
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    a * f x + b * f y ≤ f (a • x + b • y) := by
  obtain ⟨⟨z, w⟩, hzw, hm⟩ :=
    (hb.isCompact_closure.prod hb.isCompact_closure).exists_isMaxOn
      (hne.closure.prod hne.closure) (defect_cont hf a b).continuousOn
  have hle : defect f a b (x,y) ≤ defect f a b (z,w) :=
    hm ⟨subset_closure hx, subset_closure hy⟩
  change a * f x + b * f y ≤ _
  refine sub_nonpos.mp (hle.trans ?_)
  by_cases hz : z ∈ Ω
  · by_cases hw : w ∈ Ω
    · have hu := hconv hz hw ha.le hb'.le hab
      exact sub_nonpos.mpr (variation_bound (hd.contDiffAt (ho.mem_nhds hz))
        (hd.contDiffAt (ho.mem_nhds hw)) (hd.contDiffAt (ho.mem_nhds hu))
        ha hb' (variation_max ho hz hw hm) (hPDE _ hz) (hPDE _ hw) (hPDE _ hu)
        (hp _ hu) hmax)
    · exact hbd _ hzw (.inr hw)
  · exact hbd _ hzw (.inl hz)


/-- Square-root concavity for a classical torsion function on a bounded
convex domain. Its extension by zero need only be continuous. -/
theorem sqrt_concave {w : Plane → ℝ} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) (hw : Continuous w)
    (hd : ContDiffOn ℝ ∞ w Ω) (hzero : ∀ x ∉ Ω, w x = 0)
    (hp : ∀ x ∈ Ω, 0 < w x) (heq : ∀ x ∈ Ω, lap w x = -1) :
    ConcaveOn ℝ Ω (fun x => √(w x)) := by
  let f := fun x => √(w x)
  have h₂ : ContDiffOn ℝ 2 w Ω := hd.of_le (by decide)
  have hc : Continuous f := hw.sqrt
  have hf : ContDiffOn ℝ 2 f Ω := h₂.sqrt fun x hx => (hp x hx).ne'
  have hpos : ∀ x ∈ Ω, 0 < f x := fun x hx => Real.sqrt_pos.mpr (hp x hx)
  have hsq : ∀ x, w x = f x * f x := fun x =>
    (Real.mul_self_sqrt (all_nonneg hzero hp x)).symm
  refine ⟨hconv, ?_⟩
  intro x hx y hy a b ha hb' hab
  rcases ha.eq_or_lt with h | ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb'.eq_or_lt with h | hb'
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have hbd : ∀ p ∈ closure Ω ×ˢ closure Ω, (p.1 ∉ Ω ∨ p.2 ∉ Ω) → defect f a b p ≤ 0 := by
    rintro ⟨p,q⟩ ⟨hpc,hqc⟩ (hpn|hqn)
    · have hh := boundary_lower (y := q) ho hb hconv hw h₂ hzero hp heq hpc
        ha.le hb' hab max_comparison
      simpa only [defect, f, hzero p hpn, Real.sqrt_zero, mul_zero, zero_add]
        using sub_nonpos.mpr hh
    · have hh := boundary_lower (y := p) ho hb hconv hw h₂ hzero hp heq hqc
        hb'.le ha ((add_comm b a).trans hab) max_comparison
      rw [add_comm (b • q)] at hh
      simpa only [defect, f, hzero q hqn, Real.sqrt_zero, mul_zero, add_zero]
        using sub_nonpos.mpr hh
  exact valid_combo ho hne hb hconv hc hf hpos
    (fun _ hx => sqrt_equation ho hf heq hsq hx) ha hb' hab hbd lap_max hx hy

end
end PlanarPolya.Kennington

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

namespace PlanarPolya.Levels
noncomputable section

variable {Ω : Set Plane} {U : Plane → ℝ} {M : ℝ}

/-- An interior point of a superlevel set at its own level would
be a local minimum of the torsion function. -/
lemma level_subset_frontier (ho : IsOpen Ω) (hM : 0 < M)
    (hd : ContDiffOn ℝ 2 U Ω) (heq : ∀ x ∈ Ω, M * lap U x = -1) (t : ℝ)
    (hmax : ∀ {u : Plane → ℝ} {x : Plane}, ContDiffAt ℝ 2 u x → IsLocalMax u x → lap u x ≤ 0) :
    {x ∈ Ω | U x = t} ⊆ frontier {x ∈ Ω | t ≤ U x} := by
  rintro x ⟨hx, he⟩
  refine ⟨subset_closure ⟨hx, he.ge⟩, ?_⟩
  intro hi
  have hh : IsLocalMax (fun y => (-1:ℝ) * U y) x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with y hy
    change (-1 : ℝ) * U y ≤ (-1 : ℝ) * U x
    exact mul_le_mul_of_nonpos_left (he.le.trans hy.2) (by norm_num)
  have hc := hd.contDiffAt (ho.mem_nhds hx)
  have hm := hmax (contDiffAt_const.mul hc) hh
  rw [lap_mul_const hc] at hm
  have h := mul_le_mul_of_nonneg_left hm hM.le
  linarith only [h, heq x hx]

lemma strict_open (ho : IsOpen Ω) (hc : Continuous U) (t : ℝ) :
    IsOpen {x ∈ Ω | t < U x} :=
  ho.inter (isOpen_lt continuous_const hc)

def cutoff (Ω : Set Plane) (U : Plane → ℝ) (t : ℝ) : Plane → ℝ :=
  {x ∈ Ω | t < U x}.indicator (fun _ => (1 : ℝ))

lemma cutoff_tendsto (t : ℝ) (x : Plane) (hx : x ∉ {x ∈ Ω | U x = t}) :
    Tendsto (fun s => cutoff Ω U s x) (𝓝 t) (𝓝 (cutoff Ω U t x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases ho : x ∈ Ω
  · have hne : U x ≠ t := fun h => hx ⟨ho, h⟩
    rcases hne.lt_or_gt with h|h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [cutoff, ho, h.not_gt, hs.not_gt]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [cutoff, ho, h, hs]
  · exact Eventually.of_forall fun s => by simp [cutoff, ho]

lemma mass_continuous (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Continuous U)
    (hnull : ∀ t : ℝ, volume {x ∈ Ω | U x = t} = 0) :
    Continuous (fun t => (volume {x ∈ Ω | t < U x}).toReal) := by
  let B := Ω.indicator (fun _ => (1 : ℝ))
  have hB : Integrable B volume := by
    unfold B
    rw [integrable_indicator_iff ho.measurableSet]
    exact integrableOn_const hb.measure_lt_top.ne
  have hmeas (t : ℝ) : AEStronglyMeasurable (cutoff Ω U t) volume :=
    aestronglyMeasurable_const.indicator (strict_open ho hc t).measurableSet
  have hbound (t : ℝ) : ∀ᵐ x ∂volume, ‖cutoff Ω U t x‖ ≤ B x := by
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · by_cases h : t < U x <;> simp [cutoff, B, hx, h]
    · simp [cutoff, B, hx]
  have hint (t : ℝ) : (volume {x ∈ Ω | t < U x}).toReal = ∫ x, cutoff Ω U t x := by
    rw [cutoff, integral_indicator (strict_open ho hc t).measurableSet, setIntegral_const]
    simp [Measure.real]
  simp_rw [hint]
  rw [continuous_iff_continuousAt]
  intro t
  refine tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hB ?_
  have ha : ∀ᵐ x ∂volume, x ∉ {x ∈ Ω | U x = t} := by
    rw [ae_iff]
    simpa using hnull t
  filter_upwards [ha] with x hx using cutoff_tendsto t x hx

lemma superlevels {w : Plane → ℝ} (hM : 0 < M)
    (hp : ∀ x ∈ Ω, 0 < w x) (hn : ∀ x ∈ Ω, M * U x = w x)
    (hconc : ConcaveOn ℝ Ω (fun x => Real.sqrt (w x))) (t : ℝ) :
    Convex ℝ {x ∈ Ω | t ≤ U x} := by
  have h : {x ∈ Ω | t ≤ U x} =
      {x ∈ Ω | Real.sqrt (M * t) ≤ Real.sqrt (w x)} := by
    ext x
    simp only [mem_setOf_eq]
    exact and_congr_right fun hx => by
      rw [Real.sqrt_le_sqrt_iff (hp _ hx).le, ← hn _ hx, mul_le_mul_iff_right₀ hM]
  rw [h]
  exact hconc.convex_ge _

lemma direction (ho : IsOpen Ω) (hd : ContDiffOn ℝ 2 U Ω)
    (hconvex : ∀ t : ℝ, Convex ℝ {x ∈ Ω | t ≤ U x}) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, U x ≤ U y → 0 ≤ fderiv ℝ U x (y - x) := by
  intro x hx y hy hxy
  have hdx := (hd.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
  have h : HasDerivAt (fun t : ℝ => U (x + t • (y - x))) (fderiv ℝ U x (y - x)) 0 :=
    hdx.hasFDerivAt.hasLineDerivAt (y - x)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (lt_irrefl (0:ℝ))).mp
    (h.hasDerivWithinAt (s := Ioi 0))
  apply ge_of_tendsto hs
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hseg := hconvex (U x) (x := x) (y := y) ⟨hx, le_rfl⟩ ⟨hy, hxy⟩
    (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  have hr : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [slope_def_field, zero_smul, add_zero, sub_zero, hr]
  exact div_nonneg (sub_nonneg.mpr hseg.2) ht.1.le

lemma strict_superlevels (hconvex : ∀ t : ℝ, Convex ℝ {x ∈ Ω | t ≤ U x}) (t : ℝ) :
    Convex ℝ {x ∈ Ω | t < U x} := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  have h := hconvex (min (U x) (U y)) (x := x) (y := y)
    ⟨hx,min_le_left _ _⟩ ⟨hy,min_le_right _ _⟩ ha hb hab
  exact ⟨h.1,(lt_min hx' hy').trans_le h.2⟩

lemma layer_integral {S : ℝ → ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Continuous U)
    (hr : ∀ x ∈ Ω, U x ∈ Ioc (0:ℝ) 1) (hA : 0 < (volume Ω).toReal)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = (volume Ω).toReal * S t) :
    (∫ t in (0 : ℝ)..1, S t) = (∫ x in Ω, U x) / (volume Ω).toReal := by
  have hi : Integrable U (volume.restrict Ω) :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hp : 0 ≤ᵐ[volume.restrict Ω] U := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using (hr x hx).1.le
  let F := fun t : ℝ => (volume.restrict Ω).real {x | t < U x}
  have hF (t : ℝ) : F t = (volume {x ∈ Ω | t < U x}).toReal := by
    unfold F Measure.real
    rw [Measure.restrict_apply (isOpen_lt continuous_const hc).measurableSet, inter_comm]
    rfl
  have hvan (t : ℝ) (ht : t ∉ Iic (1:ℝ)) : F t = 0 := by
    have h : {x ∈ Ω | t < U x} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx => ht (hx.2.le.trans (hr x hx.1).2)
    rw [hF, h, measure_empty, ENNReal.toReal_zero]
  have hcut : (∫ t in Ioi (0:ℝ), F t) = ∫ t in Ioc (0:ℝ) 1, F t := by
    have hh := setIntegral_eq_integral_of_forall_compl_eq_zero
      (μ := volume.restrict (Ioi (0:ℝ))) hvan
    rw [Measure.restrict_restrict measurableSet_Iic, inter_comm] at hh
    exact hh.symm
  apply (eq_div_iff hA.ne').mpr
  rw [mul_comm, intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul,
    hi.integral_eq_integral_meas_lt hp]
  change _ = ∫ t in Ioi (0:ℝ), F t
  rw [hcut]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro t ht
  exact ((hF t).trans (hS t (Ioc_subset_Icc_self ht))).symm


theorem distribution (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (_hconv : Convex ℝ Ω) (hM : 0 < M) (hc : Continuous U) (hd : ContDiffOn ℝ 2 U Ω)
    (heq : ∀ x ∈ Ω, M * lap U x = -1) (hr : ∀ x ∈ Ω, U x ∈ Ioc (0:ℝ) 1)
    (htop : ∃ z ∈ Ω, U z = 1)
    (hconvex : ∀ t : ℝ, Convex ℝ {x ∈ Ω | t ≤ U x}) :
    ∃ S : ℝ → ℝ, ContinuousOn S (Icc 0 1) ∧ S 0 = 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = (volume Ω).toReal * S t) ∧
      AntitoneOn S (Icc 0 1) := by
  obtain ⟨z,hz,he⟩ := htop
  have hA : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (ho.measure_pos volume ⟨z,hz⟩).ne' hb.measure_lt_top.ne
  have hnull (t : ℝ) : volume {x ∈ Ω | U x = t} = 0 :=
    measure_mono_null (level_subset_frontier ho hM hd heq t lap_max)
      (Convex.addHaar_frontier volume (hconvex t))
  refine ⟨fun t => (volume {x ∈ Ω | t < U x}).toReal / (volume Ω).toReal,
    ((mass_continuous ho hb hc hnull).div_const _).continuousOn, ?_, ?_, ?_, ?_⟩
  · have h : {x ∈ Ω | 0 < U x} = Ω := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, (hr x h).1⟩⟩
    simp only [h, div_self hA.ne']
  · intro t ht
    have hn : {x ∈ Ω | t < U x}.Nonempty := ⟨z,hz,ht.2.trans_eq he.symm⟩
    have hs : {x ∈ Ω | t < U x} ⊆ Ω := fun _ h => h.1
    exact div_pos (ENNReal.toReal_pos ((strict_open ho hc t).measure_pos volume hn).ne'
      (hb.subset hs).measure_lt_top.ne) hA
  · intro t _
    exact (mul_div_cancel₀ _ hA.ne').symm
  · intro s _ t _ hst
    apply div_le_div_of_nonneg_right _ hA.le
    have hs : {x ∈ Ω | s < U x} ⊆ Ω := fun _ h => h.1
    exact ENNReal.toReal_mono (hb.subset hs).measure_lt_top.ne
      (measure_mono (fun _ h => ⟨h.1, hst.trans_lt h.2⟩))

end
end PlanarPolya.Levels

open Set MeasureTheory
open scoped ContDiff Topology Real

namespace PlanarPolya
noncomputable section

variable {Ω : Set Plane} {M : ℝ} {U : Plane → ℝ}

lemma UnitTorsion.superlevels (hu : UnitTorsion Ω M U) (t : ℝ) :
    Convex ℝ {x ∈ Ω | t ≤ U x} := by
  let w := fun x => M * U x
  have hc : Continuous w := continuous_const.mul hu.cont
  have hd : ContDiffOn ℝ ∞ w Ω := contDiffOn_const.mul hu.smooth
  have hz (x : Plane) (hx : x ∉ Ω) : w x = 0 := by simp [w, hu.zero x hx]
  have hp (x : Plane) (hx : x ∈ Ω) : 0 < w x := mul_pos hu.mpos (hu.pos x hx)
  have he (x : Plane) (hx : x ∈ Ω) : lap w x = -1 := by
    have h₂ : ContDiffOn ℝ 2 U Ω := hu.smooth.of_le (by decide)
    exact (lap_mul_const (h₂.contDiffAt (hu.region.1.mem_nhds hx)) M).trans (hu.equation x hx)
  have hs := Kennington.sqrt_concave hu.region.1 hu.region.2.1 hu.region.2.2.1
    hu.region.2.2.2 hc hd hz hp he
  exact Levels.superlevels hu.mpos hp (fun _ _ => rfl) hs t

theorem UnitTorsion.strict_payne (hu : UnitTorsion Ω M U)
    (hP : ∀ x ∈ Ω, M * density U x ≤ 2 * (1 - U x))
    (hstrict : ∃ x ∈ Ω, M * density U x < 2 * (1 - U x)) :
    π ^ 2 / 8 < firstEigenvalue Ω * M := by
  have hd : ContDiffOn ℝ 2 U Ω := hu.smooth.of_le (by decide)
  exact Payne.strict_payne hu.region.1 hu.region.2.2.1 hu.mpos hd
    (fun x hx => ⟨hu.pos x hx,hu.le x hx⟩) hu.equation hP hstrict
    (Levels.direction hu.region.1 hd hu.superlevels) (barta hu.region)

theorem UnitTorsion.levels (hu : UnitTorsion Ω M U) (htop : ∃ z ∈ Ω, U z = 1) :
    ∃ S : ℝ → ℝ, ContinuousOn S (Icc 0 1) ∧ S 0 = 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = (volume Ω).toReal * S t) ∧
      AntitoneOn S (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, Convex ℝ {x ∈ Ω | t < U x}) ∧
      (∫ t in (0 : ℝ)..1, S t) = (∫ x in Ω, U x) / (volume Ω).toReal := by
  have hr (x : Plane) (hx : x ∈ Ω) : U x ∈ Ioc (0:ℝ) 1 := ⟨hu.pos x hx,hu.le x hx⟩
  have hA : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos (hu.region.1.measure_pos volume hu.region.2.1).ne'
      hu.region.2.2.1.measure_lt_top.ne
  obtain ⟨S,hc,h₀,hp,hS,ha⟩ := Levels.distribution hu.region.1 hu.region.2.2.1 hu.region.2.2.2
    hu.mpos hu.cont (hu.smooth.of_le (by decide)) hu.equation hr htop hu.superlevels
  exact ⟨S,hc,h₀,hp,hS,ha,fun t _ => Levels.strict_superlevels hu.superlevels t,
    Levels.layer_integral hu.region.1 hu.region.2.2.1 hu.cont hr hA hS⟩

end
end PlanarPolya

/-!
Directional profiles for the sharp torsion-efficiency bound, following the
strategy in Zikang Deng, arXiv:2609.13221, Sections 3 and 4, with a
first-order comparison replacing the inverse-profile layer integral.
-/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace PlanarPolya.Efficiency

/-- The profile is measured from its maximum outwards.
At an interior point write q = √u, p = -q', and a² = max u.
The correction below is nonnegative and decreases in p up to the P-function barrier. -/
def gain (a q p : ℝ) : ℝ := 2 * q * (a ^ 2 - q ^ 2) / p + 4 * q ^ 3 * p

lemma gain_nonneg {a q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hP : 2 * q ^ 2 * p ^ 2 ≤ a ^ 2 - q ^ 2) : 0 ≤ gain a q p := by
  have h : 0 ≤ a ^ 2 - q ^ 2 := le_trans (by positivity) hP
  unfold gain
  positivity

lemma gain_antitone {a q p r : ℝ} (hq : 0 ≤ q) (hp : 0 < p) (hpr : p ≤ r)
    (hP : 2 * q ^ 2 * r ^ 2 ≤ a ^ 2 - q ^ 2) : gain a q r ≤ gain a q p := by
  have hr := hp.trans_le hpr
  have hprd : 2 * q ^ 2 * (p * r) ≤ 2 * q ^ 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right hpr hr.le)
      (by positivity)
  have hz : 0 ≤ a ^ 2 - q ^ 2 - 2 * q ^ 2 * (p * r) := sub_nonneg.mpr (hprd.trans hP)
  have hid : (gain a q p - gain a q r) * (p * r) =
      2 * q * (r - p) * (a ^ 2 - q ^ 2 - 2 * q ^ 2 * (p * r)) := by
    unfold gain
    field_simp
    ring
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right (mul_pos hp hr), hid]
  exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hpr)) hz

lemma gain_upper {a q p t : ℝ} (hq : 0 ≤ q) (hqa : q ≤ a) (hp : 0 < p)
    (h : a - q ≤ t * p) :
    gain a q p ≤ 2 * q * (a + q) * t + 4 * q ^ 3 * p := by
  unfold gain
  refine add_le_add ?_ le_rfl
  apply (div_le_iff₀ hp).2
  have ha := hq.trans hqa
  calc
    _ = 2 * q * (a + q) * (a - q) := by ring
    _ ≤ 2 * q * (a + q) * (t * p) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Supporting-line inequalities of a concave profile identify its right
derivative, provided the slopes along the chosen maximizing fibers vary continuously. -/
lemma profile_right_deriv {L : ℝ} {q p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 0 L))
    (hs : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, q s ≤ q t - p t * (s - t))
    {t : ℝ} (ht : t ∈ Ico 0 L) : HasDerivWithinAt q (-p t) (Ioi t) t := by
  have ht' : t ∈ Icc 0 L := Ico_subset_Icc_self ht
  have hpt : Tendsto p (𝓝[>] t) (𝓝 (p t)) :=
    (hp t ht').mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht))
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpt.neg tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT ht.2] with s hst
    have hs' : s ∈ Icc 0 L := ⟨ht.1.trans hst.1.le, hst.2⟩
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hst.1)]
    change -p s * (s - t) ≤ q s - q t
    linarith only [hs s hs' t ht']
  · filter_upwards [Ioc_mem_nhdsGT ht.2] with s hst
    have hs' : s ∈ Icc 0 L := ⟨ht.1.trans hst.1.le, hst.2⟩
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hst.1)]
    linarith only [hs t ht' s hs']

lemma profile_slope_mono {L : ℝ} {q p : ℝ → ℝ}
    (hs : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, q s ≤ q t - p t * (s - t)) :
    MonotoneOn p (Icc 0 L) := by
  intro t ht s hs' h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
    linarith only [hs t ht s hs', hs s hs' t ht]

/-- Freeze the slope at the current point. The derivative of this
upper touching function vanishes identically at the point of contact. -/
lemma contact_deriv {a t p : ℝ} {q z : ℝ → ℝ} (hp : 0 < p)
    (hq : HasDerivWithinAt q (-p) (Ioi t) t)
    (hz : HasDerivWithinAt z (2 * q t ^ 2 - 4 * q t ^ 2 * p ^ 2) (Ioi t) t) :
    HasDerivWithinAt (fun s => gain a (q s) p + 2 * a ^ 2 * s - 3 * z s)
      0 (Ioi t) t := by
  have h₁ := ((hq.const_mul 2).mul ((hq.fun_pow 2).const_sub (a ^ 2))).div_const p
  have h₂ := ((hq.fun_pow 3).const_mul 4).mul_const p
  have h₃ := (hasDerivWithinAt_id t (Ioi t)).const_mul (2 * a ^ 2)
  convert ((h₁.add h₂).add h₃).sub (hz.const_mul 3) using 1
  all_goals first | rfl | (norm_num; field_simp; ring)

/-- Monotonicity of the corrected integral on subintervals avoiding the
maximum. No second derivative of the profile or its inverse is required. -/
lemma profile_away {L a l : ℝ} {q p z : ℝ → ℝ}
    (hl : l ∈ Ioc 0 L)
    (hq : ContinuousOn q (Icc 0 L))
    (hp : ContinuousOn p (Icc 0 L))
    (hz : ContinuousOn z (Icc 0 L))
    (hqn : ∀ t ∈ Icc 0 L, 0 ≤ q t)
    (hpos : ∀ t ∈ Ioc 0 L, 0 < p t)
    (hs : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, q s ≤ q t - p t * (s - t))
    (hP : ∀ t ∈ Icc 0 L, 2 * q t ^ 2 * p t ^ 2 ≤ a ^ 2 - q t ^ 2)
    (hd : ∀ t ∈ Ioo 0 L, HasDerivWithinAt z
       (2 * q t ^ 2 - 4 * q t ^ 2 * p t ^ 2) (Ioi t) t) :
    gain a (q L) (p L) + 2 * a ^ 2 * L - 3 * z L ≤
      gain a (q l) (p l) + 2 * a ^ 2 * l - 3 * z l := by
  let F : ℝ → ℝ := fun t => gain a (q t) (p t) + 2 * a ^ 2 * t - 3 * z t
  have sub : Icc l L ⊆ Icc 0 L := Icc_subset_Icc_left hl.1.le
  have pp : ∀ t ∈ Icc l L, 0 < p t :=
    fun t ht => hpos t ⟨hl.1.trans_le ht.1, ht.2⟩
  have hc : ContinuousOn F (Icc l L) := by
    have cq := hq.mono sub
    have cp := hp.mono sub
    have cz := hz.mono sub
    unfold F gain
    exact ((((continuousOn_const.mul cq).mul (continuousOn_const.sub (cq.pow 2))).div cp
      (fun t ht => (pp t ht).ne')).add ((continuousOn_const.mul (cq.pow 3)).mul cp)
      |>.add (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul cz)
  change F L ≤ F l
  refine image_le_of_liminf_slope_right_le_deriv_boundary hc
    (B := fun _ => F l) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _) ?_ (right_mem_Icc.mpr hl.2)
  intro t ht r hr
  have ht' : t ∈ Icc l L := Ico_subset_Icc_self ht
  have htl : t ∈ Ioo 0 L := ⟨hl.1.trans_le ht.1, ht.2⟩
  let G : ℝ → ℝ := fun s => gain a (q s) (p t) + 2 * a ^ 2 * s - 3 * z s
  have hG : HasDerivWithinAt G 0 (Ioi t) t :=
    contact_deriv (pp t ht') (profile_right_deriv hp hs ⟨htl.1.le, htl.2⟩) (hd t htl)
  apply Eventually.frequently
  filter_upwards [Ioc_mem_nhdsGT ht.2,
    hG.limsup_slope_le' (lt_irrefl t) hr] with s hst hg
  have hs' : s ∈ Icc 0 L := ⟨htl.1.le.trans hst.1.le, hst.2⟩
  have hmono := profile_slope_mono hs (sub ht') hs' hst.1.le
  have hle := gain_antitone (hqn s hs') (pp t ht') hmono (hP s hs')
  refine lt_of_le_of_lt ?_ hg
  rw [slope_def_field, slope_def_field, div_le_div_iff_of_pos_right (sub_pos.mpr hst.1)]
  exact sub_le_sub (sub_le_sub (add_le_add hle le_rfl) le_rfl) le_rfl

/-- Profile comparison, including the endpoint p(0)=0. The first-order
support inequality removes the singularity of the correction at that endpoint. -/
theorem profile {L a : ℝ} {q p z : ℝ → ℝ}
    (hL : 0 < L) (ha : 0 < a) (h0 : q 0 = a)
    (hq : ContinuousOn q (Icc 0 L))
    (hp : ContinuousOn p (Icc 0 L))
    (hz : ContinuousOn z (Icc 0 L))
    (hqn : ∀ t ∈ Icc 0 L, 0 ≤ q t)
    (hlt : ∀ t ∈ Ioc 0 L, q t < a)
    (hs : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, q s ≤ q t - p t * (s - t))
    (hP : ∀ t ∈ Icc 0 L, 2 * q t ^ 2 * p t ^ 2 ≤ a ^ 2 - q t ^ 2)
    (hd : ∀ t ∈ Ioo 0 L, HasDerivWithinAt z
       (2 * q t ^ 2 - 4 * q t ^ 2 * p t ^ 2) (Ioi t) t) :
    gain a (q L) (p L) + 2 * a ^ 2 * L ≤ 3 * (z L - z 0) := by
  have hmem : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hz0 : p 0 = 0 := by
    have h := hP 0 hmem
    rw [h0, sub_self] at h
    by_contra hn
    exact (not_lt.mpr h) (by positivity)
  have hdq : ∀ t ∈ Ioc 0 L, a - q t ≤ t * p t := by
    intro t ht
    have h := hs t (Ioc_subset_Icc_self ht) 0 hmem
    rw [h0] at h
    linarith
  have hpos : ∀ t ∈ Ioc 0 L, 0 < p t := by
    intro t ht
    have hprod := (sub_pos.mpr (hlt t ht)).trans_le (hdq t ht)
    exact pos_of_mul_pos_right hprod ht.1.le
  let B : ℝ → ℝ := fun t => 2 * q t * (a + q t) * t + 4 * q t ^ 3 * p t +
    2 * a ^ 2 * t - 3 * z t
  have hB : ContinuousOn B (Icc 0 L) := by
    unfold B
    fun_prop
  have hbound : ∀ t ∈ Ioc 0 L,
      gain a (q L) (p L) + 2 * a ^ 2 * L - 3 * z L ≤ B t := by
    intro t ht
    have h₁ := profile_away ht hq hp hz hqn hpos hs hP hd
    have h₂ := gain_upper (hqn t (Ioc_subset_Icc_self ht)) (hlt t ht).le (hpos t ht) (hdq t ht)
    unfold B
    linarith only [h₁,h₂]
  have hzero : (0 : ℝ) ∈ closure (Ioc 0 L) := by rw [closure_Ioc hL.ne]; exact hmem
  have h := ContinuousWithinAt.closure_le hzero continuousWithinAt_const
    ((hB 0 hmem).mono Ioc_subset_Icc_self) hbound
  simp only [B, hz0, mul_zero, add_zero] at h
  linarith only [h]

section Fibers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} {g : E → E →L[ℝ] ℝ}

/-- Gradient monotonicity, in the form used along small chords joining
two neighboring maximizing fibers. -/
lemma chord_antitone
    (hs : ∀ x ∈ C, ∀ y ∈ C, f y ≤ f x + g x (y - x))
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    g y (y - x) ≤ g x (y - x) := by
  have h := hs y hy x hx
  rw [← neg_sub y x, map_neg] at h
  linarith only [h, hs x hx y hy]

lemma chord_bounds (hc : Convex ℝ C)
    (hs : ∀ x ∈ C, ∀ y ∈ C, f y ≤ f x + g x (y - x))
    {x y w : E} (hx : x ∈ C) (hy : y ∈ C) (hw : w ∈ segment ℝ x y) :
    g y (y - x) ≤ g w (y - x) ∧ g w (y - x) ≤ g x (y - x) := by
  have hw' := hc.segment_subset hx hy hw
  generalize hv : y - x = v
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨s, hs', rfl⟩ := hw
  have heq₁ : AffineMap.lineMap x y s - x = s • v := by
    rw [AffineMap.lineMap_apply_module', hv, add_sub_cancel_right]
  have heq₂ : y - AffineMap.lineMap x y s = (1 - s) • v := by
    rw [AffineMap.lineMap_apply_module', hv, sub_smul, one_smul, ← hv]
    abel
  constructor
  · rcases hs'.2.eq_or_lt with he | he
    · rw [he, AffineMap.lineMap_apply_one]
    · have h := chord_antitone hs hw' hy
      rw [heq₂, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      exact le_of_mul_le_mul_left h (sub_pos.mpr he)
  · rcases hs'.1.eq_or_lt with he | he
    · rw [← he, AffineMap.lineMap_apply_zero]
    · have h := chord_antitone hs hx hw'
      rw [heq₁, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
      exact le_of_mul_le_mul_left h he

/-- Continuity of the maximizing point suffices. The domain mean-value
theorem applies to the entire chord, and concavity traps its directional
derivative between the endpoint slopes. -/
theorem fiber_deriv {L : ℝ} {y : ℝ → E} {p : ℝ → ℝ}
    {ℓ : E →L[ℝ] ℝ} {J c d : E → ℝ}
    (hc : Convex ℝ C)
    (hs : ∀ x ∈ C, ∀ v ∈ C, f v ≤ f x + g x (v - x))
    (hm : MapsTo y (Icc 0 L) C)
    (hy : ContinuousOn y (Icc 0 L))
    (hp : ContinuousOn p (Icc 0 L))
    (hℓ : ∀ t ∈ Icc 0 L, ℓ (y t - y 0) = t)
    (hg : ∀ t ∈ Icc 0 L, g (y t) = (-(p t)) • ℓ)
    (hc' : ContinuousOn c C) (hd' : ContinuousOn d C)
    (hJ : ∀ x ∈ C, HasFDerivAt J (c x • ℓ + d x • g x) x)
    {t : ℝ} (ht : t ∈ Ico 0 L) :
    HasDerivWithinAt (J ∘ y) (c (y t) + d (y t) * (-p t)) (Ioi t) t := by
  classical
  have ht' : t ∈ Icc 0 L := Ico_subset_Icc_self ht
  have htm : y t ∈ C := hm ht'
  have he : ∀ s ∈ Icc 0 L, ∃ w ∈ segment ℝ (y t) (y s),
      J (y s) - J (y t) = c w * (s - t) + d w * g w (y s - y t) := by
    intro s hs'
    obtain ⟨w, hw, he⟩ := domain_mvt
      (f' := fun x => c x • ℓ + d x • g x)
      (fun x hx => (hJ x hx).hasFDerivWithinAt) hc htm (hm hs')
    have hproj : ℓ (y s - y t) = s - t := by
      rw [← sub_sub_sub_cancel_right (y s) (y t) (y 0), map_sub, hℓ s hs', hℓ t ht']
    refine ⟨w, hw, ?_⟩
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hproj,
      smul_eq_mul] using he
  choose! w hw hw' using he
  have hS : ∀ᶠ s in 𝓝[>] t, s ∈ Icc 0 L := Icc_mem_nhdsGT_of_mem ht
  have hwlim : Tendsto w (𝓝[>] t) (𝓝[C] y t) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hylim : Tendsto y (𝓝[>] t) (𝓝 (y t)) :=
        (hy t ht').mono_left (nhdsWithin_le_of_mem hS)
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hS, Metric.tendsto_nhds.mp hylim ε hε] with s hst hse
      exact (convex_ball (y t) ε).segment_subset (Metric.mem_ball_self hε) hse (hw s hst)
    · filter_upwards [hS] with s hst using hc.segment_subset htm (hm hst) (hw s hst)
  let r : ℝ → ℝ := fun s => g (w s) (y s - y t) / (s - t)
  have hrlim : Tendsto r (𝓝[>] t) (𝓝 (-p t)) := by
    have hplim : Tendsto p (𝓝[>] t) (𝓝 (p t)) :=
      (hp t ht').mono_left (nhdsWithin_le_of_mem hS)
    have hrr : ∀ᶠ s in 𝓝[>] t, -p s ≤ r s ∧ r s ≤ -p t := by
      filter_upwards [hS, self_mem_nhdsWithin] with s hst hs₁
      have hproj : ℓ (y s - y t) = s - t := by
        rw [← sub_sub_sub_cancel_right (y s) (y t) (y 0), map_sub, hℓ s hst, hℓ t ht']
      have hpair := chord_bounds hc hs htm (hm hst) (hw s hst)
      have hpos : 0 < s - t := sub_pos.mpr hs₁
      dsimp only [r]
      rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
      simpa only [hg s hst, hg t ht', ContinuousLinearMap.smul_apply, hproj,
        smul_eq_mul] using hpair
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hplim.neg tendsto_const_nhds
      (hrr.mono fun _ h => h.1) (hrr.mono fun _ h => h.2)
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mpr
  have hlim := ((hc' _ htm).tendsto.comp hwlim).add
    (((hd' _ htm).tendsto.comp hwlim).mul hrlim)
  refine hlim.congr' ?_
  filter_upwards [hS, self_mem_nhdsWithin] with s hst hs₁
  have hpos : 0 < s - t := sub_pos.mpr hs₁
  rw [slope_def_field]
  simp only [Function.comp_apply, r, hw' s hst]
  field_simp


/-- A weaker condition than strict concavity: no chord of a level set.
In particular it follows by analytic continuation along lines, if the function
is positive in the domain and vanishes at the boundary. -/
def NoFlat (C : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (∀ t ∈ Icc (0 : ℝ) 1, f ((1 - t) • x + t • y) = f x) → x = y

lemma noFlat_of_strict (hs : StrictConcaveOn ℝ C f) : NoFlat C f := by
  intro x hx y hy h
  by_contra hn
  have heq : f y = f x := by simpa using h 1 (right_mem_Icc.mpr zero_le_one)
  have hmid := hs.2 hx hy hn (show (0:ℝ) < 1-1/2 by norm_num)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  rw [h (1/2) (by constructor <;> norm_num), heq, smul_eq_mul, smul_eq_mul] at hmid
  linarith

lemma supporting (hconc : ConcaveOn ℝ C f)
    (hder : ∀ x ∈ C, HasFDerivAt f (g x) x) :
    ∀ x ∈ C, ∀ y ∈ C, f y ≤ f x + g x (y - x) := by
  intro x hx y hy
  have h : HasDerivAt (fun t : ℝ => f (x + t • (y - x))) (g x (y - x)) 0 :=
    (hder x hx).hasLineDerivAt (y - x)
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (lt_irrefl (0:ℝ))).mp
    (h.hasDerivWithinAt (s := Ioi 0))
  rw [add_comm, ← sub_le_iff_le_add]
  apply ge_of_tendsto hs
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hseg := hconc.2 hx hy (sub_nonneg.mpr ht.2) ht.1.le (by ring)
  have hr : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  simp only [smul_eq_mul] at hseg
  rw [slope_def_field]
  simp only [zero_smul, add_zero, sub_zero, hr]
  rw [le_div_iff₀ ht.1]
  linarith only [hseg]

lemma stationary_unique {ℓ : E →L[ℝ] ℝ} {x y : E}
    (hconc : ConcaveOn ℝ C f) (hflat : NoFlat C f)
    (hder : ∀ w ∈ C, HasFDerivAt f (g w) w)
    (hx : x ∈ C) (hy : y ∈ C) (he : ℓ x = ℓ y)
    {a b : ℝ} (hxg : g x = a • ℓ) (hyg : g y = b • ℓ) : x = y := by
  have hs := supporting hconc hder
  have hxy := hs x hx y hy
  have hyx := hs y hy x hx
  simp only [hxg, hyg, ContinuousLinearMap.smul_apply, map_sub, he, sub_self,
    smul_eq_mul, mul_zero, add_zero] at hxy hyx
  have heq : f x = f y := le_antisymm hyx hxy
  apply hflat x hx y hy
  intro t ht
  have h₁ := hconc.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h₂ := hs x hx _ (hconc.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have h₃ : ℓ ((1 - t) • x + t • y - x) = 0 := by
    rw [map_sub, map_add, map_smul, map_smul, he, smul_eq_mul, smul_eq_mul]
    ring
  rw [hxg, ContinuousLinearMap.smul_apply, h₃, smul_zero, add_zero] at h₂
  rw [smul_eq_mul, smul_eq_mul, ← heq] at h₁
  exact le_antisymm h₂ (by linarith only [h₁])

lemma fiber_stationary {x e : E} {ℓ : E →L[ℝ] ℝ} (ho : IsOpen C)
    (hx : x ∈ C) (he : ℓ e = 1) (hder : HasFDerivAt f (g x) x)
    (hmax : ∀ z ∈ C, ℓ z = ℓ x → f z ≤ f x) : g x = (g x e) • ℓ := by
  apply ContinuousLinearMap.ext
  intro v
  let b := v - ℓ v • e
  have hzero : ℓ b = 0 := by simp [b, he]
  have hli : HasDerivAt (fun t : ℝ => f (x + t • b)) (g x b) 0 :=
    hder.hasLineDerivAt b
  have hmax' : IsLocalMax (fun t : ℝ => f (x + t • b)) 0 := by
    have hcont : Continuous (fun t : ℝ => x + t • b) := by fun_prop
    have h₀ : (fun t : ℝ => x + t • b) 0 ∈ C := by simpa using hx
    have hm := hcont.continuousAt.preimage_mem_nhds (ho.mem_nhds h₀)
    filter_upwards [hm] with t ht
    simpa only [zero_smul, add_zero] using hmax (x + t • b) ht (by simp [hzero])
  have hh := hmax'.hasDerivAt_eq_zero hli
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [b, map_sub, map_smul, smul_eq_mul] at hh
  linarith only [hh]

/-- A continuous projection that is injective on a compact set has a
continuous inverse on any parameter range where that inverse is defined. -/
lemma continuous_section {K : Set E} {j : E → ℝ} {I : Set ℝ} {y : ℝ → E}
    (hK : IsCompact K) (hj : Continuous j) (hinj : InjOn j K)
    (hm : MapsTo y I K) (hi : ∀ x ∈ I, j (y x) = x) : ContinuousOn y I := by
  intro t ht
  apply Metric.continuousWithinAt_iff'.mpr
  intro ε hε
  have hclosed := ((hK.inter_right (isClosed_le
    (f := fun _ : E => ε) (g := fun z => dist z (y t)) continuous_const
    (continuous_id.dist continuous_const))).image hj).isClosed
  have hn : t ∉ j '' (K ∩ {z | ε ≤ dist z (y t)}) := by
    rintro ⟨w, ⟨hw, hw'⟩, he⟩
    have h : w = y t := hinj hw (hm ht) (he.trans (hi t ht).symm)
    change ε ≤ dist w (y t) at hw'
    rw [h, dist_self] at hw'
    exact not_le.mpr hε hw'
  have hh := hclosed.isOpen_compl.mem_nhds hn
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hh] with s hs hn'
  by_contra hbad
  exact hn' ⟨y s, ⟨hm hs, not_lt.mp hbad⟩, hi s hs⟩


/-- Select the maximizing point on every slice by a continuous inverse of
the projection restricted to stationary points. Compactness is needed only on
the single positive superlevel set determined by the endpoint. -/
lemma exists_section {x₀ x e : E} {ℓ : E →L[ℝ] ℝ} {L : ℝ}
    (ho : IsOpen C) (hconc : ConcaveOn ℝ C f) (hflat : NoFlat C f)
    (hder : ∀ w ∈ C, HasFDerivAt f (g w) w) (hg : ContinuousOn g C)
    (hm : x₀ ∈ C) (hx : x ∈ C) (hmax : IsMaxOn f C x₀)
    (hk : IsCompact {w | w ∈ C ∧ f x ≤ f w})
    (he : ℓ e = 1) (hL : 0 < L) (hproj : ℓ (x - x₀) = L)
    (hstat : g x = (g x e) • ℓ) :
    ∃ y : ℝ → E, ContinuousOn y (Icc 0 L) ∧ MapsTo y (Icc 0 L) C ∧
      y 0 = x₀ ∧ y L = x ∧ ∀ t ∈ Icc 0 L,
        ℓ (y t - x₀) = t ∧ g (y t) = (g (y t) e) • ℓ := by
  classical
  let K := {w | w ∈ C ∧ f x ≤ f w}
  let S := {w | w ∈ K ∧ g w = (g w e) • ℓ}
  let j := fun w => ℓ (w - x₀)
  have hcj : Continuous j := ℓ.continuous.comp (continuous_id.sub continuous_const)
  have hSK : S ⊆ K := fun _ h => h.1
  have hKC : K ⊆ C := fun _ h => h.1
  have hK : IsCompact K := hk
  have hS : IsCompact S := by
    have hg' := hg.mono hKC
    exact hK.of_isClosed_subset (hK.isClosed.isClosed_eq hg'
      ((hg'.clm_apply continuousOn_const).smul continuousOn_const)) hSK
  have hinj : InjOn j S := by
    intro v hv w hw h
    have h' : ℓ v = ℓ w := by
      change ℓ (v - x₀) = ℓ (w - x₀) at h
      simpa only [map_sub, sub_left_inj] using h
    exact stationary_unique hconc hflat hder hv.1.1 hw.1.1 h' hv.2 hw.2
  have hsec : ∀ t ∈ Icc 0 L, ∃ w ∈ S, j w = t := by
    intro t ht
    let s := t / L
    have hsn : 0 ≤ s := div_nonneg ht.1 hL.le
    have hs1 : s ≤ 1 := (div_le_one hL).mpr ht.2
    have hcone : (1 - s) • x₀ + s • x ∈ K := by
      refine ⟨hconc.1 hm hx (sub_nonneg.mpr hs1) hsn (by ring), ?_⟩
      have hcon := hconc.2 hm hx (sub_nonneg.mpr hs1) hsn (by ring)
      rw [smul_eq_mul, smul_eq_mul] at hcon
      linarith only [hcon, mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hmax x hx)
        (sub_nonneg.mpr hs1)]
    have hlevel : j ((1 - s) • x₀ + s • x) = t := by
      have hl : ℓ x - ℓ x₀ = L := (map_sub ℓ x x₀).symm.trans hproj
      change ℓ (_ - x₀) = t
      rw [map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc
        _ = s * (ℓ x - ℓ x₀) := by ring
        _ = t := by rw [hl]; exact div_mul_cancel₀ _ hL.ne'
    let Kt := {w | w ∈ K ∧ j w = t}
    have hKt : IsCompact Kt :=
      hK.of_isClosed_subset (hK.isClosed.isClosed_eq hcj.continuousOn continuousOn_const)
        (fun _ h => h.1)
    have hf : ContinuousOn f C := fun w hw =>
      (hder w hw).continuousAt.continuousWithinAt
    obtain ⟨w, hw, hgood⟩ := hKt.exists_isMaxOn
      ⟨_,hcone,hlevel⟩ (hf.mono fun _ h => h.1.1)
    have hle : ∀ z ∈ C, ℓ z = ℓ w → f z ≤ f w := by
      intro z hz heq
      by_cases hle : f x ≤ f z
      · apply isMaxOn_iff.mp hgood
        refine ⟨⟨hz, hle⟩, ?_⟩
        have hz' : j z = j w := by simp [j, heq]
        exact hz'.trans hw.2
      · exact (le_of_not_ge hle).trans hw.1.2
    exact ⟨w, ⟨hw.1, fiber_stationary ho hw.1.1 he (hder w hw.1.1) hle⟩, hw.2⟩
  choose! y hy hyj using hsec
  have hy' : MapsTo y (Icc 0 L) S := fun _ h => hy _ h
  have hcy := continuous_section hS hcj hinj hy' hyj
  have g0 : g x₀ = 0 := (hmax.isLocalMax (ho.mem_nhds hm)).hasFDerivAt_eq_zero (hder _ hm)
  have h0 : x₀ ∈ S :=
    ⟨⟨hm, isMaxOn_iff.mp hmax x hx⟩, by simp [g0]⟩
  have h₁ : x ∈ S := ⟨⟨hx, le_rfl⟩, hstat⟩
  refine ⟨y, hcy, fun t ht => (hy t ht).1.1, ?_, ?_, fun t ht => ⟨hyj t ht, (hy t ht).2⟩⟩
  · apply hinj (hy 0 (left_mem_Icc.mpr hL.le)) h0
    rw [hyj 0 (left_mem_Icc.mpr hL.le)]
    simp [j]
  · apply hinj (hy L (right_mem_Icc.mpr hL.le)) h₁
    exact (hyj L (right_mem_Icc.mpr hL.le)).trans hproj.symm


/-- A projection inequality at one endpoint. The condition on c,d is
only required where the differential of f is parallel to the chosen
projection. In the PDE application, g=D√u and J=ℓ∘X. -/
theorem projected_bound {x₀ x e : E} {ℓ : E →L[ℝ] ℝ} {J c d : E → ℝ}
    (ho : IsOpen C) (hconc : ConcaveOn ℝ C f) (hflat : NoFlat C f)
    (hder : ∀ w ∈ C, HasFDerivAt f (g w) w) (hg : ContinuousOn g C)
    (hm : x₀ ∈ C) (hx : x ∈ C) (hmax : IsMaxOn f C x₀)
    (hk : IsCompact {w | w ∈ C ∧ f x ≤ f w}) (hpos : ∀ w ∈ C, 0 < f w)
    (he : ℓ e = 1) (hL : 0 < ℓ (x - x₀)) (hstat : g x = (g x e) • ℓ)
    (hc : ContinuousOn c C) (hd : ContinuousOn d C)
    (hJ : ∀ w ∈ C, HasFDerivAt J (c w • ℓ + d w • g w) w)
    (hP : ∀ w ∈ C, g w = (g w e) • ℓ →
      2 * f w ^ 2 * (g w e) ^ 2 ≤ f x₀ ^ 2 - f w ^ 2)
    (hlink : ∀ w ∈ C, g w = (g w e) • ℓ →
      c w + d w * g w e = 2 * f w ^ 2 - 4 * f w ^ 2 * (g w e) ^ 2) :
    2 * f x₀ ^ 2 * ℓ (x - x₀) ≤ 3 * (J x - J x₀) := by
  let L := ℓ (x - x₀)
  obtain ⟨y, hy, hm', hy0, hyL, hyj⟩ :=
    exists_section ho hconc hflat hder hg hm hx hmax hk he hL rfl hstat
  let q := f ∘ y
  let p : ℝ → ℝ := fun t => -g (y t) e
  let z := J ∘ y
  have hq : ContinuousOn q (Icc 0 L) := by
    have hf : ContinuousOn f C := fun v hv => (hder _ hv).continuousAt.continuousWithinAt
    exact hf.comp hy hm'
  have hp : ContinuousOn p (Icc 0 L) :=
    ((hg.comp hy hm').clm_apply (continuousOn_const (c := e))).neg
  have hz : ContinuousOn z (Icc 0 L) := by
    have hj : ContinuousOn J C := fun v hv => (hJ _ hv).continuousAt.continuousWithinAt
    exact hj.comp hy hm'
  have hqn : ∀ t ∈ Icc 0 L, 0 ≤ q t := fun t ht => (hpos _ (hm' ht)).le
  have hlt : ∀ t ∈ Ioc 0 L, q t < f x₀ := by
    intro t ht
    have ht' : t ∈ Icc 0 L := Ioc_subset_Icc_self ht
    have hyt := hm' ht'
    refine (isMaxOn_iff.mp hmax (y t) hyt).lt_of_ne ?_
    intro heq
    have hyt0 : y t = x₀ := by
      apply hflat _ hyt _ hm
      intro s hs
      have h₁ := hconc.2 hyt hm (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have h₂ := isMaxOn_iff.mp hmax _ (hconc.1 hyt hm (sub_nonneg.mpr hs.2) hs.1 (by ring))
      rw [smul_eq_mul, smul_eq_mul, heq] at h₁
      rw [heq]
      exact le_antisymm h₂ (by linarith only [h₁])
    have h := (hyj _ ht').1
    rw [hyt0, sub_self, map_zero] at h
    exact ht.1.ne h
  have hs := supporting hconc hder
  have hℓ : ∀ t ∈ Icc 0 L, ℓ (y t - y 0) = t := by
    intro t ht
    rw [hy0]
    exact (hyj _ ht).1
  have hgy : ∀ t ∈ Icc 0 L, g (y t) = (-p t) • ℓ := by
    intro t ht
    simpa only [p, neg_neg] using (hyj _ ht).2
  have hsup : ∀ t ∈ Icc 0 L, ∀ s ∈ Icc 0 L, q s ≤ q t - p t * (s - t) := by
    intro t ht s hs'
    have h := hs _ (hm' ht) _ (hm' hs')
    have heq : ℓ (y s - y t) = s - t := by
      rw [← sub_sub_sub_cancel_right (y s) (y t) (y 0), map_sub, hℓ s hs', hℓ t ht]
    rw [hgy t ht, ContinuousLinearMap.smul_apply, heq, smul_eq_mul,
      neg_mul, ← sub_eq_add_neg] at h
    exact h
  have hbar : ∀ t ∈ Icc 0 L,
      2 * q t ^ 2 * p t ^ 2 ≤ f x₀ ^ 2 - q t ^ 2 := by
    intro t ht
    simpa only [q, Function.comp_apply, p, neg_sq] using hP _ (hm' ht) (hyj _ ht).2
  have hdz : ∀ t ∈ Ioo 0 L, HasDerivWithinAt z
      (2 * q t ^ 2 - 4 * q t ^ 2 * p t ^ 2) (Ioi t) t := by
    intro t ht
    have ht' : t ∈ Icc 0 L := Ioo_subset_Icc_self ht
    have h := fiber_deriv hconc.1 hs hm' hy hp hℓ hgy hc hd hJ (Ioo_subset_Ico_self ht)
    simp only [p, neg_neg, hlink _ (hm' ht') (hyj _ ht').2] at h
    simpa only [z, q, Function.comp_apply, p, neg_sq] using h
  have hq0 : q 0 = f x₀ := by simp [q, hy0]
  have hpr := profile hL (hpos x₀ hm) hq0 hq hp hz hqn hlt hsup hbar hdz
  have ht' : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  have hpl : 0 ≤ p L := by
    have h := hsup L ht' 0 (left_mem_Icc.mpr hL.le)
    have hn := hlt L ⟨hL, le_rfl⟩
    have hprod : 0 ≤ L * p L := by linarith only [h,hn,hq0]
    exact nonneg_of_mul_nonneg_right hprod hL
  have hgn := gain_nonneg (hqn L ht') hpl (hbar L ht')
  have hh := le_trans (le_add_of_nonneg_left hgn) hpr
  change 2 * f x₀ ^ 2 * L ≤ 3 * (J x - J x₀)
  change 2 * f x₀ ^ 2 * L ≤ 3 * (J (y L) - J (y 0)) at hh
  rwa [hy0, hyL] at hh

end Fibers

open scoped ContDiff

abbrev P2 := Fin 2 → ℝ
abbrev BasisVec (i : Fin 2) : P2 := Pi.single i (1 : ℝ)
abbrev part (i : Fin 2) (u : P2 → ℝ) (x : P2) := fderiv ℝ u x (BasisVec i)
abbrev squareNorm (w : P2 → ℝ) (x : P2) := (part 0 w x) ^ 2 + (part 1 w x) ^ 2
abbrev form2 (a b : ℝ) : P2 →L[ℝ] ℝ :=
  a • ContinuousLinearMap.proj (0 : Fin 2) + b • ContinuousLinearMap.proj (1 : Fin 2)

lemma form2_apply (a b : ℝ) (v : P2) : form2 a b v = a * v 0 + b * v 1 := rfl

lemma form2_basis0 (a b : ℝ) : form2 a b (BasisVec 0) = a := by
  simp [form2_apply, BasisVec]

lemma form2_basis1 (a b : ℝ) : form2 a b (BasisVec 1) = b := by
  simp [form2_apply, BasisVec]

lemma clm_decomp (g : P2 →L[ℝ] ℝ) (v : P2) :
    g v = g (BasisVec 0) * v 0 + g (BasisVec 1) * v 1 := by
  have h : v = v 0 • BasisVec 0 + v 1 • BasisVec 1 := by
    ext i
    fin_cases i <;> simp [BasisVec]
  conv => lhs; rw [h]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

variable {Ω : Set P2} {w : P2 → ℝ}

lemma smooth_part (ho : IsOpen Ω) (hs : ContDiffOn ℝ ∞ w Ω) (i : Fin 2) :
    ContDiffOn ℝ ∞ (part i w) Ω :=
  (hs.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

lemma part_diff {x : P2} (ho : IsOpen Ω) (hs : ContDiffOn ℝ ∞ w Ω)
    (hx : x ∈ Ω) (i : Fin 2) : DifferentiableAt ℝ (part i w) x :=
  ((smooth_part ho hs i).contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)

lemma part_comm {x : P2} (ho : IsOpen Ω) (hs : ContDiffOn ℝ ∞ w Ω) (hx : x ∈ Ω)
    (i j : Fin 2) : part i (part j w) x = part j (part i w) x := by
  have h := hs.contDiffAt (ho.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (h.fderiv_right (m := 1) (by decide)).differentiableAt_one
  have heq : ∀ k t : Fin 2,
      part k (part t w) x = fderiv ℝ (fderiv ℝ w) x (BasisVec k) (BasisVec t) := by
    intro k t
    unfold part
    rw [fderiv_clm_apply hd (differentiableAt_const (BasisVec t))]
    simp
  rw [heq, heq]
  exact (h.isSymmSndFDerivAt (by simp; decide)).eq _ _

/-- Elementary planar Poincaré lemma from the symmetric derivative
criterion for one-forms. The curl is expressed in coordinates. -/
lemma closed_form {a b : P2 → ℝ} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hcross : ∀ x ∈ Ω, part 1 a x = part 0 b x) :
    ∃ X : P2 → ℝ, ContDiffOn ℝ 1 X Ω ∧ ∀ x ∈ Ω, HasFDerivAt X (form2 (a x) (b x)) x := by
  let F := fun x : P2 => form2 (a x) (b x)
  have hf : DifferentiableOn ℝ F Ω :=
    ((ha.differentiableOn (by decide)).smul (differentiableOn_const _)).add
      ((hb.differentiableOn (by decide)).smul (differentiableOn_const _))
  have heq : ∀ x ∈ Ω, ∀ v t, fderiv ℝ F x v t = fderiv ℝ F x t v := by
    intro x hx v t
    have had := (ha.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
    have hbd := (hb.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
    have h1 : ∀ v t, fderiv ℝ F x v t =
        (part 0 a x * v 0 + part 1 a x * v 1) * t 0 +
        (part 0 b x * v 0 + part 1 b x * v 1) * t 1 := by
      intro u z
      have hder : HasFDerivAt F
          ((fderiv ℝ a x).smulRight (ContinuousLinearMap.proj (0 : Fin 2) : P2 →L[ℝ] ℝ) +
           (fderiv ℝ b x).smulRight (ContinuousLinearMap.proj (1 : Fin 2) : P2 →L[ℝ] ℝ)) x :=
        (had.hasFDerivAt.smul_const (ContinuousLinearMap.proj (0 : Fin 2) : P2 →L[ℝ] ℝ)).fun_add
          (hbd.hasFDerivAt.smul_const (ContinuousLinearMap.proj (1 : Fin 2) : P2 →L[ℝ] ℝ))
      rw [hder.fderiv]
      change fderiv ℝ a x u * z 0 + fderiv ℝ b x u * z 1 = _
      rw [clm_decomp (fderiv ℝ a x) u, clm_decomp (fderiv ℝ b x) u]
    rw [h1, h1, hcross x hx]
    ring
  obtain ⟨X, hX⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho hf heq
  refine ⟨X, ?_, hX⟩
  change ContDiffOn ℝ (0 + 1) X Ω
  apply (contDiffOn_succ_iff_fderiv_of_isOpen ho).mpr
  refine ⟨fun x hx => (hX _ hx).differentiableAt.differentiableWithinAt,
    fun h => False.elim (by simp at h), ?_⟩
  exact contDiffOn_zero.mpr
    (hf.continuousOn.congr (fun x hx => (hX x hx).fderiv))

def diag (i j : Fin 2) (w : P2 → ℝ) (x : P2) : ℝ :=
  2 * w x + part j w x ^ 2 - part i w x ^ 2

def cross (i j : Fin 2) (w : P2 → ℝ) (x : P2) : ℝ :=
  -2 * (part i w x * part j w x)

lemma diag_smooth (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (diag i j w) Ω :=
  (((contDiffOn_const.mul hw).add ((smooth_part ho hw j).pow 2)).sub
    ((smooth_part ho hw i).pow 2))

lemma cross_smooth (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (cross i j w) Ω :=
  contDiffOn_const.mul ((smooth_part ho hw i).mul (smooth_part ho hw j))

lemma curl {x : P2} (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (hx : x ∈ Ω)
    (i j : Fin 2) (hΔ : part i (part i w) x + part j (part j w) x = -1) :
    part j (diag i j w) x = part i (cross i j w) x := by
  have h := (hw.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
  have hi := part_diff ho hw hx i
  have hj := part_diff ho hw hx j
  have h₁ := ((h.hasFDerivAt.const_mul 2).fun_add
    (hj.hasFDerivAt.pow 2)).fun_sub (hi.hasFDerivAt.pow 2)
  have h₂ := (hi.hasFDerivAt.fun_mul hj.hasFDerivAt).const_mul (-2)
  have hmix := part_comm ho hw hx i j
  unfold diag cross
  rw [part, part, h₁.fderiv, h₂.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one]
  unfold part at hmix hΔ ⊢
  linear_combination 2 * fderiv ℝ w x (BasisVec j) * hΔ +
    2 * fderiv ℝ w x (BasisVec i) * hmix

/-- Both rows of the rotated stress have potentials. We use them as
a vector field directly, without taking a second scalar primitive. -/
theorem stress_potentials (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hw : ContDiffOn ℝ ∞ w Ω)
    (hΔ : ∀ x ∈ Ω, part 0 (part 0 w) x + part 1 (part 1 w) x = -1) :
    ∃ X Y : P2 → ℝ, ContDiffOn ℝ 1 X Ω ∧ ContDiffOn ℝ 1 Y Ω ∧
      (∀ x ∈ Ω, HasFDerivAt X (form2 (diag 0 1 w x) (cross 0 1 w x)) x) ∧
      (∀ x ∈ Ω, HasFDerivAt Y (form2 (cross 0 1 w x) (diag 1 0 w x)) x) := by
  obtain ⟨X, hX, hD⟩ := closed_form ho hc (diag_smooth ho hw 0 1) (cross_smooth ho hw 0 1)
    (fun x hx => curl ho hw hx 0 1 (hΔ x hx))
  have hcross : cross 0 1 w = cross 1 0 w := by ext x; unfold cross; ring
  obtain ⟨Y, hY, hE⟩ := closed_form ho hc (cross_smooth ho hw 0 1) (diag_smooth ho hw 1 0)
    (fun x hx => by
      rw [hcross]
      exact (curl ho hw hx 1 0 (by rw [add_comm, hΔ x hx])).symm)
  exact ⟨X, Y, hX, hY, hD, hE⟩

def cs (w : P2 → ℝ) (x : P2) : ℝ := 2 * w x + squareNorm w x

def ds (w f : P2 → ℝ) (e x : P2) : ℝ :=
  -4 * f x * (e 0 * part 0 w x + e 1 * part 1 w x)

abbrev axis (e : P2) : P2 →L[ℝ] ℝ := form2 (e 0) (e 1)

lemma square_fderiv {f : P2 → ℝ} {x : P2}
    (ho : IsOpen Ω) (hx : x ∈ Ω) (hsq : ∀ z ∈ Ω, f z ^ 2 = w z)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ w x = (2 * f x) • fderiv ℝ f x := by
  have he : w =ᶠ[𝓝 x] (fun z => f z ^ 2) := by
    filter_upwards [ho.mem_nhds hx] with z hz using (hsq z hz).symm
  rw [he.fderiv_eq, (hf.hasFDerivAt.pow 2).fderiv]
  norm_num [nsmul_eq_mul]

lemma field_proj {f X Y : P2 → ℝ} {x : P2}
    (hX : HasFDerivAt X (form2 (diag 0 1 w x) (cross 0 1 w x)) x)
    (hY : HasFDerivAt Y (form2 (cross 0 1 w x) (diag 1 0 w x)) x)
    (hw : fderiv ℝ w x = (2 * f x) • fderiv ℝ f x) (e : P2) :
    HasFDerivAt (fun z => e 0 * X z + e 1 * Y z)
      (cs w x • axis e + ds w f e x • fderiv ℝ f x) x := by
  have h := (hX.const_mul (e 0)).fun_add (hY.const_mul (e 1))
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    axis, form2_apply, ContinuousLinearMap.proj_apply, cs, ds, squareNorm, diag, cross, part, hw]
  rw [clm_decomp (fderiv ℝ f x) v]
  ring

lemma field_normal_restrict {f : P2 → ℝ} {x : P2} {e : P2}
    (he : axis e e = 1)
    (hsq : f x ^ 2 = w x)
    (hw : fderiv ℝ w x = (2 * f x) • fderiv ℝ f x)
    (hn : fderiv ℝ f x = (fderiv ℝ f x e) • axis e) :
    squareNorm w x = 4 * f x ^ 2 * (fderiv ℝ f x e) ^ 2 ∧
    cs w x + ds w f e x * fderiv ℝ f x e =
      2 * f x ^ 2 - 4 * f x ^ 2 * (fderiv ℝ f x e) ^ 2 := by
  have h₀ : part 0 w x = 2 * f x * (fderiv ℝ f x e * e 0) := by
    unfold part
    rw [hw, ContinuousLinearMap.smul_apply, smul_eq_mul, hn]
    simp only [axis, ContinuousLinearMap.smul_apply, smul_eq_mul,
      form2_basis0, show form2 (e 0) (e 1) e = 1 from he, mul_one]
  have h₁ : part 1 w x = 2 * f x * (fderiv ℝ f x e * e 1) := by
    unfold part
    rw [hw, ContinuousLinearMap.smul_apply, smul_eq_mul, hn]
    simp only [axis, ContinuousLinearMap.smul_apply, smul_eq_mul,
      form2_basis1, show form2 (e 0) (e 1) e = 1 from he, mul_one]
  have hue : e 0 ^ 2 + e 1 ^ 2 = 1 := by simpa [axis, form2_apply, sq] using he
  constructor
  · rw [squareNorm, h₀, h₁]
    linear_combination 4 * f x ^ 2 * (fderiv ℝ f x e) ^ 2 * hue
  · rw [cs, ds, squareNorm, h₀, h₁, ← hsq]
    linear_combination -4 * f x ^ 2 * (fderiv ℝ f x e) ^ 2 * hue

lemma unit_normal {g : P2 →L[ℝ] ℝ} (hg : g ≠ 0) :
    ∃ e : P2, axis e e = 1 ∧ g e < 0 ∧ g = (g e) • axis e := by
  let a := g (BasisVec 0)
  let b := g (BasisVec 1)
  have hab : 0 < a ^ 2 + b ^ 2 := by
    by_contra! h
    have ha : g (BasisVec 0) = 0 := by
      change a = 0
      nlinarith [sq_nonneg b]
    have hb : g (BasisVec 1) = 0 := by
      change b = 0
      nlinarith [sq_nonneg a]
    apply hg
    apply ContinuousLinearMap.ext
    intro v
    simp only [clm_decomp g v, ha, hb, zero_mul, zero_add, ContinuousLinearMap.zero_apply]
  let r := Real.sqrt (a ^ 2 + b ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hab
  have hr' : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hab.le
  let e : P2 := ![-a / r, -b / r]
  have he0 : e 0 = -a / r := rfl
  have he1 : e 1 = -b / r := rfl
  have he : axis e e = 1 := by
    rw [axis, form2_apply, he0, he1]
    field_simp
    linarith only [hr']
  have hg' : g = (-r) • axis e := by
    apply ContinuousLinearMap.ext
    intro v
    rw [clm_decomp g v, ContinuousLinearMap.smul_apply, smul_eq_mul, axis,
      form2_apply, he0, he1]
    change a * v 0 + b * v 1 = _
    field_simp
    ring
  have hge : g e = -r := by rw [hg', ContinuousLinearMap.smul_apply, he, smul_eq_mul, mul_one]
  exact ⟨e, he, by rw [hge]; exact neg_lt_zero.mpr hr, hge.symm ▸ hg'⟩


lemma superlevel_compact {f : P2 → ℝ} {x : P2} (hb : Bornology.IsBounded Ω)
    (hc : Continuous f) (hz : ∀ y ∉ Ω, f y = 0) (hp : 0 < f x) :
    IsCompact {v | v ∈ Ω ∧ f x ≤ f v} := by
  have hsub : {v | f x ≤ f v} ⊆ Ω := by
    intro v hv
    by_contra hn
    exact hp.not_ge ((show f x ≤ f v from hv).trans_eq (hz v hn))
  have heq : {v | v ∈ Ω ∧ f x ≤ f v} = {v | f x ≤ f v} :=
    Set.Subset.antisymm (fun _ h => h.2) (fun _ h => ⟨hsub h,h⟩)
  rw [heq]
  exact (hb.subset hsub).isCompact_closure.of_isClosed_subset
    (isClosed_le continuous_const hc) subset_closure

def centered (M : ℝ) (x₀ : P2) (i : Fin 2) (X : P2 → ℝ) (x : P2) : ℝ :=
  3 * (X x - X x₀) - 2 * M * (x i - x₀ i)

theorem normal_bound {x₀ x : P2} {X Y f : P2 → ℝ} (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hw : ContDiffOn ℝ ∞ w Ω)
    (hfc : Continuous f) (hfs : ContDiffOn ℝ ∞ f Ω)
    (hzero : ∀ z ∉ Ω, f z = 0) (hpos : ∀ z ∈ Ω, 0 < f z)
    (hsq : ∀ z ∈ Ω, f z ^ 2 = w z) (hmax : IsMaxOn f Ω x₀)
    (hx₀ : x₀ ∈ Ω) (hx : x ∈ Ω) (hconc : ConcaveOn ℝ Ω f) (hflat : NoFlat Ω f)
    (hP : ∀ z ∈ Ω, squareNorm w z ≤ 2 * (w x₀ - w z))
    (hX : ∀ z ∈ Ω, HasFDerivAt X (form2 (diag 0 1 w z) (cross 0 1 w z)) z)
    (hY : ∀ z ∈ Ω, HasFDerivAt Y (form2 (cross 0 1 w z) (diag 1 0 w z)) z) :
    part 0 w x * centered (w x₀) x₀ 0 X x + part 1 w x * centered (w x₀) x₀ 1 Y x ≤ 0 := by
  let g := fderiv ℝ f
  have hder : ∀ z ∈ Ω, HasFDerivAt f (g z) z :=
    fun z hz => ((hfs.contDiffAt (ho.mem_nhds hz)).differentiableAt (by decide)).hasFDerivAt
  have hg : ContinuousOn g Ω := hfs.continuousOn_fderiv_of_isOpen ho (by decide)
  have hfw : ∀ z ∈ Ω, fderiv ℝ w z = (2 * f z) • g z :=
    fun z hz => square_fderiv ho hz hsq (hder _ hz).differentiableAt
  by_cases hgz : g x = 0
  · simp only [part, hfw x hx, hgz, smul_zero, ContinuousLinearMap.zero_apply,
      zero_mul, zero_add, le_refl]
  obtain ⟨e, he, hge, hpar⟩ := unit_normal hgz
  have hlt : f x < f x₀ := by
    refine (isMaxOn_iff.mp hmax x hx).lt_of_ne ?_
    intro h
    have h' : IsMaxOn f Ω x := isMaxOn_iff.mpr fun z hz =>
      (isMaxOn_iff.mp hmax z hz).trans_eq h.symm
    exact hgz ((h'.isLocalMax (ho.mem_nhds hx)).hasFDerivAt_eq_zero (hder _ hx))
  have hL : 0 < axis e (x - x₀) := by
    have hh := supporting hconc hder x hx x₀ hx₀
    rw [hpar, ContinuousLinearMap.smul_apply, smul_eq_mul, ← neg_sub x x₀, map_neg] at hh
    by_contra! hn
    linarith only [hh, hlt, mul_nonneg_of_nonpos_of_nonpos hge.le hn]
  have hc : ContinuousOn (cs w) Ω :=
    (continuousOn_const.mul hw.continuousOn).add
      (((smooth_part ho hw 0).continuousOn.pow 2).add ((smooth_part ho hw 1).continuousOn.pow 2))
  have hd : ContinuousOn (ds w f e) Ω :=
    (continuousOn_const.mul hfc.continuousOn).mul
      ((continuousOn_const.mul (smooth_part ho hw 0).continuousOn).add
        (continuousOn_const.mul (smooth_part ho hw 1).continuousOn))
  let J := fun z => e 0 * X z + e 1 * Y z
  have hJ : ∀ z ∈ Ω, HasFDerivAt J ((cs w z) • axis e + (ds w f e z) • g z) z :=
    fun z hz => field_proj (hX z hz) (hY z hz) (hfw z hz) e
  have hN (z : P2) (hz : z ∈ Ω) (hn : g z = (g z e) • axis e) :=
    field_normal_restrict he (hsq z hz) (hfw z hz) hn
  have hPo : ∀ z ∈ Ω, g z = (g z e) • axis e →
      2 * f z ^ 2 * (g z e) ^ 2 ≤ f x₀ ^ 2 - f z ^ 2 := by
    intro z hz hn
    have h := hP z hz
    rw [(hN z hz hn).1, ← hsq _ hx₀, ← hsq _ hz] at h
    unfold g
    linarith only [h]
  have hh := projected_bound ho hconc hflat hder hg hx₀ hx hmax
    (superlevel_compact hb hfc hzero (hpos x hx)) hpos he hL hpar hc hd hJ hPo
    (fun z hz hn => (hN z hz hn).2)
  have hZ : 0 ≤ e 0 * centered (w x₀) x₀ 0 X x + e 1 * centered (w x₀) x₀ 1 Y x := by
    rw [hsq _ hx₀] at hh
    simp only [axis, form2_apply, Pi.sub_apply, J, centered] at hh ⊢
    linarith only [hh]
  have hgrad : fderiv ℝ w x = (2 * f x) • ((g x e) • axis e) := by
    rw [hfw x hx, hpar]
    simp only [ContinuousLinearMap.smul_apply, he, smul_eq_mul, mul_one]
  simp only [part, hgrad, ContinuousLinearMap.smul_apply, smul_eq_mul, axis,
    form2_basis0, form2_basis1]
  have hh' := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * f x from mul_nonneg
      (by norm_num) (hpos _ hx).le) hge.le) hZ
  linarith only [hh']


lemma centered_diagonal {X : P2 → ℝ} {x₀ x : P2} {M : ℝ} (i : Fin 2)
    (hX : DifferentiableAt ℝ X x) :
    part i (centered M x₀ i X) x = 3 * part i X x - 2 * M := by
  have hdi : HasFDerivAt (fun y : P2 => y i)
      (ContinuousLinearMap.proj i : P2 →L[ℝ] ℝ) x := hasFDerivAt_apply i x
  have h := ((hX.hasFDerivAt.sub_const (X x₀)).const_mul 3).fun_sub
    ((hdi.sub_const (x₀ i)).const_mul (2 * M))
  unfold part centered
  rw [h.fderiv]
  simp [BasisVec]

lemma centered_smooth {X : P2 → ℝ} (x₀ : P2) (M : ℝ) (i : Fin 2)
    (hX : ContDiffOn ℝ 1 X Ω) : ContDiffOn ℝ 1 (centered M x₀ i X) Ω := by
  have h : ContDiffOn ℝ 1 (fun y : P2 => y i) Ω := (contDiff_apply ℝ ℝ i).contDiffOn
  exact (contDiffOn_const.mul (hX.sub contDiffOn_const)).sub
    (contDiffOn_const.mul (h.sub contDiffOn_const))

/-- Two genuine vector-field properties suffice for the efficiency estimate.
Interior regularity suffices for arbitrary convex boundaries. -/
theorem centered_field {x₀ : P2}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (hconc : ConcaveOn ℝ Ω (fun x => √(w x)))
    (hflat : NoFlat Ω (fun x => √(w x)))
    (hP : ∀ z ∈ Ω, squareNorm w z ≤ 2 * (w x₀ - w z)) :
    ∃ A B : P2 → ℝ, ContDiffOn ℝ 1 A Ω ∧ ContDiffOn ℝ 1 B Ω ∧
      (∀ x ∈ Ω, part 0 A x + part 1 B x = 12 * w x - 4 * w x₀) ∧
      (∀ x ∈ Ω, part 0 w x * A x + part 1 w x * B x ≤ 0) := by
  obtain ⟨X,Y,hX,hY,hDX,hDY⟩ := stress_potentials ho hconc.1 hw heq
  refine ⟨centered (w x₀) x₀ 0 X, centered (w x₀) x₀ 1 Y,
    centered_smooth _ _ _ hX, centered_smooth _ _ _ hY, ?_, ?_⟩
  · intro x hx
    rw [centered_diagonal 0 (hDX x hx).differentiableAt,
      centered_diagonal 1 (hDY x hx).differentiableAt]
    rw [part, part, (hDX x hx).fderiv, (hDY x hx).fderiv, form2_basis0, form2_basis1]
    unfold diag
    ring
  · intro x hx
    refine normal_bound ho hb hw hc.sqrt (hw.sqrt fun v hv => (hp v hv).ne')
      (fun z h => by simp [hz z h]) (fun v hv => Real.sqrt_pos.mpr (hp _ hv))
      (fun v hv => Real.sq_sqrt (hp _ hv).le) ?_ hx₀ hx hconc hflat hP hDX hDY
    exact isMaxOn_iff.mpr fun z h => Real.sqrt_le_sqrt (isMaxOn_iff.mp hm z h)

/-- Compactly supported first derivatives have zero integral. -/
lemma integrated_deriv_zero {F : P2 → ℝ} (i : Fin 2) (hf : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (hs : tsupport F ⊆ Ω) :
    IntegrableOn (part i F) Ω ∧ (∫ x in Ω, part i F x) = 0 := by
  have hcont : Continuous (part i F) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : Integrable (part i F) volume :=
    hcont.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  refine ⟨hi.integrableOn, ?_⟩
  have hsupport : tsupport (part i F) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : P2 => (1:ℝ)) (g := F) (v := BasisVec i)
    (by simp) (by simpa only [one_mul] using hi)
    (by simpa only [one_mul] using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable_one x)
  have hzero : ∀ x ∉ Ω, part i F x = 0 := by
    intro x hx
    by_contra h
    exact hx (hsupport (subset_tsupport _ h))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  simpa [part] using ht

/-- Multiplication by a cutoff removes all boundary terms. -/
lemma cutoff_product {A : P2 → ℝ} {χ : ℝ → ℝ} {δ : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hA : ContDiffOn ℝ 1 A Ω)
    (hχ : ContDiff ℝ 1 χ) (hδ : 0 < δ) (hvanish : ∀ t ≤ δ, χ t = 0) :
    ContDiff ℝ 1 (fun x => χ (w x) * A x) ∧
    HasCompactSupport (fun x => χ (w x) * A x) ∧
    tsupport (fun x => χ (w x) * A x) ⊆ Ω := by
  let F := fun x => χ (w x) * A x
  have hsub : tsupport F ⊆ {x | δ ≤ w x} := by
    refine closure_minimal ?_ (isClosed_le continuous_const hc)
    intro x hx
    change δ ≤ w x
    exact le_of_not_ge fun hh => hx (by simp [F, hvanish _ hh])
  have hs : tsupport F ⊆ Ω := by
    intro x hx
    by_contra hn
    have h : δ ≤ w x := hsub hx
    rw [hz x hn] at h
    exact hδ.not_ge h
  refine ⟨?_, (hb.subset hs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) subset_closure, hs⟩
  change ContDiff ℝ 1 F
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ Ω
  · exact (hχ.contDiffAt.comp x ((hw.contDiffAt (ho.mem_nhds hx)).of_le (by decide))).mul
      (hA.contDiffAt (ho.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))

lemma cutoff_part {A : P2 → ℝ} {χ : ℝ → ℝ} {x : P2} (i : Fin 2)
    (hX : DifferentiableAt ℝ w x) (hA : DifferentiableAt ℝ A x)
    (hχ : ContDiff ℝ 1 χ) :
    part i (fun z => χ (w z) * A z) x =
      χ (w x) * part i A x + A x * (deriv χ (w x) * part i w x) := by
  have h := ((hχ.differentiable_one (w x)).hasDerivAt.comp_hasFDerivAt x
    hX.hasFDerivAt).fun_mul hA.hasFDerivAt
  unfold part
  change fderiv ℝ (fun z => (χ ∘ w) z * A z) x (BasisVec i) = _
  rw [h.fderiv]
  rfl

lemma cutoff_estimate {A B : P2 → ℝ} {χ : ℝ → ℝ} {δ M : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w) (hz : ∀ z ∉ Ω, w z = 0)
    (hA : ContDiffOn ℝ 1 A Ω) (hB : ContDiffOn ℝ 1 B Ω)
    (hdiv : ∀ x ∈ Ω, part 0 A x + part 1 B x = 12 * w x - 4 * M)
    (hsign : ∀ x ∈ Ω, part 0 w x * A x + part 1 w x * B x ≤ 0)
    (hχ : ContDiff ℝ 1 χ) (hmono : Monotone χ)
    (hδ : 0 < δ) (hvanish : ∀ t ≤ δ, χ t = 0) :
    0 ≤ ∫ x in Ω, χ (w x) * (12 * w x - 4 * M) := by
  obtain ⟨hF, hFc, hFs⟩ := cutoff_product ho hb hw hc hz hA hχ hδ hvanish
  obtain ⟨hG, hGc, hGs⟩ := cutoff_product ho hb hw hc hz hB hχ hδ hvanish
  obtain ⟨hi, hz₁⟩ := integrated_deriv_zero 0 hF hFc hFs
  obtain ⟨hj, hz₂⟩ := integrated_deriv_zero 1 hG hGc hGs
  have hright : Continuous (fun x => χ (w x) * (12 * w x - 4 * M)) :=
    (hχ.continuous.comp hc).mul ((continuous_const.mul hc).sub continuous_const)
  have hr : IntegrableOn (fun x => χ (w x) * (12 * w x - 4 * M)) Ω :=
    (hright.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  refine le_trans ?_ (setIntegral_mono_on (hi.add hj) hr ho.measurableSet ?_)
  · simp only [Pi.add_apply, integral_add hi hj, hz₁, hz₂, add_zero, le_refl]
  · intro x hx
    have hw' := (hw.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
    have hA' := (hA.contDiffAt (ho.mem_nhds hx)).differentiableAt_one
    have hB' := (hB.contDiffAt (ho.mem_nhds hx)).differentiableAt_one
    rw [Pi.add_apply, cutoff_part 0 hw' hA' hχ, cutoff_part 1 hw' hB' hχ, ← hdiv x hx]
    have h := mul_nonpos_of_nonneg_of_nonpos
      (hmono.deriv_nonneg (x := w x)) (hsign x hx)
    linarith only [h]

def cut (δ t : ℝ) : ℝ := Real.smoothTransition (t / δ - 1)

lemma cut_smooth (δ : ℝ) : ContDiff ℝ 1 (cut δ) :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.div_const δ).sub contDiff_const)

lemma cut_mono {δ : ℝ} (h : 0 < δ) : Monotone (cut δ) :=
  fun _ _ hxy => Real.smoothTransition.monotone
    (sub_le_sub (div_le_div_of_nonneg_right hxy h.le) le_rfl)

lemma cut_vanish {δ : ℝ} (h : 0 < δ) : ∀ t ≤ δ, cut δ t = 0 :=
  fun _ ht => Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one h).mpr ht))

lemma cut_tendsto {t : ℝ} (h : 0 < t) :
    Tendsto (fun δ => cut δ t) (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos h)] with δ hδ
  apply Eq.symm
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
  linarith only [hδ.2]

lemma integral_nonneg_limit {M : ℝ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : Continuous w) (hp : ∀ x ∈ Ω, 0 < w x)
    (hint : ∀ δ : ℝ, 0 < δ →
      0 ≤ ∫ x in Ω, cut δ (w x) * (12 * w x - 4 * M)) :
    M * (volume Ω).toReal ≤ 3 * ∫ x in Ω, w x := by
  let F := fun δ x => cut δ (w x) * (12 * w x - 4 * M)
  let F₀ := fun x => 12 * w x - 4 * M
  have hct : Continuous F₀ := (continuous_const.mul hc).sub continuous_const
  have hfi : IntegrableOn F₀ Ω :=
    (hct.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hpos : 0 ≤ ∫ x in Ω, F₀ x := by
    apply ge_of_tendsto (tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict Ω) (l := 𝓝[>] (0 : ℝ)) (F := F) (f := F₀)
      (fun x => ‖F₀ x‖) ?_ ?_ hfi.norm ?_)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ using hint δ hδ
    · exact Eventually.of_forall fun δ =>
        (((cut_smooth δ).continuous.comp hc).mul hct).aestronglyMeasurable
    · refine Eventually.of_forall fun δ => Eventually.of_forall fun x => ?_
      change ‖cut δ (w x) * F₀ x‖ ≤ ‖F₀ x‖
      have hh : 0 ≤ cut δ (w x) := Real.smoothTransition.nonneg _
      rw [norm_mul, Real.norm_eq_abs (cut δ (w x)), abs_of_nonneg hh]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      simpa only [one_mul] using
        (cut_tendsto (hp x hx)).mul (tendsto_const_nhds (x := F₀ x))
  have hwi : IntegrableOn w Ω :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hi : IntegrableOn (fun _ : P2 => 4 * M) Ω := integrableOn_const hb.measure_lt_top.ne
  unfold F₀ at hpos
  unfold IntegrableOn at hwi
  rw [integral_sub (hwi.const_mul _) hi, integral_const_mul, setIntegral_const,
    Measure.real, smul_eq_mul] at hpos
  linarith only [hpos]


theorem torsion_efficiency_of_P {x₀ : P2}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (hconc : ConcaveOn ℝ Ω (fun x => √(w x)))
    (hflat : NoFlat Ω (fun x => √(w x)))
    (hP : ∀ z ∈ Ω, squareNorm w z ≤ 2 * (w x₀ - w z)) :
    w x₀ * (volume Ω).toReal ≤ 3 * ∫ x in Ω, w x := by
  obtain ⟨A,B,hA,hB,hdiv,hsign⟩ :=
    centered_field ho hb hw hc hz hp heq hx₀ hm hconc hflat hP
  apply integral_nonneg_limit ho hb hc hp
  intro δ hδ
  exact cutoff_estimate ho hb hw hc hz hA hB hdiv hsign
    (cut_smooth δ) (cut_mono hδ) hδ (cut_vanish hδ)

lemma ray_inside {x : P2} (ho : IsOpen Ω) (hx : x ∈ Ω) (v : P2) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ Ω := by
  have h : Continuous (fun s : ℝ => x + s • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact mem_nhdsWithin_of_mem_nhds (h.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (by simp [hx] : x + (0 : ℝ) • v ∈ Ω)))

/-- At every stationary tangent, concavity of the square root forces the
second derivative of the torsion function to be nonpositive. -/
lemma tangential_second {x v : P2}
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (hp : ∀ z ∈ Ω, 0 < w z)
    (hconc : ConcaveOn ℝ Ω (fun z => √(w z))) (hx : x ∈ Ω)
    (hstat : fderiv ℝ w x v = 0) :
    fderiv ℝ (part 0 w) x v * v 0 + fderiv ℝ (part 1 w) x v * v 1 ≤ 0 := by
  let g : P2 → P2 →L[ℝ] ℝ := fun z => (1 / (2 * √(w z))) • (fderiv ℝ w z)
  have hg : ∀ z ∈ Ω, HasFDerivAt (fun u => √(w u)) (g z) z := by
    intro z hz
    have hd := (hw.contDiffAt (ho.mem_nhds hz)).differentiableAt (by decide)
    exact hd.hasFDerivAt.sqrt (hp _ hz).ne'
  have hs := supporting hconc hg
  have h : HasDerivAt (fun t : ℝ => fderiv ℝ w (x + t • v) v)
      (fderiv ℝ (part 0 w) x v * v 0 + fderiv ℝ (part 1 w) x v * v 1) 0 := by
    have hd := (((part_diff ho hw hx 0).hasFDerivAt.mul_const (v 0)).fun_add
      ((part_diff ho hw hx 1).hasFDerivAt.mul_const (v 1))).hasLineDerivAt v
    have he : (fun t : ℝ => fderiv ℝ w (x + t • v) v) =
        (fun t : ℝ => part 0 w (x + t • v) * v 0 + part 1 w (x + t • v) * v 1) := by
      funext t
      exact clm_decomp _ _
    rw [he, mul_comm _ (v 0), mul_comm _ (v 1)]
    exact hd
  have hl := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (lt_irrefl (0:ℝ))).mp
    (h.hasDerivWithinAt (s := Ioi 0))
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, ray_inside ho hx v] with t ht hy
  change 0 < t at ht
  rw [slope_def_field, zero_smul, add_zero, hstat, sub_zero, sub_zero]
  have h₁ := chord_antitone hs hx hy
  rw [add_sub_cancel_left, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h₁
  have h₂ := le_of_mul_le_mul_left h₁ ht
  simp only [g, ContinuousLinearMap.smul_apply, smul_eq_mul, hstat, mul_zero] at h₂
  have hpos : 0 < 1 / (2 * √(w (x + t • v))) := by
    have hh := hp _ hy
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right h₂ hpos) ht.le

def grad (w : P2 → ℝ) (x : P2) : P2 := ![part 0 w x, part 1 w x]

def perp (w : P2 → ℝ) (x : P2) : P2 := ![-part 1 w x, part 0 w x]

lemma grad_w (w : P2 → ℝ) (x : P2) :
    fderiv ℝ w x (grad w x) = squareNorm w x := by
  rw [clm_decomp]
  simp [grad, squareNorm, part, sq]

lemma perp_w (w : P2 → ℝ) (x : P2) : fderiv ℝ w x (perp w x) = 0 := by
  rw [clm_decomp]
  simp [perp, part, mul_comm]

lemma cs_derivative {x : P2}
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (hx : x ∈ Ω) :
    HasFDerivAt (cs w)
      ((2 : ℝ) • fderiv ℝ w x + ((2 * part 0 w x) • fderiv ℝ (part 0 w) x +
        (2 * part 1 w x) • fderiv ℝ (part 1 w) x)) x := by
  have hd := (hw.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
  have h := (hd.hasFDerivAt.const_mul 2).fun_add
    (((part_diff ho hw hx 0).hasFDerivAt.pow 2).fun_add ((part_diff ho hw hx 1).hasFDerivAt.pow 2))
  norm_num [nsmul_eq_mul] at h ⊢
  exact h

/-- The P-function is nondecreasing in the gradient direction. The trace
equation reduces its derivative precisely to the tangential estimate. -/
lemma cs_gradient {x : P2}
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hconc : ConcaveOn ℝ Ω (fun z => √(w z))) (hx : x ∈ Ω) :
    0 ≤ fderiv ℝ (cs w) x (grad w x) := by
  have ht := tangential_second ho hw hp hconc hx (perp_w w x)
  rw [(cs_derivative ho hw hx).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, grad_w]
  rw [clm_decomp (fderiv ℝ (part 0 w) x), clm_decomp (fderiv ℝ (part 1 w) x)] at ht ⊢
  change (part 0 (part 0 w) x * -part 1 w x + part 1 (part 0 w) x * part 0 w x) * -part 1 w x +
    (part 0 (part 1 w) x * -part 1 w x + part 1 (part 1 w) x * part 0 w x) * part 0 w x ≤ 0 at ht
  change 0 ≤ 2 * squareNorm w x + (2 * part 0 w x *
      (part 0 (part 0 w) x * part 0 w x + part 1 (part 0 w) x * part 1 w x) +
    2 * part 1 w x * (part 0 (part 1 w) x * part 0 w x + part 1 (part 1 w) x * part 1 w x))
  unfold squareNorm
  linear_combination 2 * ht - 2 * ((part 0 w x) ^ 2 + (part 1 w x) ^ 2) * heq x hx

lemma ray_increases {f : P2 → ℝ} {x v : P2} (hd : DifferentiableAt ℝ f x)
    (h : 0 < fderiv ℝ f x v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f x < f (x + t • v) := by
  have hl : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hd.hasFDerivAt.hasLineDerivAt v
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0:ℝ)) (lt_irrefl (0:ℝ))).mp
    (hl.hasDerivWithinAt (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds h)] with t ht h₁
  change 0 < t at ht
  rw [slope_def_field, zero_smul, add_zero, sub_zero, lt_div_iff₀ ht, zero_mul] at h₁
  exact sub_pos.mp h₁

/-- Every superlevel maximum of the strictly perturbed P-function is critical. -/
lemma critical_max {x y : P2} {ε : ℝ}
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hconc : ConcaveOn ℝ Ω (fun z => √(w z)))
    (hε : 0 < ε) (hy : y ∈ Ω) (hxy : w x ≤ w y)
    (hm : IsMaxOn (fun z => cs w z + ε * w z) {z | z ∈ Ω ∧ w x ≤ w z} y) :
    squareNorm w y = 0 := by
  apply le_antisymm _ (by unfold squareNorm; positivity)
  by_contra! hg
  have hd := (hw.contDiffAt (ho.mem_nhds hy)).differentiableAt (by decide)
  have hd' := (cs_derivative ho hw hy).differentiableAt
  have hd₂ := hd'.hasFDerivAt.fun_add (hd.hasFDerivAt.const_mul ε)
  have hdir : 0 < fderiv ℝ (fun z => cs w z + ε * w z) y (grad w y) := by
    rw [hd₂.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, grad_w]
    exact add_pos_of_nonneg_of_pos (cs_gradient ho hw hp heq hconc hy) (mul_pos hε hg)
  have h₁ := ray_increases (v := grad w y) hd (by rwa [grad_w])
  have h₂ := ray_increases hd₂.differentiableAt hdir
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, False := by
    filter_upwards [ray_inside ho hy (grad w y), h₁, h₂] with t ht h₁t h₂t
    exact h₂t.not_ge (isMaxOn_iff.mp hm _ ⟨ht,hxy.trans h₁t.le⟩)
  exact hh.exists.choose_spec

/-- The sharp P-function estimate needs only interior smoothness and
concavity of √w. Positive superlevels are compact. -/
theorem gradient_bound {x₀ : P2}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hm : IsMaxOn w Ω x₀) (hconc : ConcaveOn ℝ Ω (fun x => √(w x))) :
    ∀ z ∈ Ω, squareNorm w z ≤ 2 * (w x₀ - w z) := by
  intro x hx
  have hK := superlevel_compact hb hc hz (hp x hx)
  have hs : ContinuousOn (cs w) Ω :=
    (continuousOn_const.mul hc.continuousOn).add
      (((smooth_part ho hw 0).continuousOn.pow 2).add ((smooth_part ho hw 1).continuousOn.pow 2))
  have hbound : ∀ ε : ℝ, 0 < ε → cs w x ≤ (2 + ε) * w x₀ := by
    intro ε hε
    have hf : ContinuousOn (fun z => cs w z + ε * w z) Ω :=
      hs.add (continuousOn_const.mul hc.continuousOn)
    obtain ⟨y,hy,hm'⟩ := hK.exists_isMaxOn (show {z | z ∈ Ω ∧ w x ≤ w z}.Nonempty from
      ⟨x,hx,le_rfl⟩) (hf.mono fun z hz => hz.1)
    have hg := critical_max ho hw hp heq hconc hε hy.1 hy.2 hm'
    have hmax := isMaxOn_iff.mp hm' x ⟨hx,le_rfl⟩
    calc
      cs w x ≤ cs w x + ε * w x := le_add_of_nonneg_right (mul_nonneg hε.le (hp _ hx).le)
      _ ≤ cs w y + ε * w y := hmax
      _ = (2 + ε) * w y := by rw [cs, hg, add_zero, add_mul]
      _ ≤ (2 + ε) * w x₀ :=
        mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hm y hy.1) (by positivity)
  have hb' : cs w x ≤ (2 + 0) * w x₀ := by
    have hlim : Tendsto (fun ε : ℝ => (2 + ε) * w x₀) (𝓝[>] 0) (𝓝 ((2 + 0) * w x₀)) :=
      ((continuous_const.add continuous_id).mul continuous_const).continuousWithinAt
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε)
  unfold cs at hb'
  linarith only [hb']

/-- An interior segment of constant positive torsion would extend all the
way along its supporting line by analytic continuation. -/
lemma noFlat_sqrt (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hcv : Convex ℝ Ω)
    (hc : Continuous w) (ha : AnalyticOnNhd ℝ w Ω)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z) :
    NoFlat Ω (fun z => √(w z)) := by
  intro x hx y hy hxy
  by_contra hn
  let l := fun t : ℝ => x + t • (y - x)
  let S := {t | l t ∈ Ω}
  have hl : Continuous l := continuous_const.add (continuous_id.smul continuous_const)
  have ho' : IsOpen S := ho.preimage hl
  have hcv' : Convex ℝ S := by
    intro s hs t ht a b ha hb hab
    change l (a * s + b * t) ∈ Ω
    have he : l (a * s + b * t) = a • l s + b • l t := by
      unfold l
      calc
        _ = (a + b) • x + (a * s + b * t) • (y - x) := by rw [hab, one_smul]
        _ = _ := by module
    rw [he]
    exact hcv hs ht ha hb hab
  have h₀ : (0 : ℝ) ∈ S := by simp [S, l, hx]
  have h₁ : (1 : ℝ) ∈ S := by simp [S, l, hy]
  have hi : Icc (0:ℝ) 1 ⊆ S := hcv'.ordConnected.out h₀ h₁
  have hl' : AnalyticOnNhd ℝ l S := analyticOnNhd_const.add
    (analyticOnNhd_id.smul analyticOnNhd_const)
  have hwl : AnalyticOnNhd ℝ (w ∘ l) S := ha.comp hl' (fun _ h => h)
  have hmid : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have he : EqOn (w ∘ l) (fun _ => w x) S := by
    apply hwl.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hcv'.isPreconnected (hi (Ioo_subset_Icc_self hmid))
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have he : l t = (1 - t) • x + t • y := by unfold l; module
    have hs : √(w (l t)) = √(w x) := by rw [he]; exact hxy t ht'
    change w (l t) = w x
    rw [← Real.sq_sqrt (hp _ (hi ht')).le, hs, Real.sq_sqrt (hp _ hx).le]
  have hclosed : IsClosed S := by
    have hs : S = {t | (w ∘ l) t = w x} := by
      ext t
      refine ⟨fun h => he h, fun h => ?_⟩
      by_contra ht
      exact (hp _ hx).ne ((hz (l t) ht).symm.trans h)
    rw [hs]
    exact isClosed_eq (hc.comp hl) continuous_const
  have hall : S = univ := (show IsClopen S from ⟨hclosed,ho'⟩).eq_univ ⟨0,h₀⟩
  obtain ⟨C,hC⟩ := hb.exists_norm_le
  have hCp := (norm_nonneg x).trans (hC _ hx)
  have hv : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  let t := (C + ‖x‖ + 1) / ‖y - x‖
  have htp : 0 < t := by unfold t; positivity
  have hct := hC (l t) (show t ∈ S by rw [hall]; exact mem_univ _)
  have hn' := (norm_sub_le (l t) x).trans (add_le_add_left hct ‖x‖)
  have hid : l t - x = t • (y - x) := add_sub_cancel_left _ _
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos htp] at hn'
  unfold t at hn'
  rw [div_mul_cancel₀ _ hv.ne'] at hn'
  linarith only [hn']

/-- Sharp lower estimate for the torsional efficiency of a planar domain. -/
theorem torsion_efficiency {x₀ : P2}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w) (ha : AnalyticOnNhd ℝ w Ω)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (hconc : ConcaveOn ℝ Ω (fun x => √(w x))) :
    w x₀ * (volume Ω).toReal ≤ 3 * ∫ x in Ω, w x :=
  torsion_efficiency_of_P ho hb hw hc hz hp heq hx₀ hm hconc
    (noFlat_sqrt ho hb hconc.1 hc ha hz hp)
    (gradient_bound ho hb hw hc hz hp heq hm hconc)

lemma unique_peak {x₀ : P2} (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (hconc : ConcaveOn ℝ Ω (fun x => √(w x)))
    (hf : NoFlat Ω (fun x => √(w x))) :
    ∀ z ∈ Ω, w z = w x₀ → z = x₀ := by
  intro z hz he
  apply hf z hz x₀ hx₀
  intro t ht
  have hmem := hconc.1 hz hx₀ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have h := hconc.2 hz hx₀ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  simp only [smul_eq_mul, he] at h ⊢
  exact le_antisymm (Real.sqrt_le_sqrt (isMaxOn_iff.mp hm _ hmem)) (by linarith only [h])

/-- If equality in the P-estimate were global, then on each off-center
coordinate slice the second normal derivative would be exactly −1 at its peak. -/
lemma slice_second {x₀ y : P2} (i : Fin 2)
    (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) (hy : y ∈ Ω)
    (hP : ∀ z ∈ Ω, squareNorm w z = 2 * (w x₀ - w z))
    (hneq : w y ≠ w x₀)
    (hmax : ∀ z ∈ Ω, z i = y i → w z ≤ w y) :
    part i (part i w) y = -1 := by
  have hd := (hw.contDiffAt (ho.mem_nhds hy)).differentiableAt (by decide)
  let L := (ContinuousLinearMap.proj i : P2 →L[ℝ] ℝ)
  have hstat : fderiv ℝ w y = (part i w y) • L :=
    fiber_stationary (g := fderiv ℝ w) ho hy
      (show L (BasisVec i) = 1 by simp [L, BasisVec]) hd.hasFDerivAt hmax
  have hperp : ∀ j : Fin 2, j ≠ i → part j w y = 0 := by
    intro j hj
    rw [part, hstat]
    simp [L, BasisVec, hj, Ne.symm hj]
  have hi : part i w y ≠ 0 := by
    intro hzero
    have hdz : fderiv ℝ w y = 0 := by rw [hstat, hzero, zero_smul]
    have h := hP y hy
    simp [squareNorm, part, hdz] at h
    exact hneq (by linarith only [h])
  have hconst : cs w =ᶠ[𝓝 y] (fun _ => 2 * w x₀) := by
    filter_upwards [ho.mem_nhds hy] with z hz
    rw [cs, hP z hz]
    ring
  have hdP : fderiv ℝ (cs w) y = 0 := by rw [hconst.fderiv_eq]; simp
  have hzero : fderiv ℝ (cs w) y (BasisVec i) = 0 := by rw [hdP]; rfl
  rw [(cs_derivative ho hw hy).fderiv] at hzero
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hzero
  change 2 * part i w y + (2 * part 0 w y * part i (part 0 w) y +
    2 * part 1 w y * part i (part 1 w) y) = 0 at hzero
  apply mul_left_cancel₀ hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [hperp 1 (by decide)] at hzero
    linarith only [hzero]
  · rw [hperp 0 (by decide)] at hzero
    linarith only [hzero]

lemma near_peak_second {x₀ : P2} (i : Fin 2)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (hx₀ : x₀ ∈ Ω) (huniq : ∀ z ∈ Ω, w z = w x₀ → z = x₀)
    (hP : ∀ z ∈ Ω, squareNorm w z = 2 * (w x₀ - w z)) :
    ∀ t < w x₀, ∃ y ∈ Ω, t < w y ∧ part i (part i w) y = -1 := by
  intro t ht
  have ho' : IsOpen (Ω ∩ {z | t < w z}) := ho.inter (isOpen_lt continuous_const hc)
  obtain ⟨s, hs, hx, htx⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (ray_inside ho' (show x₀ ∈ Ω ∩ {z | t < w z} from ⟨hx₀, ht⟩) (BasisVec i))).exists
  let x := x₀ + s • BasisVec i
  let K := {v | v ∈ Ω ∧ w x ≤ w v}
  let S := {v | v ∈ K ∧ v i = x i}
  have hk : IsCompact K := superlevel_compact hb hc hz (hp _ hx)
  have hS : IsCompact S := hk.of_isClosed_subset
    (hk.isClosed.isClosed_eq (continuous_apply i).continuousOn continuousOn_const)
    (fun _ h => h.1)
  obtain ⟨y,hy,hm⟩ := hS.exists_isMaxOn ⟨x,⟨hx,le_rfl⟩,rfl⟩ hc.continuousOn
  have hneq : w y ≠ w x₀ := by
    intro h
    have he := (congrFun (huniq y hy.1.1 h) i).symm.trans hy.2
    change 0 < s at hs
    simp [x, BasisVec, hs.ne'] at he
  refine ⟨y,hy.1.1,lt_of_lt_of_le htx hy.1.2,
    slice_second i ho hw hy.1.1 hP hneq ?_⟩
  intro z hz he
  by_cases h : w x ≤ w z
  · exact isMaxOn_iff.mp hm z ⟨⟨hz,h⟩,he.trans hy.2⟩
  exact (le_of_not_ge h).trans hy.1.2

lemma peak_second {x₀ : P2} (i : Fin 2)
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (huniq : ∀ z ∈ Ω, w z = w x₀ → z = x₀)
    (hP : ∀ z ∈ Ω, squareNorm w z = 2 * (w x₀ - w z)) :
    part i (part i w) x₀ = -1 := by
  have hall := near_peak_second i ho hb hw hc hz hp hx₀ huniq hP
  obtain ⟨x,hx,_,hx'⟩ := hall 0 (hp _ hx₀)
  let K := {v | v ∈ Ω ∧ w x ≤ w v}
  let S := {v | v ∈ K ∧ part i (part i w) v = -1}
  have hk : IsCompact K := superlevel_compact hb hc hz (hp _ hx)
  have hcont := (smooth_part ho (smooth_part ho hw i) i).continuousOn
  have hs : IsCompact S := hk.of_isClosed_subset
    (hk.isClosed.isClosed_eq (hcont.mono (show K ⊆ Ω from fun z hz => hz.1)) continuousOn_const)
    (fun _ h => h.1)
  obtain ⟨y,hy,hmax⟩ := hs.exists_isMaxOn ⟨x,⟨hx,le_rfl⟩,hx'⟩ hc.continuousOn
  have he : w y = w x₀ := by
    refine le_antisymm (isMaxOn_iff.mp hm y hy.1.1) ?_
    by_contra! h
    obtain ⟨z,hz,hlt,hz'⟩ := hall _ h
    exact hlt.not_ge (isMaxOn_iff.mp hmax z ⟨⟨hz,hy.1.2.trans hlt.le⟩,hz'⟩)
  rw [← huniq y hy.1.1 he]
  exact hy.2

/-- Simultaneous saturation in both coordinate directions contradicts Δw = −1. -/
theorem gradient_strict {x₀ : P2}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w) (ha : AnalyticOnNhd ℝ w Ω)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (hconc : ConcaveOn ℝ Ω (fun x => √(w x))) :
    ∃ x ∈ Ω, squareNorm w x < 2 * (w x₀ - w x) := by
  by_contra! h
  have hP := gradient_bound ho hb hw hc hz hp heq hm hconc
  have hP' : ∀ z ∈ Ω, squareNorm w z = 2 * (w x₀ - w z) :=
    fun z hz => le_antisymm (hP _ hz) (h _ hz)
  have huniq := unique_peak hx₀ hm hconc (noFlat_sqrt ho hb hconc.1 hc ha hz hp)
  have hdiag := fun i => peak_second i ho hb hw hc hz hp hx₀ hm huniq hP'
  linarith only [heq _ hx₀, hdiag 0, hdiag 1]

/-- Smoothly clip the torsion test function away from the boundary while
keeping its derivative between zero and one. -/
def clipped (δ t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, cut δ s

lemma clipped_deriv (δ t : ℝ) : HasDerivAt (clipped δ) (cut δ t) t := by
  have hc := (cut_smooth δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma clipped_smooth (δ : ℝ) : ContDiff ℝ 1 (clipped δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (clipped_deriv δ t).differentiableAt, ?_⟩
  have hd : deriv (clipped δ) = cut δ := funext fun t => (clipped_deriv δ t).deriv
  rw [hd]
  exact (cut_smooth δ).continuous

lemma clipped_vanish {δ : ℝ} (hδ : 0 < δ) : ∀ t ≤ δ, clipped δ t = 0 := by
  intro t ht
  have hz : EqOn (cut δ) (fun _ => 0) (uIcc 0 t) := by
    intro s hs
    exact cut_vanish hδ s (hs.2.trans (sup_le hδ.le ht))
  rw [clipped, intervalIntegral.integral_congr hz]
  simp

lemma clipped_bounds (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ clipped δ t ∧ clipped δ t ≤ t := by
  have hi := (cut_smooth δ).continuous.intervalIntegrable 0 t (μ := volume)
  constructor
  · exact intervalIntegral.integral_nonneg ht fun _ _ => Real.smoothTransition.nonneg _
  · have h := intervalIntegral.integral_mono_on ht hi
      (intervalIntegrable_const (c := (1:ℝ))) (fun _ _ => Real.smoothTransition.le_one _)
    simpa [clipped] using h

lemma clipped_tendsto {t : ℝ} (ht : 0 < t) :
    Tendsto (fun δ => clipped δ t) (𝓝[>] 0) (𝓝 t) := by
  have hlim : Tendsto (fun δ : ℝ => t - 2 * δ) (𝓝[>] 0) (𝓝 t) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun δ : ℝ => t - 2 * δ) from
      continuous_const.sub (continuous_const.mul continuous_id)).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun δ => (clipped_bounds δ ht.le).2)
  filter_upwards [Ioo_mem_nhdsGT (half_pos ht)] with δ hδ
  have ht' : 2 * δ ≤ t := by linarith only [hδ.2]
  have hone : EqOn (cut δ) (fun _ => 1) (uIcc (2 * δ) t) := by
    rw [uIcc_of_le ht']
    intro s hs
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ hδ.1]
    linarith only [hs.1]
  have hi := (cut_smooth δ).continuous
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable (μ := volume) 0 (2 * δ)) (hi.intervalIntegrable (2 * δ) t)
  rw [intervalIntegral.integral_congr hone, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at he
  rw [clipped, ← he]
  exact le_add_of_nonneg_left (clipped_bounds δ
    (show 0 ≤ 2 * δ from mul_nonneg (by norm_num) hδ.1.le)).1

lemma norm_continuous (ho : IsOpen Ω) (hw : ContDiffOn ℝ ∞ w Ω) :
    ContinuousOn (squareNorm w) Ω :=
  ((smooth_part ho hw 0).continuousOn.pow 2).add ((smooth_part ho hw 1).continuousOn.pow 2)

lemma norm_integrable {M : ℝ} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hp : ∀ z ∈ Ω, 0 < w z)
    (hP : ∀ z ∈ Ω, squareNorm w z ≤ 2 * (M - w z)) :
    IntegrableOn (squareNorm w) Ω := by
  have hi : IntegrableOn (fun _ : P2 => 2 * M) Ω := integrableOn_const hb.measure_lt_top.ne
  refine Integrable.mono' hi ((norm_continuous ho hw).aestronglyMeasurable ho.measurableSet) ?_
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hnn : 0 ≤ squareNorm w z := by unfold squareNorm; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith only [hP _ hz, hp _ hz]

lemma clipped_balance {δ : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hδ : 0 < δ) :
    (∫ x in Ω, cut δ (w x) * squareNorm w x - clipped δ (w x)) = 0 := by
  let F := fun (i : Fin 2) x => clipped δ (w x) * part i w x
  have hF : ∀ i : Fin 2, IntegrableOn (part i (F i)) Ω ∧
      (∫ x in Ω, part i (F i) x) = 0 := by
    intro i
    obtain ⟨hd,hc',hs⟩ := cutoff_product ho hb hw hc hz
      ((smooth_part ho hw i).of_le (by decide)) (clipped_smooth δ) hδ (clipped_vanish hδ)
    exact integrated_deriv_zero i hd hc' hs
  calc
    _ = ∫ x in Ω, part 0 (F 0) x + part 1 (F 1) x := by
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      have hd := (hw.contDiffAt (ho.mem_nhds hx)).differentiableAt (by decide)
      dsimp only [F]
      rw [cutoff_part 0 hd (part_diff ho hw hx 0) (clipped_smooth δ),
        cutoff_part 1 hd (part_diff ho hw hx 1) (clipped_smooth δ), (clipped_deriv δ _).deriv]
      unfold squareNorm
      linear_combination -clipped δ (w x) * heq x hx
    _ = 0 := by rw [integral_add (hF 0).1 (hF 1).1, (hF 0).2, (hF 1).2, add_zero]

/-- Testing directly with smooth clipped torsion functions gives the energy
identity without boundary regularity or any prior global Sobolev extension. -/
theorem torsion_energy {M : ℝ}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hP : ∀ z ∈ Ω, squareNorm w z ≤ 2 * (M - w z)) :
    (∫ x in Ω, squareNorm w x) = ∫ x in Ω, w x := by
  let F := fun δ x => cut δ (w x) * squareNorm w x - clipped δ (w x)
  let F₀ := fun x => squareNorm w x - w x
  have hi := norm_integrable ho hb hw hp hP
  have hwi : IntegrableOn w Ω :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have ht : Tendsto (fun δ => ∫ x in Ω, F δ x) (𝓝[>] 0) (𝓝 (∫ x in Ω, F₀ x)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict Ω) (l := 𝓝[>] (0:ℝ)) (F := F) (f := F₀)
      (fun x => squareNorm w x + w x) ?_ ?_ (hi.add hwi) ?_
    · refine Eventually.of_forall fun δ => ?_
      have hh := ((cut_smooth δ).continuous.comp hc).continuousOn.mul (norm_continuous ho hw)
      exact (hh.sub ((clipped_smooth δ).continuous.comp hc).continuousOn).aestronglyMeasurable
        ho.measurableSet
    · refine Eventually.of_forall fun δ => ?_
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      have hnn : 0 ≤ squareNorm w x := by unfold squareNorm; positivity
      have hcut : 0 ≤ cut δ (w x) := Real.smoothTransition.nonneg _
      have hcl := clipped_bounds δ (hp x hx).le
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcut hnn)]
        exact mul_le_of_le_one_left hnn (Real.smoothTransition.le_one _)
      · rw [Real.norm_eq_abs, abs_of_nonneg hcl.1]
        exact hcl.2
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      simpa only [one_mul] using
        (((cut_tendsto (hp x hx)).mul (tendsto_const_nhds (x := squareNorm w x))).sub
          (clipped_tendsto (hp x hx)))
  have hzero : Tendsto (fun δ => ∫ x in Ω, F δ x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ using
      (clipped_balance ho hb hw hc hz heq hδ).symm
  have he := tendsto_nhds_unique ht hzero
  unfold F₀ at he
  rw [integral_sub hi hwi] at he
  exact sub_eq_zero.mp he

lemma pos_of_interior {f : P2 → ℝ} {x : P2} (ho : IsOpen Ω)
    (hf : ContinuousOn f Ω) (hi : IntegrableOn f Ω)
    (hn : ∀ z ∈ Ω, 0 ≤ f z) (hx : x ∈ Ω) (hpos : 0 < f x) :
    0 < ∫ z in Ω, f z := by
  have hn' : 0 ≤ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with z hz using hn z hz
  rw [integral_pos_iff_support_of_nonneg_ae hn' hi, Measure.restrict_apply' ho.measurableSet]
  apply Measure.measure_pos_of_mem_nhds volume (x := x)
  have hc := hf.continuousAt (ho.mem_nhds hx)
  filter_upwards [ho.mem_nhds hx, hc.eventually (lt_mem_nhds hpos)] with z hz hpos'
  exact ⟨hpos'.ne',hz⟩

/-- The opposite bound on the torsional efficiency is strict in the plane. -/
theorem torsion_efficiency_strict {x₀ : P2}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hw : ContDiffOn ℝ ∞ w Ω) (hc : Continuous w) (ha : AnalyticOnNhd ℝ w Ω)
    (hz : ∀ z ∉ Ω, w z = 0) (hp : ∀ z ∈ Ω, 0 < w z)
    (heq : ∀ z ∈ Ω, part 0 (part 0 w) z + part 1 (part 1 w) z = -1)
    (hx₀ : x₀ ∈ Ω) (hm : IsMaxOn w Ω x₀)
    (hconc : ConcaveOn ℝ Ω (fun x => √(w x))) :
    3 * (∫ x in Ω, w x) < 2 * w x₀ * (volume Ω).toReal := by
  have hP := gradient_bound ho hb hw hc hz hp heq hm hconc
  have hE := torsion_energy ho hb hw hc hz hp heq hP
  have hG := norm_integrable ho hb hw hp hP
  obtain ⟨z,hz,hstrict⟩ := gradient_strict ho hb hw hc ha hz hp heq hx₀ hm hconc
  have hwi : IntegrableOn w Ω :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hci : IntegrableOn (fun _ : P2 => 2 * w x₀) Ω := integrableOn_const hb.measure_lt_top.ne
  have h₂ : IntegrableOn (fun x => 2 * w x) Ω := Integrable.const_mul hwi 2
  have hdiff : IntegrableOn (fun x => 2 * w x₀ - 2 * w x) Ω := hci.sub h₂
  have hpos : 0 < ∫ x in Ω, 2 * w x₀ - 2 * w x - squareNorm w x := by
    apply pos_of_interior (f := fun x => 2 * w x₀ - 2 * w x - squareNorm w x) ho
      ((continuousOn_const.sub (continuousOn_const.mul hc.continuousOn)).sub
        (norm_continuous ho hw)) ((hci.sub h₂).sub hG) _ hz
    · linarith only [hstrict]
    · intro v hv
      linarith only [hP _ hv]
  rw [integral_sub hdiff hG, integral_sub hci h₂, setIntegral_const,
    Measure.real, smul_eq_mul, integral_const_mul, hE] at hpos
  linarith only [hpos]

end PlanarPolya.Efficiency
end

section PlanarMomentBound

/-!
We write S(t) for the fraction of the domain where normalized torsion
exceeds t.  Denote ∫_t^1 S by I(t).  The argument below establishes

    S(t)^3 I(0) ≤ I(t)

by a smooth calibration of a narrow strip.  Neither perimeter theory nor
regular level sets are required.  For the spectral estimate use the
coordinate y(t) = (I(t) / I(0))^(1/3) and the derivative sin(π y/2) / y,
with its removable endpoint singularity filled in.  Because S ≤ y, the
primitive is bounded below by an explicit cosine.  Equality throughout
would force 3 I(0) = 2.
-/

/-!
An integrated comparison in the torsion coordinate. We use the profile in
Deng, arXiv:2609.13221, §5, but compare the primitive of the trial function
directly with a cosine. This gives the strict bound without any assumption
about how the level sets behave at their top point.
-/
open MeasureTheory Set Real
open scoped Topology
namespace PlanarPolya.Moment
noncomputable section

/-- Tail integral of the normalized area of superlevel sets. -/
def tail (S : ℝ → ℝ) (t : ℝ) := ∫ s in t..1, S s

variable {S : ℝ → ℝ} {t : ℝ}

lemma tail_cont (hc : ContinuousOn S (Icc 0 1)) : ContinuousOn (tail S) (Icc 0 1) := by
  have hi : IntegrableOn S (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact hc.integrableOn_Icc
  change ContinuousOn (fun x => ∫ t in x..(1 : ℝ), S t) (Icc 0 1)
  simpa only [uIcc_of_le zero_le_one] using
    intervalIntegral.continuousOn_primitive_interval_left hi

lemma tail_deriv (hc : ContinuousOn S (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (tail S) (-(S t)) t := by
  have ho := hc.mono (Ioo_subset_Icc_self (a := 0) (b := (1 : ℝ)))
  exact intervalIntegral.integral_hasDerivAt_left
    ((hc.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2.le)
    (ho.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (ho.continuousAt (isOpen_Ioo.mem_nhds ht))

lemma primitive_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, f s) (Icc 0 1) := by
  have hi : IntegrableOn f (uIcc 0 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact hf.integrableOn_Icc
  simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hi

lemma primitive_deriv {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, f s) (f t) t := by
  have ho := hf.mono (Ioo_subset_Icc_self (a := 0) (b := (1 : ℝ)))
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ho.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (ho.continuousAt (isOpen_Ioo.mem_nhds ht))

lemma tail_one : tail S 1 = 0 := by simp [tail]

lemma tail_anti (hc : ContinuousOn S (Icc 0 1))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t) : StrictAntiOn (tail S) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..) (tail_cont hc) ?_
  intro t ht
  rw [interior_Icc] at ht
  rw [(tail_deriv hc ht).deriv]
  exact neg_neg_of_pos (hs _ ht)

lemma tail_pos (hc : ContinuousOn S (Icc 0 1))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t) (ht : t ∈ Ico (0 : ℝ) 1) : 0 < tail S t := by
  have h := tail_anti hc hs (Ico_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one) ht.2
  rwa [tail_one] at h

/-- No derivative of the area profile is assumed in this version. -/
structure WeakFlux (S : ℝ → ℝ) : Prop where
  cont : ContinuousOn S (Icc 0 1)
  start : S 0 = 1
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t
  bound : ∀ t ∈ Ioo (0 : ℝ) 1, S t ^ 3 * tail S 0 ≤ tail S t

lemma phi_pos (hs : WeakFlux S) : 0 < tail S 0 :=
  tail_pos hs.cont hs.pos ⟨le_rfl, zero_lt_one⟩

/-- The decreasing change of variable y, on the interval [0,1]. -/
def coord (S : ℝ → ℝ) (t : ℝ) : ℝ := (tail S t / tail S 0) ^ ((3 : ℝ)⁻¹)

lemma coord_cont (hs : WeakFlux S) : ContinuousOn (coord S) (Icc 0 1) :=
  ((tail_cont hs.cont).div_const _).rpow_const (fun _ _ => Or.inr (by positivity))

lemma coord_zero (hs : WeakFlux S) : coord S 0 = 1 := by
  rw [coord, div_self (phi_pos hs).ne', Real.one_rpow]

lemma coord_one : coord S 1 = 0 := by
  rw [coord, tail_one, zero_div, Real.zero_rpow (by norm_num)]

lemma tail_nonneg (hs : WeakFlux S) (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ tail S t := by
  have h := (tail_anti hs.cont hs.pos).antitoneOn ht (right_mem_Icc.mpr zero_le_one) ht.2
  rwa [tail_one] at h

lemma coord_cube (hs : WeakFlux S) (ht : t ∈ Icc (0 : ℝ) 1) :
    coord S t ^ 3 = tail S t / tail S 0 := by
  simpa only [coord, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (n := 3)
    (div_nonneg (tail_nonneg hs ht) (phi_pos hs).le) (by decide)

lemma coord_mem (hs : WeakFlux S) (ht : t ∈ Icc (0 : ℝ) 1) :
    coord S t ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ coord S t :=
    Real.rpow_nonneg (div_nonneg (tail_nonneg hs ht) (phi_pos hs).le) _
  refine ⟨hp, (pow_le_pow_iff_left₀ hp zero_le_one (show (3 : ℕ) ≠ 0 by decide)).mp ?_⟩
  rw [coord_cube hs ht, one_pow, div_le_one (phi_pos hs)]
  exact (tail_anti hs.cont hs.pos).antitoneOn (left_mem_Icc.mpr zero_le_one) ht ht.1


lemma area_le_coord (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) :
    S t ≤ coord S t := by
  have hy := (coord_mem hs (Ioo_subset_Icc_self ht)).1
  apply (pow_le_pow_iff_left₀ (hs.pos t ht).le hy (show (3 : ℕ) ≠ 0 by decide)).mp
  rw [coord_cube hs (Ioo_subset_Icc_self ht), le_div_iff₀ (phi_pos hs)]
  exact hs.bound t ht

lemma coord_pos (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < coord S t :=
  (hs.pos _ ht).trans_le (area_le_coord hs ht)

lemma coord_deriv (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (coord S) (-(S t) / (3 * tail S 0 * coord S t ^ 2)) t := by
  have hI := tail_pos hs.cont hs.pos ⟨ht.1.le, ht.2⟩
  have hΦ := phi_pos hs
  have hy := coord_pos hs ht
  have hD := (tail_deriv hs.cont ht).div_const (tail S 0)
  have hdc : DifferentiableAt ℝ (coord S) t :=
    (hD.rpow_const (p := (3 : ℝ)⁻¹) (Or.inl (div_pos hI hΦ).ne')).differentiableAt
  have hid : HasDerivAt (fun x => coord S x ^ 3) (-(S t) / tail S 0) t :=
    hD.congr_of_eventuallyEq (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx using coord_cube hs hx)
  have hd := (hdc.hasDerivAt.fun_pow 3).unique hid
  norm_num at hd
  have h' : deriv (coord S) t = -(S t) / (3 * tail S 0 * coord S t ^ 2) := by
    field_simp at hd ⊢
    linarith only [hd]
  exact h' ▸ hdc.hasDerivAt

/-- Rigidity of equality in the area bound. In this case the profile is that
of parallel lines and the normalized torsion is exactly 2/3. -/
lemma equality_case (hs : WeakFlux S)
    (he : ∀ t ∈ Ioo (0 : ℝ) 1, S t = coord S t) : 3 * tail S 0 = 2 := by
  have hΦ := phi_pos hs
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t => coord S t ^ 2)
      (-2 / (3 * tail S 0)) t := by
    intro t ht
    have hy := coord_pos hs ht
    have hg := (coord_deriv hs ht).fun_pow 2
    rw [he t ht] at hg
    convert! hg using 1
    norm_num
    field_simp
    <;> ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((coord_cont hs).pow 2) (f' := fun _ => -2 / (3 * tail S 0)) hd intervalIntegrable_const
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
    Pi.pow_apply, coord_one, coord_zero hs, zero_pow (by decide : (2 : ℕ) ≠ 0), one_pow] at h
  field_simp at h
  linarith

lemma mono_witness {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, HasDerivAt F d t ∧ 0 ≤ d) :
    MonotoneOn F (Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d, hd, _⟩ := hd t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨d, hd, he⟩ := hd t ht
    rwa [hd.deriv]

lemma zero_at_interior {F : ℝ → ℝ} (h : MonotoneOn F (Icc 0 1))
    (he : F 1 ≤ F 0) (ht : t ∈ Ioo (0 : ℝ) 1) {d : ℝ} (hd : HasDerivAt F d t) : d = 0 := by
  have hg : F =ᶠ[𝓝 t] (fun _ => F 0) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
    exact le_antisymm ((h hx (right_mem_Icc.mpr zero_le_one) hx.2).trans he)
      (h (left_mem_Icc.mpr zero_le_one) hx hx.1)
  exact hd.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hg)

open PlanarPolya.Weighted

/-- Derivative of the trial function, including its continuous value at t=1. -/
def trial (S : ℝ → ℝ) (t : ℝ) := g (coord S t)

def prim (S : ℝ → ℝ) (t : ℝ) := ∫ s in (0 : ℝ)..t, trial S s

lemma trial_cont (hs : WeakFlux S) : ContinuousOn (trial S) (Icc 0 1) :=
  continuous_g.comp_continuousOn (coord_cont hs)

lemma trial_pos (hs : WeakFlux S) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < trial S t :=
  g_pos (coord_mem hs ht)

lemma prim_cont (hs : WeakFlux S) : ContinuousOn (prim S) (Icc 0 1) :=
  primitive_cont (trial_cont hs)

lemma prim_deriv (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (prim S) (trial S t) t :=
  primitive_deriv (trial_cont hs) ht

lemma scaled_cos_deriv (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => 6 * tail S 0 / π * c (coord S x))
      (trial S t * S t / coord S t) t := by
  have hp := phi_pos hs
  have hy := coord_pos hs ht
  have hp' := Real.pi_pos
  have hcalc := ((hasDerivAt_c (coord S t)).comp t (coord_deriv hs ht)).const_mul
    (6 * tail S 0 / π)
  convert! hcalc using 1
  rw [trial, g_eq hy.ne']
  field_simp
  <;> ring


lemma cos_lower (hs : WeakFlux S) (ht : t ∈ Icc (0 : ℝ) 1) :
    6 * tail S 0 / π * c (coord S t) ≤ prim S t := by
  have hmono : MonotoneOn (fun x => prim S x - 6 * tail S 0 / π * c (coord S x))
      (Icc 0 1) := by
    refine mono_witness
      ((prim_cont hs).sub ((continuous_c.comp_continuousOn' (coord_cont hs)).const_mul _)) ?_
    intro x hx
    refine ⟨_, (prim_deriv hs hx).fun_sub (scaled_cos_deriv hs hx), ?_⟩
    rw [sub_nonneg, div_le_iff₀ (coord_pos hs hx)]
    exact mul_le_mul_of_nonneg_left (area_le_coord hs hx)
      (trial_pos hs (Ioo_subset_Icc_self hx)).le
  have hle := hmono (left_mem_Icc.mpr zero_le_one) ht ht.1
  have h0 : prim S 0 = 0 := by simp [prim]
  simpa only [h0, coord_zero hs, c_one, mul_zero, sub_zero, sub_nonneg] using hle

lemma energy_deriv (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => -(3 * tail S 0) * J (coord S x)) (S t * trial S t ^ 2) t := by
  have hp := phi_pos hs
  have hy := coord_pos hs ht
  have hcalc := ((hasDerivAt_J (coord S t)).comp t (coord_deriv hs ht)).const_mul
    (-(3 * tail S 0))
  convert! hcalc using 1
  rw [trial, g_eq hy.ne']
  field_simp
  <;> ring

lemma trial_energy (hs : WeakFlux S) :
    (∫ t in (0 : ℝ)..1, S t * trial S t ^ 2) = 3 * tail S 0 / 2 := by
  have hc : Continuous J := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_J x).continuousAt)
  have hi : IntervalIntegrable (fun t => S t * trial S t ^ 2) volume 0 1 :=
    (hs.cont.mul ((trial_cont hs).pow 2)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    ((hc.comp_continuousOn' (coord_cont hs)).const_mul (-(3 * tail S 0)))
    (fun _ hx => energy_deriv hs hx) hi]
  rw [coord_one, coord_zero hs, J_zero, J_one]
  ring

lemma mass_deriv (hs : WeakFlux S) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => -(36 * tail S 0 ^ 2 / π) * K (coord S x))
      (2 * S t * (6 * tail S 0 / π * c (coord S t)) * trial S t) t := by
  have hp := phi_pos hs
  have hy := coord_pos hs ht
  have hp' := Real.pi_pos
  have hcalc := ((hasDerivAt_K (coord S t)).comp t (coord_deriv hs ht)).const_mul
    (-(36 * tail S 0 ^ 2 / π))
  convert! hcalc using 1
  rw [trial, g_eq hy.ne']
  field_simp
  <;> ring

lemma trial_mass (hs : WeakFlux S)
    (hgap : ¬ (∀ t ∈ Ioo (0 : ℝ) 1, S t = coord S t)) :
    18 * tail S 0 ^ 2 / π ^ 2 <
      ∫ t in (0 : ℝ)..1, 2 * S t * prim S t * trial S t := by
  let D : ℝ → ℝ := fun t => 2 * S t * prim S t * trial S t
  have hc : Continuous K := continuous_iff_continuousAt.mpr
    (fun x => (hasDerivAt_K x).continuousAt)
  have hD : ContinuousOn D (Icc 0 1) :=
    (((hs.cont.const_mul 2).mul (prim_cont hs)).mul (trial_cont hs))

  let W : ℝ → ℝ := fun x => (∫ t in (0 : ℝ)..x, D t) -
      -(36 * tail S 0 ^ 2 / π) * K (coord S x)
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt W (D x - 2 * S x * (6 * tail S 0 / π * c (coord S x)) * trial S x) x :=
    (primitive_deriv hD hx).fun_sub (mass_deriv hs hx)
  have hmono : MonotoneOn W (Icc 0 1) := by
    refine mono_witness
      ((primitive_cont hD).sub ((hc.comp_continuousOn' (coord_cont hs)).const_mul _)) ?_
    intro x hx
    refine ⟨_, hd x hx, sub_nonneg.mpr ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (cos_lower hs (Ioo_subset_Icc_self hx))
        (mul_pos two_pos (hs.pos _ hx)).le)
      (trial_pos hs (Ioo_subset_Icc_self hx)).le
  have h₀ : W 0 = 18 * tail S 0 ^ 2 / π ^ 2 := by
    simp only [W, intervalIntegral.integral_same, coord_zero hs, K_one]
    have hp := Real.pi_pos
    field_simp
    <;> ring
  have h₁ : W 1 = ∫ t in (0 : ℝ)..1, D t := by
    simp only [W, coord_one, K_zero, mul_zero, sub_zero]
  by_contra! hle
  have hend : W 1 ≤ W 0 := by rw [h₀, h₁]; exact hle
  have heq (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      prim S x - 6 * tail S 0 / π * c (coord S x) = 0 := by
    have hh := sub_eq_zero.mp (zero_at_interior hmono hend hx (hd x hx))
    exact sub_eq_zero.mpr <| mul_left_cancel₀ (mul_pos two_pos (hs.pos _ hx)).ne' <|
      mul_right_cancel₀ (trial_pos hs (Ioo_subset_Icc_self hx)).ne' hh
  apply hgap
  intro x hx
  have hv : (fun z => prim S z - 6 * tail S 0 / π * c (coord S z)) =ᶠ[𝓝 x]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using heq z hz
  have he := ((prim_deriv hs hx).fun_sub (scaled_cos_deriv hs hx)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hv)
  have hy := coord_pos hs hx
  have htr := trial_pos hs (Ioo_subset_Icc_self hx)
  exact mul_left_cancel₀ htr.ne' ((div_eq_iff hy.ne').mp (sub_eq_zero.mp he).symm)

/-- Sharp Pólya upper bound from the regular level-set inequality and
Rayleigh testing. Here L represents λ₁ times the torsion maximum. -/
theorem upper_general {L : ℝ} (hs : WeakFlux S)
    (hgap : ¬ (∀ t ∈ Ioo (0 : ℝ) 1, S t = coord S t))
    (hRay : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      L * (∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t) ≤
        ∫ t in (0 : ℝ)..1, S t * (f t) ^ 2) :
    L * tail S 0 < π ^ 2 / 12 := by
  have hΦ := phi_pos hs
  have hp := Real.pi_pos
  by_cases hL : 0 < L
  · have hRay' := hRay _ (trial_cont hs)
    rw [trial_energy hs] at hRay'
    have hlt := (mul_lt_mul_of_pos_left (trial_mass hs hgap) hL).trans_le hRay'
    field_simp at hlt
    linarith only [hlt]
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hL) hΦ.le)
      (by positivity)

theorem upper_weak {L : ℝ} (hs : WeakFlux S) (hcap : 3 * tail S 0 < 2)
    (hRay : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      L * (∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t) ≤
        ∫ t in (0 : ℝ)..1, S t * (f t) ^ 2) :
    L * tail S 0 < π ^ 2 / 12 := by
  exact upper_general hs (fun he => hcap.ne (equality_case hs he)) hRay


section LayerCake

variable {Ω : Set (Fin 2 → ℝ)} {U : (Fin 2 → ℝ) → ℝ} {A : ℝ}

/-- A signed layer-cake identity on [0,1]. We keep both endpoints out of the
outer level integral, so no level-set hypothesis at the endpoints is needed. -/
lemma layer_cake
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (hU : Measurable U)
    (hU01 : ∀ x ∈ Ω, U x ∈ Icc (0 : ℝ) 1)
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..U x, f t) = A * ∫ t in (0 : ℝ)..1, S t * f t := by
  letI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hfin⟩
  let R : Set ((Fin 2 → ℝ) × ℝ) := {p | p.2 < U p.1}
  have hR : MeasurableSet R := measurableSet_lt measurable_snd (hU.comp measurable_fst)
  let k : (Fin 2 → ℝ) → ℝ → ℝ := fun x t => R.indicator (fun p => f p.2) (x, t)
  have hi : Integrable f (volume.restrict (Ioo 0 1)) :=
    hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hk : Integrable (Function.uncurry k)
      ((volume.restrict Ω).prod (volume.restrict (Ioo 0 1))) :=
    (hi.comp_snd (volume.restrict Ω)).indicator hR
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul]
  calc
    _ = ∫ x in Ω, ∫ t in Ioo (0 : ℝ) 1, k x t := by
      apply setIntegral_congr_fun hΩ
      intro x hx
      have hr := hU01 x hx
      have hxR : Ioo (0 : ℝ) 1 ∩ Iio (U x) = Ioo 0 (U x) := by
        ext t
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le hr.2⟩, h.2⟩⟩
      change (∫ t in (0 : ℝ)..U x, f t) =
        ∫ t in Ioo (0 : ℝ) 1, (Iio (U x)).indicator f t
      rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo,
        setIntegral_indicator measurableSet_Iio, hxR]
    _ = ∫ t in Ioo (0 : ℝ) 1, ∫ x in Ω, k x t := integral_integral_swap hk
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have hm : MeasurableSet {x | t < U x} := measurableSet_lt measurable_const hU
      change (∫ x in Ω, {x | t < U x}.indicator (fun _ => f t) x) = A * (S t * f t)
      rw [setIntegral_indicator hm, setIntegral_const, smul_eq_mul]
      change (volume {x ∈ Ω | t < U x}).toReal * f t = _
      rw [hS t ht, mul_assoc]

lemma layer_one
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (hU : Measurable U)
    (hU01 : ∀ x ∈ Ω, U x ∈ Icc (0 : ℝ) 1)
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t) :
    (∫ x in Ω, U x) = A * tail S 0 := by
  simpa only [tail, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] using
    layer_cake hΩ hfin hU hU01 hS (f := fun _ => 1) continuousOn_const

lemma layer_energy
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (hU : Measurable U)
    (hU01 : ∀ x ∈ Ω, U x ∈ Icc (0 : ℝ) 1)
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..U x, (f t) ^ 2) =
      A * ∫ t in (0 : ℝ)..1, S t * (f t) ^ 2 :=
  layer_cake hΩ hfin hU hU01 hS (hf.pow 2)

lemma primitive_squared {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ r in (0 : ℝ)..v, f r) ^ 2 =
      ∫ t in (0 : ℝ)..v, 2 * (∫ r in (0 : ℝ)..t, f r) * f t := by
  have hp := primitive_cont hf
  have hsub : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv.2
  have hi := (((hp.const_mul 2).mul hf).mono hsub).intervalIntegrable_of_Icc
    (μ := volume) hv.1
  have hd : ∀ x ∈ Ioo (0 : ℝ) v, HasDerivAt (fun t => (∫ r in (0 : ℝ)..t, f r) ^ 2)
      (2 * (∫ r in (0 : ℝ)..x, f r) * f x) x := by
    intro x hx
    have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hv.2⟩
    simpa using (primitive_deriv hf hx').fun_pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
    ((hp.pow 2).mono hsub) hd hi]
  simp

lemma layer_mass
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (hU : Measurable U)
    (hU01 : ∀ x ∈ Ω, U x ∈ Icc (0 : ℝ) 1)
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    (∫ x in Ω, (∫ r in (0 : ℝ)..U x, f r) ^ 2) =
      A * ∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t := by
  calc
    _ = ∫ x in Ω, ∫ t in (0 : ℝ)..U x, 2 * (∫ r in (0 : ℝ)..t, f r) * f t :=
      setIntegral_congr_fun hΩ (fun x hx => primitive_squared hf (hU01 x hx))
    _ = _ := by
      rw [layer_cake hΩ hfin hU hU01 hS
        (f := fun t => 2 * (∫ r in (0 : ℝ)..t, f r) * f t)
        (((primitive_cont hf).const_mul 2).mul hf)]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      ring

lemma rayleigh_from_tests
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (hU : Measurable U)
    (hU01 : ∀ x ∈ Ω, U x ∈ Icc (0 : ℝ) 1) (hA : 0 < A)
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    {L : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hq : L * (∫ x in Ω, (∫ r in (0 : ℝ)..U x, f r) ^ 2) ≤
      ∫ x in Ω, ∫ t in (0 : ℝ)..U x, (f t) ^ 2) :
    L * (∫ t in (0 : ℝ)..1, 2 * S t * (∫ r in (0 : ℝ)..t, f r) * f t) ≤
      ∫ t in (0 : ℝ)..1, S t * (f t) ^ 2 := by
  rw [layer_mass hΩ hfin hU hU01 hS hf, layer_energy hΩ hfin hU hU01 hS hf,
    mul_left_comm L A] at hq
  exact le_of_mul_le_mul_left hq hA

open scoped ContDiff

lemma upper_of_smooth_tests
    (hΩ : MeasurableSet Ω) (hfin : volume Ω < ⊤) (hU : Measurable U)
    (hU01 : ∀ x ∈ Ω, U x ∈ Icc (0 : ℝ) 1) (hA : 0 < A)
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    (hs : WeakFlux S) (hcap : 3 * tail S 0 < 2) {L : ℝ}
    (hq : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
      (∃ δ : ℝ, 0 < δ ∧ ∀ x ≤ δ, f x = 0) →
      L * (∫ x in Ω, (∫ r in (0 : ℝ)..U x, f r) ^ 2) ≤
        ∫ x in Ω, ∫ t in (0 : ℝ)..U x, (f t) ^ 2) :
    L * (∫ x in Ω, U x) / A < π ^ 2 / 12 := by
  rw [layer_one hΩ hfin hU hU01 hS, mul_left_comm L A, mul_div_cancel_left₀ _ hA.ne']
  refine upper_weak hs hcap (Weighted.extend_rayleigh hs.cont ?_)
  intro f hf hz
  exact rayleigh_from_tests hΩ hfin hU hU01 hA hS hf.continuous.continuousOn (hq _ hf hz)

end LayerCake
end

end PlanarPolya.Moment

/-! Local one-sided comparison for the area profile. -/
open MeasureTheory Set Filter
open scoped Topology
namespace PlanarPolya.Moment
noncomputable section
variable {S : ℝ → ℝ}

/-- Every local upper secant bound for lost area must be large enough. -/
def Secants (S : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, ∀ b : ℝ, 0 < b →
    (∀ᶠ r in 𝓝[>] t, S t - S r ≤ b * (r - t)) →
      S t ^ 2 ≤ 3 * tail S t * b

lemma drop_le (hc : ContinuousOn S (Icc 0 1)) (ha : AntitoneOn S (Icc 0 1))
    {t r : ℝ} (ht : 0 ≤ t) (htr : t ≤ r) (hr : r ≤ 1) :
    tail S t - tail S r ≤ (r - t) * S t := by
  have hi : IntervalIntegrable S volume t r :=
    (hc.mono (Icc_subset_Icc ht hr)).intervalIntegrable_of_Icc htr
  have hj : IntervalIntegrable S volume r 1 :=
    (hc.mono (Icc_subset_Icc (ht.trans htr) le_rfl)).intervalIntegrable_of_Icc hr
  unfold tail
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj, add_sub_cancel_right]
  have hh := intervalIntegral.integral_mono_on htr hi
    (intervalIntegrable_const (c := S t)) (fun x hx =>
      ha ⟨ht, htr.trans hr⟩ ⟨ht.trans hx.1, hx.2.trans hr⟩ hx.1)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh

lemma no_positive_slope (hc : ContinuousOn S (Icc 0 1))
    (ha : AntitoneOn S (Icc 0 1)) (hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t)
    (hsec : Secants S) {t m : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hm : 0 < m)
    (h : ∀ᶠ r in 𝓝[>] t,
      S t ^ 3 / tail S t + m * (r - t) ≤ S r ^ 3 / tail S r) :
    False := by
  have hI := tail_pos hc hs (Ioo_subset_Ico_self ht)
  have hS := hs _ ht
  let ρ := S t ^ 3 / tail S t
  let β := S t ^ 2 / (3 * tail S t)
  have hβ : 0 < β := by unfold β; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρI : ρ * tail S t = S t ^ 3 := div_mul_cancel₀ _ hI.ne'
  have h0 : ρ * S t - m * tail S t < 3 * β * S t ^ 2 := by
    have hid : ρ * S t = 3 * β * S t ^ 2 := by
      unfold ρ β
      field_simp
      <;> ring
    rw [hid]
    exact sub_lt_self _ (mul_pos hm hI)
  let b₀ := (ρ * S t - m * tail S t) / (3 * S t ^ 2)
  have hb₀ : b₀ < β := by
    apply (div_lt_iff₀ (by positivity : 0 < 3 * S t ^ 2)).mpr
    linarith only [h0]
  obtain ⟨b, hb, hlt⟩ := exists_between (max_lt hβ hb₀)
  obtain ⟨hbpos, hbb⟩ := max_lt_iff.mp hb
  have hstrict := (div_lt_iff₀ (by positivity : 0 < 3 * S t ^ 2)).mp hbb
  have hslope : ∀ᶠ r in 𝓝 t, ρ * S t - m * tail S r <
      b * (S t ^ 2 + S t * S r + S r ^ 2) := by
    have hci := (tail_cont hc).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hcs := hc.continuousAt (Icc_mem_nhds ht.1 ht.2)
    refine ContinuousAt.eventually_lt
      (f := fun r => ρ * S t - m * tail S r)
      (g := fun r => b * (S t ^ 2 + S t * S r + S r ^ 2))
      (by fun_prop) (by fun_prop) ?_
    linarith only [hstrict]
  have he : ∀ᶠ r in 𝓝[>] t, S t - S r ≤ b * (r - t) := by
    filter_upwards [h, hslope.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT ht.2] with r hr hsr hx
    have htr : t < r := hx.1
    have hr1 : r < 1 := hx.2
    have hsr' := hs r ⟨ht.1.trans htr, hr1⟩
    have hIr := tail_pos hc hs ⟨(ht.1.trans htr).le, hr1⟩
    have hu : (ρ + m * (r - t)) * tail S r ≤ S r ^ 3 := (le_div_iff₀ hIr).mp hr
    have hm₁ := mul_le_mul_of_nonneg_left (drop_le hc ha ht.1.le htr.le hr1.le) hρ.le
    have hm₂ := mul_lt_mul_of_pos_right hsr (sub_pos.mpr htr)
    apply le_of_mul_le_mul_right _
      (show 0 < S t ^ 2 + S t * S r + S r ^ 2 by positivity)
    linarith only [hu, hm₁, hm₂, hρI]
  have hcontra := (lt_div_iff₀ (show 0 < 3 * tail S t by positivity)).mp hlt
  linarith only [hcontra, hsec t ht b hbpos he]

/-- A compact minimum argument avoids differentiating the distribution
function. Only a bound on its lower right difference quotient is needed. -/
theorem weak_of_secants (hc : ContinuousOn S (Icc 0 1)) (h₀ : S 0 = 1)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t) (ha : AntitoneOn S (Icc 0 1))
    (hsec : Secants S) : WeakFlux S := by
  refine ⟨hc, h₀, hs, ?_⟩
  intro u hu
  let G := fun t => S t ^ 3 / tail S t
  have hgc : ContinuousOn G (Ico 0 1) :=
    ((hc.mono Ico_subset_Icc_self).pow 3).div
      ((tail_cont hc).mono Ico_subset_Icc_self) (fun _ h => (tail_pos hc hs h).ne')
  have hg : G u ≤ G 0 := by
    by_contra! hgt
    let m := (G u - G 0) / 2
    have hm : 0 < m := by unfold m; linarith
    let F := fun t => G t - m * t
    have hsub : Icc 0 u ⊆ Ico (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans_lt hu.2⟩
    have hfc : ContinuousOn F (Icc 0 u) :=
      (hgc.mono hsub).sub (continuousOn_const.mul continuousOn_id)
    have h0 : F 0 < F u := by
      change G 0 - m * 0 < G u - m * u
      have hv := mul_lt_mul_of_pos_left hu.2 hm
      dsimp [m] at hv ⊢
      linarith
    have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), F a < F u := by
      have hh := (hfc 0 (left_mem_Icc.mpr hu.1.le)).eventually (gt_mem_nhds h0)
      apply hh.filter_mono
      exact nhdsWithin_le_of_mem (Icc_mem_nhdsGT hu.1)
    have hea : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioo 0 u := Ioo_mem_nhdsGT hu.1
    obtain ⟨a, ha0, h₁⟩ := (hea.and he).exists
    have hsub' : Icc a u ⊆ Icc (0 : ℝ) u := Icc_subset_Icc ha0.1.le le_rfl
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha0.2.le)
      (hfc.mono hsub')
    have htu : t < u := lt_of_le_of_ne ht.2 (by
      intro h
      subst t
      exact h₁.not_ge (hmin (left_mem_Icc.mpr ha0.2.le)))
    refine no_positive_slope hc ha hs hsec
      ⟨ha0.1.trans_le ht.1, htu.trans hu.2⟩ hm ?_
    filter_upwards [Ioo_mem_nhdsGT htu] with r hr
    have hle : G t - m * t ≤ G r - m * r := hmin ⟨ht.1.trans hr.1.le, hr.2.le⟩
    change G t + m * (r - t) ≤ G r
    linarith
  change S u ^ 3 / tail S u ≤ S 0 ^ 3 / tail S 0 at hg
  rwa [h₀, one_pow, div_le_div_iff₀ (tail_pos hc hs (Ioo_subset_Ico_self hu))
    (tail_pos hc hs (left_mem_Ico.mpr zero_lt_one)), one_mul] at hg

end
end PlanarPolya.Moment

/-!
Compact convex level sets admit smooth approximate distances without
requiring the differentiability theorem for Lipschitz functions.
-/
open MeasureTheory Set
open scoped ContDiff
namespace PlanarPolya.Moment
noncomputable section

variable {Γ K : Set Plane} {ε δ : ℝ} {x : Plane}

def e (i : Fin 2) : Plane := Pi.single i (1 : ℝ)

structure Face (Γ : Set Plane) where
  n : Plane →L[ℝ] ℝ
  b : ℝ
  unit : n (e 0) ^ 2 + n (e 1) ^ 2 = 1
  bound : ∀ y ∈ Γ, b ≤ n y

def Face.level (f : Face Γ) (x : Plane) : ℝ := f.n x - f.b

lemma Face.regular (f : Face Γ) : ContDiff ℝ ∞ f.level :=
  f.n.contDiff.sub contDiff_const

lemma plane_decompose (x : Plane) : x = x 0 • e 0 + x 1 • e 1 := by
  ext i
  fin_cases i <;> simp [e]

lemma face_at (hΓ : IsOpen Γ) (hc : Convex ℝ Γ) (hne : Γ.Nonempty) (hx : x ∉ Γ) :
    ∃ f : Face Γ, f.level x = 0 := by
  obtain ⟨g, hg⟩ := geometric_hahn_banach_point_open hc hΓ hx
  have hp : 0 < g (e 0) ^ 2 + g (e 1) ^ 2 := by
    by_contra! hn
    have h0 : g (e 0) = 0 := by nlinarith [sq_nonneg (g (e 1))]
    have h1 : g (e 1) = 0 := by nlinarith [sq_nonneg (g (e 0))]
    have he : ∀ z : Plane, g z = 0 := by
      intro z
      rw [plane_decompose z, map_add, map_smul, map_smul, h0, h1]
      simp
    obtain ⟨y, hy⟩ := hne
    exact (hg y hy).ne (by rw [he, he])
  let N := Real.sqrt (g (e 0) ^ 2 + g (e 1) ^ 2)
  have hn : 0 < N := Real.sqrt_pos_of_pos hp
  have hsq : N ^ 2 = g (e 0) ^ 2 + g (e 1) ^ 2 := Real.sq_sqrt hp.le
  let n : Plane →L[ℝ] ℝ := N⁻¹ • g
  have hunit : n (e 0) ^ 2 + n (e 1) ^ 2 = 1 := by
    simp only [n, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow, ← mul_add, ← hsq]
    rw [inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hn).ne']
  have hinside : ∀ y ∈ Γ, n x ≤ n y := by
    intro y hy
    exact mul_le_mul_of_nonneg_left (hg y hy).le (inv_pos.mpr hn).le
  exact ⟨⟨n, n x, hunit, hinside⟩, sub_self _⟩

lemma face_nonempty (hb : Bornology.IsBounded Γ) : Nonempty (Face Γ) := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  refine ⟨⟨ContinuousLinearMap.proj (0 : Fin 2), -R, ?_, ?_⟩⟩
  · simp [e]
  · intro y hy
    have hle := (norm_le_pi_norm y (0 : Fin 2)).trans (hR y hy)
    rw [Real.norm_eq_abs] at hle
    exact (abs_le.mp hle).1

lemma compact_faces (ho : IsOpen Γ) (hc : Convex ℝ Γ) (hne : Γ.Nonempty)
    (hb : Bornology.IsBounded Γ) (hK : IsCompact K) (hout : ∀ x ∈ K, x ∉ Γ)
    (hδ : 0 < δ) : ∃ B : Finset (Face Γ), B.Nonempty ∧
      ∀ x ∈ K, ∃ f ∈ B, f.level x < δ := by
  classical
  let O : Face Γ → Set Plane := fun f => {x | f.level x < δ}
  have hopen (f : Face Γ) : IsOpen (O f) := isOpen_lt f.regular.continuous continuous_const
  have hcover : K ⊆ ⋃ f, O f := by
    intro y hy
    obtain ⟨f, hf⟩ := face_at ho hc hne (hout _ hy)
    exact mem_iUnion.mpr ⟨f, show f.level y < δ by rwa [hf]⟩
  obtain ⟨B, hB⟩ := hK.elim_finite_subcover O hopen hcover
  obtain ⟨g⟩ := face_nonempty hb
  refine ⟨insert g B, Finset.insert_nonempty _ _, ?_⟩
  intro y hy
  obtain ⟨f, hf, hfy⟩ := mem_iUnion₂.mp (hB hy)
  exact ⟨f, Finset.mem_insert_of_mem hf, hfy⟩

def Face.w (ε : ℝ) (f : Face Γ) (x : Plane) : ℝ :=
  Real.exp ((-ε⁻¹) * f.level x)

def Z (ε : ℝ) (B : Finset (Face Γ)) (x : Plane) : ℝ :=
  ∑ f ∈ B, f.w ε x

def soft (ε : ℝ) (B : Finset (Face Γ)) (x : Plane) : ℝ :=
  ε * (Real.log B.card - Real.log (Z ε B x))

variable {B : Finset (Face Γ)}

lemma weight_pos (f : Face Γ) (ε : ℝ) (x : Plane) : 0 < f.w ε x := Real.exp_pos _

lemma Z_pos (hB : B.Nonempty) (ε : ℝ) (x : Plane) : 0 < Z ε B x :=
  Finset.sum_pos (fun f _ => weight_pos f ε x) hB

lemma weight_smooth (f : Face Γ) (ε : ℝ) : ContDiff ℝ ∞ (f.w ε) :=
  (contDiff_const.mul f.regular).exp

lemma Z_smooth (B : Finset (Face Γ)) (ε : ℝ) : ContDiff ℝ ∞ (Z ε B) :=
  ContDiff.sum (fun f _ => weight_smooth f ε)

lemma soft_smooth (hB : B.Nonempty) (ε : ℝ) : ContDiff ℝ ∞ (soft ε B) :=
  contDiff_const.mul (contDiff_const.sub ((Z_smooth B ε).log (fun x => (Z_pos hB ε x).ne')))

lemma soft_nonneg (hB : B.Nonempty) (hε : 0 < ε) (hx : x ∈ Γ) : 0 ≤ soft ε B x := by
  have hw (f : Face Γ) (_ : f ∈ B) : f.w ε x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (inv_nonneg.mpr hε.le)) (sub_nonneg.mpr (f.bound x hx)))
  have hz : Z ε B x ≤ (B.card : ℝ) := by
    simpa only [nsmul_eq_mul, mul_one, Z] using
      Finset.sum_le_card_nsmul B (fun f => f.w ε x) 1 hw
  exact mul_nonneg hε.le (sub_nonneg.mpr (Real.log_le_log (Z_pos hB _ _) hz))

lemma soft_le_face (hε : 0 < ε) (f : Face Γ) (hf : f ∈ B) :
    soft ε B x ≤ f.level x + ε * Real.log B.card := by
  have hle : f.w ε x ≤ Z ε B x :=
    Finset.single_le_sum (fun g _ => (weight_pos g ε x).le) hf
  have hl := Real.log_le_log (weight_pos _ _ _) hle
  rw [Face.w, Real.log_exp] at hl
  have h' := mul_le_mul_of_nonneg_left hl hε.le
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hε.ne'] at h'
  unfold soft
  linarith only [h']

/-- For any given δ, a smooth nonnegative distance approximation can be
made < δ on a compact piece of the exterior, while ε < δ. -/
lemma soft_exists (ho : IsOpen Γ) (hc : Convex ℝ Γ) (hne : Γ.Nonempty)
    (hb : Bornology.IsBounded Γ) (hK : IsCompact K) (hout : ∀ x ∈ K, x ∉ Γ)
    (hδ : 0 < δ) : ∃ ε : ℝ, ∃ B : Finset (Face Γ), 0 < ε ∧ ε < δ ∧ B.Nonempty ∧
      ∀ x ∈ K, soft ε B x < δ := by
  obtain ⟨B, hB, hF⟩ := compact_faces ho hc hne hb hK hout (half_pos hδ)
  let C := Real.log B.card
  let ε := δ / (2 * (1 + |C|))
  have he : 0 < ε := by unfold ε; positivity
  have hi : ε * (1 + |C|) = δ / 2 := by
    unfold ε
    field_simp
  have he' : ε * |C| < δ / 2 := by linarith
  have hes : ε < δ := by nlinarith [mul_nonneg he.le (abs_nonneg C)]
  refine ⟨ε, B, he, hes, hB, ?_⟩
  intro x hx
  obtain ⟨f, hf, hfx⟩ := hF x hx
  have hl : ε * C < δ / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self C) he.le) he'
  refine lt_of_le_of_lt (soft_le_face he f hf) ?_
  change f.level x + ε * C < δ
  linarith

end
end PlanarPolya.Moment

/-! Directional derivatives of a smooth minimum of affine functions. -/
open MeasureTheory Set
open scoped ContDiff
namespace PlanarPolya.Moment
noncomputable section

variable {Γ : Set Plane} {ε : ℝ} {B : Finset (Face Γ)}
variable {v w : Plane → ℝ} {x : Plane}

lemma mulD (i : Fin 2) (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    D i (fun y => v y * w y) x = v x * D i w x + w x * D i v x := by
  unfold D
  rw [fderiv_fun_mul hv hw]
  rfl

lemma constD (i : Fin 2) (a : ℝ) (hv : DifferentiableAt ℝ v x) :
    D i (fun y => a * v y) x = a * D i v x := by
  unfold D
  rw [fderiv_const_mul hv a]
  rfl

lemma subD (i : Fin 2) (a : ℝ) (v : Plane → ℝ) (x : Plane) :
    D i (fun y => a - v y) x = -D i v x := by
  unfold D
  rw [fderiv_const_sub]
  rfl

lemma regD (hv : ContDiff ℝ ∞ v) (i : Fin 2) : ContDiff ℝ ∞ (D i v) :=
  (hv.fderiv_right (by simp)).clm_apply contDiff_const

lemma levelD (i : Fin 2) (f : Face Γ) (x : Plane) : D i f.level x = f.n (e i) := by
  unfold D Face.level
  rw [fderiv_sub_const, f.n.fderiv]
  rfl

lemma weightD (i : Fin 2) (f : Face Γ) (ε : ℝ) (x : Plane) :
    D i (f.w ε) x = -ε⁻¹ * f.n (e i) * f.w ε x := by
  have hd := f.regular.differentiable (by decide) x
  have hg := hd.const_mul (-ε⁻¹)
  change D i (Real.exp ∘ (fun y => -ε⁻¹ * f.level y)) x = _
  rw [D_comp (Real.hasDerivAt_exp _) hg, constD _ _ hd, levelD]
  exact mul_comm _ _

def avg (ε : ℝ) (B : Finset (Face Γ)) (q : Face Γ → ℝ) (x : Plane) :=
  ∑ f ∈ B, q f * f.w ε x

lemma avgD (i : Fin 2) (B : Finset (Face Γ)) (q : Face Γ → ℝ) (ε : ℝ) (x : Plane) :
    D i (avg ε B q) x = -ε⁻¹ * avg ε B (fun f => q f * f.n (e i)) x := by
  have hh (f : Face Γ) (_ : f ∈ B) := ((weight_smooth f ε).differentiable
    (by decide) x).const_mul (q f)
  unfold D avg
  rw [fderiv_fun_sum hh, ContinuousLinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change D i (fun y => q f * f.w ε y) x = _
  rw [constD _ _ ((weight_smooth f ε).differentiable (by decide) x), weightD]
  ring

lemma ZD (i : Fin 2) (B : Finset (Face Γ)) (ε : ℝ) (x : Plane) :
    D i (Z ε B) x = -ε⁻¹ * avg ε B (fun f => f.n (e i)) x := by
  have hid : Z ε B = avg ε B (fun _ => 1) := by
    ext y
    simp [Z, avg]
  rw [hid, avgD]
  simp only [one_mul]

lemma softD (i : Fin 2) (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    D i (soft ε B) x * Z ε B x = avg ε B (fun f => f.n (e i)) x := by
  have hZ := Z_pos hB ε x
  have hd := (Z_smooth B ε).differentiable (by decide) x
  have hl : DifferentiableAt ℝ (Real.log ∘ Z ε B) x :=
    (Real.hasDerivAt_log hZ.ne').differentiableAt.comp x hd
  change D i (fun y => ε * (Real.log B.card - (Real.log ∘ Z ε B) y)) x * _ = _
  rw [constD _ _ (hl.const_sub _), subD, D_comp (Real.hasDerivAt_log hZ.ne') hd, ZD]
  field_simp
  <;> ring

lemma softDD (i : Fin 2) (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    ε * D i (D i (soft ε B)) x * Z ε B x =
      D i (soft ε B) x ^ 2 * Z ε B x - avg ε B (fun f => f.n (e i) ^ 2) x := by
  have hfunc : (fun y => D i (soft ε B) y * Z ε B y) =
      avg ε B (fun f => f.n (e i)) := funext (softD i hB he)
  have hg := congrArg (fun v => D i v x) hfunc
  have hd := (regD (soft_smooth hB ε) i).differentiable (by decide) x
  have hz := (Z_smooth B ε).differentiable (by decide) x
  change D i (fun y => D i (soft ε B) y * Z ε B y) x =
    D i (avg ε B (fun f => f.n (e i))) x at hg
  rw [mulD i hd hz, avgD, ZD, ← softD i hB he] at hg
  simp only [← sq] at hg
  field_simp at hg
  linarith only [hg]

lemma avg_variance (i : Fin 2) (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    D i (soft ε B) x ^ 2 * Z ε B x ≤ avg ε B (fun f => f.n (e i) ^ 2) x := by
  let a := D i (soft ε B) x
  have hp : 0 ≤ ∑ f ∈ B, (f.n (e i) - a) ^ 2 * f.w ε x :=
    Finset.sum_nonneg (fun f _ => mul_nonneg (sq_nonneg _) (weight_pos _ _ _).le)
  have hid : (∑ f ∈ B, (f.n (e i) - a) ^ 2 * f.w ε x) =
      avg ε B (fun f => f.n (e i) ^ 2) x - 2 * a * avg ε B (fun f => f.n (e i)) x +
        a ^ 2 * Z ε B x := by
    unfold avg Z
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [hid, ← softD i hB he] at hp
  unfold a at hp
  linarith only [hp]

lemma softDD_nonpos (i : Fin 2) (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    D i (D i (soft ε B)) x ≤ 0 := by
  have hd := softDD i hB he x
  have ha := avg_variance i hB he x
  by_contra! hg
  have hp := mul_pos (mul_pos he hg) (Z_pos hB ε x)
  linarith only [hd, ha, hp]

lemma soft_lap_nonpos (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    lap (soft ε B) x ≤ 0 :=
  add_nonpos (softDD_nonpos 0 hB he x) (softDD_nonpos 1 hB he x)

/-- The smoothed eikonal identity is exact. -/
lemma soft_lap (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    bil (soft ε B) (soft ε B) x = 1 + ε * lap (soft ε B) x := by
  have hu : avg ε B (fun f => f.n (e 0) ^ 2) x +
      avg ε B (fun f => f.n (e 1) ^ 2) x = Z ε B x := by
    unfold avg Z
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    rw [← add_mul, f.unit, one_mul]
  apply mul_right_cancel₀ (Z_pos hB ε x).ne'
  unfold bil lap
  linarith only [hu, softDD 0 hB he x, softDD 1 hB he x]

lemma soft_norm (hB : B.Nonempty) (he : 0 < ε) (x : Plane) :
    bil (soft ε B) (soft ε B) x ≤ 1 := by
  rw [soft_lap hB he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos he.le (soft_lap_nonpos hB he x))

end
end PlanarPolya.Moment

/-! Two truncated polynomials used as test functions. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {c δ z : ℝ}

def q (c z : ℝ) := max (c-z) 0

lemma q_pos (c z : ℝ) : 0 ≤ q c z := le_max_right _ _

lemma q_le (hc : 0 < c) (hz : 0 ≤ z) : q c z ≤ c :=
  max_le (sub_le_self _ hz) hc.le

lemma q_left (h : z ≤ c) : q c z = c-z := max_eq_left (sub_nonneg.mpr h)

lemma q_right (h : c ≤ z) : q c z = 0 := max_eq_right (sub_nonpos.mpr h)

lemma q_cont (c : ℝ) : Continuous (q c) := (continuous_const.sub continuous_id).max continuous_const

def web (c z : ℝ) := (c^2 - q c z ^ 2) / 2

def ww (c δ z : ℝ) := -(q c z ^ 3) / 3 - δ * c^2

def coeff (c δ : ℝ) := c^3 / 3 + δ * c^2

lemma web_bound (hc : 0 < c) (hz : 0 ≤ z) : web c z ≤ c * z := by
  rcases le_total z c with h | h
  · unfold web
    rw [q_left h]
    nlinarith [sq_nonneg z]
  · unfold web
    rw [q_right h]
    nlinarith

lemma ww_le (hc : 0 < c) (hd : 0 < δ) (hz : 0 ≤ z) :
    0 ≤ -(ww c δ z) ∧ -(ww c δ z) ≤ coeff c δ := by
  have hp := q_pos c z
  have hq := pow_le_pow_left₀ hp (q_le hc hz) 3
  unfold ww coeff
  constructor
  · linarith [mul_nonneg hd.le (sq_nonneg c), pow_nonneg hp 3]
  · linarith

lemma ww_corr {ε : ℝ} (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ δ) (hz : 0 ≤ z) :
    ww c δ z + ε * q c z ^ 2 ≤ 0 := by
  have hp := q_pos c z
  have hq := pow_le_pow_left₀ hp (q_le hc hz) 2
  have hm := mul_le_mul he' hq (sq_nonneg _) (he.le.trans he')
  unfold ww
  linarith [pow_nonneg hp 3]

lemma clip_deriv {F : ℝ → ℝ} {F' : ℝ → ℝ} (hF : ∀ t, HasDerivAt F (F' t) t)
    (h0 : F' 0 = 0) (c z : ℝ) : HasDerivAt (fun t => F (q c t)) (- F' (q c z)) z := by
  have hl (t : ℝ) (ht : t ≤ c) :
      HasDerivAt (fun s => F (c-s)) (- F' (q c t)) t := by
    rw [q_left ht]
    simpa only [mul_neg, mul_one] using! (hF (c-t)).comp t ((hasDerivAt_id' t).const_sub c)
  have hr (t : ℝ) (ht : c ≤ t) :
      HasDerivAt (fun _ : ℝ => F 0) (- F' (q c t)) t := by
    rw [q_right ht, h0, neg_zero]
    exact hasDerivAt_const _ _
  rcases lt_trichotomy z c with h | rfl | h
  · apply (hl z h.le).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    exact congrArg F (q_left (le_of_lt ht))
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := z)]
    apply HasDerivWithinAt.union
    · exact (hl z le_rfl).hasDerivWithinAt.congr
        (fun _ ht => congrArg F (q_left ht)) (congrArg F (q_left le_rfl))
    · exact (hr z le_rfl).hasDerivWithinAt.congr
        (fun _ ht => congrArg F (q_right ht)) (congrArg F (q_right le_rfl))
  · apply (hr z h.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    exact congrArg F (q_right (le_of_lt ht))

lemma web_deriv (c z : ℝ) : HasDerivAt (web c) (q c z) z := by
  have hF (t : ℝ) : HasDerivAt (fun x => (c^2 - x^2) / 2) (-t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_sub (c^2)).div_const (2 : ℝ) using 1
    all_goals first | rfl | (norm_num <;> ring)
  simpa only [neg_neg] using! clip_deriv hF (neg_zero (G := ℝ)) c z

lemma ww_deriv (c δ z : ℝ) : HasDerivAt (ww c δ) (q c z ^ 2) z := by
  have hF (t : ℝ) : HasDerivAt (fun x => -(x^3) / 3 - δ * c^2) (-(t^2)) t := by
    convert ((((hasDerivAt_id' t).pow 3).neg.div_const (3 : ℝ)).sub_const (δ*c^2)) using 1
    all_goals first | rfl | (norm_num <;> ring)
  simpa only [neg_neg] using! clip_deriv hF (by norm_num) c z

lemma web_cd (c : ℝ) : ContDiff ℝ 1 (web c) := by
  rw [contDiff_one_iff_deriv]
  have he : deriv (web c) = q c := funext fun x => (web_deriv c x).deriv
  exact ⟨fun x => (web_deriv c x).differentiableAt, he.symm ▸ q_cont c⟩

lemma ww_cd (c δ : ℝ) : ContDiff ℝ 1 (ww c δ) := by
  rw [contDiff_one_iff_deriv]
  have he : deriv (ww c δ) = (fun x => q c x ^ 2) := funext fun x => (ww_deriv c δ x).deriv
  exact ⟨fun x => (ww_deriv c δ x).differentiableAt, he.symm ▸ (q_cont c).pow 2⟩

end
end PlanarPolya.Moment

/-! Smooth approximations to a level strip with sharp derivative bound. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {t r δ z : ℝ}

structure Strip (t r δ : ℝ) (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ z, 0 ≤ φ z
  small : ∀ z, φ z ≤ 1 / (r - t)
  left : ∀ z ≤ t, φ z = 0
  right : ∀ z, r ≤ z → φ z = 0
  plateau : ∀ z, r ≤ z → 1 - δ ≤ PlanarPolya.prim φ z

lemma make_strip (ht : 0 < t) (hr : t < r) (hd : 0 < δ) (hs : δ < 1) :
    ∃ φ, Strip t r δ φ := by
  let a := δ * (r-t) / 2
  have hrt := sub_pos.mpr hr
  have ha : 0 < a := by unfold a; positivity
  have hs' : t + a ≤ r - a := by
    unfold a
    nlinarith
  let g : ℝ → ℝ := fun z => Real.smoothTransition ((z-t)/a)
  let h : ℝ → ℝ := fun z => Real.smoothTransition ((r-z)/a)
  let φ : ℝ → ℝ := fun z => g z * h z / (r-t)
  have hg : ContDiff ℝ ∞ g := Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ => (z-t)/a))
  have hh : ContDiff ℝ ∞ h := Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ => (r-z)/a))
  have hp : ContDiff ℝ ∞ φ := (hg.mul hh).div_const _
  have hn (z) : 0 ≤ φ z := div_nonneg
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)) hrt.le
  refine ⟨φ, hp, hn, ?_, ?_, ?_, ?_⟩
  · intro z
    refine div_le_div_of_nonneg_right ?_ hrt.le
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  · intro z hz
    have hz0 : g z = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) ha.le)
    simp only [φ, hz0, zero_mul, zero_div]
  · intro z hz
    have hz0 : h z = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) ha.le)
    simp only [φ, hz0, mul_zero, zero_div]
  intro z hz
  calc
    1 - δ = ∫ _ in t+a..r-a, 1/(r-t) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      unfold a
      field_simp
      <;> ring
    _ = ∫ x in t+a..r-a, φ x := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs']
      intro x hx
      have hg1 : g x = 1 := Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ ha).mpr (by linarith [hx.1]))
      have hh1 : h x = 1 := Real.smoothTransition.one_of_one_le
        ((le_div_iff₀ ha).mpr (by linarith [hx.2]))
      simp only [φ, hg1, hh1, one_mul]
    _ ≤ PlanarPolya.prim φ z :=
      intervalIntegral.integral_mono_interval (by linarith : 0 ≤ t+a) hs' (by linarith)
        (Eventually.of_forall hn) (hp.continuous.intervalIntegrable _ _)

variable {φ : ℝ → ℝ}
lemma Strip.prim_zero (hs : Strip t r δ φ) (ht : 0 < t) :
    ∀ z ≤ t, PlanarPolya.prim φ z = 0 := prim_vanish ht hs.left

lemma Strip.prim_pos (hs : Strip t r δ φ) (hz : 0 ≤ z) : 0 ≤ PlanarPolya.prim φ z :=
  intervalIntegral.integral_nonneg hz (fun x _ => hs.nonneg x)

lemma Strip.prim_le (hs : Strip t r δ φ) (ht : 0 < t) (hr : t < r) (z : ℝ) :
    PlanarPolya.prim φ z ≤ 1 := by
  have hi := hs.smooth.continuous
  have hr0 : PlanarPolya.prim φ r ≤ 1 := by
    calc
      _ = (∫ x in t..r, φ x) := by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hi.intervalIntegrable 0 t) (hi.intervalIntegrable t r) (μ := volume)
        change PlanarPolya.prim φ t + _ = PlanarPolya.prim φ r at h
        rw [hs.prim_zero ht t le_rfl, zero_add] at h
        exact h.symm
      _ ≤ ∫ _ in t..r, 1/(r-t) := intervalIntegral.integral_mono_on hr.le
        (hi.intervalIntegrable _ _) (intervalIntegrable_const) (fun x _ => hs.small x)
      _ = 1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one_div, div_self (sub_pos.mpr hr).ne']
  rcases le_total z t with h | h
  · rw [hs.prim_zero ht _ h]
    exact zero_le_one
  rcases le_total z r with h' | h'
  · exact (intervalIntegral.integral_mono_interval le_rfl (ht.le.trans h) h'
      (Eventually.of_forall hs.nonneg) (hi.intervalIntegrable _ _)).trans hr0
  have hzero : (∫ x in r..z, φ x) = 0 := by
    calc
      _ = ∫ _ in r..z, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le h']
        exact fun x hx => hs.right x hx.1
      _ = 0 := by simp
  unfold PlanarPolya.prim
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable 0 r)
    (hi.intervalIntegrable _ z), hzero, add_zero]
  exact hr0

end
end PlanarPolya.Moment

/-! Young inequalities and pointwise calibration. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {c M δ ε z : ℝ} {U d : Plane → ℝ} {x : Plane}

def penalty (c δ : ℝ) := 2*c*δ + coeff c δ / c

lemma penalty_small (hc : 0 < c) (hd : δ < c / 5) : 0 ≤ c ^ 2 - penalty c δ := by
  unfold penalty coeff
  field_simp
  nlinarith [mul_pos hc (sub_pos.mpr hd)]

lemma young (M a : ℝ) (h : bil d d x ≤ 1) :
    2 * M * a * bil d U x ≤ M^2 * bil U U x + a^2 := by
  have ha := mul_le_mul_of_nonneg_left h (sq_nonneg a)
  unfold bil at *
  linarith only [ha, sq_nonneg (M * D 0 U x - a * D 0 d x),
    sq_nonneg (M * D 1 U x - a * D 1 d x)]

lemma young_outer (hc : 0 < c) (hm : 0 < M) (hd : 0 < δ)
    (hz : 0 ≤ z) (hzd : z ≤ δ) (hn : bil d d x ≤ 1) :
    0 ≤ M * (penalty c δ - 2*web c z) * bil U U x +
      coeff c δ * c / M + 2 * ww c δ z * bil d U x := by
  have hu : 0 ≤ bil U U x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hw := ww_le hc hd hz
  have hw' := (web_bound hc hz).trans (mul_le_mul_of_nonneg_left hzd hc.le)
  have hy := mul_le_mul_of_nonneg_left (young (U := U) M c hn) hw.1
  have hY := hy.trans (mul_le_mul_of_nonneg_right hw.2
      (show 0 ≤ M^2 * bil U U x + c^2 from by positivity))
  have hx : 0 ≤ M * (coeff c δ / c) * bil U U x +
      coeff c δ * c / M + 2 * ww c δ z * bil d U x := by
    field_simp
    linarith only [hY]
  have h₀ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' hm.le) hu
  unfold penalty
  linarith only [hx, h₀]

lemma young_inner (hc : 0 < c) (he : 0 < ε) (hes : ε ≤ δ)
    (hz : 0 ≤ z) (hl : lap d x ≤ 0) (hid : bil d d x = 1 + ε * lap d x)
    (hn : bil d d x ≤ 1) (M : ℝ) :
    0 ≤ M^2 * bil U U x - 2*M*q c z*bil d U x - q c z^2 +
      2 * (ww c δ z * lap d x + q c z^2 * bil d d x) := by
  have hy := young (U := U) M (q c z) hn
  have hq := mul_nonneg_of_nonpos_of_nonpos (ww_corr hc he hes hz) hl
  rw [hid]
  linarith only [hy, hq]

lemma calibration {p b w : ℝ} (hc : 0 < c) (hm : 0 < M) (he : 0 < ε) (hes : ε ≤ δ)
    (hl : lap d x ≤ 0) (hid : bil d d x = 1 + ε * lap d x) (hn : bil d d x ≤ 1)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (hz : p ≠ 0 → 0 ≤ z) (hz' : b ≠ 0 → z ∈ Icc 0 δ) :
    (c^2 - penalty c δ) * p - M * w - (coeff c δ * c / M) * b ≤
      p * (2 * web c z - penalty c δ) - M * w -
      M * (p * (2 * q c z * bil d U x) +
          (2 * web c z - penalty c δ) * (b * bil U U x) - M * (p * bil U U x)) +
      2 * (p * ww c δ z * lap d x +
        (p * (q c z^2 * bil d d x) + ww c δ z * (b * bil d U x))) := by
  have h₁ : 0 ≤ p * (M^2 * bil U U x - 2*M*q c z*bil d U x - q c z^2 +
      2 * (ww c δ z * lap d x + q c z^2 * bil d d x)) := by
    rcases eq_or_ne p 0 with rfl | hp'
    · simp
    exact mul_nonneg hp (young_inner hc he hes (hz hp') hl hid hn M)
  have h₂ : 0 ≤ b * (M * (penalty c δ - 2*web c z) * bil U U x +
      coeff c δ * c / M + 2 * ww c δ z * bil d U x) := by
    rcases eq_or_ne b 0 with rfl | hb'
    · simp
    exact mul_nonneg hb (young_outer hc hm (he.trans_le hes) (hz' hb').1 (hz' hb').2 hn)
  unfold web at *
  linarith only [h₁, h₂]

end
end PlanarPolya.Moment

/-! Compactly supported tests and gradients of the calibration. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {Ω : Set Plane} {u v w d U : Plane → ℝ} {x : Plane}

structure Test (Ω : Set Plane) (u : Plane → ℝ) : Prop where
  cd : ContDiff ℝ 1 u
  hc : HasCompactSupport u
  hs : tsupport u ⊆ Ω

lemma Test.mul (hu : Test Ω u) (hv : ContDiff ℝ 1 v) : Test Ω (fun x => u x * v x) :=
  ⟨hu.cd.mul hv, hu.hc.mul_right, tsupport_mul_subset_left.trans hu.hs⟩

lemma Test.scale (hu : Test Ω u) (a : ℝ) : Test Ω (fun x => a * u x) :=
  ⟨contDiff_const.mul hu.cd, hu.hc.mul_left, tsupport_mul_subset_right.trans hu.hs⟩

lemma Test.sub (hu : Test Ω u) (hv : Test Ω v) : Test Ω (fun x => u x - v x) :=
  ⟨hu.cd.sub hv.cd, hu.hc.sub hv.hc, (tsupport_sub u v).trans (union_subset hu.hs hv.hs)⟩

lemma Test.bilIntegrable (hu : Test Ω u) (ho : IsOpen Ω) (hv : ContDiffOn ℝ 1 v Ω) :
    Integrable (bil u v) (volume.restrict Ω) := by
  have h (i : Fin 2) :=
    (mul_integrable ho (d_cont hu.cd i) (hu.hc.fderiv_apply ℝ _) (d_supp hu.hs i)
      (d_on ho hv i)).integrableOn (s := Ω)
  exact (h 0).add (h 1)

lemma Test.pair (hu : Test Ω u) (ho : IsOpen Ω) (hv : ContDiffOn ℝ 2 v Ω) :
    Integrable (fun x => u x * lap v x) (volume.restrict Ω) :=
  (mul_integrable ho hu.cd.continuous hu.hc hu.hs
    ((d_on ho (d_one ho hv 0) 0).add (d_on ho (d_one ho hv 1) 1))).integrableOn

lemma region_int (hΩ : IsConvexDomain Ω) (hv : Continuous v) :
    Integrable v (volume.restrict Ω) :=
  (hv.continuousOn.integrableOn_compact hΩ.2.2.1.isCompact_closure).mono_set subset_closure

lemma bil_symm (u v : Plane → ℝ) (x : Plane) : bil u v x = bil v u x := by
  unfold bil
  ring

lemma bil_chain {f : ℝ → ℝ} {k : ℝ} (w : Plane → ℝ)
    (hf : HasDerivAt f k (u x)) (hu : DifferentiableAt ℝ u x) :
    bil (f ∘ u) w x = k * bil u w x := by
  unfold bil
  rw [D_comp hf hu, D_comp hf hu]
  ring

lemma bil_mul (w : Plane → ℝ) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    bil (fun y => u y * v y) w x = u x * bil v w x + v x * bil u w x := by
  unfold bil
  rw [mulD _ hu hv, mulD _ hu hv]
  ring

lemma bil_const (w : Plane → ℝ) (a : ℝ) (hu : DifferentiableAt ℝ u x) :
    bil (fun y => a * u y) w x = a * bil u w x := by
  unfold bil
  rw [constD _ _ hu, constD _ _ hu]
  ring

lemma bil_sub (w : Plane → ℝ) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    bil (fun y => u y - v y) w x = bil u w x - bil v w x := by
  unfold bil D
  rw [fderiv_fun_sub hu hv]
  simp only [ContinuousLinearMap.sub_apply]
  ring

variable {φ : ℝ → ℝ} {M t r c δ ε : ℝ}

def calF (c δ z : ℝ) := 2 * web c z - penalty c δ

lemma calF_cd (c δ : ℝ) : ContDiff ℝ 1 (calF c δ) :=
  (contDiff_const.mul (web_cd c)).sub contDiff_const

lemma calF_deriv (c δ z : ℝ) : HasDerivAt (calF c δ) (2 * q c z) z :=
  ((web_deriv c z).const_mul 2).sub_const _

def calX (c δ M : ℝ) (U d : Plane → ℝ) (φ : ℝ → ℝ) (x : Plane) :=
  (PlanarPolya.prim φ ∘ U) x * (calF c δ ∘ d) x -
    M * (PlanarPolya.prim (PlanarPolya.prim φ) ∘ U) x

def calY (c δ : ℝ) (U d : Plane → ℝ) (φ : ℝ → ℝ) (x : Plane) :=
  (PlanarPolya.prim φ ∘ U) x * (ww c δ ∘ d) x

lemma Strip.tests (hs : Strip t r δ φ) (hU : UnitTorsion Ω M U)
    (ht : 0 < t) (hd : ContDiff ℝ ∞ d) (c : ℝ) :
    Test Ω (calX c δ M U d φ) ∧ Test Ω (calY c δ U d φ) := by
  obtain ⟨ha, hb, hc⟩ := hU.test hs.smooth ht hs.left
  obtain ⟨ha', hb', hc'⟩ := hU.test (prim_smooth hs.smooth) ht (hs.prim_zero ht)
  have hp : Test Ω (PlanarPolya.prim φ ∘ U) := ⟨ha.of_le (by decide), hb, hc⟩
  have hp' : Test Ω (PlanarPolya.prim (PlanarPolya.prim φ) ∘ U) :=
    ⟨ha'.of_le (by decide), hb', hc'⟩
  have hd' : ContDiff ℝ 1 d := hd.of_le (by decide)
  exact ⟨(hp.mul ((calF_cd c δ).comp hd')).sub (hp'.scale M),
    hp.mul ((ww_cd c δ).comp hd')⟩

lemma calX_bil (hφ : Continuous φ) (hu : DifferentiableAt ℝ U x)
    (hd : DifferentiableAt ℝ d x) (c δ M : ℝ) :
    bil (calX c δ M U d φ) U x =
      PlanarPolya.prim φ (U x) * (2 * q c (d x) * bil d U x) +
      calF c δ (d x) * (φ (U x) * bil U U x) -
      M * (PlanarPolya.prim φ (U x) * bil U U x) := by
  have hφ' : Continuous (PlanarPolya.prim φ) :=
    Differentiable.continuous (𝕜 := ℝ) (fun t => (PlanarPolya.prim_deriv hφ t).differentiableAt)
  have hp := PlanarPolya.prim_deriv hφ (U x)
  have hp' := PlanarPolya.prim_deriv hφ' (U x)
  have hpU := hp.differentiableAt.comp x hu
  have hpU' := hp'.differentiableAt.comp x hu
  have hf := calF_deriv c δ (d x)
  have hfd := hf.differentiableAt.comp x hd
  unfold calX
  have hfg : DifferentiableAt ℝ
      (fun y => (PlanarPolya.prim φ ∘ U) y * (calF c δ ∘ d) y) x := hpU.mul hfd
  rw [bil_sub _ hfg (hpU'.const_mul M), bil_mul _ hpU hfd, bil_const _ _ hpU',
    bil_chain _ hp hu, bil_chain _ hf hd, bil_chain _ hp' hu]
  rfl

lemma calY_bil (hφ : Continuous φ) (hu : DifferentiableAt ℝ U x)
    (hd : DifferentiableAt ℝ d x) (c δ : ℝ) :
    bil (calY c δ U d φ) d x =
      PlanarPolya.prim φ (U x) * (q c (d x)^2 * bil d d x) +
      ww c δ (d x) * (φ (U x) * bil d U x) := by
  have hp := PlanarPolya.prim_deriv hφ (U x)
  have hpU := hp.differentiableAt.comp x hu
  have hf := ww_deriv c δ (d x)
  have hfd := hf.differentiableAt.comp x hd
  unfold calY
  rw [bil_mul _ hpU hfd, bil_chain _ hp hu, bil_chain _ hf hd, bil_symm U d]
  rfl

end
end PlanarPolya.Moment

/-! The integrated calibration estimate. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {Ω : Set Plane} {u v d U : Plane → ℝ} {x : Plane}
    {φ : ℝ → ℝ} {M t r c δ ε : ℝ}

lemma compare_tests (hu : Test Ω u) (hv : Test Ω v)
    (hU : UnitTorsion Ω M U) (hd : ContDiff ℝ ∞ d)
    {f : Plane → ℝ} (hi : Integrable f (volume.restrict Ω))
    (hf : ∀ x ∈ Ω, f x ≤ u x - M * bil u U x + 2 * (v x * lap d x + bil v d x)) :
    (∫ x in Ω, f x) ≤ 0 := by
  have ho := hU.region.1
  have h₁ := region_int hU.region hu.cd.continuous
  have h₂ := (hu.bilIntegrable ho (hU.smooth.of_le (by decide))).const_mul M
  have h₃ := hv.pair ho (hd.contDiffOn.of_le (by decide))
  have h₄ := hv.bilIntegrable ho (hd.contDiffOn.of_le (by decide))
  have h := setIntegral_mono_on hi ((h₁.sub h₂).add ((h₃.add h₄).const_mul 2)) ho.measurableSet hf
  change (∫ x in Ω, f x) ≤ ∫ x in Ω,
    (u x - M * bil u U x) + 2 * (v x * lap d x + bil v d x) at h
  have h₁₂ : Integrable (fun x => u x - M * bil u U x) (volume.restrict Ω) := h₁.sub h₂
  have h₃₄ : Integrable (fun x => 2 * (v x * lap d x + bil v d x))
      (volume.restrict Ω) := (h₃.add h₄).const_mul 2
  rw [integral_add h₁₂ h₃₄, integral_sub h₁ h₂, integral_const_mul, integral_const_mul,
      integral_add h₃ h₄, hU.weak hu.cd hu.hc hu.hs,
      ibp_sum ho hv.cd hv.hc hv.hs (hd.contDiffOn.of_le (by decide))] at h
  simpa using h

lemma Strip.cal_at (hs : Strip t r δ φ) (hU : UnitTorsion Ω M U)
    (hx : x ∈ Ω) (ht : 0 < t) (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ δ)
    (hd : ContDiff ℝ ∞ d) (hl : lap d x ≤ 0) (hid : bil d d x = 1 + ε * lap d x)
    (hn : bil d d x ≤ 1) (hpos : t < U x → 0 ≤ d x) (hup : U x ≤ r → d x ≤ δ) :
    (c^2 - penalty c δ) * PlanarPolya.prim φ (U x) -
        M * PlanarPolya.prim (PlanarPolya.prim φ) (U x) - (coeff c δ * c / M) * φ (U x) ≤
      calX c δ M U d φ x - M * bil (calX c δ M U d φ) U x +
      2 * (calY c δ U d φ x * lap d x + bil (calY c δ U d φ) d x) := by
  have hp := hs.smooth.continuous
  have hu := hU.diff hx
  have hd' := hd.differentiable (by decide) x
  rw [calX_bil hp hu hd', calY_bil hp hu hd']
  exact calibration hc hU.mpos he he' hl hid hn (hs.prim_pos (hU.pos _ hx).le)
    (hs.nonneg (U x)) (fun hz => hpos (lt_of_not_ge (fun h => hz (hs.prim_zero ht _ h))))
    (fun hz => ⟨hpos (lt_of_not_ge (fun h => hz (hs.left _ h))),
      hup (le_of_not_ge (fun h => hz (hs.right _ h)))⟩)

lemma Strip.cal_integral (hs : Strip t r δ φ) (hU : UnitTorsion Ω M U)
    (ht : 0 < t) (hc : 0 < c) (he : 0 < ε) (he' : ε ≤ δ)
    (hd : ContDiff ℝ ∞ d) (hl : ∀ x, lap d x ≤ 0)
    (hid : ∀ x, bil d d x = 1 + ε * lap d x)
    (hn : ∀ x, bil d d x ≤ 1) (hpos : ∀ x ∈ Ω, t < U x → 0 ≤ d x)
    (hup : ∀ x ∈ Ω, U x ≤ r → d x ≤ δ) :
    (c^2 - penalty c δ) * (∫ x in Ω, PlanarPolya.prim φ (U x)) ≤
      M * (∫ x in Ω, PlanarPolya.prim (PlanarPolya.prim φ) (U x)) +
      (coeff c δ * c / M) * (∫ x in Ω, φ (U x)) := by
  obtain ⟨hu, hv⟩ := hs.tests hU ht hd c
  have hφ := hs.smooth.continuous
  have hp := (prim_smooth hs.smooth).continuous
  have hp' := (prim_smooth (prim_smooth hs.smooth)).continuous
  have h₁ : Integrable (fun x => (c^2 - penalty c δ) * PlanarPolya.prim φ (U x))
      (volume.restrict Ω) := (region_int hU.region (hp.comp hU.cont)).const_mul _
  have h₂ : Integrable (fun x => M * PlanarPolya.prim (PlanarPolya.prim φ) (U x))
      (volume.restrict Ω) := (region_int hU.region (hp'.comp hU.cont)).const_mul _
  have h₃ : Integrable (fun x => (coeff c δ * c / M) * φ (U x)) (volume.restrict Ω) :=
    (region_int hU.region (hφ.comp hU.cont)).const_mul _
  have h₁₂ : Integrable (fun x => (c^2 - penalty c δ) * PlanarPolya.prim φ (U x) -
      M * PlanarPolya.prim (PlanarPolya.prim φ) (U x)) (volume.restrict Ω) := h₁.sub h₂
  have hi : Integrable (fun x => (c^2 - penalty c δ) * PlanarPolya.prim φ (U x) -
      M * PlanarPolya.prim (PlanarPolya.prim φ) (U x) - (coeff c δ * c / M) * φ (U x))
      (volume.restrict Ω) := h₁₂.sub h₃
  have h := compare_tests hu hv hU hd hi (fun x hx =>
    hs.cal_at hU hx ht hc he he' hd (hl x) (hid x) (hn x) (hpos x hx) (hup x hx))
  rw [integral_sub h₁₂ h₃, integral_sub h₁ h₂,
      integral_const_mul, integral_const_mul, integral_const_mul] at h
  linarith only [h]

end
end PlanarPolya.Moment

/-! Area estimates for a strip in the torsion variable. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {Ω : Set Plane} {U : Plane → ℝ}
    {φ S : ℝ → ℝ} {M A t r c δ b : ℝ}

lemma Strip.plateau_area (hs : Strip t r δ φ) (hU : UnitTorsion Ω M U)
    (hr : (volume {x ∈ Ω | r < U x}).toReal = A * S r) :
    A * S r * (1 - δ) ≤ ∫ x in Ω, PlanarPolya.prim φ (U x) := by
  have hR : MeasurableSet {x | r < U x} := measurableSet_lt measurable_const hU.cont.measurable
  have hi := region_int hU.region ((prim_smooth hs.smooth).continuous.comp hU.cont)
  have hj := (region_int hU.region (continuous_const (y := 1 - δ))).indicator hR
  calc
    _ = ∫ x in Ω, {y | r < U y}.indicator (fun _ => 1 - δ) x := by
      rw [setIntegral_indicator hR, setIntegral_const, smul_eq_mul, ← hr]
      rfl
    _ ≤ _ := by
      refine setIntegral_mono_on hj hi hU.region.1.measurableSet ?_
      intro x hx
      by_cases hx' : r < U x
      · rw [indicator_of_mem (show x ∈ {y | r < U y} from hx')]
        exact hs.plateau _ hx'.le
      · rw [indicator_of_notMem (show x ∉ {y | r < U y} from hx')]
        exact hs.prim_pos (hU.pos _ hx).le

lemma Strip.strip_area (hs : Strip t r δ φ) (hU : UnitTorsion Ω M U)
    (hA : 0 < A) (htr : t < r)
    (ht : (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    (hr : (volume {x ∈ Ω | r < U x}).toReal = A * S r)
    (hb : S t - S r ≤ b * (r - t)) :
    (∫ x in Ω, φ (U x)) ≤ A * b := by
  let T := {x | t < U x}
  let R := {x | r < U x}
  have hT : MeasurableSet T := measurableSet_lt measurable_const hU.cont.measurable
  have hR : MeasurableSet R := measurableSet_lt measurable_const hU.cont.measurable
  let f := fun _ : Plane => 1 / (r - t)
  have hf : Integrable f (volume.restrict Ω) := region_int hU.region continuous_const
  have hi := region_int hU.region (hs.smooth.continuous.comp hU.cont)
  have hj : Integrable (fun x => T.indicator f x - R.indicator f x) (volume.restrict Ω) :=
    (hf.indicator hT).sub (hf.indicator hR)
  calc
    _ ≤ ∫ x in Ω, T.indicator f x - R.indicator f x := by
      refine setIntegral_mono_on hi hj hU.region.1.measurableSet ?_
      intro x _
      by_cases hx : r < U x
      · rw [indicator_of_mem (show x ∈ R from hx),
          indicator_of_mem (show x ∈ T from htr.trans hx), sub_self]
        exact (hs.right _ hx.le).le
      rw [indicator_of_notMem (show x ∉ R from hx), sub_zero]
      by_cases hx' : t < U x
      · rw [indicator_of_mem (show x ∈ T from hx')]
        exact hs.small _
      rw [indicator_of_notMem (show x ∉ T from hx')]
      exact (hs.left _ (le_of_not_gt hx')).le
    _ = A * (S t - S r) / (r-t) := by
      rw [integral_sub (hf.indicator hT) (hf.indicator hR), setIntegral_indicator hT,
          setIntegral_indicator hR]
      unfold f
      rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
      change (volume {x ∈ Ω | t < U x}).toReal * _ -
          (volume {x ∈ Ω | r < U x}).toReal * _ = _
      rw [ht, hr]
      ring
    _ ≤ A * b := by
      rw [div_le_iff₀ (sub_pos.mpr htr), mul_assoc]
      exact mul_le_mul_of_nonneg_left hb hA.le

lemma Strip.layer_le (hs : Strip t r δ φ) (hU : UnitTorsion Ω M U)
    (hA : 0 < A) (htr : t < r) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    (hc : ContinuousOn S (Icc 0 1)) :
    (∫ x in Ω, PlanarPolya.prim (PlanarPolya.prim φ) (U x)) ≤ A * tail S t := by
  have hpos (z) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ S z := by
    apply nonneg_of_mul_nonneg_right _ hA
    rw [← hS _ hz]
    exact ENNReal.toReal_nonneg
  have hp := (prim_smooth hs.smooth).continuous
  have hct : ContinuousOn (fun z => S z * PlanarPolya.prim φ z) (Icc 0 1) :=
    hc.mul hp.continuousOn
  have hi := (hct.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hj := (hct.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2.le
  have hk := (hc.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2.le
  have h₀ : (∫ z in (0 : ℝ)..t, S z * PlanarPolya.prim φ z) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le ht.1.le]
        intro z hz
        simp only [hs.prim_zero ht.1 _ hz.2, mul_zero]
      _ = 0 := by simp
  have hz := layer_cake (S := S) (A := A) hU.region.1.measurableSet
    hU.region.2.2.1.measure_lt_top hU.cont.measurable
    (fun x hx => ⟨(hU.pos _ hx).le, hU.le _ hx⟩)
    (fun z h => hS _ (Ioo_subset_Icc_self h)) hp.continuousOn
  change (∫ x in Ω, PlanarPolya.prim (PlanarPolya.prim φ) (U x)) = _ at hz
  rw [hz, ← intervalIntegral.integral_add_adjacent_intervals hi hj, h₀, zero_add]
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply intervalIntegral.integral_mono_on ht.2.le hj hk
  intro z hz
  exact mul_le_of_le_one_right (hpos _ ⟨ht.1.le.trans hz.1, hz.2⟩) (hs.prim_le ht.1 htr z)

end
end PlanarPolya.Moment

/-! A level strip and an approximate distance adapted to it. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {Ω : Set Plane} {U d : Plane → ℝ}
    {S : ℝ → ℝ} {M A t r δ b : ℝ}

lemma exterior_gap (hU : UnitTorsion Ω M U) (hd : Continuous d)
    (he : ∀ x ∈ closure Ω ∩ {y | U y ≤ t}, d x < δ) :
    ∀ᶠ r in 𝓝[>] t, ∀ x ∈ Ω, U x ≤ r → d x ≤ δ := by
  let K := closure Ω ∩ {x | δ ≤ d x}
  have hk : IsCompact K :=
    hU.region.2.2.1.isCompact_closure.inter_right (isClosed_le continuous_const hd)
  by_cases h : K.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hk.exists_isMinOn h hU.cont.continuousOn
    have hty : t < U y := lt_of_not_ge (fun hy' => (he _ ⟨hy.1, hy'⟩).not_ge hy.2)
    filter_upwards [Ioo_mem_nhdsGT hty] with r hr
    intro x hx hu
    exact le_of_not_ge (fun hf =>
      hr.2.not_ge ((show U y ≤ U x from hmin ⟨subset_closure hx, hf⟩).trans hu))
  exact Eventually.of_forall (fun _ _ hx _ => le_of_not_ge (fun hf =>
    h ⟨_, subset_closure hx, hf⟩))

lemma choose_distance (hU : UnitTorsion Ω M U)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hcv : Convex ℝ {x ∈ Ω | t < U x})
    (hne : {x ∈ Ω | t < U x}.Nonempty) (hδ : 0 < δ) :
    ∃ (d : Plane → ℝ) (ε : ℝ), 0 < ε ∧ ε ≤ δ ∧ ContDiff ℝ ∞ d ∧
      (∀ x, lap d x ≤ 0) ∧ (∀ x, bil d d x = 1 + ε * lap d x) ∧
      (∀ x, bil d d x ≤ 1) ∧ (∀ x ∈ Ω, t < U x → 0 ≤ d x) ∧
      (∀ᶠ r in 𝓝[>] t, ∀ x ∈ Ω, U x ≤ r → d x ≤ δ) := by
  let Γ := {x ∈ Ω | t < U x}
  let K := closure Ω ∩ {x | U x ≤ t}
  have ho : IsOpen Γ := hU.region.1.inter (isOpen_lt continuous_const hU.cont)
  have hb : Bornology.IsBounded Γ := hU.region.2.2.1.subset (fun _ h => h.1)
  have hk : IsCompact K :=
    hU.region.2.2.1.isCompact_closure.inter_right (isClosed_le hU.cont continuous_const)
  have hf : ∀ x ∈ K, x ∉ Γ := fun _ hx hy => hy.2.not_ge hx.2
  obtain ⟨ε, B, he, hes, hB, hd⟩ := soft_exists ho hcv hne hb hk hf hδ
  have hs := soft_smooth hB ε
  exact ⟨soft ε B, ε, he, hes.le, hs, soft_lap_nonpos hB he, soft_lap hB he,
    soft_norm hB he, fun x hx ht' => soft_nonneg hB he ⟨hx, ht'⟩,
    exterior_gap hU hs.continuous hd⟩

lemma strip_estimate (hU : UnitTorsion Ω M U) (hA : 0 < A)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    (hsc : ContinuousOn S (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hcv : Convex ℝ {x ∈ Ω | t < U x}) (hpos : 0 < S t)
    (hb : 0 < b) (hsec : ∀ᶠ r in 𝓝[>] t, S t - S r ≤ b * (r - t))
    {c : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδ' : δ < 1) (hδc : δ < c / 5) :
    (c^2 - penalty c δ) * ((S t - δ) * (1 - δ)) ≤
      M * tail S t + (coeff c δ * c / M) * b := by
  have hs₀ := hS _ (Ioo_subset_Icc_self ht)
  have hne : {x ∈ Ω | t < U x}.Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    intro h
    rw [h, ENNReal.toReal_zero] at hs₀
    exact (mul_pos hA hpos).ne hs₀
  obtain ⟨d, ε, he, hes, hd, hl, hid, hn, hz, hup⟩ :=
    choose_distance hU ht hcv hne hδ
  have hδb : t < t + δ / b := lt_add_of_pos_right _ (div_pos hδ hb)
  have hclose : ∀ᶠ r in 𝓝[>] t, r ∈ Ioo t (t + δ / b) := Ioo_mem_nhdsGT hδb
  have hone : ∀ᶠ r in 𝓝[>] t, r ∈ Ioo t 1 := Ioo_mem_nhdsGT ht.2
  obtain ⟨r, hr, hr', hupper, hs⟩ := (hone.and (hclose.and (hup.and hsec))).exists
  have hrS : S t - δ ≤ S r := by
    have hrd : r - t < δ/b := by linarith [hr'.2]
    have hrd' := (lt_div_iff₀ hb).mp hrd
    linarith only [hrd', hs]
  obtain ⟨φ, hφ⟩ := make_strip ht.1 hr.1 hδ hδ'
  have ha := hS r ⟨ht.1.le.trans hr.1.le, hr.2.le⟩
  have ha₁ := hφ.plateau_area hU ha
  have ha₂ := hφ.layer_le hU hA hr.1 ht hS hsc
  have ha₃ := hφ.strip_area hU hA hr.1 hs₀ ha hs
  have hi := hφ.cal_integral hU ht.1 hc he hes hd hl hid hn hz hupper
  have hm := hU.mpos
  have hcoeff : 0 ≤ coeff c δ * c / M := by unfold coeff; positivity
  apply le_of_mul_le_mul_left _ hA
  calc
    _ = (c^2 - penalty c δ) * (A * (S t - δ) * (1 - δ)) := by ring
    _ ≤ (c^2 - penalty c δ) * (∫ x in Ω, PlanarPolya.prim φ (U x)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrS hA.le) (sub_nonneg.mpr hδ'.le)).trans ha₁)
          (penalty_small hc hδc)
    _ ≤ M * (A * tail S t) + (coeff c δ * c / M) * (A * b) :=
      hi.trans (add_le_add (mul_le_mul_of_nonneg_left ha₂ hm.le)
        (mul_le_mul_of_nonneg_left ha₃ hcoeff))
    _ = _ := by ring

end
end PlanarPolya.Moment

/-! Removal of the regularization and optimization of the free parameter. -/
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarPolya.Moment
noncomputable section

variable {Ω : Set Plane} {U : Plane → ℝ}
    {S : ℝ → ℝ} {M A t b : ℝ}

lemma optimize {s i : ℝ} (hm : 0 < M) (hs : 0 < s) (hi : 0 < i)
    (h : ∀ c : ℝ, 0 < c → 2 * c^2 * s ≤ 3 * M * i + c^4 * b / M) :
    s^2 ≤ 3 * i * b := by
  let c := Real.sqrt (3 * M * i / s)
  have hc : 0 < c := Real.sqrt_pos_of_pos (by positivity)
  have hpow : c^2 = 3 * M * i / s := Real.sq_sqrt (by positivity)
  have h' := h c hc
  rw [show c^4 = (c^2)^2 by ring, hpow] at h'
  field_simp at h'
  linarith only [h']

lemma remove_delta {s i : ℝ} (hm : 0 < M) {c : ℝ} (hc : 0 < c)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 → δ < c / 5 →
      (c^2 - penalty c δ) * ((s - δ) * (1 - δ)) ≤ M * i + (coeff c δ * c / M) * b) :
    2 * c^2 * s ≤ 3 * M * i + c^4 * b / M := by
  let F := fun δ : ℝ => (c^2 - penalty c δ) * ((s - δ) * (1 - δ))
  let G := fun δ : ℝ => M * i + (coeff c δ * c / M) * b
  have hf : Continuous F := by unfold F penalty coeff; fun_prop
  have hg : Continuous G := by unfold G coeff; fun_prop
  have hle : F 0 ≤ G 0 := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
      (tendsto_nhdsWithin_of_tendsto_nhds hf.continuousAt)
      (tendsto_nhdsWithin_of_tendsto_nhds hg.continuousAt)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      Ioo_mem_nhdsGT (show 0 < c/5 by positivity)] with δ hδ hd
    exact h _ hδ.1 hδ.2 hd.2
  unfold F G penalty coeff at hle
  field_simp at hle ⊢
  linarith only [hle]

theorem secants_convex (hU : UnitTorsion Ω M U) (hA : 0 < A)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    (hc : ContinuousOn S (Icc 0 1))
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t)
    (hcv : ∀ t ∈ Ioo (0 : ℝ) 1, Convex ℝ {x ∈ Ω | t < U x}) :
    Secants S := by
  intro t ht b hb hsec
  apply optimize hU.mpos (hp t ht) (tail_pos hc hp (Ioo_subset_Ico_self ht))
  intro c hc'
  apply remove_delta hU.mpos hc'
  intro δ hδ hδ' hδc
  exact strip_estimate hU hA hS hc ht (hcv _ ht) (hp _ ht) hb hsec hc' hδ hδ' hδc

/-- The sharp area profile bound, using only convex superlevels, the
torsion equation and the continuity of the profile. -/
theorem flux_convex (hU : UnitTorsion Ω M U) (hA : 0 < A)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, (volume {x ∈ Ω | t < U x}).toReal = A * S t)
    (hc : ContinuousOn S (Icc 0 1)) (h₀ : S 0 = 1)
    (hp : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < S t) (ha : AntitoneOn S (Icc 0 1))
    (hcv : ∀ t ∈ Ioo (0 : ℝ) 1, Convex ℝ {x ∈ Ω | t < U x}) :
    WeakFlux S :=
  weak_of_secants hc h₀ hp ha (secants_convex hU hA hS hc hp hcv)

end
end PlanarPolya.Moment

end PlanarMomentBound

namespace PlanarPolya

open scoped Real
open MeasureTheory Set

variable {Ω : Set Plane} {w U : Plane → ℝ} {M : ℝ}

/-- The natural gradient estimate is invariant under normalization of w. -/
lemma scale_gradient (hM : 0 < M) {x : Plane} (hd : DifferentiableAt ℝ w x) :
    M * density (unit w M) x = M⁻¹ * Efficiency.squareNorm w x ∧
    2 * (1 - unit w M x) = M⁻¹ * (2 * (M - w x)) := by
  rw [density_unit hd]
  change M * (M⁻¹ ^ 2 * Efficiency.squareNorm w x) = _ ∧
    2 * (1 - M⁻¹ * w x) = _
  constructor <;> field_simp <;> ring

/-- Combine the upper and lower estimates in the normalized torsion variable. -/
lemma bounds_from_unit (hu : UnitTorsion Ω M U) (htop : ∃ z ∈ Ω, U z = 1)
    (hP : ∀ x ∈ Ω, M * density U x ≤ 2 * (1 - U x))
    (hg : ∃ x ∈ Ω, M * density U x < 2 * (1 - U x))
    (hlo : (volume Ω).toReal ≤ 3 * ∫ x in Ω, U x)
    (hhi : 3 * (∫ x in Ω, U x) < 2 * (volume Ω).toReal) :
    π ^ 2 / 24 < polyaFunctional Ω ∧ polyaFunctional Ω < π ^ 2 / 12 := by
  obtain ⟨hA,hfin⟩ := volume_pos_and_lt_top_of_isConvexDomain hu.region
  have hform : polyaFunctional Ω =
      firstEigenvalue Ω * M * (∫ x in Ω, U x) / (volume Ω).toReal := by
    rw [polyaFunctional, hu.rigidity, mul_assoc]
  rw [hform]
  constructor
  · have hl := hu.strict_payne hP hg
    have hpos : 0 < firstEigenvalue Ω * M := mul_pos (firstEigenvalue_pos hu.region) hu.mpos
    rw [lt_div_iff₀ hA]
    linarith only [mul_lt_mul_of_pos_right hl hA, mul_le_mul_of_nonneg_left hlo hpos.le]
  obtain ⟨S,hc,h₀,hp,hS,ha,hcv,hI⟩ := hu.levels htop
  have hcap : 3 * Moment.tail S 0 < 2 := by
    unfold Moment.tail
    rw [hI, ← mul_div_assoc, div_lt_iff₀ hA]
    exact hhi
  have hs := Moment.flux_convex hu hA hS hc h₀ hp ha hcv
  exact Moment.upper_of_smooth_tests (L := firstEigenvalue Ω * M) hu.region.1.measurableSet
    hfin hu.cont.measurable (fun x hx => ⟨(hu.pos _ hx).le,hu.le _ hx⟩) hA
    (fun t ht => hS t (Ioo_subset_Icc_self ht)) hs hcap hu.rayleigh

theorem sharp_bounds (hΩ : IsConvexDomain Ω) :
    π ^ 2 / 24 < polyaFunctional Ω ∧ polyaFunctional Ω < π ^ 2 / 12 := by
  obtain ⟨w,z,hz,hm,hc,ha,hout,hp,he⟩ := torsion_exists hΩ
  have hd : ContDiffOn ℝ ∞ w Ω := ha.contDiffOn hΩ.1.uniqueDiffOn
  have hM := hp z hz
  have hconc := Kennington.sqrt_concave hΩ.1 hΩ.2.1 hΩ.2.2.1 hΩ.2.2.2 hc hd hout hp he
  have hP := Efficiency.gradient_bound hΩ.1 hΩ.2.2.1 hd hc hout hp he hm hconc
  obtain ⟨y,hy,hy'⟩ := Efficiency.gradient_strict hΩ.1 hΩ.2.2.1 hd hc ha hout hp he hz hm hconc
  have hl := Efficiency.torsion_efficiency hΩ.1 hΩ.2.2.1 hd hc ha hout hp he hz hm hconc
  have hr := Efficiency.torsion_efficiency_strict hΩ.1 hΩ.2.2.1 hd hc ha hout hp he hz hm hconc
  have hu := normalize hΩ hM hc hd hout hp (fun _ hx => hm hx) he
  have htop : unit w (w z) z = 1 := inv_mul_cancel₀ hM.ne'
  have hg (x : Plane) (hx : x ∈ Ω) := scale_gradient hM (ha x hx).differentiableAt
  apply bounds_from_unit hu ⟨z,hz,htop⟩
  · intro x hx
    rw [(hg x hx).1, (hg x hx).2]
    exact mul_le_mul_of_nonneg_left (hP x hx) (inv_nonneg.mpr hM.le)
  · refine ⟨y,hy,?_⟩
    rw [(hg y hy).1, (hg y hy).2]
    exact mul_lt_mul_of_pos_left hy' (inv_pos.mpr hM)
  · rw [unit_integral, mul_left_comm, le_inv_mul_iff₀ hM]
    exact hl
  · rw [unit_integral, mul_left_comm, inv_mul_lt_iff₀ hM]
    linarith only [hr]

end PlanarPolya
end UniversalBounds

section SharpnessWitnesses
-- Verified from sol62 (Round 0):

open Set MeasureTheory Filter
open scoped ContDiff Topology

namespace PolyaCraft

-- Ground-state calculation for the interval with a cosine positive on its closure.
private theorem cos_energy {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : u 0 = 0) (h1 : u 1 = 0) {k : ℝ} (hk : 0 ≤ k) (hk' : k < Real.pi) :
    k ^ 2 * (∫ x in (0 : ℝ)..1, u x ^ 2) ≤ ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  let w (x : ℝ) := Real.cos (k * (x - 1/2))
  let d (x : ℝ) := -Real.sin (k * (x - 1/2)) * k
  have hlin (x : ℝ) : HasDerivAt (fun y : ℝ ↦ k * (y - 1/2)) k x := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id x).sub_const (1/2)).const_mul k)
  have hw (x : ℝ) : HasDerivAt w (d x) x :=
    (Real.hasDerivAt_cos _).comp x (hlin x)
  have hd (x : ℝ) : HasDerivAt d (-(k^2) * w x) x := by
    convert (((Real.hasDerivAt_sin _).comp x (hlin x)).neg.mul_const k) using 1
    all_goals first | rfl | simp [w, d, Function.comp_def, id_eq] <;> ring
  have hp (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < w x := by
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by nlinarith [mul_nonneg hk hx.1],
      by nlinarith [mul_nonneg hk (sub_nonneg.mpr hx.2)]⟩
  let c (x : ℝ) := d x / w x
  let B (x : ℝ) := c x * u x ^ 2
  have hB (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivAt B ((-(k^2) - c x ^ 2) * u x ^ 2 + c x * (2 * u x * deriv u x)) x := by
    have hxw := (hp x hx).ne'
    have hh := (hd x).div (hw x) hxw
    have hc : HasDerivAt c (-(k^2) - c x ^ 2) x := by
      convert hh using 1
      all_goals first | rfl | (simp only [c] <;> field_simp [hxw] <;> ring)
    convert hc.mul ((hu.differentiable (by norm_num) x).hasDerivAt.pow 2) using 1 <;> (first | rfl | (try funext y) <;> (try dsimp [B]) <;> ring)
  have hc : ContinuousOn c (Icc 0 1) :=
    (by dsimp [d]; fun_prop : Continuous d).continuousOn.div
      (by dsimp [w]; fun_prop : Continuous w).continuousOn (fun x hx ↦ (hp x hx).ne')
  have huv := hu.continuous_deriv le_rfl
  have hcu := hu.continuous.continuousOn (s := Icc (0 : ℝ) 1)
  have hcv := huv.continuousOn (s := Icc (0 : ℝ) 1)
  have hint1 : IntervalIntegrable (fun x ↦ (deriv u x - c x * u x)^2) volume 0 1 :=
    ((hcv.sub (hc.mul hcu)).pow 2).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
  have hint2 : IntervalIntegrable (deriv B) volume 0 1 := by
    have hkconst : ContinuousOn (fun _ : ℝ ↦ -(k^2)) (Icc 0 1) := continuousOn_const
    have htwoconst : ContinuousOn (fun _ : ℝ ↦ (2 : ℝ)) (Icc 0 1) := continuousOn_const
    have hh := (((hkconst.sub (hc.pow 2)).mul (hcu.pow 2)).add
      (hc.mul ((htwoconst.mul hcu).mul hcv))).intervalIntegrable_of_Icc (μ := volume) (by norm_num)
    apply hh.congr
    intro x hx
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    exact (hB x ⟨hx.1.le, hx.2⟩).deriv.symm
  have hFTC : (∫ x in (0 : ℝ)..1, deriv B x) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub _ hint2]
    · simp [B, h0, h1]
    · rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact fun x hx ↦ (hB x hx).differentiableAt
  have hId :
      (∫ x in (0 : ℝ)..1, deriv u x ^ 2 - k ^ 2 * u x ^ 2) =
      ∫ x in (0 : ℝ)..1, (deriv u x - c x * u x)^2 + deriv B x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    intro x hx
    dsimp only
    rw [(hB x hx).deriv]
    ring
  rw [intervalIntegral.integral_add hint1 hint2, hFTC, add_zero] at hId
  have hv2 : IntervalIntegrable (fun x ↦ deriv u x ^ 2) volume 0 1 :=
    (huv.pow 2).intervalIntegrable _ _
  have hu2 : IntervalIntegrable (fun x ↦ k ^ 2 * u x ^ 2) volume 0 1 :=
    (continuous_const.mul (hu.continuous.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hv2 hu2, intervalIntegral.integral_const_mul] at hId
  have hn : 0 ≤ (∫ x in (0 : ℝ)..1, (deriv u x - c x * u x)^2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ sq_nonneg _
  linarith

theorem interval_dirichlet_energy {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (h0 : u 0 = 0) (h1 : u 1 = 0) :
    Real.pi ^ 2 * (∫ x in (0 : ℝ)..1, u x ^ 2) ≤ ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  have hp : Real.pi ∈ closure (Ioo (0 : ℝ) Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact ⟨Real.pi_pos.le, le_rfl⟩
  have hclosed : IsClosed {t : ℝ | t ^ 2 * (∫ x in (0 : ℝ)..1, u x ^ 2) ≤
      ∫ x in (0 : ℝ)..1, deriv u x ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  exact (closure_minimal (fun t ht ↦ cos_energy hu h0 h1 ht.1.le ht.2) hclosed) hp

-- Pairing the derivative with that of the parabola gives the torsion bound.
theorem integral_interval_eq_moment {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    {a b : ℝ} (ha : u a = 0) (hb : u b = 0) :
    (∫ x in a..b, ((a+b)/2 - x) * deriv u x) = ∫ x in a..b, u x := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x ↦ (a+b)/2 - x) (u' := fun _ ↦ -1)
    (fun x _ ↦ by simpa only [id_eq] using (hasDerivAt_id x).const_sub ((a+b)/2))
    (fun x _ ↦ (hu.differentiable (by norm_num) x).hasDerivAt)
    (continuous_const.intervalIntegrable _ _) ((hu.continuous_deriv le_rfl).intervalIntegrable _ _)]
  simp [ha, hb]

theorem integral_midpoint_sq (a b : ℝ) :
    (∫ x in a..b, ((a+b)/2 - x)^2) = (b-a)^3/12 := by
  let F (x : ℝ) := -(((a+b)/2 - x)^3)/3
  have hd (x : ℝ) : HasDerivAt F (((a+b)/2 - x)^2) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ (a+b)/2 - y) (-1) x := by
      simpa only [id_eq] using (hasDerivAt_id x).const_sub ((a+b)/2)
    convert (hlin.pow 3).neg.div_const 3 using 1 <;> (first | rfl | ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  dsimp [F]
  ring

end PolyaCraft

namespace PolyaCraft

open OMA.S_arxiv_2406_01778

noncomputable section

def underGraph (L : ℝ) (h : ℝ → ℝ) : Set Plane :=
  {p | p 0 ∈ Ioo 0 L ∧ p 1 ∈ Ioo 0 (h (p 0))}

theorem underGraph_open {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h) :
    IsOpen (underGraph L h) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt (continuous_apply 1) (hh.comp (continuous_apply 0))))

theorem underGraph_domain {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hc : ConcaveOn ℝ (Ioo 0 L) h) (hb : ∀ x ∈ Ioo 0 L, h x ≤ 1)
    (hn : ∃ x ∈ Ioo 0 L, 0 < h x) : IsConvexDomain (underGraph L h) := by
  refine ⟨underGraph_open hh, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hpos⟩ := hn
    exact ⟨![x, h x / 2], hx, by dsimp; constructor <;> linarith⟩
  · have hK := isCompact_pi_infinite (fun _ : Fin 2 ↦ isCompact_Icc (α := ℝ)
      (a := 0) (b := max L 1))
    refine hK.isBounded.subset ?_
    rintro p ⟨hp, hq⟩ i
    fin_cases i
    · exact ⟨hp.1.le, hp.2.le.trans (le_max_left L 1)⟩
    · exact ⟨hq.1.le, (hq.2.le.trans (hb _ hp)).trans (le_max_right L 1)⟩
  · intro p hp q hq a b ha hb' hab
    rcases hp with ⟨hp0, hp1⟩
    rcases hq with ⟨hq0, hq1⟩
    have hh' := hc.2 hp0 hq0 ha hb' hab
    have h0 := hc.1 hp0 hq0 ha hb' hab
    change a * p 0 + b * q 0 ∈ Ioo 0 L ∧
      a * p 1 + b * q 1 ∈ Ioo 0 (h (a * p 0 + b * q 0))
    change a * h (p 0) + b * h (q 0) ≤ h (a * p 0 + b * q 0) at hh'
    refine ⟨h0, ⟨?_, ?_⟩⟩
    have hp1' := hp1.1
    have hq1' := hq1.1
    rcases ha.eq_or_lt with ha' | ha'
    · have : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hp1'.le) (mul_pos this hq1')
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hp1') (mul_nonneg hb' hq1'.le)
    · apply lt_of_lt_of_le _ hh'
      rcases ha.eq_or_lt with ha' | ha'
      · have : 0 < b := by linarith
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hp1.2.le ha)
          (mul_lt_mul_of_pos_left hq1.2 this)
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp1.2 ha')
          (mul_le_mul_of_nonneg_left hq1.2.le hb')

theorem underGraph_integral {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    {f : Plane → ℝ} (hf : IntegrableOn f (underGraph L h)) :
    (∫ p in underGraph L h, f p) =
      ∫ x in Ioo 0 L, ∫ y in Ioo 0 (h x), f ![x,y] := by
  classical
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  let F := (underGraph L h).indicator f
  have hmeas := (underGraph_open (L := L) hh).measurableSet
  have hFi : Integrable F := hf.integrable_indicator hmeas
  have hvol : MeasurePreserving e.symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm e
  have hFe : Integrable (F ∘ e.symm) :=
    (hvol.integrable_comp_emb e.symm.measurableEmbedding).2 hFi
  rw [← integral_indicator hmeas,
    ← hvol.integral_comp e.symm.measurableEmbedding F]
  change (∫ z : ℝ × ℝ, (F ∘ e.symm) z ∂(volume.prod volume)) = _
  rw [integral_prod _ hFe, ← integral_indicator measurableSet_Ioo]
  congr 1
  ext x
  simp only [Function.comp_apply, F]
  by_cases hx : x ∈ Ioo 0 L
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ioo]
    congr 1
    ext y
    change (underGraph L h).indicator f ![x,y] = _
    have hy : ![x,y] ∈ underGraph L h ↔ y ∈ Ioo 0 (h x) :=
      ⟨And.right, And.intro hx⟩
    by_cases hy' : y ∈ Ioo 0 (h x)
    · simp [indicator_of_mem, hy.mpr hy', hy']
    · simp [indicator_of_notMem, mt hy.mp hy', hy']
  · rw [indicator_of_notMem hx]
    have hz : ∀ y : ℝ, (underGraph L h).indicator f (e.symm (x,y)) = 0 := by
      intro y
      apply indicator_of_notMem
      exact fun hp ↦ hx hp.1
    simp [hz]

theorem intervalIntegral_eq_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

theorem underGraph_area {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hbd : Bornology.IsBounded (underGraph L h)) (hpos : ∀ x ∈ Ioo 0 L, 0 ≤ h x) :
    (volume (underGraph L h)).toReal = ∫ x in Ioo 0 L, h x := by
  haveI : IsFiniteMeasure (volume.restrict (underGraph L h)) :=
    ⟨by simpa using hbd.measure_lt_top (μ := volume)⟩
  calc
    _ = ∫ _ in underGraph L h, (1 : ℝ) := by simp [Measure.real]
    _ = ∫ x in Ioo 0 L, h x := by
      rw [underGraph_integral hh (integrable_const _)]
      refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (hpos x hx)]

private theorem weak_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hg2 : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ)^2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hf' := (memLp_two_iff_integrable_sq hf).2 hf2
  have hg' := (memLp_two_iff_integrable_sq hg).2 hg2
  have hc := integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) (by norm_num [Real.holderConjugate_iff])
    (by simpa using hf' : MemLp f (ENNReal.ofReal 2) μ)
    (by simpa using hg' : MemLp g (ENNReal.ofReal 2) μ)
  have hs : |∫ x, f x * g x ∂μ| ≤ (√(∫ x, f x ^ 2 ∂μ)) * √(∫ x, g x ^ 2 ∂μ) := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [Real.norm_eq_abs, abs_mul, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow] using hc
  have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2 hs
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg (f x))),
    Real.sq_sqrt (integral_nonneg (fun x ↦ sq_nonneg (g x)))] using hsq

def partialD (i : Fin 2) (u : Plane → ℝ) (p : Plane) : ℝ :=
  fderiv ℝ u p (Pi.single i (1 : ℝ))

theorem partialD_continuous {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin 2) :
    Continuous (partialD i u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem partialD_tsupport {u : Plane → ℝ} (i : Fin 2) :
    tsupport (partialD i u) ⊆ tsupport u := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  have hz := (notMem_tsupport_iff_eventuallyEq.1 hn).fderiv_eq (𝕜 := ℝ)
  apply hx
  simp [partialD, hz]

theorem partialD_compact {u : Plane → ℝ} (hu : HasCompactSupport u) (i : Fin 2) :
    HasCompactSupport (partialD i u) :=
  hu.of_isClosed_subset isClosed_closure (partialD_tsupport i)

theorem vertical_deriv {u : Plane → ℝ} (hu : Differentiable ℝ u) (x y : ℝ) :
    deriv (fun t ↦ u ![x,t]) y = partialD 1 u ![x,y] := by
  have hy : HasDerivAt (fun t : ℝ ↦ (![x,t] : Plane)) (Pi.single 1 (1 : ℝ)) y := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · simpa [Pi.single] using hasDerivAt_const y x
    · simpa using hasDerivAt_id' y
  exact ((hu ![x,y]).hasFDerivAt.comp_hasDerivAt y hy).deriv

theorem vertical_smooth {u : Plane → ℝ} (hu : ContDiff ℝ 1 u) (x : ℝ) :
    ContDiff ℝ 1 (fun y ↦ u ![x,y]) := by
  apply hu.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp <;> fun_prop

theorem vanishes_off {u : Plane → ℝ} {Ω : Set Plane} (hs : tsupport u ⊆ Ω) {p : Plane}
    (hp : p ∉ Ω) : u p = 0 := by
  by_contra hn
  exact hp (hs (subset_closure (show p ∈ Function.support u from hn)))

private theorem underGraph_integrable {L : ℝ} {h : ℝ → ℝ}
    (hb : Bornology.IsBounded (underGraph L h)) {f : Plane → ℝ} (hf : Continuous f) :
    IntegrableOn f (underGraph L h) :=
  (hf.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

theorem underGraph_torsion_bound {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hb : Bornology.IsBounded (underGraph L h)) (hpos : ∀ x ∈ Ioo 0 L, 0 ≤ h x)
    {u : Plane → ℝ} (hu : DirichletTest (underGraph L h) u) :
    (∫ p in underGraph L h, u p)^2 ≤
        (∫ x in Ioo 0 L, (h x)^3 / 12) * energy (underGraph L h) u := by
  let Ω := underGraph L h
  let v := partialD 1 u
  let w (p : Plane) := h (p 0)/2 - p 1
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by norm_num)
  have hv : Continuous v := partialD_continuous hu1 1
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hFi : ∫ p in Ω, w p * v p = ∫ p in Ω, u p := by
    rw [underGraph_integral (f := fun p ↦ w p * v p) hh (underGraph_integrable hb (hw.mul hv)),
      underGraph_integral hh (underGraph_integrable hb hu1.continuous)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [← intervalIntegral_eq_Ioo (hpos x hx), ← intervalIntegral_eq_Ioo (hpos x hx)]
    have h0 : u ![x,0] = 0 := vanishes_off hu.2.2.1 (by simp [Ω, underGraph])
    have hH : u ![x,h x] = 0 := vanishes_off hu.2.2.1 (by simp [Ω, underGraph])
    have he := integral_interval_eq_moment (vertical_smooth hu1 x) h0 hH
    simpa [w, v, vertical_deriv (hu1.differentiable one_ne_zero)] using he
  have hWi : ∫ p in Ω, (w p)^2 = ∫ x in Ioo 0 L, (h x)^3/12 := by
    rw [underGraph_integral (f := fun p ↦ (w p)^2) hh (underGraph_integrable hb (hw.pow 2))]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ ?_)
    rw [← intervalIntegral_eq_Ioo (hpos x hx)]
    simpa [w] using integral_midpoint_sq 0 (h x)
  have hc := weak_cauchy (μ := volume.restrict Ω) hw.aestronglyMeasurable hv.aestronglyMeasurable
    (underGraph_integrable hb (hw.pow 2)) (underGraph_integrable hb (hv.pow 2))
  have hposW : 0 ≤ ∫ p in Ω, (w p)^2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hE : (∫ p in Ω, (v p)^2) ≤ energy Ω u := by
    apply integral_mono
    · exact underGraph_integrable hb (hv.pow 2)
    · exact underGraph_integrable hb (continuous_finset_sum _ fun i _ ↦
        (partialD_continuous hu1 i).pow 2)
    · intro p
      exact Finset.single_le_sum (f := fun i ↦ (partialD i u p)^2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))
  rw [hFi] at hc
  rw [← hWi]
  exact hc.trans (mul_le_mul_of_nonneg_left hE hposW)

end

end PolyaCraft

namespace PolyaCraft

open OMA.S_arxiv_2406_01778

noncomputable section

def rectangle (L H : ℝ) : Set Plane := underGraph L (fun _ ↦ H)

def taper (L : ℝ) : Set Plane := underGraph L (fun x ↦ 1 - x/L)

theorem rectangle_domain {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1) :
    IsConvexDomain (rectangle L H) :=
  underGraph_domain continuous_const (concaveOn_const _ (convex_Ioo 0 L))
    (fun _ _ ↦ hH') ⟨L/2, ⟨by linarith, by linarith⟩, hH⟩

theorem taper_domain {L : ℝ} (hL : 0 < L) : IsConvexDomain (taper L) := by
  apply underGraph_domain (by fun_prop)
  · refine ⟨convex_Ioo 0 L, ?_⟩
    intro x hx y hy a b ha hb hab
    simp only [smul_eq_mul]
    rw [show b = 1 - a by linarith]
    ring_nf
    rfl
  · exact fun x hx ↦ sub_le_self _ (div_nonneg hx.1.le hL.le)
  · refine ⟨L/2, ⟨by linarith, by linarith⟩, ?_⟩
    have he : L/2/L = 1/2 := by field_simp
    rw [he]
    norm_num

theorem taper_inside {L : ℝ} (hL : 0 < L) : taper L ⊆ rectangle L 1 := by
  rintro p ⟨hp, hq⟩
  exact ⟨hp, hq.1, hq.2.trans_le (sub_le_self _ (div_nonneg hp.1.le hL.le))⟩

theorem taper_contains_rect {L d : ℝ} (hL : 0 < L) (hd : d ≤ 1) :
    rectangle (L*d) (1-d) ⊆ taper L := by
  rintro p ⟨hp, hq⟩
  refine ⟨⟨hp.1, hp.2.trans_le (mul_le_of_le_one_right hL.le hd)⟩,
    hq.1, hq.2.trans_le ?_⟩
  dsimp at hp ⊢
  have hs : p 0 / L < d := (div_lt_iff₀ hL).2 (by linarith [hp.2])
  linarith

theorem rectangle_area {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1) :
    (volume (rectangle L H)).toReal = L * H := by
  unfold rectangle
  rw [underGraph_area continuous_const (rectangle_domain hL hH hH').2.2.1 (fun _ _ ↦ hH.le)]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, mul_comm]

theorem taper_area {L : ℝ} (hL : 0 < L) : (volume (taper L)).toReal = L/2 := by
  have hp (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 ≤ 1 - x/L :=
    sub_nonneg.mpr ((div_le_one hL).2 hx.2.le)
  unfold taper
  rw [underGraph_area (by fun_prop) (taper_domain hL).2.2.1 hp,
    ← intervalIntegral_eq_Ioo hL.le]
  have hder (x : ℝ) :
      HasDerivAt (fun y ↦ y - y^2 / (2*L)) (1 - x/L) x := by
    have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const (2*L))
    convert h using 1 <;> (first | rfl | ring_nf)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x) (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  field_simp
  ring

theorem taper_torsion_coeff {L : ℝ} (hL : 0 < L) :
    (∫ x in Ioo (0 : ℝ) L, (1 - x/L)^3/12) = L/48 := by
  rw [← intervalIntegral_eq_Ioo hL.le]
  have hder (x : ℝ) :
      HasDerivAt (fun y ↦ -(L/48)*(1-y/L)^4) ((1-x/L)^3/12) x := by
    have h := (((hasDerivAt_id' x).div_const L).const_sub 1).pow 4 |>.const_mul (-(L/48))
    convert h using 1
    all_goals first | rfl | skip
    norm_num only [Nat.cast_ofNat, show 4 - 1 = (3 : ℕ) by decide]
    symm
    calc
      _ = (L * (1/L)) * (1-x/L)^3/12 := by ring
      _ = _ := by rw [show L * (1/L) = 1 by field_simp, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hder x) (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  simp [hL.ne']

theorem rectangle_torsion_coeff (L : ℝ) (hL : 0 < L) :
    (∫ _ in Ioo (0 : ℝ) L, (1 : ℝ)^3/12) = L/12 := by
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hL.le, div_eq_mul_inv]

theorem energy_nonnegative (Ω : Set Plane) (u : Plane → ℝ) : 0 ≤ energy Ω u :=
  integral_nonneg (fun _ ↦ Finset.sum_nonneg (fun i _ ↦ sq_nonneg _))

private theorem integrable_vertical {f : Plane → ℝ} (hf : Integrable f) (s : Set ℝ) :
    Integrable (fun x ↦ ∫ y in s, f ![x,y]) := by
  let e := @MeasurableEquiv.finTwoArrow ℝ _
  have hvol := (volume_preserving_finTwoArrow ℝ).symm e
  have hInt : Integrable (fun z : ℝ × ℝ ↦ f ![z.1,z.2]) (volume.prod volume) :=
    (hvol.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  have hRestrict := hInt.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_le_self (s := s) (μ := volume)))
  exact hRestrict.integral_prod_left

private theorem partial_energy_le {Ω : Set Plane} {u : Plane → ℝ}
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    (∫ p in Ω, (partialD 1 u p)^2) ≤ energy Ω u := by
  apply integral_mono
  · exact ((partialD_continuous hu 1).pow 2 |>.integrable_of_hasCompactSupport
      (by simpa only [pow_two] using (partialD_compact hc 1).mul_right (f' := partialD 1 u))).integrableOn
  · apply Integrable.integrableOn
    apply integrable_finset_sum
    intro i hi
    exact ((partialD_continuous hu i).pow 2).integrable_of_hasCompactSupport
      (by simpa only [pow_two] using (partialD_compact hc i).mul_right (f' := partialD i u))
  · intro p
    exact Finset.single_le_sum (f := fun i ↦ (partialD i u p)^2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (1 : Fin 2))

theorem unit_strip_energy {L : ℝ} (hL : 0 < L) {Ω : Set Plane}
    (hΩ : Ω ⊆ rectangle L 1) {u : Plane → ℝ} (hu : DirichletTest Ω u) :
    Real.pi^2 * squaredMass Ω u ≤ energy Ω u := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by norm_num)
  have hr : tsupport u ⊆ rectangle L 1 := hu.2.2.1.trans hΩ
  let v := partialD 1 u
  have hv : Continuous v := partialD_continuous hu1 1
  have hv2 : Integrable (fun p ↦ (v p)^2) :=
    (hv.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (partialD_compact hu.2.1 1).mul_right (f' := v))
  have hu2 : Integrable (fun p ↦ (u p)^2) :=
    (hu1.continuous.pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using hu.2.1.mul_right (f' := u))
  have hm (p : Plane) : p ∉ Ω → (u p)^2 = 0 := fun hp ↦ by simp [vanishes_off hu.2.2.1 hp]
  have hv' (p : Plane) : p ∉ Ω → (v p)^2 = 0 :=
    fun hp ↦ by
      have hz : v p = 0 := vanishes_off ((partialD_tsupport 1).trans hu.2.2.1) hp
      simp [hz]
  have hmass : squaredMass Ω u = ∫ p in rectangle L 1, (u p)^2 := by
    unfold squaredMass
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hm,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ hm p (fun hp' ↦ hp (hΩ hp')))]
  have hvert : (∫ p in rectangle L 1, (v p)^2) = ∫ p in Ω, (v p)^2 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hv',
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ hv' p (fun hp' ↦ hp (hΩ hp')))]
  apply le_trans _ (partial_energy_le hu1 hu.2.1)
  rw [hmass, ← hvert]
  have hvF := underGraph_integral (L := L) (h := fun _ ↦ 1) continuous_const hv2.integrableOn
  change Real.pi^2 * (∫ p in underGraph L (fun _ ↦ 1), (u p)^2) ≤
    ∫ p in underGraph L (fun _ ↦ 1), (v p)^2
  rw [← integral_const_mul, underGraph_integral (f := fun p ↦ Real.pi^2 * (u p)^2)
    (L := L) (h := fun _ ↦ 1) continuous_const ((hu2.const_mul _).integrableOn), hvF]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioo ?_
  · exact (integrable_vertical (hu2.const_mul (Real.pi^2)) (Ioo 0 1)).integrableOn
  · exact (integrable_vertical hv2 (Ioo 0 1)).integrableOn
  · intro x hx
    rw [integral_const_mul, ← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1),
      ← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1)]
    have h0 : u ![x,0] = 0 := vanishes_off hr (by simp [rectangle, underGraph])
    have h1 : u ![x,1] = 0 := vanishes_off hr (by simp [rectangle, underGraph])
    simpa [v, vertical_deriv (hu1.differentiable one_ne_zero)] using
      interval_dirichlet_energy (vertical_smooth hu1 x) h0 h1

end

end PolyaCraft

namespace PolyaCraft

open OMA.S_arxiv_2406_01778

noncomputable section

def testMean (g : ℝ → ℝ) := ∫ x in Ioo (0 : ℝ) 1, g x

def testMass (g : ℝ → ℝ) := ∫ x in Ioo (0 : ℝ) 1, (g x)^2

def testEnergy (g : ℝ → ℝ) := ∫ x in Ioo (0 : ℝ) 1, (deriv g x)^2

def productTest (L H : ℝ) (g k : ℝ → ℝ) (p : Plane) : ℝ :=
  g (p 0 / L) * k (p 1 / H)

theorem productTest_smooth {L H : ℝ} {g k : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (productTest L H g k) :=
  (hg.comp (by fun_prop)).mul (hk.comp (by fun_prop))

theorem productTest_support {L H : ℝ} (hL : 0 < L) (hH : 0 < H) {g k : ℝ → ℝ}
    (hg : tsupport g ⊆ Ioo 0 1) (hk : tsupport k ⊆ Ioo 0 1) :
    tsupport (productTest L H g k) ⊆ rectangle L H := by
  have hpg := tsupport_comp_subset_preimage g (f := fun p : Plane ↦ p 0/L) (by fun_prop)
  have hpk := tsupport_comp_subset_preimage k (f := fun p : Plane ↦ p 1/H) (by fun_prop)
  intro p hp
  have h0 : p 0 / L ∈ Ioo (0 : ℝ) 1 := hg (hpg (tsupport_mul_subset_left hp))
  have h1 : p 1 / H ∈ Ioo (0 : ℝ) 1 := hk (hpk (tsupport_mul_subset_right hp))
  exact ⟨⟨(div_pos_iff_of_pos_right hL).1 h0.1, (div_lt_one hL).1 h0.2⟩,
    ⟨(div_pos_iff_of_pos_right hH).1 h1.1, (div_lt_one hH).1 h1.2⟩⟩

private theorem scale_unit_integral {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    (∫ x in Ioo 0 L, f (x/L)) = L * ∫ x in Ioo (0 : ℝ) 1, f x := by
  simp only [← intervalIntegral_eq_Ioo hL.le, ← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1),
    div_eq_mul_inv]
  rw [intervalIntegral.integral_comp_mul_right f (inv_ne_zero hL.ne')]
  simp [hL.ne']

theorem rectangle_integral_product {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1)
    {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) :
    (∫ p in rectangle L H, productTest L H g k p) = (L*H) * testMean g * testMean k := by
  have hD := rectangle_domain hL hH hH'
  have hc : Continuous (productTest L H g k) := by
    unfold productTest
    fun_prop
  unfold rectangle
  rw [underGraph_integral continuous_const (underGraph_integrable hD.2.2.1 hc)]
  simp only [productTest, Matrix.cons_val_zero, Matrix.cons_val_one, integral_const_mul,
    integral_mul_const]
  rw [scale_unit_integral hL g, scale_unit_integral hH k]
  unfold testMean
  ring

private theorem rectangle_integral_product_scaled {L H : ℝ} (hL : 0 < L) (hH : 0 < H)
    (hH' : H ≤ 1) {g k : ℝ → ℝ} (hg : Continuous g) (hk : Continuous k) (e : ℝ) :
    (∫ p in rectangle L H, e * (productTest L H g k p)) =
      e * (L*H) * testMean g * testMean k := by
  rw [integral_const_mul, rectangle_integral_product hL hH hH' hg hk]
  ring

private theorem product_deriv {L H : ℝ} {g k : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hk : Differentiable ℝ k) (p : Plane) :
    partialD 0 (productTest L H g k) p = deriv g (p 0/L) / L * k (p 1/H) ∧
    partialD 1 (productTest L H g k) p = g (p 0/L) * (deriv k (p 1/H) / H) := by
  let c (i : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  have hProj (i : Fin 2) (r : ℝ) :
      HasFDerivAt (fun q : Plane ↦ q i / r) (r⁻¹ • c i) p :=
    by simpa only [c, ContinuousLinearMap.proj_apply, div_eq_mul_inv] using
      ((c i).hasFDerivAt (x := p)).mul_const r⁻¹
  have h0 := (hg (p 0/L)).hasDerivAt.comp_hasFDerivAt p (hProj 0 L)
  have h1 := (hk (p 1/H)).hasDerivAt.comp_hasFDerivAt p (hProj 1 H)
  have heq := (h0.mul h1).fderiv
  change fderiv ℝ (productTest L H g k) p = _ at heq
  constructor <;>
    simp [partialD, heq, ContinuousLinearMap.smul_apply, c, Function.comp_def, div_eq_mul_inv,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul] <;> ring

private theorem integral_eq_rectangle {L H : ℝ} {Ω : Set Plane} (hs : rectangle L H ⊆ Ω)
    {f : Plane → ℝ} (hf : ∀ p ∉ rectangle L H, f p = 0) :
    (∫ p in Ω, f p) = ∫ p in rectangle L H, f p := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp ↦ hf p (fun h ↦ hp (hs h))),
    setIntegral_eq_integral_of_forall_compl_eq_zero hf]

theorem product_test_mean {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1)
    {Ω : Set Plane} (hs : rectangle L H ⊆ Ω) {g k : ℝ → ℝ}
    (hg : Continuous g) (hk : Continuous k)
    (hgs : tsupport g ⊆ Ioo 0 1) (hks : tsupport k ⊆ Ioo 0 1) :
    (∫ p in Ω, productTest L H g k p) = (L*H) * testMean g * testMean k := by
  rw [integral_eq_rectangle hs (fun p hp ↦ vanishes_off (productTest_support hL hH hgs hks) hp)]
  exact rectangle_integral_product hL hH hH' hg hk

theorem product_test_mass {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1)
    {Ω : Set Plane} (hs : rectangle L H ⊆ Ω) {g k : ℝ → ℝ}
    (hg : Continuous g) (hk : Continuous k)
    (hgs : tsupport g ⊆ Ioo 0 1) (hks : tsupport k ⊆ Ioo 0 1) :
    squaredMass Ω (productTest L H g k) = (L*H) * testMass g * testMass k := by
  unfold squaredMass
  rw [integral_eq_rectangle hs (fun p hp ↦ by
    rw [vanishes_off (productTest_support hL hH hgs hks) hp]; norm_num)]
  simp_rw [productTest, mul_pow]
  exact rectangle_integral_product hL hH hH' (hg.pow 2) (hk.pow 2)

theorem product_test_energy {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1)
    {Ω : Set Plane} (hs : rectangle L H ⊆ Ω) {g k : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hk : ContDiff ℝ 1 k)
    (hgs : tsupport g ⊆ Ioo 0 1) (hks : tsupport k ⊆ Ioo 0 1) :
    energy Ω (productTest L H g k) =
      (H/L) * testEnergy g * testMass k + (L/H) * testMass g * testEnergy k := by
  let U := productTest L H g k
  have hSupp := productTest_support hL hH hgs hks
  have hb := (rectangle_domain hL hH hH').2.2.1
  have hg' := hg.continuous_deriv le_rfl
  have hk' := hk.continuous_deriv le_rfl
  unfold energy
  change (∫ p in Ω, ∑ i, (partialD i U p)^2) = _
  rw [integral_eq_rectangle hs (fun p hp ↦ Finset.sum_eq_zero (fun i _ ↦ by
    rw [vanishes_off ((partialD_tsupport i).trans hSupp) hp]; norm_num))]
  let f := productTest L H (fun x ↦ (deriv g x)^2) (fun x ↦ (k x)^2)
  let h := productTest L H (fun x ↦ (g x)^2) (fun x ↦ (deriv k x)^2)
  have hf : Continuous f := by
    change Continuous (fun p : Plane ↦ (deriv g (p 0/L))^2 * (k (p 1/H))^2)
    fun_prop
  have hh : Continuous h := by
    change Continuous (fun p : Plane ↦ (g (p 0/L))^2 * (deriv k (p 1/H))^2)
    fun_prop
  have hf1 : IntegrableOn (fun p ↦ (L^2)⁻¹ * f p) (rectangle L H) :=
    underGraph_integrable hb (continuous_const.mul hf)
  have hh1 : IntegrableOn (fun p ↦ (H^2)⁻¹ * h p) (rectangle L H) :=
    underGraph_integrable hb (continuous_const.mul hh)
  have heq : (fun p ↦ ∑ i, (partialD i U p)^2) =
      fun p ↦ (L^2)⁻¹ * f p + (H^2)⁻¹ * h p := by
    funext p
    obtain ⟨h0, h1⟩ := product_deriv (L := L) (H := H) (hg.differentiable one_ne_zero)
      (hk.differentiable one_ne_zero) p
    simp only [Fin.sum_univ_two, U, h0, h1, f, h, productTest, div_pow, mul_pow]
    ring
  rw [heq, integral_add hf1 hh1]
  dsimp only [f, h]
  rw [rectangle_integral_product_scaled hL hH hH'
      (g := fun x ↦ (deriv g x)^2) (k := fun x ↦ (k x)^2) (hg'.pow 2) (hk.continuous.pow 2),
    rectangle_integral_product_scaled hL hH hH'
      (g := fun x ↦ (g x)^2) (k := fun x ↦ (deriv k x)^2) (hg.continuous.pow 2) (hk'.pow 2)]
  change (L^2)⁻¹*(L*H)*testEnergy g*testMass k +
    (H^2)⁻¹*(L*H)*testMass g*testEnergy k = _
  field_simp <;> ring

theorem product_dirichletTest {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (hH' : H ≤ 1)
    {Ω : Set Plane} (hs : rectangle L H ⊆ Ω) {g k : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k)
    (hgs : tsupport g ⊆ Ioo 0 1) (hks : tsupport k ⊆ Ioo 0 1)
    (hgm : 0 < testMass g) (hkm : 0 < testMass k) :
    DirichletTest Ω (productTest L H g k) := by
  have hSup := productTest_support hL hH hgs hks
  refine ⟨productTest_smooth hg hk,
    (rectangle_domain hL hH hH').2.2.1.isCompact_closure.of_isClosed_subset
      isClosed_closure (hSup.trans subset_closure), hSup.trans hs, ?_⟩
  rw [product_test_mass hL hH hH' hs hg.continuous hk.continuous hgs hks]
  positivity

end

end PolyaCraft
namespace PolyaCraft

noncomputable section

def transitionSide (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 4) * x - 1)

def intervalCutoff (n : ℕ) (x : ℝ) : ℝ :=
  transitionSide n x * transitionSide n (1 - x)

theorem transitionSide_smooth (n : ℕ) : ContDiff ℝ ∞ (transitionSide n) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem intervalCutoff_smooth (n : ℕ) : ContDiff ℝ ∞ (intervalCutoff n) :=
  (transitionSide_smooth n).mul ((transitionSide_smooth n).comp (by fun_prop))

theorem intervalCutoff_range (n : ℕ) (x : ℝ) : 0 ≤ intervalCutoff n x ∧ intervalCutoff n x ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)

theorem intervalCutoff_support (n : ℕ) :
    tsupport (intervalCutoff n) ⊆ Icc (1 / ((n : ℝ) + 4)) (1 - 1 / ((n : ℝ) + 4)) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hp : 0 < (n : ℝ) + 4 := by positivity
  by_contra h
  apply hx
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · have hb : ((n : ℝ) + 4) * x ≤ 1 := by
      simpa [mul_comm] using ((lt_div_iff₀ hp).1 h).le
    simp [intervalCutoff, transitionSide, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hb)]
  · have hb : ((n : ℝ) + 4) * (1 - x) ≤ 1 := by
      have h' : 1 - x < 1 / ((n : ℝ) + 4) := by linarith
      simpa [mul_comm] using ((lt_div_iff₀ hp).1 h').le
    simp [intervalCutoff, transitionSide, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hb)]

theorem intervalCutoff_tsupport (n : ℕ) : tsupport (intervalCutoff n) ⊆ Ioo 0 1 := by
  have h : 0 < 1 / ((n : ℝ) + 4) := by positivity
  intro x hx
  obtain ⟨hl, hr⟩ := intervalCutoff_support n hx
  exact ⟨h.trans_le hl, hr.trans_lt (by linarith)⟩

theorem intervalCutoff_compact (n : ℕ) : HasCompactSupport (intervalCutoff n) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (intervalCutoff_support n)

theorem intervalCutoff_locally_one {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n : ℕ in atTop, intervalCutoff n =ᶠ[𝓝 x] fun _ ↦ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / x) (2 / (1 - x)))
  refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 2 / x < (n : ℝ) + 4 := by linarith [le_max_left (2/x) (2/(1-x))]
  have hr : 2 / (1 - x) < (n : ℝ) + 4 := by linarith [le_max_right (2/x) (2/(1-x))]
  have hL : 1 < ((n : ℝ) + 4) * x - 1 := by
    linarith [(div_lt_iff₀ hx.1).mp hl]
  have hR : 1 < ((n : ℝ) + 4) * (1 - x) - 1 := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hx.2)).mp hr]
  have hLc : Continuous (fun t : ℝ ↦ ((n : ℝ) + 4) * t - 1) := by fun_prop
  have hRc : Continuous (fun t : ℝ ↦ ((n : ℝ) + 4) * (1 - t) - 1) := by fun_prop
  filter_upwards [hLc.continuousAt (Ioi_mem_nhds hL),
    hRc.continuousAt (Ioi_mem_nhds hR)] with t ht hu
  simp only [mem_preimage, mem_Ioi] at ht hu
  simp [intervalCutoff, transitionSide, Real.smoothTransition.one_of_one_le ht.le,
    Real.smoothTransition.one_of_one_le hu.le]

private theorem transitionDeriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : HasCompactSupport (deriv Real.smoothTransition) := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_Icc)
    intro x hx
    by_contra h
    have hs' : x < 0 ∨ 1 < x := by simp only [mem_Icc, not_and_or, not_le] at h; exact h
    apply hx
    rcases hs' with h0 | h1
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (show EqOn Real.smoothTransition (fun _ ↦ 0) (Iio 0) from
          fun _ hy ↦ Real.smoothTransition.zero_of_nonpos hy.le).eventuallyEq_of_mem
          (Iio_mem_nhds h0)
      simp [e.deriv_eq]
    · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 :=
        (show EqOn Real.smoothTransition (fun _ ↦ 1) (Ioi 1) from
          fun _ hy ↦ Real.smoothTransition.one_of_one_le hy.le).eventuallyEq_of_mem
          (Ioi_mem_nhds h1)
      simp [e.deriv_eq]
  obtain ⟨C, hC⟩ := (hs.continuous_deriv le_rfl).bounded_above_of_compact_support hc
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x ↦ hC x⟩

private theorem hasDerivAt_transitionSide (n : ℕ) (x : ℝ) :
    HasDerivAt (transitionSide n)
      (deriv Real.smoothTransition (((n : ℝ) + 4) * x - 1) * ((n : ℝ) + 4)) x := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable (by norm_num)
  have hl : HasDerivAt (fun y : ℝ ↦ ((n : ℝ) + 4) * y - 1) ((n : ℝ) + 4) x := by
    simpa [id_eq] using (((hasDerivAt_id x).const_mul ((n : ℝ) + 4)).sub_const 1)
  exact (hd _).hasDerivAt.comp x hl

private theorem transitionSide_mul_bound {u : ℝ → ℝ} {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hC' : ∀ x, |deriv Real.smoothTransition x| ≤ C)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, |u x| ≤ A * x)
    (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv (transitionSide n) x * u x| ≤ 2 * C * A := by
  have hP : 0 < (n : ℝ) + 4 := by positivity
  by_cases h : ((n : ℝ) + 4) * x ≤ 2
  · rw [(hasDerivAt_transitionSide n x).deriv, abs_mul, abs_mul, abs_of_nonneg hP.le]
    calc
      _ ≤ C * ((n : ℝ) + 4) * (A * x) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hC' _) hP.le) (hu x hx)
          (abs_nonneg _) (mul_nonneg hC hP.le)
      _ = C * A * (((n : ℝ) + 4) * x) := by ring
      _ ≤ 2 * C * A := by nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hC hA)]
  · have hn : 1 < ((n : ℝ) + 4) * x - 1 := by linarith
    have hc : Continuous (fun t : ℝ ↦ ((n : ℝ) + 4) * t - 1) := by fun_prop
    have hz : transitionSide n =ᶠ[𝓝 x] fun _ ↦ 1 := by
      filter_upwards [hc.continuousAt (Ioi_mem_nhds hn)] with t ht
      exact Real.smoothTransition.one_of_one_le (show 1 < ((n : ℝ) + 4) * t - 1 from ht).le
    rw [hz.deriv_eq]
    simp only [deriv_const, zero_mul, abs_zero]
    positivity

theorem smoothCutoff_control {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0)
    (h1 : u 1 = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
      |intervalCutoff n x * u x| ≤ B ∧ |deriv (fun t ↦ intervalCutoff n t * u t) x| ≤ B := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuous_deriv le_rfl).continuousOn (s := Icc (0 : ℝ) 1))
  have hAn : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  have huL (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |u x| ≤ A * x := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hu.differentiable (by norm_num) y) hA (by norm_num : (0 : ℝ) ∈ Icc 0 1) hx
    simpa [h0, Real.norm_eq_abs, abs_of_nonneg hx.1] using h
  have huR (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : |u x| ≤ A * (1 - x) := by
    have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hu.differentiable (by norm_num) y) hA (by norm_num : (1 : ℝ) ∈ Icc 0 1) hx
    have he : |x - 1| = 1 - x := by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; ring
    simpa [h1, Real.norm_eq_abs, he] using h
  obtain ⟨C, hCn, hC⟩ := transitionDeriv_bound
  let B := A + (2 * C * A + 2 * C * A)
  have hBA : A ≤ B := by dsimp [B]; nlinarith [mul_nonneg hCn hAn]
  refine ⟨B, hAn.trans hBA, fun n x hx ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨hn, hl⟩ := intervalCutoff_range n x
    rw [abs_mul, abs_of_nonneg hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans
      ((huL x hx).trans ((mul_le_of_le_one_right hAn hx.2).trans hBA))
  · let w := transitionSide n
    have hLin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa [id_eq] using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hdL := hasDerivAt_transitionSide n x
    have hdR := ((hasDerivAt_transitionSide n (1-x))).comp x hLin
    have hdu := (hu.differentiable (by norm_num) x).hasDerivAt
    have hde : deriv (fun t ↦ intervalCutoff n t * u t) x =
        (w x * w (1-x)) * deriv u x +
        (w x * (deriv w (1-x) * (-1)) + deriv w x * w (1-x)) * u x := by
      rw [show deriv w (1-x) = _ from (hasDerivAt_transitionSide n (1-x)).deriv,
        show deriv w x = _ from hdL.deriv]
      convert ((hdL.mul hdR).mul hdu).deriv using 1 <;> (first | rfl | (dsimp [w]; ring))
    have hxR : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hlt := transitionSide_mul_bound hAn hCn hC huL n x hx
    have hrt := transitionSide_mul_bound (u := fun y ↦ u (1-y)) hAn hCn hC
      (fun y hy ↦ by
        have hh := huR (1-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
        simpa using hh) n (1-x) hxR
    rw [show 1 - (1 - x) = x by ring] at hrt
    have hw (t : ℝ) : |w t| ≤ 1 := by
      dsimp [w, transitionSide]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [hde, add_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ((abs_add_le ..).trans (add_le_add ?_ ?_)))
    · rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hw x) (abs_nonneg _) (hw (1-x)))).trans (hA x hx)
    · rw [show w x * (deriv w (1-x) * (-1)) * u x =
          w x * (-1) * (deriv w (1-x) * u x) by ring, abs_mul, abs_mul, abs_neg, abs_one, mul_one]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw x)).trans hrt
    · rw [show deriv w x * w (1-x) * u x = w (1-x) * (deriv w x * u x) by ring, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw (1-x))).trans hlt

theorem tendsto_integral_Ioo_of_eventual_eq {g : ℕ → ℝ → ℝ} {u : ℝ → ℝ} {B : ℝ}
    (hg : ∀ n, Continuous (g n)) (hb : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, |g n x| ≤ B)
    (he : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, g n x = u x) :
    Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, g n x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, u x)) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun n ↦ (hg n).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    exact hb n x hx
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
    apply tendsto_const_nhds.congr'
    exact (he x hx).mono (fun n hn ↦ hn.symm)

theorem cutoff_converges {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0) (h1 : u 1 = 0) :
    let g := fun n t ↦ intervalCutoff n t * u t
    Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, g n x) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, u x)) ∧
    Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, (g n x)^2) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, u x ^ 2)) ∧
    Tendsto (fun n ↦ ∫ x in Ioo (0 : ℝ) 1, (deriv (g n) x)^2) atTop
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, (deriv u x)^2)) := by
  dsimp only
  let g (n : ℕ) (t : ℝ) := intervalCutoff n t * u t
  have hg (n : ℕ) : ContDiff ℝ 1 (g n) :=
    ((intervalCutoff_smooth n).of_le (by norm_num)).mul hu
  obtain ⟨B, hB, hB'⟩ := smoothCutoff_control hu h0 h1
  have he (x : ℝ) (hx : x ∈ Ioo 0 1) : ∀ᶠ n : ℕ in atTop, g n =ᶠ[𝓝 x] u := by
    filter_upwards [intervalCutoff_locally_one hx] with n hn
    filter_upwards [hn] with t ht
    simp [g, ht]
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_integral_Ioo_of_eventual_eq (fun n ↦ (hg n).continuous)
      (fun n x hx ↦ (hB' n x (Ioo_subset_Icc_self hx)).1)
      (fun x hx ↦ (he x hx).mono (fun _ hn ↦ hn.eq_of_nhds))
  · refine tendsto_integral_Ioo_of_eventual_eq (fun n ↦ (hg n).continuous.pow 2)
      (B := B^2) (fun n x hx ↦ ?_) (fun x hx ↦ (he x hx).mono (fun _ hn ↦ congrArg (fun t : ℝ ↦ t^2) hn.eq_of_nhds)) 
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).2 (hB' n x (Ioo_subset_Icc_self hx)).1
  · refine tendsto_integral_Ioo_of_eventual_eq (fun n ↦ ((hg n).continuous_deriv le_rfl).pow 2)
      (B := B^2) (fun n x hx ↦ ?_) (fun x hx ↦ (he x hx).mono (fun _ hn ↦ by rw [hn.deriv_eq]))
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hB).2 (hB' n x (Ioo_subset_Icc_self hx)).2

end

end PolyaCraft

namespace PolyaCraft

noncomputable section

def sineProfile (x : ℝ) : ℝ := Real.sin (Real.pi * x)

def parabolaProfile (x : ℝ) : ℝ := x * (1-x)/2

private theorem sineProfile_deriv (x : ℝ) :
    deriv sineProfile x = Real.pi * Real.cos (Real.pi*x) := by
  unfold sineProfile
  have hlin : HasDerivAt (fun y ↦ Real.pi * y) Real.pi x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul Real.pi
  change deriv (Real.sin ∘ fun y : ℝ ↦ Real.pi * y) x = _
  rw [((Real.hasDerivAt_sin _).comp x hlin).deriv, mul_comm]

private theorem parabolaProfile_deriv (x : ℝ) :
    deriv parabolaProfile x = 1/2-x := by
  unfold parabolaProfile
  exact (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).div_const 2).deriv.trans
    (by ring)

theorem sineProfile_moments :
    testMass sineProfile = 1/2 ∧ testEnergy sineProfile = Real.pi^2/2 := by
  have hπ := Real.pi_ne_zero
  constructor
  · unfold testMass sineProfile
    rw [← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_left (fun y ↦ Real.sin y ^ 2) hπ]
    simp [integral_sin_sq, hπ, div_eq_mul_inv] <;> ring
  · unfold testEnergy
    simp_rw [sineProfile_deriv, mul_pow, integral_const_mul]
    rw [← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_left (fun y ↦ Real.cos y ^ 2) hπ]
    simp [integral_cos_sq, hπ, div_eq_mul_inv] <;> ring

private theorem testMean_eq_of_deriv {v f : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x, HasDerivAt v (f x) x) :
    testMean f = v 1 - v 0 := by
  unfold testMean
  rw [← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hd x) (hc.intervalIntegrable _ _)

theorem parabolaProfile_moments :
    testMean parabolaProfile = 1/12 ∧ testMass parabolaProfile = 1/120 ∧
      testEnergy parabolaProfile = 1/12 := by
  refine ⟨?_, ?_, ?_⟩
  · have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y^2/4-y^3/6) (parabolaProfile x) x := by
      convert (((hasDerivAt_id' x).pow 2).div_const 4).sub
        (((hasDerivAt_id' x).pow 3).div_const 6) using 1 <;>
        (first | rfl | (unfold parabolaProfile; ring))
    rw [testMean_eq_of_deriv (by unfold parabolaProfile; fun_prop) h]
    norm_num
  · change testMean (fun x ↦ (parabolaProfile x)^2) = 1/120
    have h (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y^3/12-y^4/8+y^5/20) ((parabolaProfile x)^2) x := by
      convert ((((hasDerivAt_id' x).pow 3).div_const 12).sub
        (((hasDerivAt_id' x).pow 4).div_const 8)).add
        (((hasDerivAt_id' x).pow 5).div_const 20) using 1 <;>
        (first | rfl | (unfold parabolaProfile; ring))
    rw [testMean_eq_of_deriv (by unfold parabolaProfile; fun_prop) h]
    norm_num
  · unfold testEnergy
    simp_rw [parabolaProfile_deriv]
    rw [← intervalIntegral_eq_Ioo (by norm_num : (0 : ℝ) ≤ 1)]
    simpa using integral_midpoint_sq 0 1

private theorem cutoff_profile_support (n : ℕ) (f : ℝ → ℝ) :
    tsupport (fun x ↦ intervalCutoff n x * f x) ⊆ Ioo 0 1 :=
  tsupport_mul_subset_left.trans (intervalCutoff_tsupport n)

theorem exists_sharp_rayleigh_profile {q : ℝ} (hq : Real.pi^2 < q) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 1 ∧
      0 < testMass g ∧ testEnergy g / testMass g < q := by
  let g (n : ℕ) (x : ℝ) := intervalCutoff n x * sineProfile x
  have hs : ContDiff ℝ ∞ sineProfile := by unfold sineProfile; fun_prop
  have hconv := cutoff_converges (hs.of_le (by norm_num) : ContDiff ℝ 1 sineProfile)
    (by simp [sineProfile]) (by simp [sineProfile, Real.sin_pi])
  have hm : Tendsto (fun n ↦ testMass (g n)) atTop (𝓝 (1/2)) := by
    rw [← sineProfile_moments.1]
    exact hconv.2.1
  have he : Tendsto (fun n ↦ testEnergy (g n)) atTop (𝓝 (Real.pi^2/2)) := by
    rw [← sineProfile_moments.2]
    exact hconv.2.2
  have hr : Tendsto (fun n ↦ testEnergy (g n) / testMass (g n)) atTop (𝓝 (Real.pi^2)) := by
    rw [← show (Real.pi^2/2)/(1/2) = Real.pi^2 by ring]
    exact he.div hm (by norm_num)
  obtain ⟨n, hp, hq'⟩ := (((tendsto_order.1 hm).1 _ (by norm_num : (0 : ℝ) < 1/2)).and
    ((tendsto_order.1 hr).2 _ hq)).exists
  exact ⟨g n, (intervalCutoff_smooth n).mul hs, cutoff_profile_support n _, hp, hq'⟩

theorem exists_sharp_torsion_profiles {q : ℝ} (hq : q < 1/12) :
    ∃ g k : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo 0 1 ∧ ContDiff ℝ ∞ k ∧
      tsupport k ⊆ Ioo 0 1 ∧ 0 < testMass g ∧ 0 < testMass k ∧ 0 < testEnergy k ∧
      q < (testMean g)^2 / testMass g * ((testMean k)^2 / testEnergy k) := by
  let g := intervalCutoff
  let k (n : ℕ) (x : ℝ) := intervalCutoff n x * parabolaProfile x
  have hk : ContDiff ℝ ∞ parabolaProfile := by unfold parabolaProfile; fun_prop
  have hkc := cutoff_converges (hk.of_le (by norm_num) : ContDiff ℝ 1 parabolaProfile)
    (by norm_num [parabolaProfile]) (by norm_num [parabolaProfile])
  have hkI : Tendsto (fun n ↦ testMean (k n)) atTop (𝓝 (1/12)) := by
    rw [← parabolaProfile_moments.1]
    exact hkc.1
  have hkM : Tendsto (fun n ↦ testMass (k n)) atTop (𝓝 (1/120)) := by
    rw [← parabolaProfile_moments.2.1]
    exact hkc.2.1
  have hkE : Tendsto (fun n ↦ testEnergy (k n)) atTop (𝓝 (1/12)) := by
    rw [← parabolaProfile_moments.2.2]
    exact hkc.2.2
  have hone : testMean (fun _ ↦ (1 : ℝ)) = 1 := by
    simp [testMean, Measure.real, Real.volume_Ioo]
  have hgI : Tendsto (fun n ↦ testMean (g n)) atTop (𝓝 1) := by
    rw [← hone]
    exact tendsto_integral_Ioo_of_eventual_eq (fun n ↦ (intervalCutoff_smooth n).continuous)
      (B := 1) (fun n x _ ↦ by
        rw [abs_of_nonneg (intervalCutoff_range n x).1]
        exact (intervalCutoff_range n x).2)
      (fun _ hx ↦ (intervalCutoff_locally_one hx).mono (fun _ hn ↦ hn.eq_of_nhds))
  have hgM : Tendsto (fun n ↦ testMass (g n)) atTop (𝓝 1) := by
    rw [← hone]
    exact tendsto_integral_Ioo_of_eventual_eq (fun n ↦ (intervalCutoff_smooth n).continuous.pow 2)
      (B := 1) (fun n x _ ↦ by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ (intervalCutoff_range n x).1 (intervalCutoff_range n x).2)
      (fun _ hx ↦ (intervalCutoff_locally_one hx).mono (fun _ hn ↦
        (congrArg (fun t : ℝ ↦ t^2) hn.eq_of_nhds).trans (one_pow _)))
  have ht1 := (hgI.pow 2).div hgM (by norm_num)
  have ht2 := (hkI.pow 2).div hkE (by norm_num)
  have ht : Tendsto (fun n ↦ (testMean (g n))^2 / testMass (g n) *
      ((testMean (k n))^2 / testEnergy (k n))) atTop (𝓝 (1/12)) := by
    convert ht1.mul ht2 using 1 <;> norm_num
  have hpg := (tendsto_order.1 hgM).1 0 (by norm_num)
  have hpk := (tendsto_order.1 hkM).1 0 (by norm_num)
  have hpe := (tendsto_order.1 hkE).1 0 (by norm_num)
  obtain ⟨n, hpg, hpk, hpe, hqt⟩ := (hpg.and (hpk.and (hpe.and ((tendsto_order.1 ht).1 q hq)))).exists
  exact ⟨g n, k n, intervalCutoff_smooth n, intervalCutoff_tsupport n,
    (intervalCutoff_smooth n).mul hk, cutoff_profile_support n _, hpg, hpk, hpe, hqt⟩

end

end PolyaCraft

namespace PolyaCraft

open OMA.S_arxiv_2406_01778

noncomputable section

private theorem firstEigenvalue_le_test {Ω : Set Plane} {u : Plane → ℝ}
    (hu : DirichletTest Ω u) : firstEigenvalue Ω ≤ energy Ω u / squaredMass Ω u := by
  unfold firstEigenvalue
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro q ⟨v, hv, rfl⟩
    exact div_nonneg (energy_nonnegative Ω v) hv.2.2.2.le
  · exact ⟨u, hu, rfl⟩

private theorem firstEigenvalue_ge_strip {L : ℝ} (hL : 0 < L) {Ω : Set Plane}
    (hs : Ω ⊆ rectangle L 1) {u : Plane → ℝ} (hu : DirichletTest Ω u) :
    Real.pi^2 ≤ firstEigenvalue Ω := by
  unfold firstEigenvalue
  refine le_csInf ?_ ?_
  · exact ⟨energy Ω u / squaredMass Ω u, u, hu, rfl⟩
  · rintro q ⟨v, hv, rfl⟩
    exact (le_div_iff₀ hv.2.2.2).2 (unit_strip_energy hL hs hv)

private def torsionValues (Ω : Set Plane) : Set ℝ :=
  {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
    q = (∫ x in Ω, u x)^2 / energy Ω u}

private theorem underGraph_torsionValues_le {L : ℝ} {h : ℝ → ℝ} (hh : Continuous h)
    (hb : Bornology.IsBounded (underGraph L h)) (hh' : ∀ x ∈ Ioo 0 L, 0 ≤ h x)
    {q : ℝ} (hq : q ∈ torsionValues (underGraph L h)) :
    q ≤ ∫ x in Ioo 0 L, (h x)^3/12 := by
  obtain ⟨u, hu, hE, rfl⟩ := hq
  exact (div_le_iff₀ hE).2 (underGraph_torsion_bound hh hb hh' hu)

theorem sharpness_lower_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Set Plane, IsConvexDomain Ω ∧
      polyaFunctional Ω < Real.pi^2/24 + ε := by
  -- Thin triangle / inner rectangle test; see Bañuelos–Mariano, arXiv:2406.01778, Proposition 5.2.
  let C := Real.pi^2 + 24*ε
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨f, hf, hfs, hfm, hfC⟩ :=
    exists_sharp_rayleigh_profile (q := C) (by dsimp [C]; linarith)
  let q := testEnergy f / testMass f
  have hq : 0 ≤ q := div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hfm.le
  have hqC : q < C := hfC
  let d := min (1/2 : ℝ) ((C-q)/(4*C))
  have hdp : 0 < d := lt_min (by norm_num) (div_pos (sub_pos.mpr hqC) (by positivity))
  have hdu : d ≤ 1/2 := min_le_left _ _
  let H := 1-d
  have hHp : 0 < H := by dsimp [H]; linarith
  have hHu : H ≤ 1 := by dsimp [H]; linarith
  have hdC : d * (4*C) ≤ C-q :=
    (le_div_iff₀ (by positivity : 0 < 4*C)).1 (min_le_right _ _)
  have hv : q/H^2 < C := by
    apply (div_lt_iff₀ (by positivity)).2
    dsimp [H]
    nlinarith only [hdC, hqC, mul_nonneg hC.le (sq_nonneg d)]
  let gap := C-q/H^2
  have hgap : 0 < gap := sub_pos.mpr hv
  let w := 1+Real.sqrt (q/gap)
  have hwp : 0 < w := by dsimp [w]; positivity
  have hwt : q/w^2 < gap := by
    have hs := Real.sq_sqrt (div_nonneg hq hgap.le)
    have hstrong : q/gap < w^2 := by
      dsimp [w]
      nlinarith only [hs, Real.sqrt_nonneg (q/gap)]
    have hm := (div_lt_iff₀ hgap).1 hstrong
    exact (div_lt_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hm)
  let L := w/d
  have hL : 0 < L := div_pos hwp hdp
  let X := L*d
  have hXp : 0 < X := mul_pos hL hdp
  have hXeq : X = w := by dsimp [X,L]; field_simp
  let Ω := taper L
  let u := productTest X H f f
  have hs : rectangle X H ⊆ Ω := taper_contains_rect hL (hdu.trans (by norm_num))
  have hu : DirichletTest Ω u := product_dirichletTest hXp hHp hHu hs hf hf hfs hfs hfm hfm
  have hE : 0 < energy Ω u := (mul_pos (sq_pos_of_pos Real.pi_pos) hu.2.2.2).trans_le
    (unit_strip_energy hL (taper_inside hL) hu)
  have hRay : energy Ω u / squaredMass Ω u = q/X^2 + q/H^2 := by
    change energy Ω (productTest X H f f) / squaredMass Ω (productTest X H f f) = _
    rw [product_test_energy hXp hHp hHu hs (hf.of_le (by norm_num)) (hf.of_le (by norm_num)) hfs hfs,
      product_test_mass hXp hHp hHu hs hf.continuous hf.continuous hfs hfs]
    dsimp [q]
    field_simp <;> ring
  have hRay' : energy Ω u / squaredMass Ω u < C := by
    rw [hRay, hXeq]
    dsimp only [gap] at hwt
    linarith only [hwt]
  have hdom := taper_domain hL
  have ht {r : ℝ} (hr : r ∈ torsionValues Ω) : r ≤ L/48 := by
    have hp (x : ℝ) (hx : x ∈ Ioo 0 L) : 0 ≤ 1 - x/L :=
      sub_nonneg.mpr ((div_le_one hL).2 hx.2.le)
    exact (underGraph_torsionValues_le (by fun_prop) hdom.2.2.1 hp hr).trans_eq
      (taper_torsion_coeff hL)
  have hm : (∫ p in Ω, u p)^2 / energy Ω u ∈ torsionValues Ω := ⟨u, hu, hE, rfl⟩
  have hT : torsionalRigidity Ω ≤ L/48 := csSup_le ⟨_, hm⟩ (fun _ ↦ ht)
  have hT0 : 0 ≤ torsionalRigidity Ω :=
    (div_nonneg (sq_nonneg _) hE.le).trans (le_csSup (s := torsionValues Ω) ⟨_, fun _ ↦ ht⟩ hm)
  have hF : polyaFunctional Ω ≤ (energy Ω u / squaredMass Ω u)/24 := by
    unfold polyaFunctional
    rw [show (volume Ω).toReal = L/2 from taper_area hL]
    calc
      _ ≤ ((energy Ω u / squaredMass Ω u) * (L/48))/(L/2) :=
        div_le_div_of_nonneg_right (mul_le_mul (firstEigenvalue_le_test hu) hT hT0
          (div_nonneg hE.le hu.2.2.2.le)) (by positivity)
      _ = _ := by field_simp <;> ring
  refine ⟨Ω, hdom, hF.trans_lt ?_⟩
  dsimp [C] at hRay'
  linarith

theorem sharpness_upper_witness {ε : ℝ} (hε : 0 < ε) :
    ∃ Ω : Set Plane, IsConvexDomain Ω ∧
      Real.pi^2/12 - ε < polyaFunctional Ω := by
  -- Long rectangle product trial, with a horizontal cutoff and the vertical parabola.
  -- See Zikang Deng, arXiv:2609.13221, Section 6, for the rectangular limit.
  let q := 1/12 - ε/Real.pi^2
  have hq : q < 1/12 := sub_lt_self _ (div_pos hε (by positivity))
  obtain ⟨g,k,hg,hgs,hk,hks,hgm,hkm,hke,hq'⟩ := exists_sharp_torsion_profiles hq
  let N := (testMean g * testMean k)^2
  let D := testMass g * testEnergy k
  let J := testEnergy g * testMass k
  have hD : 0 < D := mul_pos hgm hke
  have hl : q < N/D := by
    have he : N/D = (testMean g)^2/testMass g * ((testMean k)^2/testEnergy k) := by
      dsimp [N,D]; field_simp <;> ring
    exact he.symm ▸ hq'
  let lengths (n : ℕ) : ℝ := (n : ℝ)+1
  have hlp (n : ℕ) : 0 < lengths n := by dsimp [lengths]; positivity
  have hl' : Tendsto lengths atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp [lengths]; linarith) tendsto_natCast_atTop_atTop
  have hI : Tendsto (fun n ↦ (lengths n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl'
  have hZ : Tendsto (fun n ↦ D + J/(lengths n)^2) atTop (𝓝 D) := by
    simpa only [div_eq_mul_inv, inv_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      add_zero] using (tendsto_const_nhds (x := D)).add ((hI.pow 2).const_mul J)
  have hQ : Tendsto (fun n ↦ N/(D + J/(lengths n)^2)) atTop (𝓝 (N/D)) :=
    tendsto_const_nhds.div hZ hD.ne'
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hQ).1 q hl).exists
  let L := lengths n
  have hL : 0 < L := hlp n
  let Ω := rectangle L 1
  let u := productTest L 1 g k
  have hu : DirichletTest Ω u :=
    product_dirichletTest hL zero_lt_one le_rfl Subset.rfl hg hk hgs hks hgm hkm
  have hE : 0 < energy Ω u := (mul_pos (sq_pos_of_pos Real.pi_pos) hu.2.2.2).trans_le
    (unit_strip_energy hL Subset.rfl hu)
  have hdom := rectangle_domain hL zero_lt_one le_rfl
  have hbd {r : ℝ} (hr : r ∈ torsionValues Ω) : r ≤ L/12 :=
    (underGraph_torsionValues_le continuous_const hdom.2.2.1 (fun _ _ ↦ zero_le_one) hr).trans_eq
      (rectangle_torsion_coeff L hL)
  have hTm : (∫ p in Ω, u p)^2 / energy Ω u ≤ torsionalRigidity Ω :=
    le_csSup (s := torsionValues Ω) ⟨_, fun _ ↦ hbd⟩ ⟨u, hu, hE, rfl⟩
  have hΛ := firstEigenvalue_ge_strip hL (Ω := Ω) Subset.rfl hu
  have htrial : (∫ p in Ω, u p)^2 / energy Ω u / L = N/(D + J/L^2) := by
    change _ ^ 2 / energy Ω (productTest L 1 g k) / L = _
    rw [product_test_mean hL zero_lt_one le_rfl (Ω := Ω) Subset.rfl hg.continuous hk.continuous hgs hks,
      product_test_energy hL zero_lt_one le_rfl (Ω := Ω) Subset.rfl
        (hg.of_le (by norm_num)) (hk.of_le (by norm_num)) hgs hks]
    have hJ : 0 ≤ J := mul_nonneg (integral_nonneg (fun _ ↦ sq_nonneg _)) hkm.le
    have hK : 0 < D+J/L^2 := add_pos_of_pos_of_nonneg hD (by positivity)
    have hK' : 0 < 1/L*J+L*D := add_pos_of_nonneg_of_pos (by positivity) (mul_pos hL hD)
    simp only [mul_one, div_one]
    rw [show 1/L * testEnergy g * testMass k = 1/L * J from mul_assoc ..,
      show L * testMass g * testEnergy k = L*D from mul_assoc ..]
    dsimp [N]
    field_simp [hK.ne', hK'.ne', hL.ne'] <;> ring
  have hF : Real.pi^2 * ((∫ p in Ω, u p)^2 / energy Ω u / L) ≤ polyaFunctional Ω := by
    unfold polyaFunctional
    rw [show (volume Ω).toReal = L from by simpa using rectangle_area hL zero_lt_one le_rfl,
      ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hL.le
    exact mul_le_mul hΛ hTm (div_nonneg (sq_nonneg _) hE.le)
      ((sq_nonneg Real.pi).trans hΛ)
  refine ⟨Ω, hdom, ?_⟩
  calc
    _ = Real.pi^2*q := by dsimp [q]; field_simp
    _ < Real.pi^2*((∫ p in Ω, u p)^2 / energy Ω u / L) := by
      rw [htrial]
      exact mul_lt_mul_of_pos_left hn (by positivity)
    _ ≤ _ := hF

theorem polya_endpoints_approachable :
    ∀ ε : ℝ, 0 < ε → ∃ A B : Set Plane, IsConvexDomain A ∧ IsConvexDomain B ∧
      polyaFunctional A < Real.pi ^ 2 / 24 + ε ∧ Real.pi ^ 2 / 12 - ε < polyaFunctional B := by
  intro ε hε
  obtain ⟨A, hA, hA'⟩ := sharpness_lower_witness hε
  obtain ⟨B, hB, hB'⟩ := sharpness_upper_witness hε
  exact ⟨A, B, hA, hB, hA', hB'⟩

end

end PolyaCraft
end SharpnessWitnesses

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_01778.main :=
  ⟨fun _ hΩ => PlanarPolya.sharp_bounds hΩ, PolyaCraft.polya_endpoints_approachable⟩
