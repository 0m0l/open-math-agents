import OMAStatements.S_mo_396756
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.TietzeExtension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory Metric Filter Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal NNReal

namespace Mo396756

open scoped Classical
open OMA.S_mo_396756

/-! ### Section 1: Laplacian, integration by parts, and fundamental solution on `ℝ³` -/

private lemma finrank_point : Module.finrank ℝ Point = 3 := by simp [Point]

private noncomputable def eBasis (i : Fin 3) : Point :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

private lemma norm_eBasis (i : Fin 3) : ‖eBasis i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i

private lemma inner_eBasis (x : Point) (i : Fin 3) : ⟪x, eBasis i⟫_ℝ = x.ofLp i := by
  simp [eBasis, EuclideanSpace.basisFun_apply, PiLp.inner_apply, PiLp.single_apply]

private lemma sum_sq_point (x : Point) : ∑ i : Fin 3, (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp

private lemma lineDeriv2_eq_iteratedFDeriv {φ : Point → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i : Fin 3) (x : Point) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => φ (x + s • eBasis i)) t) 0 =
      iteratedFDeriv ℝ 2 φ x ![eBasis i, eBasis i] := by
  have hd1 : ∀ t : ℝ, deriv (fun s : ℝ => φ (x + s • eBasis i)) t =
      fderiv ℝ φ (x + t • eBasis i) (eBasis i) := fun t =>
    ((hφ.differentiable (by simp) (x + t • eBasis i)).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (eBasis i)).const_add x)).deriv
  simp_rw [hd1]
  have hf' : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have h1 : HasDerivAt (fun t : ℝ => x + t • eBasis i) (eBasis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eBasis i)).const_add x
  have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • eBasis i))
      (fderiv ℝ (fderiv ℝ φ) x (eBasis i)) 0 := by
    have hdf : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (x + (0 : ℝ) • eBasis i) := by
      simpa using (hf'.differentiable one_ne_zero x).hasFDerivAt
    exact hdf.comp_hasDerivAt 0 h1
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ φ (x + t • eBasis i) (eBasis i))
      (fderiv ℝ (fderiv ℝ φ) x (eBasis i) (eBasis i)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (eBasis i)).hasFDerivAt.comp_hasDerivAt 0 h2
  rw [h3.deriv, iteratedFDeriv_two_apply]; rfl

private lemma laplacian_eq_sum_lineDeriv {φ : Point → ℝ} (hφ : ContDiff ℝ 2 φ) (x : Point) :
    Laplacian.laplacian φ x =
      ∑ i : Fin 3, deriv (fun t : ℝ => deriv (fun s : ℝ => φ (x + s • eBasis i)) t) 0 := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
  exact Finset.sum_congr rfl fun i _ => (lineDeriv2_eq_iteratedFDeriv hφ i x).symm

private lemma continuous_laplacian {φ : Point → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Laplacian.laplacian φ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact continuous_finsetSum _ fun i _ =>
    (hφ.continuous_iteratedFDeriv (by simp)).eval_const _

private lemma laplacian_eq_zero_of_notMem_tsupport {φ : Point → ℝ} {x : Point}
    (hx : x ∉ tsupport φ) : Laplacian.laplacian φ x = 0 := by
  have h0 : φ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hx,
      fun w hw => image_eq_zero_of_notMem_tsupport hw⟩
  have h00 : Laplacian.laplacian (0 : Point → ℝ) x = 0 := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (0 : Point → ℝ)
      (EuclideanSpace.basisFun (Fin 3) ℝ)) x]
    simp
  rw [(laplacian_congr_nhds h0).eq_of_nhds, h00]

private lemma hasCompactSupport_laplacian {φ : Point → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (Laplacian.laplacian φ) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hx =>
    by_contra fun hx' => hx (laplacian_eq_zero_of_notMem_tsupport hx')

private lemma tsupport_laplacian_subset {φ : Point → ℝ} :
    tsupport (Laplacian.laplacian φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx => by_contra fun hx' => hx (laplacian_eq_zero_of_notMem_tsupport hx'))
    (isClosed_tsupport φ)

private lemma continuous_add_smul_pt (x₀ : Point) (r : ℝ) :
    Continuous (fun ξ : Point => x₀ + r • ξ) :=
  continuous_const.add (continuous_const_smul r)

private lemma measurable_add_smul_pt (x₀ : Point) (r : ℝ) :
    Measurable (fun ξ : Point => x₀ + r • ξ) :=
  (continuous_add_smul_pt x₀ r).measurable

private lemma laplacian_const (c : ℝ) : Laplacian.laplacian (fun _ : Point => c) = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  ext x
  have h0 : iteratedFDeriv ℝ 2 (fun _ : Point => c) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]; rfl
  simp [h0]

private lemma ibp_1d_twice {u v : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hsupp : HasCompactSupport v) :
    ∫ t : ℝ, u t * deriv (deriv v) t = ∫ t : ℝ, deriv (deriv u) t * v t := by
  have step1 : ∀ (a b : ℝ → ℝ), ContDiff ℝ 1 a → ContDiff ℝ 1 b → HasCompactSupport b →
      ∫ t : ℝ, a t * deriv b t = - ∫ t : ℝ, deriv a t * b t := by
    intro a b ha hb hsb
    have hmul : HasCompactSupport (a * b) := hsb.mul_left
    obtain ⟨R, hR⟩ := hmul.isCompact.isBounded.subset_closedBall (0 : ℝ)
    have htop : Tendsto (a * b) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop R] with t ht
        symm; exact image_eq_zero_of_notMem_tsupport fun hm =>
          not_le.mpr ht ((abs_le.mp (by simpa using hR hm)).2))
    have hbot : Tendsto (a * b) atBot (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_lt_atBot (-R)] with t ht
        symm; exact image_eq_zero_of_notMem_tsupport fun hm =>
          not_le.mpr ht ((abs_le.mp (by simpa using hR hm)).1))
    have h := integral_mul_deriv_eq_deriv_mul
      (fun x _ => (ha.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => (hb.differentiable one_ne_zero x).hasDerivAt)
      ((ha.continuous.mul (hb.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
        hsb.deriv.mul_left)
      (((ha.continuous_deriv le_rfl).mul hb.continuous).integrable_of_hasCompactSupport
        hsb.mul_left)
      hbot htop
    simpa using h
  have hu1 : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have hv1 : ContDiff ℝ 1 (deriv v) := (contDiff_succ_iff_deriv.mp hv).2.2
  rw [step1 u (deriv v) (hu.of_le one_le_two) hv1 hsupp.deriv,
    step1 (deriv u) v hu1 (hv.of_le one_le_two) hsupp, neg_neg]

private lemma integral_point_coord (i : Fin 3) {F : Point → ℝ} (hF : Integrable F volume) :
    ∫ x : Point, F x =
      ∫ y : (Fin 2 → ℝ), ∫ t : ℝ, F (WithLp.toLp 2 (i.insertNth t y)) := by
  let e1 := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  let e2 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have mp1 : MeasurePreserving e1 volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have mp2 : MeasurePreserving e2 (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have mp := mp1.comp mp2
  have hFi : Integrable (fun p => F (e1 (e2 p))) (volume.prod volume) :=
    (mp.integrable_comp_emb (e1.measurableEmbedding.comp e2.measurableEmbedding)).mpr hF
  rw [← mp.integral_comp (e1.measurableEmbedding.comp e2.measurableEmbedding) F]
  exact MeasureTheory.integral_prod_symm (fun p => F (e1 (e2 p))) hFi

private lemma insertNth_eq_add_smul (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    (WithLp.toLp 2 (i.insertNth t y) : Point) =
      WithLp.toLp 2 (i.insertNth 0 y) + t • eBasis i := by
  ext j
  simp only [eBasis, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply]
  rcases eq_or_ne j i with rfl | hne
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [Fin.insertNth_apply_succAbove, hne]

private lemma ibp_laplacian {ψ φ : Point → ℝ} (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) :
    ∫ x : Point, ψ x * Laplacian.laplacian φ x =
      ∫ x : Point, Laplacian.laplacian ψ x * φ x := by
  have hintL : ∀ i : Fin 3, Integrable (fun x : Point =>
      ψ x * iteratedFDeriv ℝ 2 φ x ![eBasis i, eBasis i]) volume := fun i =>
    (hψ.continuous.mul ((hφ.continuous_iteratedFDeriv (by simp)).eval_const _))
      |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun x hx =>
          by_contra fun hx' => hx (by
            have h0 : φ =ᶠ[𝓝 x] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport φ)ᶜ, (isClosed_tsupport φ).isOpen_compl.mem_nhds hx',
                fun w hw => image_eq_zero_of_notMem_tsupport hw⟩
            have hi := (h0.iteratedFDeriv ℝ 2).eq_of_nhds
            simp [hi]))
  have hintR : ∀ i : Fin 3, Integrable (fun x : Point =>
      iteratedFDeriv ℝ 2 ψ x ![eBasis i, eBasis i] * φ x) volume := fun i =>
    (((hψ.continuous_iteratedFDeriv (by simp)).eval_const _).mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hsupp.mul_left
  have hlhs : (fun x => ψ x * Laplacian.laplacian φ x) =
      fun x => ∑ i : Fin 3, ψ x * iteratedFDeriv ℝ 2 φ x ![eBasis i, eBasis i] := by
    ext x
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis φ
      (EuclideanSpace.basisFun (Fin 3) ℝ)) x, Finset.mul_sum]; rfl
  have hrhs : (fun x => Laplacian.laplacian ψ x * φ x) =
      fun x => ∑ i : Fin 3, iteratedFDeriv ℝ 2 ψ x ![eBasis i, eBasis i] * φ x := by
    ext x
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis ψ
      (EuclideanSpace.basisFun (Fin 3) ℝ)) x, Finset.sum_mul]; rfl
  rw [hlhs, hrhs, integral_finsetSum _ fun i _ => hintL i, integral_finsetSum _ fun i _ => hintR i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_point_coord i (hintL i), integral_point_coord i (hintR i)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  let x0 : Point := WithLp.toLp 2 (i.insertNth 0 y)
  have hsh : ∀ (g : Point → ℝ), ContDiff ℝ 2 g → ∀ t : ℝ,
      iteratedFDeriv ℝ 2 g (x0 + t • eBasis i) ![eBasis i, eBasis i] =
        deriv (deriv (fun s => g (x0 + s • eBasis i))) t := by
    intro g hg t
    rw [← lineDeriv2_eq_iteratedFDeriv hg i (x0 + t • eBasis i)]
    have h1 : ∀ τ, deriv (fun s => g ((x0 + t • eBasis i) + s • eBasis i)) τ =
        deriv (fun s => g (x0 + s • eBasis i)) (τ + t) := fun τ => by
      have : (fun s => g ((x0 + t • eBasis i) + s • eBasis i)) =
          (fun s => g (x0 + (s + t) • eBasis i)) := by
        ext s; congr 1; rw [add_smul, add_comm (s • _) (t • _), add_assoc]
      rw [this, ← deriv_comp_add_const]
    simp_rw [h1]; rw [deriv_comp_add_const, zero_add]
  dsimp only
  rw [integral_congr_ae (ae_of_all _ fun t => show
        ψ (WithLp.toLp 2 (i.insertNth t y)) *
          iteratedFDeriv ℝ 2 φ (WithLp.toLp 2 (i.insertNth t y)) ![eBasis i, eBasis i] =
        ψ (x0 + t • eBasis i) * deriv (deriv (fun s => φ (x0 + s • eBasis i))) t by
        rw [insertNth_eq_add_smul i, hsh φ hφ t]),
    integral_congr_ae (ae_of_all _ fun t => show
        iteratedFDeriv ℝ 2 ψ (WithLp.toLp 2 (i.insertNth t y)) ![eBasis i, eBasis i] *
          φ (WithLp.toLp 2 (i.insertNth t y)) =
        deriv (deriv (fun s => ψ (x0 + s • eBasis i))) t * φ (x0 + t • eBasis i) by
        rw [insertNth_eq_add_smul i, hsh ψ hψ t])]
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Point)
  have hsupp_line : HasCompactSupport (fun t : ℝ => φ (x0 + t • eBasis i)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + ‖x0‖)) (b := R + ‖x0‖))
      fun t ht => abs_le.mp <| by
        have hmem : ‖x0 + t • eBasis i‖ ≤ R :=
          mem_closedBall_zero_iff.mp (hR (subset_tsupport φ ht))
        have h1 : ‖t • eBasis i‖ ≤ ‖x0 + t • eBasis i‖ + ‖x0‖ := by
          have := norm_sub_le (x0 + t • eBasis i) x0
          rwa [add_sub_cancel_left] at this
        rw [norm_smul, Real.norm_eq_abs, norm_eBasis, mul_one] at h1; linarith
  exact ibp_1d_twice
    (hψ.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
    (hφ.comp (contDiff_const.add (contDiff_id.smul contDiff_const)))
    hsupp_line

private lemma laplacian_normSq_comp {g : ℝ → ℝ} (hg : ContDiff ℝ 2 (fun z : Point => g (‖z‖ ^ 2)))
    {g1 g2 : ℝ → ℝ} (hd1 : ∀ r, 0 ≤ r → HasDerivAt g (g1 r) r)
    (hd2 : ∀ r, 0 ≤ r → HasDerivAt g1 (g2 r) r) (x : Point) :
    Laplacian.laplacian (fun z : Point => g (‖z‖ ^ 2)) x =
      6 * g1 (‖x‖ ^ 2) + 4 * ‖x‖ ^ 2 * g2 (‖x‖ ^ 2) := by
  rw [laplacian_eq_sum_lineDeriv hg x]
  have hnorm : ∀ (i : Fin 3) (s : ℝ),
      ‖x + s • eBasis i‖ ^ 2 = ‖x‖ ^ 2 + 2 * x.ofLp i * s + s ^ 2 := fun i s => by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eBasis, one_pow,
      mul_one, real_inner_smul_right, inner_eBasis]; ring
  have hterm : ∀ i : Fin 3,
      deriv (fun t : ℝ => deriv (fun s : ℝ => g (‖x + s • eBasis i‖ ^ 2)) t) 0 =
        2 * g1 (‖x‖ ^ 2) + 4 * (x.ofLp i) ^ 2 * g2 (‖x‖ ^ 2) := fun i => by
    let q : ℝ → ℝ := fun s => ‖x‖ ^ 2 + 2 * x.ofLp i * s + s ^ 2
    have hq : ∀ s, 0 ≤ q s := fun s => by dsimp [q]; rw [← hnorm i s]; exact sq_nonneg _
    have hq' : ∀ s, HasDerivAt q (2 * x.ofLp i + 2 * s) s := fun s => by
      have h1 := ((hasDerivAt_id s).const_mul (2 * x.ofLp i)).const_add (‖x‖ ^ 2)
      have h2 := hasDerivAt_pow 2 s
      exact (h1.add h2).congr_deriv (by ring)
    have h1 : ∀ t, deriv (fun s => g (‖x + s • eBasis i‖ ^ 2)) t =
        g1 (q t) * (2 * x.ofLp i + 2 * t) := fun t => by
      simp_rw [hnorm i]; exact ((hd1 (q t) (hq t)).comp t (hq' t)).deriv
    simp_rw [h1]
    have hq0 : q 0 = ‖x‖ ^ 2 := by simp [q]
    have hlin : HasDerivAt (fun t : ℝ => 2 * x.ofLp i + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x.ofLp i)
    have h2 : HasDerivAt (fun t => g1 (q t) * (2 * x.ofLp i + 2 * t))
        ((g2 (q 0) * (2 * x.ofLp i + 2 * 0)) * (2 * x.ofLp i + 2 * 0) + g1 (q 0) * 2) 0 :=
      ((hd2 (q 0) (hq 0)).comp 0 (hq' 0)).mul hlin
    rw [h2.deriv, hq0]; ring
  simp_rw [hterm]
  have hs := sum_sq_point x
  simp only [Fin.sum_univ_three] at hs ⊢
  linear_combination 4 * g2 (‖x‖ ^ 2) * hs

/-! ### Radial integrability and fundamental solution -/

private noncomputable def vBall1 : ℝ := (volume (ball (0 : Point) 1)).toReal

private lemma vBall1_pos : 0 < vBall1 :=
  ENNReal.toReal_pos (measure_ball_pos volume (0 : Point) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma volume_closedBall_point (x : Point) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ 3 * vBall1) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_point, vBall1,
    ENNReal.ofReal_mul (pow_nonneg hr 3), ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private lemma lintegral_inv_norm_sq_closedBall (x : Point) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in closedBall x R, ENNReal.ofReal (‖x - y‖⁻¹ ^ 2) ≤
      ENNReal.ofReal (8 * vBall1 * R) := by
  classical
  have hv1 : 0 < vBall1 := vBall1_pos
  let A : ℕ → Set Point := fun k =>
    closedBall x (R * (2⁻¹ : ℝ) ^ k) \ closedBall x (R * (2⁻¹ : ℝ) ^ (k + 1))
  have hsub : closedBall x R \ {x} ⊆ ⋃ k : ℕ, A k := by
    intro y ⟨hyR, hyx⟩
    have hdpos : 0 < dist y x := dist_pos.mpr hyx
    have htend : Tendsto (fun k : ℕ => R * (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
        (by positivity) (by norm_num)).comp (tendsto_add_atTop_nat 1)
      simpa using h0.const_mul R
    have hex : ∃ k : ℕ, R * (2⁻¹ : ℝ) ^ (k + 1) < dist y x :=
      ((tendsto_order.mp htend).2 _ hdpos).exists
    let k := Nat.find hex
    refine mem_iUnion.mpr ⟨k, ?_, not_le.mpr (Nat.find_spec hex)⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hkp
    · simpa [hk0] using hyR
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
      have hmin := Nat.find_min hex (show m < k by omega)
      rw [hm] at ⊢; exact not_lt.mp hmin
  have hnull : volume ({x} : Set Point) = 0 := measure_singleton x
  have hrest : volume.restrict (closedBall x R \ {x}) = volume.restrict (closedBall x R) :=
    Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by simp, measure_mono_null (fun y ⟨hy1, hy2⟩ =>
        by_contra fun hne => hy2 ⟨hy1, hne⟩) hnull⟩)
  rw [← hrest]
  calc ∫⁻ y in closedBall x R \ {x}, ENNReal.ofReal (‖x - y‖⁻¹ ^ 2)
      ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖⁻¹ ^ 2) :=
        (lintegral_mono_set hsub).trans (lintegral_iUnion_le _ _)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (4 * vBall1 * R * (2⁻¹ : ℝ) ^ k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hrk : 0 < R * (2⁻¹ : ℝ) ^ (k + 1) := by positivity
        have hbd : ∀ y ∈ A k, ENNReal.ofReal (‖x - y‖⁻¹ ^ 2) ≤
            ENNReal.ofReal ((R * (2⁻¹ : ℝ) ^ (k + 1))⁻¹ ^ 2) := fun y ⟨_, hy2⟩ => by
          have hlt : R * (2⁻¹ : ℝ) ^ (k + 1) < ‖x - y‖ := by
            rw [← dist_eq_norm, dist_comm]; exact not_le.mp hy2
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (inv_anti₀ hrk hlt.le) 2)
        calc ∫⁻ y in A k, ENNReal.ofReal (‖x - y‖⁻¹ ^ 2)
            ≤ ENNReal.ofReal ((R * (2⁻¹ : ℝ) ^ (k + 1))⁻¹ ^ 2) *
                volume (closedBall x (R * (2⁻¹ : ℝ) ^ k)) :=
              (setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall) hbd).trans
                (by simp only [setLIntegral_const]; exact mul_le_mul_right (measure_mono sdiff_subset) _)
          _ = ENNReal.ofReal (4 * vBall1 * R * (2⁻¹ : ℝ) ^ k) := by
              rw [volume_closedBall_point x (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; rw [pow_succ]; field_simp; ring
    _ = ENNReal.ofReal (8 * vBall1 * R) := by
        have hsum : Summable (fun k : ℕ => 4 * vBall1 * R * (2⁻¹ : ℝ) ^ k) :=
          (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum,
          tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
        congr 1; ring

private lemma integral_inv_norm_sq_le (x : Point) {S : Set Point} {R : ℝ}
    (hR : 0 < R) (hS : S ⊆ closedBall x R) :
    IntegrableOn (fun y : Point => ‖x - y‖⁻¹ ^ 2) S volume ∧
      ∫ y in S, ‖x - y‖⁻¹ ^ 2 ≤ 8 * vBall1 * R := by
  have hv1 : 0 < vBall1 := vBall1_pos
  have hm : AEStronglyMeasurable (fun y : Point => ‖x - y‖⁻¹ ^ 2) (volume.restrict S) :=
    ((measurable_const.sub measurable_id).norm.inv.pow_const 2).aestronglyMeasurable
  have hlt : ∫⁻ y in S, ENNReal.ofReal (‖x - y‖⁻¹ ^ 2) ≤ ENNReal.ofReal (8 * vBall1 * R) :=
    (lintegral_mono_set hS).trans (lintegral_inv_norm_sq_closedBall x hR)
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_def]
    refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hlt ENNReal.ofReal_lt_top)
    exact lintegral_mono fun y => by rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlt

private lemma memLp_inv_norm_two (x : Point) {S : Set Point} (hS : Bornology.IsBounded S) :
    MemLp (fun y : Point => ‖x - y‖⁻¹) 2 (volume.restrict S) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall x
  have h := (integral_inv_norm_sq_le x (lt_max_of_lt_right zero_lt_one)
    (hR.trans (closedBall_subset_closedBall (le_max_left R 1)))).1
  exact (memLp_two_iff_integrable_sq
    ((measurable_const.sub measurable_id).norm.inv).aestronglyMeasurable).mpr h

private lemma integrableOn_inv_norm (x : Point) {S : Set Point} (hS : Bornology.IsBounded S) :
    IntegrableOn (fun y : Point => ‖x - y‖⁻¹) S volume := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hR)
      measure_closedBall_lt_top⟩
  exact (memLp_inv_norm_two x hS).integrable one_le_two

private lemma integrable_kernel_rho :
    Integrable (fun z : Point => (1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))) volume := by
  classical
  have hv1 : 0 < vBall1 := vBall1_pos
  refine ⟨((continuous_const.add (continuous_norm.pow 2)).rpow_const
      fun z => Or.inl (by dsimp; positivity)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  let B : ℕ → Set Point := fun k =>
    closedBall (0 : Point) ((2 : ℝ) ^ (k + 1)) \ closedBall 0 ((2 : ℝ) ^ k)
  have hsplit : (Set.univ : Set Point) ⊆ closedBall 0 1 ∪ ⋃ k : ℕ, B k := by
    intro z _
    by_cases hz : ‖z‖ ≤ 1
    · exact Or.inl (by simpa using hz)
    · have hz' : 1 < ‖z‖ := not_le.mp hz
      have hex : ∃ k : ℕ, ‖z‖ ≤ (2 : ℝ) ^ (k + 1) :=
        ((tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) ‖z‖).exists).imp
          fun k hk => hk.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
      let k := Nat.find hex
      refine Or.inr (mem_iUnion.mpr ⟨k, by rw [mem_closedBall_zero_iff]; exact Nat.find_spec hex, ?_⟩)
      rw [mem_closedBall_zero_iff, not_le]
      rcases Nat.eq_zero_or_pos k with hk0 | hkp
      · simpa [hk0] using hz'
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkp.ne'
        have hmin := Nat.find_min hex (show m < k by omega)
        rw [hm]; exact not_le.mp hmin
  let F : Point → ℝ≥0∞ := fun z => ‖(1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))‖ₑ
  have h0 : ∫⁻ z in closedBall (0 : Point) 1, F z < ⊤ :=
    lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall (g := fun _ => 1) fun z _ => by
      have h1z : 1 ≤ 1 + ‖z‖ ^ 2 := by linarith [sq_nonneg ‖z‖]
      have hrp : 0 ≤ (1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
      change ‖(1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))‖ₑ ≤ 1
      rw [Real.enorm_eq_ofReal hrp]
      exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one_of_one_le_of_nonpos h1z (by norm_num)))
      (by simp [measure_closedBall_lt_top])
  have hle : ∀ k : ℕ, ∫⁻ z in B k, F z ≤ ENNReal.ofReal (8 * vBall1 * (4⁻¹ : ℝ) ^ k) := fun k => by
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hbd : ∀ z ∈ B k, F z ≤ ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ 5) := fun z ⟨_, hz2⟩ => by
      have hgt : (2 : ℝ) ^ k < ‖z‖ := not_le.mp (by rwa [mem_closedBall_zero_iff] at hz2)
      change ‖(1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))‖ₑ ≤ _
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hbase : ((2 : ℝ) ^ k) ^ 2 ≤ 1 + ‖z‖ ^ 2 := by
        have := mul_self_le_mul_self h2k.le hgt.le; nlinarith
      calc (1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))
          ≤ (((2 : ℝ) ^ k) ^ 2) ^ (-(5 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hbase (by norm_num)
        _ = ((2 : ℝ) ^ k)⁻¹ ^ 5 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul h2k.le,
              show ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = (-5 : ℤ) by norm_num, Real.rpow_intCast,
              zpow_neg, zpow_ofNat, inv_pow]
    calc ∫⁻ z in B k, F z
        ≤ ENNReal.ofReal (((2 : ℝ) ^ k)⁻¹ ^ 5) *
            volume (closedBall (0 : Point) ((2 : ℝ) ^ (k + 1))) :=
          (setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall) hbd).trans
            (by simp only [setLIntegral_const]; exact mul_le_mul_right (measure_mono sdiff_subset) _)
      _ = ENNReal.ofReal (8 * vBall1 * (4⁻¹ : ℝ) ^ k) := by
          rw [volume_closedBall_point 0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4 : (4⁻¹ : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ ^ 2 := by
            rw [show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 k,
              pow_mul, inv_pow]
          have h2ne : (2 : ℝ) ^ k ≠ 0 := h2k.ne'
          rw [pow_succ, h4]; field_simp; ring
  have h1 : ∑' k : ℕ, ∫⁻ z in B k, F z < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)]
    exact ENNReal.ofReal_lt_top
  calc ∫⁻ z, F z = ∫⁻ z in Set.univ, F z := by simp
    _ ≤ (∫⁻ z in closedBall 0 1, F z) + ∑' k, ∫⁻ z in B k, F z :=
      (lintegral_mono_set hsplit).trans
        ((lintegral_union_le _ _ _).trans (add_le_add_right (lintegral_iUnion_le _ _) _))
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨h0, h1⟩

private noncomputable def c3 : ℝ :=
  3 * ∫ z : Point, (1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))

private lemma c3_pos : 0 < c3 := by
  refine mul_pos (by norm_num) ?_
  rw [integral_pos_iff_support_of_nonneg (fun z => Real.rpow_nonneg (by positivity) _)
    integrable_kernel_rho]
  have : Function.support (fun z : Point => (1 + ‖z‖ ^ 2) ^ (-(5 / 2 : ℝ))) = Set.univ :=
    eq_univ_of_forall fun z => (Real.rpow_pos_of_pos (by positivity) _).ne'
  rw [this]; exact lt_of_lt_of_le (measure_ball_pos volume (0 : Point) zero_lt_one)
    (measure_mono (subset_univ _))

private lemma rpow_sq_neg_half {a : ℝ} (ha : 0 < a) : (a ^ 2) ^ (-(1 / 2 : ℝ)) = a⁻¹ := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le,
    show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]

private lemma fundamental_solution {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (y : Point) :
    ∫ x : Point, (-c3⁻¹ * ‖x - y‖⁻¹) * Laplacian.laplacian φ x = φ y := by
  let ψ : Point → ℝ := fun z => φ (y + z)
  have hψ2 : ContDiff ℝ 2 ψ := (hφ.comp (contDiff_const.add contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ_supp : HasCompactSupport ψ := hsupp.comp_homeomorph (Homeomorph.addLeft y)
  have hlap_shift : ∀ z, Laplacian.laplacian ψ z = Laplacian.laplacian φ (y + z) := fun z => by
    rw [laplacian_eq_sum_lineDeriv hψ2, laplacian_eq_sum_lineDeriv (hφ.of_le (WithTop.coe_le_coe.mpr le_top))]
    simp only [ψ, add_assoc]
  have htrans : ∫ x : Point, ‖x - y‖⁻¹ * Laplacian.laplacian φ x =
      ∫ z : Point, ‖z‖⁻¹ * Laplacian.laplacian ψ z := by
    have := integral_add_left_eq_self (μ := volume)
      (fun x : Point => ‖x - y‖⁻¹ * Laplacian.laplacian φ x) y
    simpa [hlap_shift] using this.symm
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n, 0 < u n := fun n => by positivity
  have hu_tend : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hibp : ∀ n : ℕ,
      ∫ z : Point, (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(1 / 2 : ℝ)) * Laplacian.laplacian ψ z =
        -3 * ∫ w : Point, (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ψ (u n • w) := fun n => by
    have hε : 0 < u n := hu_pos n
    let g : ℝ → ℝ := fun r => (r + (u n) ^ 2) ^ (-(1 / 2 : ℝ))
    let g1 : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * (r + (u n) ^ 2) ^ (-(3 / 2 : ℝ))
    let g2 : ℝ → ℝ := fun r => (3 / 4 : ℝ) * (r + (u n) ^ 2) ^ (-(5 / 2 : ℝ))
    have hd1 : ∀ r, 0 ≤ r → HasDerivAt g (g1 r) r := fun r hr => by
      have h := ((hasDerivAt_id r).add_const ((u n) ^ 2)).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl (by dsimp; positivity))
      exact h.congr_deriv (by simp only [g1, id, one_mul]; ring)
    have hd2 : ∀ r, 0 ≤ r → HasDerivAt g1 (g2 r) r := fun r hr => by
      have h := (((hasDerivAt_id r).add_const ((u n) ^ 2)).rpow_const (p := -(3 / 2 : ℝ))
        (Or.inl (by dsimp; positivity))).const_mul (-(1 / 2 : ℝ))
      exact h.congr_deriv (by simp only [g2, id, one_mul]; norm_num; ring)
    have hcg : ContDiff ℝ 2 (fun z : Point => g (‖z‖ ^ 2)) :=
      ContDiff.rpow_const_of_ne ((contDiff_norm_sq ℝ).add contDiff_const)
        fun z => (show (0 : ℝ) < ‖z‖ ^ 2 + (u n) ^ 2 by positivity).ne'
    have hlap : ∀ z : Point, Laplacian.laplacian (fun x : Point => g (‖x‖ ^ 2)) z =
        -3 * (u n) ^ 2 * (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(5 / 2 : ℝ)) := fun z => by
      rw [laplacian_normSq_comp hcg hd1 hd2 z]; dsimp only [g1, g2]
      have hpos : 0 < ‖z‖ ^ 2 + (u n) ^ 2 := by positivity
      have hsp : (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ)) =
          (‖z‖ ^ 2 + (u n) ^ 2) * (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(5 / 2 : ℝ)) := by
        have := Real.rpow_add hpos 1 (-(5 / 2 : ℝ))
        rw [Real.rpow_one] at this; norm_num at this; exact this
      rw [hsp]; ring
    rw [ibp_laplacian hcg hψ2 hψ_supp]
    have hcongr : (fun x : Point => Laplacian.laplacian (fun z : Point => g (‖z‖ ^ 2)) x * ψ x) =
        fun z : Point => -3 * (u n) ^ 2 * (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(5 / 2 : ℝ)) * ψ z := by
      ext z; rw [hlap z]
    rw [hcongr]
    have hsc := Measure.integral_comp_smul volume
      (fun z : Point => -3 * (u n) ^ 2 * (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(5 / 2 : ℝ)) * ψ z) (u n)
    rw [finrank_point, abs_of_pos (inv_pos.mpr (pow_pos hε 3)), smul_eq_mul] at hsc
    have hsc' : ∫ z : Point, -3 * u n ^ 2 * (‖z‖ ^ 2 + u n ^ 2) ^ (-(5 / 2 : ℝ)) * ψ z =
        u n ^ 3 * ∫ w : Point, -3 * u n ^ 2 * (‖u n • w‖ ^ 2 + u n ^ 2) ^ (-(5 / 2 : ℝ)) * ψ (u n • w) := by
      rw [hsc, mul_inv_cancel_left₀ (pow_pos hε 3).ne']
    rw [hsc', ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hfac : ((u n * ‖w‖) ^ 2 + (u n) ^ 2) ^ (-(5 / 2 : ℝ)) =
        ((u n) ^ 5)⁻¹ * (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
      have : (u n * ‖w‖) ^ 2 + (u n) ^ 2 = (u n) ^ 2 * (1 + ‖w‖ ^ 2) := by ring
      rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (u n) 2,
        ← Real.rpow_mul hε.le, show ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = (-5 : ℤ) by norm_num,
        Real.rpow_intCast, zpow_neg]; norm_cast
    rw [hfac]; field_simp
  have hdψ : Continuous (Laplacian.laplacian ψ) := continuous_laplacian hψ2
  obtain ⟨M, hM⟩ := hψ_supp.isCompact.exists_bound_of_continuousOn hψ2.continuous.continuousOn
  have hM' : ∀ x, ‖ψ x‖ ≤ max M 0 := fun x => by
    by_cases hx : x ∈ tsupport ψ
    · exact (hM x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨R, hR⟩ := hψ_supp.isCompact.isBounded.subset_closedBall (0 : Point)
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : Point) R).exists_bound_of_continuousOn
    hdψ.continuousOn
  have hne0 : ∀ᵐ z : Point ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton (0 : Point)]
  have hLHS : Tendsto
      (fun n => ∫ z : Point, (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(1 / 2 : ℝ)) * Laplacian.laplacian ψ z)
      atTop (𝓝 (∫ z : Point, ‖z‖⁻¹ * Laplacian.laplacian ψ z)) := by
    let bd : Point → ℝ := (closedBall 0 R).indicator (fun z => max M2 0 * ‖z‖⁻¹)
    have hbd_int : Integrable bd volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      have h := (integrableOn_inv_norm 0 (isBounded_closedBall (x := (0 : Point)) (r := R))).const_mul (max M2 0)
      exact h.congr (ae_of_all _ fun z => by simp only [zero_sub, norm_neg])
    refine tendsto_integral_of_dominated_convergence bd
      (fun n => ((((continuous_norm.pow 2).add continuous_const).rpow_const
        fun z => Or.inl (by have := hu_pos n; dsimp; positivity)).mul hdψ).aestronglyMeasurable)
      hbd_int
      (fun n => by
        have hε := hu_pos n
        filter_upwards [hne0] with z hz0
        by_cases hz : z ∈ closedBall (0 : Point) R
        · simp only [bd, indicator_of_mem hz, norm_mul]
          have hnn : 0 ≤ (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_nonneg (by positivity) _
          rw [Real.norm_of_nonneg hnn]
          have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have h1 : (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ‖z‖⁻¹ :=
            (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnz)
              (by linarith [sq_nonneg (u n)]) (by norm_num)).trans (rpow_sq_neg_half hnz).le
          rw [mul_comm (max M2 0)]
          exact mul_le_mul h1 ((hM2 z hz).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        · simp [bd, indicator_of_notMem hz,
            laplacian_eq_zero_of_notMem_tsupport (fun hm => hz (hR hm))])
      (by
        filter_upwards [hne0] with z hz0
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        refine Tendsto.mul_const _ ?_
        have h1 : Tendsto (fun n => ‖z‖ ^ 2 + (u n) ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
          simpa using (hu_tend.pow 2).const_add (‖z‖ ^ 2)
        have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (sq_pos_of_pos hnz).ne')
        rwa [rpow_sq_neg_half hnz] at h2)
  have hRHS : Tendsto
      (fun n => -3 * ∫ w : Point, (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ψ (u n • w))
      atTop (𝓝 (-c3 * ψ 0)) := by
    have h1 : Tendsto (fun n => ∫ w : Point, (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ψ (u n • w))
        atTop (𝓝 (∫ w : Point, (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ψ 0)) :=
      tendsto_integral_of_dominated_convergence
        (fun w => (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) * max M 0)
        (fun n => (((continuous_const.add (continuous_norm.pow 2)).rpow_const
          fun w => Or.inl (by dsimp; positivity)).mul
            (hψ2.continuous.comp (continuous_const_smul (u n)))).aestronglyMeasurable)
        (integrable_kernel_rho.mul_const _)
        (fun _ => ae_of_all _ fun w => by
          have hrp : 0 ≤ (1 + ‖w‖ ^ 2) ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
          rw [norm_mul, Real.norm_of_nonneg hrp]
          exact mul_le_mul_of_nonneg_left (hM' _) hrp)
        (ae_of_all _ fun w => by
          have hsw : Tendsto (fun n => u n • w) atTop (𝓝 (0 : Point)) := by
            simpa using hu_tend.smul_const w
          exact (hψ2.continuous.continuousAt.tendsto.comp hsw).const_mul _)
    have h2 := h1.const_mul (-3)
    rw [integral_mul_const, ← mul_assoc] at h2
    simpa [c3, neg_mul] using h2
  simp_rw [hibp] at hLHS
  have hlim := tendsto_nhds_unique hLHS hRHS
  have hc3 : c3 ≠ 0 := c3_pos.ne'
  simp_rw [mul_assoc]
  rw [integral_const_mul, htrans, hlim]
  simp only [ψ, add_zero]; field_simp

private lemma half_norm_laplacian {φ : Point → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    ∫ x : Point, ((2⁻¹ : ℝ) * ‖x‖) * Laplacian.laplacian φ x =
      ∫ x : Point, ‖x‖⁻¹ * φ x := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  let u : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hu_pos : ∀ n, 0 < u n := fun n => by positivity
  have hu_le1 : ∀ n, u n ≤ 1 := fun n =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hu_tend : Tendsto u atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hibp : ∀ n,
      ∫ x : Point, ((2⁻¹ : ℝ) * (‖x‖ ^ 2 + (u n) ^ 2) ^ (1 / 2 : ℝ)) * Laplacian.laplacian φ x =
        ∫ x : Point, ((‖x‖ ^ 2 + (3 / 2 : ℝ) * (u n) ^ 2) *
          (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ))) * φ x := fun n => by
    have hε := hu_pos n
    let g : ℝ → ℝ := fun r => (2⁻¹ : ℝ) * (r + (u n) ^ 2) ^ (1 / 2 : ℝ)
    let g1 : ℝ → ℝ := fun r => (4⁻¹ : ℝ) * (r + (u n) ^ 2) ^ (-(1 / 2 : ℝ))
    let g2 : ℝ → ℝ := fun r => -(8⁻¹ : ℝ) * (r + (u n) ^ 2) ^ (-(3 / 2 : ℝ))
    have hd1 : ∀ r, 0 ≤ r → HasDerivAt g (g1 r) r := fun r hr => by
      have h := (((hasDerivAt_id r).add_const ((u n) ^ 2)).rpow_const (p := (1 / 2 : ℝ))
        (Or.inl (by dsimp; positivity))).const_mul (2⁻¹ : ℝ)
      exact h.congr_deriv (by simp only [g1, id, one_mul]; norm_num; ring)
    have hd2 : ∀ r, 0 ≤ r → HasDerivAt g1 (g2 r) r := fun r hr => by
      have h := (((hasDerivAt_id r).add_const ((u n) ^ 2)).rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl (by dsimp; positivity))).const_mul (4⁻¹ : ℝ)
      exact h.congr_deriv (by simp only [g2, id, one_mul]; norm_num; ring)
    have hcg : ContDiff ℝ 2 (fun z : Point => g (‖z‖ ^ 2)) :=
      contDiff_const.mul (ContDiff.rpow_const_of_ne ((contDiff_norm_sq ℝ).add contDiff_const)
        fun z => (show (0 : ℝ) < ‖z‖ ^ 2 + (u n) ^ 2 by positivity).ne')
    rw [ibp_laplacian hcg hφ2 hsupp]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; congr 1
    rw [laplacian_normSq_comp hcg hd1 hd2 z]; dsimp only [g1, g2]
    have hpos : 0 < ‖z‖ ^ 2 + (u n) ^ 2 := by positivity
    have hsp : (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(1 / 2 : ℝ)) =
        (‖z‖ ^ 2 + (u n) ^ 2) * (‖z‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ)) := by
      have := Real.rpow_add hpos 1 (-(3 / 2 : ℝ))
      rw [Real.rpow_one] at this; norm_num at this; exact this
    rw [hsp]; ring
  have hdφ : Continuous (Laplacian.laplacian φ) := continuous_laplacian hφ2
  have hL : Tendsto
      (fun n => ∫ x : Point, ((2⁻¹ : ℝ) * (‖x‖ ^ 2 + (u n) ^ 2) ^ (1 / 2 : ℝ)) *
        Laplacian.laplacian φ x)
      atTop (𝓝 (∫ x : Point, ((2⁻¹ : ℝ) * ‖x‖) * Laplacian.laplacian φ x)) :=
    tendsto_integral_of_dominated_convergence
      (fun x => (‖x‖ + 1) * ‖Laplacian.laplacian φ x‖)
      (fun n => ((continuous_const.mul (((continuous_norm.pow 2).add continuous_const).rpow_const
        fun x => Or.inl (by have := hu_pos n; dsimp; positivity))).mul hdφ).aestronglyMeasurable)
      (((continuous_norm.add continuous_const).mul hdφ.norm).integrable_of_hasCompactSupport
        (hasCompactSupport_laplacian hsupp).norm.mul_left)
      (fun n => ae_of_all _ fun x => by
        have hε := hu_pos n
        have hrp : 0 ≤ (‖x‖ ^ 2 + (u n) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : (‖x‖ ^ 2 + (u n) ^ 2) ^ (1 / 2 : ℝ) ≤ ‖x‖ + 1 := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.mpr ⟨by positivity,
            by nlinarith [hu_le1 n, hε, norm_nonneg x, mul_self_le_mul_self hε.le (hu_le1 n)]⟩
        linarith)
      (ae_of_all _ fun x => Tendsto.mul_const _ (Tendsto.const_mul _ (by
        have h1 : Tendsto (fun n => ‖x‖ ^ 2 + (u n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
          simpa using (hu_tend.pow 2).const_add (‖x‖ ^ 2)
        have h2 := h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inr (by norm_num))
        have h3 : (‖x‖ ^ 2) ^ (1 / 2 : ℝ) = ‖x‖ := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]
        rwa [h3] at h2)))
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : Point)
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ2.continuous.continuousOn
  have hne0 : ∀ᵐ x : Point ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton (0 : Point)]
  have hR' : Tendsto
      (fun n => ∫ x : Point, ((‖x‖ ^ 2 + (3 / 2 : ℝ) * (u n) ^ 2) *
        (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ))) * φ x)
      atTop (𝓝 (∫ x : Point, ‖x‖⁻¹ * φ x)) := by
    let bd : Point → ℝ := (closedBall 0 R).indicator (fun x => (3 / 2 : ℝ) * max M 0 * ‖x‖⁻¹)
    have hbd_int : Integrable bd volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      have h := (integrableOn_inv_norm 0 (isBounded_closedBall (x := (0 : Point)) (r := R))).const_mul
        ((3 / 2 : ℝ) * max M 0)
      exact h.congr (ae_of_all _ fun x => by simp only [zero_sub, norm_neg])
    refine tendsto_integral_of_dominated_convergence bd
      (fun n => ((((continuous_norm.pow 2).add continuous_const).mul
        (((continuous_norm.pow 2).add continuous_const).rpow_const
          fun x => Or.inl (by have := hu_pos n; dsimp; positivity))).mul hφ2.continuous).aestronglyMeasurable)
      hbd_int
      (fun n => by
        have hε := hu_pos n
        filter_upwards [hne0] with x hx0
        by_cases hx : x ∈ tsupport φ
        · simp only [bd, indicator_of_mem (hR hx), norm_mul]
          have hpos : 0 < ‖x‖ ^ 2 + (u n) ^ 2 := by positivity
          have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hfac_nn : 0 ≤ (‖x‖ ^ 2 + (3 / 2 : ℝ) * (u n) ^ 2) *
              (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ)) :=
            mul_nonneg (by positivity) (Real.rpow_nonneg hpos.le _)
          rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ ^ 2 + 3 / 2 * u n ^ 2), Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
          have hle1 : (‖x‖ ^ 2 + (3 / 2 : ℝ) * (u n) ^ 2) *
              (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (3 / 2 : ℝ) * ‖x‖⁻¹ := by
            calc (‖x‖ ^ 2 + (3 / 2 : ℝ) * (u n) ^ 2) * (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ))
                ≤ (3 / 2 : ℝ) * ((‖x‖ ^ 2 + (u n) ^ 2) * (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(3 / 2 : ℝ))) := by
                  have := Real.rpow_nonneg hpos.le (-(3 / 2 : ℝ)); nlinarith [sq_nonneg ‖x‖, sq_nonneg (u n)]
              _ = (3 / 2 : ℝ) * (‖x‖ ^ 2 + (u n) ^ 2) ^ (-(1 / 2 : ℝ)) := by
                  congr 1; have := Real.rpow_add hpos 1 (-(3 / 2 : ℝ))
                  rw [Real.rpow_one] at this; norm_num at this; exact this.symm
              _ ≤ (3 / 2 : ℝ) * ‖x‖⁻¹ := mul_le_mul_of_nonneg_left
                  ((Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hnx) (by linarith [sq_nonneg (u n)])
                    (by norm_num)).trans (rpow_sq_neg_half hnx).le) (by positivity)
          calc (‖x‖ ^ 2 + 3 / 2 * u n ^ 2) * (‖x‖ ^ 2 + u n ^ 2) ^ (-(3 / 2 : ℝ)) * ‖φ x‖
              ≤ (3 / 2 * ‖x‖⁻¹) * max M 0 :=
                mul_le_mul hle1 ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
            _ = 3 / 2 * max M 0 * ‖x‖⁻¹ := by ring
        · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero, norm_zero]
          by_cases hxR : x ∈ closedBall (0 : Point) R
          · simp only [bd, indicator_of_mem hxR]; positivity
          · simp [bd, indicator_of_notMem hxR])
      (by
        filter_upwards [hne0] with x hx0
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine Tendsto.mul_const _ ?_
        have h0 : Tendsto (fun n => ‖x‖ ^ 2 + (u n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
          simpa using (hu_tend.pow 2).const_add (‖x‖ ^ 2)
        have h1 : Tendsto (fun n => ‖x‖ ^ 2 + (3 / 2 : ℝ) * (u n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
          simpa using ((hu_tend.pow 2).const_mul (3 / 2 : ℝ)).const_add (‖x‖ ^ 2)
        convert h1.mul (h0.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (sq_pos_of_pos hnx).ne')) using 1
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx.le, ← Real.rpow_add hnx,
          show ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one])
  simp_rw [hibp] at hL
  exact tendsto_nhds_unique hL hR'

/-! ### Section 2: Weak subharmonicity, maximum principle, Poisson integral, Perron method -/

private def WeakHarm (U : Set Point) (h : Point → ℝ) : Prop :=
  ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, h x * Laplacian.laplacian φ x = 0

private def WeakSubharm (U : Set Point) (h : Point → ℝ) : Prop :=
  ∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x, h x * Laplacian.laplacian φ x

private lemma setIntegral_laplacian_eq {U : Set Point} (hU : IsOpen U) {φ : Point → ℝ}
    (hsub : tsupport φ ⊆ U) (h : Point → ℝ) :
    ∫ x in U, h x * Laplacian.laplacian φ x = ∫ x, h x * Laplacian.laplacian φ x := by
  rw [← integral_indicator hU.measurableSet]
  congr 1; ext x
  by_cases hx : x ∈ U
  · simp [hx]
  · simp [hx, laplacian_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm)]

private lemma integrable_mul_laplacian {U : Set Point} (hU : IsOpen U) {h φ : Point → ℝ}
    (hh : ContinuousOn h U) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ U) :
    Integrable (fun x => h x * Laplacian.laplacian φ x) volume := by
  have hdφ : Continuous (Laplacian.laplacian φ) := continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
  have hcont : Continuous (fun x => h x * Laplacian.laplacian φ x) :=
    continuous_iff_continuousAt.mpr fun x => by
      by_cases hx : x ∈ U
      · exact (hh.continuousAt (hU.mem_nhds hx)).mul hdφ.continuousAt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [(isClosed_tsupport (Laplacian.laplacian φ)).isOpen_compl.mem_nhds
          fun hm => hx (hsub (tsupport_laplacian_subset hm))] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
  exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_laplacian hsupp).mul_left

private lemma weakHarm_of_laplacian_zero {U : Set Point} (hU : IsOpen U) {h : Point → ℝ}
    (hh : ContDiffOn ℝ 2 h U) (hlap : ∀ x ∈ U, Laplacian.laplacian h x = 0) :
    WeakHarm U h := by
  intro φ hφ hsupp hsub
  have hrad : ∀ z : Point, ∃ r : ℝ, 0 < r ∧ (z ∈ tsupport φ → closedBall z (2 * r) ⊆ U) := fun z => by
    by_cases hz : z ∈ tsupport φ
    · obtain ⟨δ, hδ, hsb⟩ := Metric.isOpen_iff.mp hU z (hsub hz)
      exact ⟨δ / 3, by linarith, fun _ => (closedBall_subset_ball (by linarith)).trans hsb⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (hz h)⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨F, hFsub, hFfin, hFcov⟩ := hsupp.isCompact.elim_finite_subcover_image
    (fun z _ => (isOpen_ball : IsOpen (ball z (rad z))))
    (fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (hrad_pos z)⟩)
  let bump : ∀ z : Point, ContDiffBump z := fun z =>
    ⟨rad z, 2 * rad z, hrad_pos z, by linarith [hrad_pos z]⟩
  let χ : Point → ℝ := fun x => 1 - ∏ z ∈ hFfin.toFinset, (1 - bump z x)
  have hχ_sm : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (by
      have hp : ∀ s : Finset Point, ContDiff ℝ ∞ (fun x => ∏ z ∈ s, (1 - bump z x)) := fun s =>
        Finset.induction_on s contDiff_const fun a t hat ih => by
          simpa [Finset.prod_insert hat] using (contDiff_const.sub (bump a).contDiff).mul ih
      exact hp hFfin.toFinset)
  let V : Set Point := ⋃ z ∈ hFfin.toFinset, ball z (rad z)
  have hVo : IsOpen V := isOpen_biUnion fun _ _ => isOpen_ball
  have hsubV : tsupport φ ⊆ V := fun x hx => by
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hFcov hx)
    exact mem_iUnion₂.mpr ⟨z, hFfin.mem_toFinset.mpr hzF, hxz⟩
  have hχ_one : ∀ x ∈ V, χ x = 1 := fun x hx => by
    obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp hx
    have h1 : (bump z) x = 1 := (bump z).one_of_mem_closedBall (ball_subset_closedBall hxz)
    simp only [χ, sub_eq_self]
    exact Finset.prod_eq_zero hzF (by simp [h1])
  let K : Set Point := ⋃ z ∈ hFfin.toFinset, closedBall z (2 * rad z)
  have hKc : IsClosed K := hFfin.toFinset.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closedBall
  have hKU : K ⊆ U := iUnion₂_subset fun z hz =>
    hrad_sub z (hFsub (hFfin.mem_toFinset.mp hz))
  have hχ_zero : ∀ x ∉ K, χ x = 0 := fun x hx => by
    have hall : ∀ z ∈ hFfin.toFinset, 1 - (bump z) x = 1 := fun z hz => by
      have h0 : (bump z) x = 0 := image_eq_zero_of_notMem_tsupport (by
        rw [(bump z).tsupport_eq]; exact fun hm => hx (mem_iUnion₂.mpr ⟨z, hz, hm⟩))
      rw [h0, sub_zero]
    simp only [χ, Finset.prod_congr rfl hall, Finset.prod_const_one, sub_self]
  let H : Point → ℝ := fun x => if x ∈ U then χ x * h x else 0
  have hH_sm : ContDiff ℝ 2 H := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ U
    · exact (((hχ_sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.mul
        (hh.contDiffAt (hU.mem_nhds hx)))).congr_of_eventuallyEq
        (by filter_upwards [hU.mem_nhds hx] with y hy; simp [H, hy])
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
        filter_upwards [hKc.isOpen_compl.mem_nhds (fun hm => hx (hKU hm))] with y hy
        by_cases hyU : y ∈ U <;> simp [H, hyU, hχ_zero y hy])
  have heqL : ∫ x, h x * Laplacian.laplacian φ x = ∫ x, H x * Laplacian.laplacian φ x :=
    integral_congr_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ tsupport φ
      · simp [H, hsub hx, hχ_one x (hsubV hx)]
      · simp [laplacian_eq_zero_of_notMem_tsupport hx])
  rw [heqL, ibp_laplacian hH_sm (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => show Laplacian.laplacian H x * φ x = 0 from ?_)
  by_cases hx : x ∈ Function.support φ
  · have hnhd : H =ᶠ[𝓝 x] h := by
      filter_upwards [hVo.mem_nhds (hsubV (subset_tsupport φ hx)),
        hU.mem_nhds (hsub (subset_tsupport φ hx))] with y hyV hyU
      simp [H, hyU, hχ_one y hyV]
    rw [(laplacian_congr_nhds hnhd).eq_of_nhds, hlap x (hsub (subset_tsupport φ hx)), zero_mul]
  · rw [Function.notMem_support.mp hx, mul_zero]

/-! ### Annulus mean-value inequality and maximum principle -/

private noncomputable def qStep (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

private noncomputable def etaRad (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t⁻¹ ^ 2 * deriv qStep t

private lemma qStep_eq_zero {t : ℝ} (ht : t ≤ 1 / 4) : qStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma qStep_eq_one {t : ℝ} (ht : 3 / 4 ≤ t) : qStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma qStep_smooth : ContDiff ℝ ∞ qStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma qStep_mono : Monotone qStep := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

private lemma deriv_qStep_nonneg (t : ℝ) : 0 ≤ deriv qStep t :=
  qStep_mono.deriv_nonneg

private lemma deriv_qStep_smooth : ContDiff ℝ ∞ (deriv qStep) :=
  contDiff_infty.mpr fun n =>
    ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp
      (qStep_smooth.of_le (by exact_mod_cast (le_top : ((n + 1 : ℕ) : ℕ∞) ≤ ⊤)))).2.2

private lemma etaRad_smooth : ContDiff ℝ ∞ etaRad := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases ht : t < 1 / 4
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with s hs
    have hd : deriv qStep s = 0 := by
      have heq : qStep =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds hs] with u hu; exact qStep_eq_zero hu.le
      simpa using heq.deriv_eq
    by_cases hs0 : s ≤ 0 <;> simp [etaRad, hs0, hd]
  · have hpos : 0 < t := by linarith
    refine (((contDiffAt_id.inv hpos.ne').pow 2).mul
      deriv_qStep_smooth.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hpos] with s hs
    simp [etaRad, not_le.mpr hs]

private lemma etaRad_nonneg (t : ℝ) : 0 ≤ etaRad t := by
  unfold etaRad; split_ifs; · exact le_rfl
  · exact mul_nonneg (sq_nonneg _) (deriv_qStep_nonneg t)

private lemma etaRad_zero_of_ge {t : ℝ} (ht : 4 / 5 ≤ t) : etaRad t = 0 := by
  have hd : deriv qStep t = 0 := by
    have heq : qStep =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
      filter_upwards [lt_mem_nhds (show (3 / 4 : ℝ) < t by linarith)] with s hs
      exact qStep_eq_one hs.le
    simpa using heq.deriv_eq
  simp [etaRad, hd]

private lemma etaRad_exists_pos : ∃ t₀ ∈ Ioo (1 / 4 : ℝ) (3 / 4), 0 < etaRad t₀ := by
  by_contra h; push Not at h
  have hd0 : ∀ t, deriv qStep t = 0 := fun t => by
    by_cases h1 : t ≤ 1 / 4
    · by_cases h1' : t < 1 / 4
      · have heq : qStep =ᶠ[𝓝 t] 0 := by
          filter_upwards [gt_mem_nhds h1'] with s hs; exact qStep_eq_zero hs.le
        simpa using heq.deriv_eq
      · have hlim : Tendsto (deriv qStep) (𝓝[<] t) (𝓝 0) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
            symm
            have heq : qStep =ᶠ[𝓝 s] 0 := by
              filter_upwards [gt_mem_nhds (hs.trans_le h1)] with u hu; exact qStep_eq_zero hu.le
            simpa using heq.deriv_eq)
        exact tendsto_nhds_unique
          (deriv_qStep_smooth.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
    · by_cases h2 : t < 3 / 4
      · have ht : 0 < t := by linarith
        have heq : etaRad t = 0 := le_antisymm (h t ⟨not_le.mp h1, h2⟩) (etaRad_nonneg t)
        simp only [etaRad, if_neg (not_le.mpr ht)] at heq
        exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero 2 (inv_ne_zero ht.ne'))
      · by_cases h2' : 3 / 4 < t
        · have heq : qStep =ᶠ[𝓝 t] (fun _ => (1 : ℝ)) := by
            filter_upwards [lt_mem_nhds h2'] with s hs; exact qStep_eq_one hs.le
          simpa using heq.deriv_eq
        · have hlim : Tendsto (deriv qStep) (𝓝[>] t) (𝓝 0) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
              symm
              have heq : qStep =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
                filter_upwards [lt_mem_nhds (lt_of_le_of_lt (not_lt.mp h2) hs)] with u hu
                exact qStep_eq_one hu.le
              simpa using heq.deriv_eq)
          exact tendsto_nhds_unique
            (deriv_qStep_smooth.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hconst := is_const_of_deriv_eq_zero (qStep_smooth.differentiable (by simp)) hd0 0 1
  have h0 : qStep 0 = 0 := qStep_eq_zero (by norm_num)
  have h1 : qStep 1 = 1 := qStep_eq_one (by norm_num)
  linarith

private lemma integrable_etaRad_point : Integrable (fun z : Point => etaRad ‖z‖) volume :=
  (etaRad_smooth.continuous.comp continuous_norm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point) 1)
      fun z hz => by
        rw [mem_closedBall_zero_iff]; by_contra hgt
        exact hz (etaRad_zero_of_ge (by linarith [not_le.mp hgt])))

private noncomputable def cEta : ℝ := ∫ z : Point, etaRad ‖z‖

private lemma cEta_pos : 0 < cEta := by
  obtain ⟨t₀, ht₀, hpos⟩ := etaRad_exists_pos
  rw [cEta, integral_pos_iff_support_of_nonneg (fun z => etaRad_nonneg ‖z‖) integrable_etaRad_point]
  let z₀ : Point := t₀ • eBasis 0
  have hz₀ : etaRad ‖z₀‖ > 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht₀.1]), norm_eBasis, mul_one]
    exact hpos
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (etaRad_smooth.continuous.comp continuous_norm)) z₀ hz₀
  exact lt_of_lt_of_le (measure_ball_pos volume z₀ hδ)
    (measure_mono fun z hz => (hsub hz).ne')

private lemma weakSubharm_avg_le {U : Set Point} (hU : IsOpen U) {h : Point → ℝ}
    (hc : ContinuousOn h U) (hh : WeakSubharm U h) {x₀ : Point} {R : ℝ}
    (hR : 0 < R) (hball : ball x₀ R ⊆ U) :
    h x₀ * cEta ≤ ∫ z : Point, h (x₀ + R • z) * etaRad ‖z‖ := by
  have havg_ineq : ∀ r₁ : ℝ, 0 < r₁ → r₁ < R →
      ∫ z : Point, h (x₀ + r₁ • z) * etaRad ‖z‖ ≤
        ∫ z : Point, h (x₀ + R • z) * etaRad ‖z‖ := by
    intro r₁ hr₁ hr₁R
    let w : ℝ → ℝ := fun t => if t ≤ 0 then 0 else t⁻¹ ^ 2 * (qStep (t / r₁) - qStep (t / R))
    have hw_zero_low : ∀ t, t ≤ r₁ / 5 → w t = 0 := fun t ht => by
      by_cases ht0 : t ≤ 0
      · simp [w, ht0]
      · have htp : 0 < t := not_le.mp ht0
        have h1 : t / r₁ ≤ 1 / 4 := by rw [div_le_iff₀ hr₁]; linarith
        have h2 : t / R ≤ 1 / 4 := (div_le_div_of_nonneg_left htp.le hr₁ hr₁R.le).trans h1
        simp [w, ht0, qStep_eq_zero h1, qStep_eq_zero h2]
    have hw_zero_high : ∀ t, 4 / 5 * R ≤ t → w t = 0 := fun t ht => by
      have htp : ¬ t ≤ 0 := not_le.mpr (by linarith)
      have h2 : 3 / 4 ≤ t / R := by rw [le_div_iff₀ hR]; linarith
      have h1 : 3 / 4 ≤ t / r₁ := h2.trans (div_le_div_of_nonneg_left (by linarith) hr₁ hr₁R.le)
      simp [w, htp, qStep_eq_one h1, qStep_eq_one h2]
    have hw_nn : ∀ t, 0 ≤ w t := fun t => by
      dsimp only [w]; split_ifs with ht0
      · exact le_rfl
      · exact mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (qStep_mono (div_le_div_of_nonneg_left (not_le.mp ht0).le hr₁ hr₁R.le)))
    have hw_sm : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.mpr fun t => by
      by_cases ht : t < r₁ / 5
      · exact contDiffAt_const.congr_of_eventuallyEq
          (by filter_upwards [gt_mem_nhds ht] with s hs; exact hw_zero_low s hs.le)
      · have htp : 0 < t := by linarith
        refine (((contDiffAt_id.inv htp.ne').pow 2).mul
          ((qStep_smooth.comp (contDiff_id.div_const r₁)).sub
            (qStep_smooth.comp (contDiff_id.div_const R))).contDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds htp] with s hs; simp [w, not_le.mpr hs]
    let Ψ : ℝ → ℝ := fun s => ∫ t in s..R, w t
    have hΨ_deriv : ∀ s, HasDerivAt Ψ (-w s) s := fun s => by
      have h1 := (intervalIntegral.integral_hasDerivAt_right
        (hw_sm.continuous.intervalIntegrable R s)
        (hw_sm.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
        hw_sm.continuous.continuousAt).neg
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun u => intervalIntegral.integral_symm R u)
    have hΨ_sm : ContDiff ℝ ∞ Ψ := contDiff_infty.mpr fun n => by
      induction n with
      | zero => exact contDiff_zero.mpr (show Differentiable ℝ Ψ from fun s => (hΨ_deriv s).differentiableAt).continuous
      | succ m _ =>
        exact (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
          ⟨fun s => (hΨ_deriv s).differentiableAt, by simp,
            by rw [show deriv Ψ = -w from funext fun s => (hΨ_deriv s).deriv]
               exact (hw_sm.of_le (WithTop.coe_le_coe.mpr le_top)).neg⟩
    have hΨ_const_low : ∀ s, s ≤ r₁ / 5 → Ψ s = Ψ 0 := fun s hs => by
      have h0 : ∫ t in (0 : ℝ)..s, w t = 0 := by
        rw [intervalIntegral.integral_congr (μ := volume) fun t ht =>
          show w t = 0 from hw_zero_low t (by cases Set.mem_uIcc.mp ht <;> linarith)]
        simp
      have := intervalIntegral.integral_add_adjacent_intervals
        (hw_sm.continuous.intervalIntegrable (μ := volume) 0 s) (hw_sm.continuous.intervalIntegrable (μ := volume) s R)
      dsimp only [Ψ]; linarith
    have hΨ_zero_high : ∀ s, 4 / 5 * R ≤ s → Ψ s = 0 := fun s hs => by
      dsimp only [Ψ]
      rw [intervalIntegral.integral_congr (μ := volume) fun t ht =>
        show w t = 0 from hw_zero_high t (by cases Set.mem_uIcc.mp ht <;> linarith)]
      simp
    have hΨ_nn : ∀ s, s ≤ R → 0 ≤ Ψ s := fun s hs =>
      intervalIntegral.integral_nonneg hs fun t _ => hw_nn t
    let φ : Point → ℝ := fun x => Ψ ‖x - x₀‖
    have hφ_sm : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr fun x => by
      by_cases hx : ‖x - x₀‖ < r₁ / 5
      · exact contDiffAt_const.congr_of_eventuallyEq (by
          filter_upwards [(continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.preimage_mem_nhds
            (gt_mem_nhds hx)] with y hy
          exact hΨ_const_low ‖y - x₀‖ hy.le)
      · have hne : x - x₀ ≠ 0 := fun h0 => hx (by simp [h0]; positivity)
        exact hΨ_sm.contDiffAt.comp x ((contDiffAt_norm ℝ hne).comp x
          (contDiffAt_id.sub contDiffAt_const))
    have hφ_supp_sub : Function.support φ ⊆ closedBall x₀ (4 / 5 * R) := fun x hx => by
      rw [mem_closedBall, dist_eq_norm]; by_contra hgt
      exact hx (hΨ_zero_high ‖x - x₀‖ (not_le.mp hgt).le)
    have hφ_supp : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ _) hφ_supp_sub
    have hφ_tsub : tsupport φ ⊆ U :=
      (closure_minimal hφ_supp_sub isClosed_closedBall).trans
        ((closedBall_subset_ball (by linarith)).trans hball)
    have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by
      by_cases hx : ‖x - x₀‖ ≤ R
      · exact hΨ_nn _ hx
      · exact (hΨ_zero_high _ (by linarith)).ge
    have hφ_lap : ∀ x : Point, Laplacian.laplacian φ x =
        (R ^ 3)⁻¹ * etaRad (‖x - x₀‖ / R) - (r₁ ^ 3)⁻¹ * etaRad (‖x - x₀‖ / r₁) := fun x => by
      by_cases hx : x = x₀
      · subst hx
        have h0 : φ =ᶠ[𝓝 x] (fun _ => Ψ 0) := by
          filter_upwards [ball_mem_nhds x (show 0 < r₁ / 5 by positivity)] with y hy
          exact hΨ_const_low _ (by rw [mem_ball, dist_eq_norm] at hy; exact hy.le)
        rw [(laplacian_congr_nhds h0).eq_of_nhds, congrFun (laplacian_const (Ψ 0)) x]
        simp [etaRad]
      · let z := x - x₀
        have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
        have hφ2 : ContDiff ℝ 2 φ := hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)
        have htr_sm : ContDiff ℝ 2 (fun u : Point => u + x₀) := contDiff_id.add contDiff_const
        have hψ2 : ContDiff ℝ 2 (fun u : Point => Ψ ‖u‖) := by
          have heq_fn : (fun u : Point => Ψ ‖u‖) = φ ∘ fun u : Point => u + x₀ :=
            funext fun u => by simp [φ]
          rw [heq_fn]; exact hφ2.comp htr_sm
        have hlap_eq : Laplacian.laplacian φ x =
            Laplacian.laplacian (fun u : Point => Ψ ‖u‖) z := by
          rw [laplacian_eq_sum_lineDeriv (hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)) x,
            laplacian_eq_sum_lineDeriv hψ2 z]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; ext t; congr 1; ext s; simp [φ, z, sub_add_eq_add_sub]
        rw [hlap_eq, laplacian_eq_sum_lineDeriv hψ2 z]
        have hw' : ∀ s, 0 < s → HasDerivAt w
            (-2 * s⁻¹ ^ 3 * (qStep (s / r₁) - qStep (s / R)) +
              s⁻¹ ^ 2 * (r₁⁻¹ * deriv qStep (s / r₁) - R⁻¹ * deriv qStep (s / R))) s := fun s hs => by
          have h1 : HasDerivAt (fun u : ℝ => u⁻¹ ^ 2) (-2 * s⁻¹ ^ 3) s := by
            exact ((hasDerivAt_inv hs.ne').pow 2).congr_deriv (by ring)
          have h2 : HasDerivAt (fun u : ℝ => qStep (u / r₁) - qStep (u / R))
              (r₁⁻¹ * deriv qStep (s / r₁) - R⁻¹ * deriv qStep (s / R)) s := by
            have ha := (qStep_smooth.differentiable (by simp) (s / r₁)).hasDerivAt.comp s
              ((hasDerivAt_id s).div_const r₁)
            have hb := (qStep_smooth.differentiable (by simp) (s / R)).hasDerivAt.comp s
              ((hasDerivAt_id s).div_const R)
            exact (ha.sub hb).congr_deriv (by ring)
          exact (h1.mul h2).congr_of_eventuallyEq (by
            filter_upwards [lt_mem_nhds hs] with u hu; simp [w, not_le.mpr hu])
        have hterm : ∀ i : Fin 3,
            deriv (fun t : ℝ => deriv (fun s : ℝ => Ψ ‖z + s • eBasis i‖) t) 0 =
              -w ‖z‖ * (‖z‖⁻¹ - (z.ofLp i) ^ 2 * ‖z‖⁻¹ ^ 3) -
                (z.ofLp i) ^ 2 * ‖z‖⁻¹ ^ 2 * deriv w ‖z‖ := fun i => by
          have hns : ∀ s, HasDerivAt (fun u => ‖z + u • eBasis i‖ ^ 2)
              (2 * (z.ofLp i + s)) s := fun s => by
            have heq : (fun u : ℝ => ‖z + u • eBasis i‖ ^ 2) =
                fun u => ‖z‖ ^ 2 + 2 * z.ofLp i * u + u ^ 2 := funext fun u => by
              rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eBasis,
                one_pow, mul_one, real_inner_smul_right, inner_eBasis]; ring
            rw [heq]
            exact ((((hasDerivAt_id s).const_mul (2 * z.ofLp i)).const_add (‖z‖ ^ 2)).add
              (hasDerivAt_pow 2 s)).congr_deriv (by ring)
          have hn1 : ∀ t, z + t • eBasis i ≠ 0 →
              HasDerivAt (fun s => ‖z + s • eBasis i‖)
                ((z.ofLp i + t) * ‖z + t • eBasis i‖⁻¹) t := fun t hne => by
            have h := (hns t).sqrt (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'
            simp_rw [Real.sqrt_sq (norm_nonneg _)] at h
            convert h using 1; field_simp
          have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ),
              deriv (fun s => Ψ ‖z + s • eBasis i‖) t =
                -w ‖z + t • eBasis i‖ * ((z.ofLp i + t) * ‖z + t • eBasis i‖⁻¹) := by
            have hc : ContinuousAt (fun t : ℝ => z + t • eBasis i) 0 :=
              (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
            filter_upwards [hc.preimage_mem_nhds (isOpen_ne.mem_nhds (by simpa using hz.ne'))]
              with t (ht : z + t • eBasis i ≠ 0)
            exact ((hΨ_deriv _).comp t (hn1 t ht)).deriv
          rw [Filter.EventuallyEq.deriv_eq hd1]
          have hz0 : z + (0 : ℝ) • eBasis i = z := by simp
          have hn0 : HasDerivAt (fun s : ℝ => ‖z + s • eBasis i‖) (z.ofLp i * ‖z‖⁻¹) (0 : ℝ) := by
            simpa [hz0] using hn1 0 (by simpa [hz0] using sub_ne_zero.mpr hx)
          have hda : HasDerivAt (fun t : ℝ => -w ‖z + t • eBasis i‖)
              (-deriv w ‖z‖ * (z.ofLp i * ‖z‖⁻¹)) (0 : ℝ) := by
            have hwd : HasDerivAt w (deriv w ‖z‖) ‖z + (0 : ℝ) • eBasis i‖ := by
              rw [hz0]; exact (hw_sm.differentiable (by simp) ‖z‖).hasDerivAt
            have hcw : HasDerivAt (w ∘ fun s : ℝ => ‖z + s • eBasis i‖)
                (deriv w ‖z‖ * (z.ofLp i * ‖z‖⁻¹)) (0 : ℝ) := HasDerivAt.comp (0 : ℝ) hwd hn0
            have hcn : HasDerivAt (fun t : ℝ => -w ‖z + t • eBasis i‖)
                (-(deriv w ‖z‖ * (z.ofLp i * ‖z‖⁻¹))) (0 : ℝ) := hcw.neg
            exact hcn.congr_deriv (by ring)
          have hdb : HasDerivAt (fun t : ℝ => (z.ofLp i + t) * ‖z + t • eBasis i‖⁻¹)
              (‖z‖⁻¹ - (z.ofLp i) ^ 2 * ‖z‖⁻¹ ^ 3) (0 : ℝ) := by
            have h1 : HasDerivAt (fun t : ℝ => z.ofLp i + t) 1 (0 : ℝ) := by
              simpa using (hasDerivAt_id (0 : ℝ)).const_add (z.ofLp i)
            have h2 : HasDerivAt (fun t : ℝ => ‖z + t • eBasis i‖⁻¹)
                (-(z.ofLp i * ‖z‖⁻¹) / (‖z + (0 : ℝ) • eBasis i‖ ^ 2)) (0 : ℝ) :=
              hn0.inv (by rw [hz0]; exact hz.ne')
            refine (h1.mul h2).congr_deriv ?_
            rw [hz0]; have hzne : ‖z‖ ≠ 0 := hz.ne'; field_simp; ring
          have hdc : deriv (fun t : ℝ => -w ‖z + t • eBasis i‖ * ((z.ofLp i + t) * ‖z + t • eBasis i‖⁻¹)) 0 = _ :=
            (hda.mul hdb).deriv
          rw [hdc, hz0, add_zero]; ring
        simp only [hterm]
        have hsum_eq : ∑ i : Fin 3,
            (-w ‖z‖ * (‖z‖⁻¹ - (z.ofLp i) ^ 2 * ‖z‖⁻¹ ^ 3) -
              (z.ofLp i) ^ 2 * ‖z‖⁻¹ ^ 2 * deriv w ‖z‖) =
            -2 * ‖z‖⁻¹ * w ‖z‖ - deriv w ‖z‖ := by
          have hs := sum_sq_point z
          have hne' : ‖z‖ ≠ 0 := hz.ne'
          simp only [Fin.sum_univ_three] at hs ⊢
          field_simp; linear_combination (w ‖z‖ - ‖z‖ * deriv w ‖z‖) * hs
        rw [hsum_eq, (hw' ‖z‖ hz).deriv]
        have hne' : ‖z‖ ≠ 0 := hz.ne'
        have hr₁' : r₁ ≠ 0 := hr₁.ne'
        have hR' : R ≠ 0 := hR.ne'
        have hzx : x - x₀ = z := rfl
        have hnr1 : ¬ ‖z‖ / r₁ ≤ 0 := not_le.mpr (div_pos hz hr₁)
        have hnrR : ¬ ‖z‖ / R ≤ 0 := not_le.mpr (div_pos hz hR)
        simp only [w, etaRad, hzx, not_le.mpr hz, hnr1, hnrR, ↓reduceIte]
        field_simp; ring
    have hineq := hh φ hφ_sm hφ_supp hφ_tsub hφ_nn
    simp_rw [hφ_lap, mul_sub] at hineq
    have hscale : ∀ r : ℝ, 0 < r → r ≤ R →
        Integrable (fun x : Point => h x * ((r ^ 3)⁻¹ * etaRad (‖x - x₀‖ / r))) volume ∧
          ∫ x : Point, h x * ((r ^ 3)⁻¹ * etaRad (‖x - x₀‖ / r)) =
            ∫ z : Point, h (x₀ + r • z) * etaRad ‖z‖ := by
      intro r hr hrR
      let F : Point → ℝ := fun x => h x * ((r ^ 3)⁻¹ * etaRad (‖x - x₀‖ / r))
      have hsuppF : HasCompactSupport F :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (4 / 5 * r))
          fun x hx => by
            rw [mem_closedBall, dist_eq_norm]; by_contra hgt
            have h0 : etaRad (‖x - x₀‖ / r) = 0 :=
              etaRad_zero_of_ge (by rw [le_div_iff₀ hr]; linarith [not_le.mp hgt])
            exact hx (by simp [F, h0])
      have hcontF : Continuous F := continuous_iff_continuousAt.mpr fun x => by
        by_cases hx : x ∈ U
        · exact (hc.continuousAt (hU.mem_nhds hx)).mul
            (continuousAt_const.mul (etaRad_smooth.continuous.continuousAt.comp
              (((continuous_id.sub continuous_const).norm.div_const r).continuousAt)))
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          have hx' : x ∉ closedBall x₀ (4 / 5 * r) := fun hm =>
            hx (hball ((closedBall_subset_ball (by linarith)).trans (ball_subset_ball hrR) hm))
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
          have hy' : 4 / 5 * r < ‖y - x₀‖ := not_le.mp (by simpa [mem_closedBall, dist_eq_norm] using hy)
          have h0e : etaRad (‖y - x₀‖ / r) = 0 :=
            etaRad_zero_of_ge (by rw [le_div_iff₀ hr]; linarith)
          show (0 : ℝ) = F y; dsimp only [F]; simp [h0e]
      refine ⟨hcontF.integrable_of_hasCompactSupport hsuppF, ?_⟩
      have h1 := integral_add_left_eq_self (μ := volume) F x₀
      have h2 := Measure.integral_comp_smul volume (fun y : Point => F (x₀ + y)) r
      rw [finrank_point, abs_of_pos (inv_pos.mpr (pow_pos hr 3)), smul_eq_mul] at h2
      have h2' : ∫ y : Point, F (x₀ + y) = r ^ 3 * ∫ z : Point, F (x₀ + r • z) := by
        rw [h2, mul_inv_cancel_left₀ (pow_pos hr 3).ne']
      rw [← h1, h2', ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hr' : r ≠ 0 := hr.ne'; field_simp
    rw [integral_sub (hscale R hR le_rfl).1 (hscale r₁ hr₁ hr₁R.le).1,
      (hscale R hR le_rfl).2, (hscale r₁ hr₁ hr₁R.le).2] at hineq
    linarith
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ (4 / 5 * R)).exists_bound_of_continuousOn
    (hc.mono ((closedBall_subset_ball (by linarith)).trans hball))
  let seq : ℕ → ℝ := fun n => R * ((n : ℝ) + 2)⁻¹
  have hs_pos : ∀ n, 0 < seq n := fun n => by positivity
  have hs_lt : ∀ n, seq n < R := fun n => by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa [seq] using mul_lt_of_lt_one_right hR (inv_lt_one_of_one_lt₀ hden)
  have hs_tend : Tendsto seq atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul R
  have hsm_seq : ∀ n, AEStronglyMeasurable (fun z : Point => h (x₀ + seq n • z) * etaRad ‖z‖) volume :=
    fun n => (continuous_iff_continuousAt.mpr fun z => by
      by_cases hz : ‖z‖ < 5 / 6
      · have hmem : x₀ + seq n • z ∈ U := hball (by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hs_pos n)]
          nlinarith [hs_lt n, hs_pos n, norm_nonneg z])
        exact (ContinuousAt.comp (g := h) (f := fun w : Point => x₀ + seq n • w)
          (hc.continuousAt (hU.mem_nhds hmem))
          (continuous_add_smul_pt x₀ (seq n)).continuousAt).mul
          (etaRad_smooth.continuous.comp continuous_norm).continuousAt
      · exact (continuousAt_const (y := (0 : ℝ))).congr (by
          filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
            (lt_mem_nhds (show (4 / 5 : ℝ) < ‖z‖ by linarith))] with w hw
          simp [etaRad_zero_of_ge hw.le])).aestronglyMeasurable
  have htend : Tendsto (fun n => ∫ z : Point, h (x₀ + seq n • z) * etaRad ‖z‖)
      atTop (𝓝 (∫ z : Point, h x₀ * etaRad ‖z‖)) :=
    tendsto_integral_of_dominated_convergence (fun z => max M 0 * etaRad ‖z‖) hsm_seq
      (integrable_etaRad_point.const_mul _)
      (fun n => ae_of_all _ fun z => by
        by_cases hz : ‖z‖ ≤ 4 / 5
        · rw [norm_mul, Real.norm_of_nonneg (etaRad_nonneg _)]
          refine mul_le_mul_of_nonneg_right ((hM _ ?_).trans (le_max_left _ _)) (etaRad_nonneg _)
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (hs_pos n)]
          nlinarith [hs_lt n, hs_pos n, norm_nonneg z]
        · simp [etaRad_zero_of_ge (not_le.mp hz).le])
      (ae_of_all _ fun z => by
        have hsz : Tendsto (fun n => x₀ + seq n • z) atTop (𝓝 x₀) := by
          simpa using (hs_tend.smul_const z).const_add x₀
        exact ((hc.continuousAt (hU.mem_nhds (hball (mem_ball_self hR)))).tendsto.comp hsz).mul_const _)
  rw [integral_const_mul] at htend
  exact le_of_tendsto htend (Eventually.of_forall fun n => havg_ineq (seq n) (hs_pos n) (hs_lt n))

private lemma weakSubharm_max_principle {U : Set Point} (hU : IsOpen U)
    (hbdd : Bornology.IsBounded U) {h : Point → ℝ} (hc : ContinuousOn h (closure U))
    (hh : WeakSubharm U h) {M : ℝ} (hbd : ∀ x ∈ frontier U, h x ≤ M) :
    ∀ x ∈ closure U, h x ≤ M := by
  by_cases hne : (closure U).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hbdd.isCompact_closure.exists_isMaxOn hne hc
    suffices h x₀ ≤ M from fun x hx => (hmax hx).trans this
    by_cases hxU : x₀ ∈ U
    · let S : Set Point := {x ∈ U | h x = h x₀}
      have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun x ⟨hx_in, hxeq⟩ => by
        obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx_in
        obtain ⟨t₀, ht₀, hpos⟩ := etaRad_exists_pos
        have ht₀_pos : 0 < t₀ := by linarith [ht₀.1]
        refine ⟨t₀ * (R / 2), by positivity, fun y hy => ?_⟩
        have hyU : y ∈ U := hball (by
          rw [mem_ball] at hy ⊢; nlinarith [ht₀.1, ht₀.2, dist_nonneg (x := y) (y := x)])
        refine ⟨hyU, le_antisymm (hmax (subset_closure hyU)) ?_⟩
        by_contra hlt; have hlt' : h y < h x₀ := not_le.mp hlt
        rcases eq_or_ne y x with rfl | hyx
        · exact hlt'.ne hxeq
        · have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
          let r : ℝ := ‖y - x‖ / t₀
          have hr_pos : 0 < r := div_pos hyx_pos ht₀_pos
          have hr_lt : r < R := by
            rw [div_lt_iff₀ ht₀_pos]
            rw [mem_ball, dist_eq_norm] at hy; linarith [mul_pos ht₀_pos hR]
          let z₀ : Point := r⁻¹ • (y - x)
          have hz₀ : x + r • z₀ = y := by
            rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
          have hnz₀ : ‖z₀‖ = t₀ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
            dsimp only [r]; have := hyx_pos.ne'; have := ht₀_pos.ne'; field_simp
          have hle := weakSubharm_avg_le hU (hc.mono subset_closure) hh hr_pos
            ((ball_subset_ball hr_lt.le).trans hball)
          rw [hxeq, cEta, ← integral_const_mul] at hle
          let diff : Point → ℝ := fun z => (h x₀ - h (x + r • z)) * etaRad ‖z‖
          have hdiff_nn : ∀ z, 0 ≤ diff z := fun z => by
            by_cases hz : ‖z‖ ≤ 4 / 5
            · refine mul_nonneg (sub_nonneg.mpr (hmax (subset_closure (hball ?_)))) (etaRad_nonneg _)
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos hr_pos]; nlinarith
            · simp [diff, etaRad_zero_of_ge (not_le.mp hz).le]
          have hint1 : Integrable (fun z : Point => h x₀ * etaRad ‖z‖) volume :=
            integrable_etaRad_point.const_mul _
          have hcont2 : Continuous (fun z : Point => h (x + r • z) * etaRad ‖z‖) :=
            continuous_iff_continuousAt.mpr fun z => by
              by_cases hz : ‖z‖ < 5 / 6
              · have hm : x + r • z ∈ U := hball (by
                  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
                    abs_of_pos hr_pos]; nlinarith [norm_nonneg z])
                exact (ContinuousAt.comp (g := h) (f := fun w : Point => x + r • w)
                  ((hc.mono subset_closure).continuousAt (hU.mem_nhds hm))
                  (continuous_add_smul_pt x r).continuousAt).mul
                  (etaRad_smooth.continuous.comp continuous_norm).continuousAt
              · exact (continuousAt_const (y := (0 : ℝ))).congr (by
                  filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds
                    (lt_mem_nhds (show (4 / 5 : ℝ) < ‖z‖ by linarith))] with w hw
                  simp [etaRad_zero_of_ge hw.le])
          have hint2 : Integrable (fun z : Point => h (x + r • z) * etaRad ‖z‖) volume :=
            hcont2.integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
                fun z hz => by
                  rw [mem_closedBall_zero_iff]; by_contra hg
                  have h0e : etaRad ‖z‖ = 0 := etaRad_zero_of_ge (by linarith [not_le.mp hg])
                  exact hz (by simp [h0e]))
          have hpos_int : 0 < ∫ z, diff z := by
            rw [integral_pos_iff_support_of_nonneg hdiff_nn
              ((hint1.sub hint2).congr (ae_of_all _ fun z => by dsimp [diff]; ring))]
            have hdz₀ : 0 < diff z₀ := mul_pos (by rw [hz₀]; linarith) (by rw [hnz₀]; exact hpos)
            have hcdiff : Continuous diff :=
              ((continuous_const.mul (etaRad_smooth.continuous.comp continuous_norm)).sub hcont2).congr
                fun z => by dsimp [diff]; ring
            obtain ⟨δ, hδ, hsb⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hcdiff) z₀ hdz₀
            exact lt_of_lt_of_le (measure_ball_pos volume z₀ hδ)
              (measure_mono fun w hw => (hsb hw).ne')
          have : ∫ z : Point, diff z = (∫ z : Point, h x₀ * etaRad ‖z‖) - ∫ z : Point, h (x + r • z) * etaRad ‖z‖ := by
            rw [← integral_sub hint1 hint2]; exact integral_congr_ae (ae_of_all _ fun z => by dsimp [diff]; ring)
          linarith
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
      let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • eBasis 0 ∈ S}
      have hTbdd : BddAbove T := ⟨max R 0 + 1, fun t ⟨ht0, htS⟩ => by
        have hm := hR htS.1
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0, norm_eBasis, mul_one] at hm
        linarith [le_max_left R 0]⟩
      let t₁ := sSup T
      have ht₁_nn : 0 ≤ t₁ := le_csSup hTbdd ⟨le_rfl, by simp [S, hxU]⟩
      let y₁ := x₀ + t₁ • eBasis 0
      have hy₁_cl : y₁ ∈ closure S := by
        rw [Metric.mem_closure_iff]; intro ε hε
        obtain ⟨t, htT, hlt⟩ := exists_lt_of_lt_csSup (⟨0, le_rfl, by simp [S, hxU]⟩ : T.Nonempty)
          (sub_lt_self t₁ hε)
        refine ⟨x₀ + t • eBasis 0, htT.2, ?_⟩
        rw [dist_eq_norm, show x₀ + t₁ • eBasis 0 - (x₀ + t • eBasis 0) = (t₁ - t) • eBasis 0
          by rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, norm_eBasis, mul_one,
          abs_of_nonneg (sub_nonneg.mpr (le_csSup hTbdd htT))]
        linarith
      have hy₁_clU : y₁ ∈ closure U := closure_mono (fun _ h => h.1) hy₁_cl
      have hy₁_eq : h y₁ = h x₀ := by
        have hcl : IsClosed {x ∈ closure U | h x = h x₀} :=
          IsSeqClosed.isClosed fun seq' lim' hseq hlim => by
            have hlim_cl : lim' ∈ closure U :=
              isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => (hseq n).1)
            exact ⟨hlim_cl, tendsto_nhds_unique
              ((hc lim' hlim_cl).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall fun n => (hseq n).1)))
              (tendsto_const_nhds.congr fun n => ((hseq n).2).symm)⟩
        have hsub_cl : S ⊆ {x ∈ closure U | h x = h x₀} := fun x hx => ⟨subset_closure hx.1, hx.2⟩
        exact (closure_minimal hsub_cl hcl hy₁_cl).2
      have hy₁_notU : y₁ ∉ U := fun hyU => by
        obtain ⟨δ, hδ, hsb⟩ := Metric.isOpen_iff.mp hS_open y₁ ⟨hyU, hy₁_eq⟩
        have hmem : t₁ + δ / 2 ∈ T := ⟨by linarith, hsb (by
          rw [mem_ball, dist_eq_norm, show x₀ + (t₁ + δ / 2) • eBasis 0 - y₁ = (δ / 2) • eBasis 0
            by dsimp [y₁]; rw [add_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
            norm_eBasis, mul_one]; linarith)⟩
        linarith [le_csSup hTbdd hmem]
      rw [← hy₁_eq]
      exact hbd y₁ ⟨hy₁_clU, by rwa [hU.interior_eq]⟩
    · exact hbd x₀ ⟨hx₀, by rwa [hU.interior_eq]⟩
  · intro x hx; exact False.elim (hne ⟨x, hx⟩)

private lemma weakHarm_eq_zero {U : Set Point} (hU : IsOpen U) (hbdd : Bornology.IsBounded U)
    {h : Point → ℝ} (hc : ContinuousOn h (closure U)) (hh : WeakHarm U h)
    (hbd : ∀ x ∈ frontier U, h x = 0) : ∀ x ∈ closure U, h x = 0 := fun x hx =>
  le_antisymm
    (weakSubharm_max_principle hU hbdd hc (fun φ a b c _ => (hh φ a b c).ge)
      (fun y hy => (hbd y hy).le) x hx)
    (neg_nonpos.mp <| weakSubharm_max_principle hU hbdd hc.neg
      (fun φ a b c _ => by simp only [Pi.neg_apply, neg_mul, integral_neg, hh φ a b c, neg_zero, le_rfl])
      (fun y hy => by simp [hbd y hy]) x hx)

private lemma extClosed {s : Set Point} (hs : IsClosed s) {v : Point → ℝ} (hv : ContinuousOn v s)
    {p : ℝ → Prop} (_ : ∀ x ∈ s, p (v x)) :
    ∃ V : Point → ℝ, Continuous V ∧ ∀ ⦃x⦄, x ∈ s → V x = v x := by
  obtain ⟨V, hV⟩ := ContinuousMap.exists_restrict_eq hs
    ⟨fun x : s => v x.1, continuousOn_iff_continuous_restrict.mp hv⟩
  exact ⟨V, V.continuous, fun x hx => congrArg (fun f : C(s, ℝ) => f ⟨x, hx⟩) hV⟩

/-! ### Section 2b: Poisson integral, Perron Dirichlet solver, smooth-boundary barrier -/

private lemma measurable_unitProj : Measurable (fun z : Point => ‖z‖⁻¹ • z) :=
  Measurable.smul (M := ℝ) measurable_norm.inv measurable_id

private noncomputable def sphMeas : Measure Point :=
  ((volume (ball (0 : Point) 1))⁻¹ • (volume.restrict (ball (0 : Point) 1))).map
    (fun z : Point => ‖z‖⁻¹ • z)

private lemma sphMeas_prob : IsProbabilityMeasure sphMeas := by
  have hm : Measurable (fun z : Point => ‖z‖⁻¹ • z) :=
    measurable_unitProj
  refine ⟨?_⟩
  rw [sphMeas, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne]

private lemma sphMeas_ae_norm_one : ∀ᵐ ξ ∂sphMeas, ‖ξ‖ = 1 := by
  have hm : Measurable (fun z : Point => ‖z‖⁻¹ • z) :=
    measurable_unitProj
  rw [sphMeas, ae_map_iff hm.aemeasurable (isClosed_eq continuous_norm continuous_const).measurableSet]
  have hne : ∀ᵐ z : Point ∂volume, z ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton (0 : Point)]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_of_ae hne] with z hz
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hz).ne']

private lemma sphMeas_map_isometry (L : Point ≃ₗᵢ[ℝ] Point) : sphMeas.map L = sphMeas := by
  have hm : Measurable (fun z : Point => ‖z‖⁻¹ • z) :=
    measurable_unitProj
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hball : L ⁻¹' ball (0 : Point) 1 = ball 0 1 := by
    ext z; simp [mem_ball, dist_eq_norm, L.norm_map]
  have hrest : (volume.restrict (ball (0 : Point) 1)).map L = volume.restrict (ball 0 1) := by
    ext S hS
    rw [Measure.map_apply L.continuous.measurable hS, Measure.restrict_apply
      (L.continuous.measurable hS), Measure.restrict_apply hS]
    have : L ⁻¹' S ∩ ball 0 1 = L ⁻¹' (S ∩ ball 0 1) := by rw [Set.preimage_inter, hball]
    rw [this, hL.measure_preimage (hS.inter measurableSet_ball).nullMeasurableSet]
  have hcomm : (L : Point → Point) ∘ (fun z : Point => ‖z‖⁻¹ • z) =
      (fun z : Point => ‖z‖⁻¹ • z) ∘ (L : Point → Point) := by
    ext z; simp [L.norm_map]
  rw [sphMeas, Measure.map_map L.continuous.measurable hm, hcomm,
    ← Measure.map_map hm L.continuous.measurable, Measure.map_smul, hrest]

private lemma continuousAt_unitProj {ξ₀ : Point} (hξ : ‖ξ₀‖ = 1) :
    ContinuousAt (fun z : Point => ‖z‖⁻¹ • z) ((2⁻¹ : ℝ) • ξ₀) := by
  let z₀ : Point := (2⁻¹ : ℝ) • ξ₀
  have hz0n : ‖z₀‖ = 2⁻¹ := by simp [z₀, norm_smul, hξ]
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min (4⁻¹ : ℝ) (ε / 9), lt_min (by norm_num) (by positivity), fun z hz => ?_⟩
  rw [dist_eq_norm] at hz ⊢
  have hlt1 : ‖z - z₀‖ < 4⁻¹ := lt_of_lt_of_le hz (min_le_left _ _)
  have hzn : (4⁻¹ : ℝ) < ‖z‖ := by
    have hnb := norm_sub_norm_le z₀ z
    rw [norm_sub_rev, hz0n] at hnb; linarith
  have hzn0 : ‖z‖ ≠ 0 := by linarith
  have hsplit : ‖z‖⁻¹ • z - ‖z₀‖⁻¹ • z₀ = ‖z‖⁻¹ • (z - z₀) + (‖z‖⁻¹ - ‖z₀‖⁻¹) • z₀ := by
    rw [smul_sub, sub_smul]; abel
  have h1 : ‖‖z‖⁻¹ • (z - z₀)‖ ≤ 4 * ‖z - z₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact mul_le_mul_of_nonneg_right ((inv_anti₀ (by norm_num) hzn.le).trans_eq (by norm_num)) (norm_nonneg _)
  have h2 : ‖(‖z‖⁻¹ - ‖z₀‖⁻¹) • z₀‖ ≤ 4 * ‖z - z₀‖ := by
    have hsub_inv : ‖z‖⁻¹ - (2⁻¹ : ℝ)⁻¹ = (2⁻¹ - ‖z‖) / (‖z‖ * 2⁻¹) := by field_simp
    rw [norm_smul, Real.norm_eq_abs, hz0n, hsub_inv, abs_div, abs_of_pos (by linarith : 0 < ‖z‖ * 2⁻¹)]
    have hd : |2⁻¹ - ‖z‖| ≤ ‖z - z₀‖ := by
      rw [← hz0n, abs_sub_comm]; exact abs_norm_sub_norm_le z z₀
    calc |2⁻¹ - ‖z‖| / (‖z‖ * 2⁻¹) * 2⁻¹
        ≤ ‖z - z₀‖ / (8⁻¹ : ℝ) * 2⁻¹ :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (norm_nonneg _) hd (by norm_num) (by linarith)) (by norm_num)
      _ = 4 * ‖z - z₀‖ := by ring
  have hlt2 : ‖z - z₀‖ < ε / 9 := lt_of_lt_of_le hz (min_le_right _ _)
  calc ‖‖z‖⁻¹ • z - ‖z₀‖⁻¹ • z₀‖
      ≤ ‖‖z‖⁻¹ • (z - z₀)‖ + ‖(‖z‖⁻¹ - ‖z₀‖⁻¹) • z₀‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ 4 * ‖z - z₀‖ + 4 * ‖z - z₀‖ := add_le_add h1 h2
    _ < ε := by linarith

set_option maxHeartbeats 400000 in
private lemma sphMeas_ball_pos {ξ₀ : Point} (hξ : ‖ξ₀‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    0 < sphMeas (ball ξ₀ δ) := by
  have hm : Measurable (fun z : Point => ‖z‖⁻¹ • z) :=
    measurable_unitProj
  rw [sphMeas, Measure.map_apply hm isOpen_ball.measurableSet, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne) ?_
  let z₀ : Point := (2⁻¹ : ℝ) • ξ₀
  have hz0n : ‖z₀‖ = 2⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), hξ, mul_one]
  have hmap : ‖z₀‖⁻¹ • z₀ = ξ₀ := by
    rw [hz0n, smul_smul]; norm_num
  have hcont : ContinuousAt (fun z : Point => ‖z‖⁻¹ • z) z₀ := continuousAt_unitProj hξ
  have hz₀_in : z₀ ∈ ball (0 : Point) 1 := by
    rw [mem_ball_zero_iff, hz0n]; norm_num
  have hpre : (fun z : Point => ‖z‖⁻¹ • z) ⁻¹' ball ξ₀ δ ∈ 𝓝 z₀ :=
    hcont.preimage_mem_nhds (by rw [hmap]; exact ball_mem_nhds ξ₀ hδ)
  obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem hpre (isOpen_ball.mem_nhds hz₀_in))
  rw [Measure.restrict_apply' measurableSet_ball]
  exact pos_iff_ne_zero.mp (lt_of_lt_of_le (measure_ball_pos volume z₀ hη)
    (measure_mono fun z hz => hsub (mem_ball.mp hz)))

private noncomputable def pKernel (R : ℝ) (z ξ : Point) : ℝ :=
  R * (R ^ 2 - ‖z‖ ^ 2) * (‖z - R • ξ‖ ^ 3)⁻¹

private lemma pKernel_laplacian_zero {R : ℝ} (hR : 0 < R) {ξ : Point} (hξ : ‖ξ‖ = 1)
    {z : Point} (hz : ‖z‖ < R) :
    ContDiffOn ℝ 2 (fun x => pKernel R x ξ) (ball 0 R) ∧
      Laplacian.laplacian (fun x => pKernel R x ξ) z = 0 := by
  let y : Point := R • ξ
  have hy : ‖y‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hξ, mul_one]
  have hne : ∀ x ∈ ball (0 : Point) R, x - y ≠ 0 := fun x hx h0 => by
    have : ‖x‖ = ‖y‖ := congrArg norm (sub_eq_zero.mp h0)
    rw [mem_ball_zero_iff] at hx; linarith
  have hfn : (fun x : Point => pKernel R x ξ) =
      fun x => R * (R ^ 2 - ‖x‖ ^ 2) * (‖x - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    ext x
    simp only [pKernel, y]
    by_cases hxy : x = R • ξ
    · subst hxy
      have : (0 : ℝ) ^ (-(3 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
      simp [this]
    · have hp : 0 < ‖x - R • ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      congr 1
      rw [← Real.rpow_natCast ‖x - R • ξ‖ 2, ← Real.rpow_mul hp.le,
        show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = (-3 : ℤ) by norm_num, Real.rpow_intCast, zpow_neg]; norm_cast
  have hcd : ContDiffOn ℝ 2 (fun x => pKernel R x ξ) (ball 0 R) := by
    rw [hfn]
    refine (contDiffOn_const.mul (contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn)).mul ?_
    exact fun x hx => (ContDiffAt.rpow_const_of_ne
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt)
      (sq_pos_of_pos (norm_pos_iff.mpr (hne x hx))).ne').contDiffWithinAt
  refine ⟨hcd, ?_⟩
  let u := z - y
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (hne z (by rwa [mem_ball_zero_iff]))
  have hloc : ContDiffAt ℝ 2 (fun x => pKernel R x ξ) z :=
    hcd.contDiffAt (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun x => pKernel R x ξ)
    (EuclideanSpace.basisFun (Fin 3) ℝ)) z]
  have hline : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (fun x => pKernel R x ξ) z ![eBasis i, eBasis i] =
        deriv (fun t : ℝ => deriv (fun s : ℝ => pKernel R (z + s • eBasis i) ξ) t) 0 := by
    intro i
    obtain ⟨δ, hδ, hsb⟩ := Metric.isOpen_iff.mp isOpen_ball z (mem_ball_zero_iff.mpr hz)
    let b : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
    let G : Point → ℝ := fun x => if x ∈ ball (0 : Point) R then b x * pKernel R x ξ else 0
    have hG : ContDiff ℝ 2 G := contDiff_iff_contDiffAt.mpr fun x => by
      by_cases hxb : x ∈ ball (0 : Point) R
      · exact (((b.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.mul
          (hcd.contDiffAt (isOpen_ball.mem_nhds hxb)))).congr_of_eventuallyEq
          (by filter_upwards [isOpen_ball.mem_nhds hxb] with w hw; exact if_pos hw)
      · have hxn : x ∉ closedBall z (δ / 2) := fun hm =>
          hxb (hsb ((closedBall_subset_ball (by linarith)) hm))
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxn] with w hw
          have hb0 : b w = 0 := image_eq_zero_of_notMem_tsupport (by rwa [b.tsupport_eq])
          show G w = 0; dsimp only [G]; split_ifs <;> simp [hb0])
    have hG_one : ∀ w ∈ ball z (δ / 3), G w = pKernel R w ξ := fun w hw => by
      have hwb : w ∈ ball (0 : Point) R := hsb (ball_subset_ball (by linarith) hw)
      have hb1 : b w = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hw)
      change (if w ∈ ball (0 : Point) R then b w * pKernel R w ξ else 0) = _
      rw [if_pos hwb, hb1, one_mul]
    have heq : G =ᶠ[𝓝 z] (fun x => pKernel R x ξ) := by
      filter_upwards [ball_mem_nhds z (show 0 < δ / 3 by linarith)] with w hw
      exact hG_one w hw
    rw [← (heq.iteratedFDeriv ℝ 2).eq_of_nhds, ← lineDeriv2_eq_iteratedFDeriv hG i z]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [ball_mem_nhds (0 : ℝ) (show 0 < δ / 3 by linarith)] with t ht
    have ht' : |t| < δ / 3 := by simpa [Real.dist_eq] using mem_ball.mp ht
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [ball_mem_nhds t (show 0 < δ / 3 - |t| by linarith)] with s hs
    have hsw : z + s • eBasis i ∈ ball z (δ / 3) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_eBasis, mul_one]
      have hs' : |s - t| < δ / 3 - |t| := by simpa [Real.dist_eq] using mem_ball.mp hs
      linarith [abs_sub_abs_le_abs_sub s t]
    exact hG_one _ hsw
  have hfn' : ∀ w : Point, pKernel R w ξ = R * (R ^ 2 - ‖w‖ ^ 2) * (‖w - y‖ ^ 2) ^ (-(3 / 2 : ℝ)) := congrFun hfn
  have hterm : ∀ i : Fin 3,
      deriv (fun t : ℝ => deriv (fun s : ℝ =>
        R * (R ^ 2 - ‖z + s • eBasis i‖ ^ 2) *
          (‖z + s • eBasis i - y‖ ^ 2) ^ (-(3 / 2 : ℝ))) t) 0 =
        R * (-2 * (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ‖u‖ ^ 2 +
          12 * z.ofLp i * u.ofLp i * (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) +
          (R ^ 2 - ‖z‖ ^ 2) * (-3 * (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) +
            15 * (u.ofLp i) ^ 2 * (‖u‖ ^ 2) ^ (-(7 / 2 : ℝ)))) := fun i => by
    let p : ℝ → ℝ := fun s => R ^ 2 - (‖z‖ ^ 2 + 2 * z.ofLp i * s + s ^ 2)
    let q : ℝ → ℝ := fun s => ‖u‖ ^ 2 + 2 * u.ofLp i * s + s ^ 2
    have hp_eq : ∀ s, R ^ 2 - ‖z + s • eBasis i‖ ^ 2 = p s := fun s => by
      simp only [p]; rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        norm_eBasis, one_pow, mul_one, real_inner_smul_right, inner_eBasis]; ring
    have hq_eq : ∀ s, ‖z + s • eBasis i - y‖ ^ 2 = q s := fun s => by
      have : z + s • eBasis i - y = u + s • eBasis i := by simp [u, sub_add_eq_add_sub]
      rw [this, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eBasis,
        one_pow, mul_one, real_inner_smul_right, inner_eBasis]; ring
    have hp' : ∀ s, HasDerivAt p (-2 * z.ofLp i - 2 * s) s := fun s => by
      have h1 := (((hasDerivAt_id s).const_mul (2 * z.ofLp i)).const_add (‖z‖ ^ 2)).add
        (hasDerivAt_pow 2 s)
      exact (h1.const_sub (R ^ 2)).congr_deriv (by ring)
    have hq' : ∀ s, HasDerivAt q (2 * u.ofLp i + 2 * s) s := fun s => by
      exact ((((hasDerivAt_id s).const_mul (2 * u.ofLp i)).const_add (‖u‖ ^ 2)).add
        (hasDerivAt_pow 2 s)).congr_deriv (by ring)
    have hq_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t := by
      have hqc : Continuous q :=
        (continuous_const.add (continuous_const.mul continuous_id)).add (continuous_id.pow 2)
      exact hqc.continuousAt.preimage_mem_nhds (lt_mem_nhds (by dsimp [q]; linarith [sq_pos_of_pos hu]))
    have hd1 : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s => R * (R ^ 2 - ‖z + s • eBasis i‖ ^ 2) *
          (‖z + s • eBasis i - y‖ ^ 2) ^ (-(3 / 2 : ℝ))) t =
        R * ((-2 * z.ofLp i - 2 * t) * (q t) ^ (-(3 / 2 : ℝ)) +
          p t * (-(3 / 2 : ℝ) * (q t) ^ (-(5 / 2 : ℝ)) * (2 * u.ofLp i + 2 * t))) := by
      filter_upwards [hq_pos] with t ht
      simp_rw [hp_eq, hq_eq, mul_assoc]
      have hdr : HasDerivAt (fun s => (q s) ^ (-(3 / 2 : ℝ)))
          (-(3 / 2 : ℝ) * (q t) ^ (-(5 / 2 : ℝ)) * (2 * u.ofLp i + 2 * t)) t := by
        exact ((hq' t).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl ht.ne')).congr_deriv (by norm_num; ring)
      exact ((((hp' t).mul hdr).const_mul R).congr_deriv (by ring)).deriv
    rw [Filter.EventuallyEq.deriv_eq hd1]
    have hq0 : q 0 = ‖u‖ ^ 2 := by simp [q]
    have hp0 : p 0 = R ^ 2 - ‖z‖ ^ 2 := by simp [p]
    have hq0p : 0 < q 0 := by rw [hq0]; positivity
    have hl1 : HasDerivAt (fun t : ℝ => -2 * z.ofLp i - 2 * t) (-2) 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (-2 * z.ofLp i)).congr_deriv (by ring)
    have hl2 : HasDerivAt (fun t : ℝ => 2 * u.ofLp i + 2 * t) 2 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * u.ofLp i)).congr_deriv (by ring)
    have hr3 : HasDerivAt (fun t => (q t) ^ (-(3 / 2 : ℝ)))
        (-(3 / 2 : ℝ) * (q 0) ^ (-(5 / 2 : ℝ)) * (2 * u.ofLp i + 2 * 0)) 0 := by
      convert (hq' 0).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hq0p.ne') using 1; norm_num; ring
    have hr5 : HasDerivAt (fun t => -(3 / 2 : ℝ) * (q t) ^ (-(5 / 2 : ℝ)))
        ((15 / 4 : ℝ) * (q 0) ^ (-(7 / 2 : ℝ)) * (2 * u.ofLp i + 2 * 0)) 0 := by
      exact (((hq' 0).rpow_const (p := -(5 / 2 : ℝ)) (Or.inl hq0p.ne')).const_mul (-(3 / 2 : ℝ))).congr_deriv
        (by norm_num; ring)
    have htot := ((hl1.mul hr3).add ((hp' 0).mul (hr5.mul hl2))).const_mul R
    have h35 : (‖u‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ‖u‖ ^ 2 := by
      have := Real.rpow_add (sq_pos_of_pos hu) (-(5 / 2 : ℝ)) 1
      rw [Real.rpow_one] at this; norm_num at this; exact this
    have ht0 : deriv (fun t => R * ((-2 * z.ofLp i - 2 * t) * q t ^ (-(3 / 2 : ℝ)) +
        p t * (-(3 / 2 : ℝ) * q t ^ (-(5 / 2 : ℝ)) * (2 * u.ofLp i + 2 * t)))) 0 = _ := htot.deriv
    rw [ht0]; simp only [Pi.mul_apply, hq0, hp0, h35]; congr 1; ring
  have hsum_rw : ∑ i : Fin 3, iteratedFDeriv ℝ 2 (fun x => pKernel R x ξ) z
        ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i] =
      ∑ i : Fin 3, R * (-2 * (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) * ‖u‖ ^ 2 +
        12 * z.ofLp i * u.ofLp i * (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) +
        (R ^ 2 - ‖z‖ ^ 2) * (-3 * (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) +
          15 * (u.ofLp i) ^ 2 * (‖u‖ ^ 2) ^ (-(7 / 2 : ℝ)))) :=
    Finset.sum_congr rfl fun i _ => by
      change iteratedFDeriv ℝ 2 (fun x => pKernel R x ξ) z ![eBasis i, eBasis i] = _
      rw [hline i]; simp only [hfn']; exact hterm i
  rw [hsum_rw]
  have hsu := sum_sq_point u
  have hzu : ∑ i : Fin 3, z.ofLp i * u.ofLp i = ‖z‖ ^ 2 - ⟪z, y⟫_ℝ := by
    have : ⟪z, u⟫_ℝ = ‖z‖ ^ 2 - ⟪z, y⟫_ℝ := by
      simp [u, inner_sub_right, real_inner_self_eq_norm_sq]
    rw [← this, PiLp.inner_apply]; simp [mul_comm]
  have hrel : R ^ 2 - ‖z‖ ^ 2 = ‖u‖ ^ 2 - 2 * (‖z‖ ^ 2 - ⟪z, y⟫_ℝ) := by
    have : ‖u‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + R ^ 2 := by
      rw [show u = z - y from rfl, norm_sub_sq_real, hy]
    linarith
  have h57 : (‖u‖ ^ 2) ^ (-(5 / 2 : ℝ)) = ‖u‖ ^ 2 * (‖u‖ ^ 2) ^ (-(7 / 2 : ℝ)) := by
    have := Real.rpow_add (sq_pos_of_pos hu) 1 (-(7 / 2 : ℝ))
    rw [Real.rpow_one] at this; norm_num at this; exact this
  simp only [Fin.sum_univ_three] at hsu hzu ⊢
  rw [h57]
  linear_combination
    R * (‖u‖ ^ 2) ^ (-(7 / 2 : ℝ)) * (15 * (R ^ 2 - ‖z‖ ^ 2) * hsu + 12 * ‖u‖ ^ 2 * hzu + 6 * ‖u‖ ^ 2 * hrel)

private noncomputable def poissonOp (x₀ : Point) (R : ℝ) (v : Point → ℝ) (x : Point) : ℝ :=
  ∫ ξ, pKernel R (x - x₀) ξ * v (x₀ + R • ξ) ∂sphMeas

private lemma measurable_pKernel (R : ℝ) (z : Point) :
    Measurable (fun ξ : Point => pKernel R z ξ) :=
  (measurable_const.mul (((continuous_const.sub (continuous_const_smul R)).measurable.norm.pow_const 3).inv))

private lemma pKernel_nonneg {R : ℝ} (hR : 0 < R) {z ξ : Point} (hz : ‖z‖ < R) :
    0 ≤ pKernel R z ξ :=
  mul_nonneg (mul_nonneg hR.le (sub_nonneg.mpr (by nlinarith [norm_nonneg z]))) (by positivity)

private lemma pKernel_bound {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) (hrR : r < R)
    {z ξ : Point} (hz : ‖z‖ ≤ r) (hξ : ‖ξ‖ = 1) :
    |pKernel R z ξ| ≤ R ^ 3 * ((R - r) ^ 3)⁻¹ := by
  have hd : R - r ≤ ‖z - R • ξ‖ := by
    have := norm_sub_norm_le (R • ξ) z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hξ, mul_one, norm_sub_rev] at this
    linarith
  have hnn : 0 ≤ pKernel R z ξ := pKernel_nonneg hR (lt_of_le_of_lt hz hrR)
  rw [abs_of_nonneg hnn, pKernel]
  refine mul_le_mul (by nlinarith [sq_nonneg ‖z‖])
    (inv_anti₀ (pow_pos (sub_pos.mpr hrR) 3) (pow_le_pow_left₀ (by linarith) hd 3))
    (by positivity) (by positivity)

private lemma poissonOp_cont_harm {x₀ : Point} {R : ℝ} (hR : 0 < R) {v : Point → ℝ}
    (hv : ContinuousOn v (sphere x₀ R)) :
    ContinuousOn (poissonOp x₀ R v) (ball x₀ R) ∧ WeakHarm (ball x₀ R) (poissonOp x₀ R v) := by
  have : IsProbabilityMeasure sphMeas := sphMeas_prob
  obtain ⟨M, hM⟩ := (isCompact_sphere x₀ R).exists_bound_of_continuousOn hv
  let M' := max M 0
  have hv_ae : ∀ᵐ ξ ∂sphMeas, ‖v (x₀ + R • ξ)‖ ≤ M' ∧ ‖ξ‖ = 1 := by
    filter_upwards [sphMeas_ae_norm_one] with ξ hξ
    refine ⟨(hM _ ?_).trans (le_max_left _ _), hξ⟩
    simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]
  have hv_meas : AEStronglyMeasurable (fun ξ => v (x₀ + R • ξ)) sphMeas := by
    obtain ⟨V, hVc, hVeq⟩ := extClosed
      (s := sphere x₀ R) isClosed_sphere hv (p := fun _ => True) (fun _ _ => trivial)
    exact (hVc.comp (continuous_add_smul_pt _ _)).aestronglyMeasurable.congr
      (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
          exact hVeq (show x₀ + R • ξ ∈ sphere x₀ R by
            simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]))
  have hcont : ContinuousOn (poissonOp x₀ R v) (ball x₀ R) := fun x hx => by
    have hxr : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
    let r := (‖x - x₀‖ + R) / 2
    have hrR : r < R := by dsimp [r]; linarith
    have hr0 : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg (x - x₀)]
    refine (continuousAt_of_dominated (bound := fun _ => R ^ 3 * ((R - r) ^ 3)⁻¹ * M')
      (Eventually.of_forall fun y => by
        have hkm : Measurable (fun ξ : Point => pKernel R (y - x₀) ξ) :=
          measurable_pKernel R (y - x₀)
        exact hkm.aestronglyMeasurable.mul hv_meas)
      (by filter_upwards [ball_mem_nhds x (show 0 < r - ‖x - x₀‖ by dsimp [r]; linarith)] with y hy
          filter_upwards [hv_ae] with ξ ⟨hvξ, hξ⟩
          have hyr : ‖y - x₀‖ ≤ r := by
            have : ‖y - x‖ < r - ‖x - x₀‖ := by simpa [mem_ball, dist_eq_norm] using hy
            have h1 := norm_add_le (y - x) (x - x₀)
            rw [sub_add_sub_cancel] at h1; linarith
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (pKernel_bound hR hr0 hrR hyr hξ) hvξ (norm_nonneg _) (by positivity))
      (integrable_const _)
      (by filter_upwards [hv_ae] with ξ ⟨_, hξ⟩
          refine ContinuousAt.mul ?_ continuousAt_const
          have hne : ‖x - x₀ - R • ξ‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_pos_iff.mpr fun h0 => by
            have := congrArg norm (sub_eq_zero.mp h0)
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hξ, mul_one] at this; linarith).ne'
          exact (continuousAt_const.mul (continuousAt_const.sub
            ((continuousAt_id.sub continuousAt_const).norm.pow 2))).mul
            (((continuousAt_id.sub continuousAt_const).sub continuousAt_const).norm.pow 3 |>.inv₀ hne))
      ).continuousWithinAt
  refine ⟨hcont, fun φ hφ hsupp hsub => ?_⟩
  obtain ⟨r, hr0, hrR, htsr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ tsupport φ ⊆ closedBall x₀ r := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨y, hy, hmax⟩ := hsupp.isCompact.exists_isMaxOn hne
        (continuous_id.dist continuous_const).continuousOn
      exact ⟨dist y x₀, dist_nonneg, mem_ball.mp (hsub hy), fun w hw => hmax hw⟩
    · exact ⟨0, le_rfl, hR, fun w hw => False.elim (hne ⟨w, hw⟩)⟩
  have hdφ : Continuous (Laplacian.laplacian φ) := continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
  have hdφ_int : Integrable (Laplacian.laplacian φ) volume :=
    hdφ.integrable_of_hasCompactSupport (hasCompactSupport_laplacian hsupp)
  have hprod : Integrable (fun p : Point × Point =>
      (pKernel R (p.1 - x₀) p.2 * v (x₀ + R • p.2)) * Laplacian.laplacian φ p.1)
      (volume.prod sphMeas) := by
    have hsm : AEStronglyMeasurable (fun p : Point × Point =>
        (pKernel R (p.1 - x₀) p.2 * v (x₀ + R • p.2)) * Laplacian.laplacian φ p.1)
        (volume.prod sphMeas) := by
      have hkm : Measurable (fun p : Point × Point => pKernel R (p.1 - x₀) p.2) :=
        (measurable_const.mul (measurable_const.sub ((measurable_fst.sub measurable_const).norm.pow_const 2))).mul
          ((((measurable_fst.sub measurable_const).sub ((continuous_const_smul R).measurable.comp measurable_snd)).norm.pow_const 3).inv)
      exact (hkm.aestronglyMeasurable.mul hv_meas.comp_snd).mul hdφ.aestronglyMeasurable.comp_fst
    refine Integrable.mono'
      ((hdφ_int.norm.const_mul (R ^ 3 * ((R - r) ^ 3)⁻¹ * M')).mul_prod (integrable_const (1 : ℝ)))
      hsm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hv_ae]
      with p ⟨hvp, hξ⟩
    by_cases hpx : p.1 ∈ tsupport φ
    · have hpr : ‖p.1 - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using htsr hpx
      simp only [norm_mul, Real.norm_eq_abs, mul_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (pKernel_bound hR hr0 hrR hpr hξ) (by rwa [← Real.norm_eq_abs])
          (abs_nonneg _) (by positivity)) (abs_nonneg _)
    · simp [laplacian_eq_zero_of_notMem_tsupport hpx]
  have heq : ∫ x, poissonOp x₀ R v x * Laplacian.laplacian φ x =
      ∫ p : Point × Point, (pKernel R (p.1 - x₀) p.2 * v (x₀ + R • p.2)) * Laplacian.laplacian φ p.1
        ∂(volume.prod sphMeas) := by
    rw [MeasureTheory.integral_prod _ hprod]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [poissonOp, ← integral_mul_const])
  rw [heq, MeasureTheory.integral_prod_symm _ hprod]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [sphMeas_ae_norm_one] with ξ hξ
  simp_rw [mul_comm (pKernel R _ ξ) (v _), mul_assoc]
  rw [integral_const_mul]
  suffices ∫ x, pKernel R (x - x₀) ξ * Laplacian.laplacian φ x = 0 by simp [this]
  have hk_harm : WeakHarm (ball x₀ R) (fun x => pKernel R (x - x₀) ξ) := by
    refine weakHarm_of_laplacian_zero isOpen_ball ?_ fun x hx => ?_
    · have h0 := (pKernel_laplacian_zero hR hξ (z := 0) (by simp [hR])).1
      exact h0.comp (contDiff_id.sub contDiff_const).contDiffOn
        fun y hy => by simpa [mem_ball, dist_eq_norm] using hy
    · have hxr : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      have h0 := (pKernel_laplacian_zero hR hξ hxr).2
      have htr : Laplacian.laplacian (fun y => pKernel R (y - x₀) ξ) x =
          Laplacian.laplacian (fun z => pKernel R z ξ) (x - x₀) := by
        rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
            (fun y => pKernel R (y - x₀) ξ) (EuclideanSpace.basisFun (Fin 3) ℝ)) x,
          congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
            (fun z => pKernel R z ξ) (EuclideanSpace.basisFun (Fin 3) ℝ)) (x - x₀)]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcl : ContDiffAt ℝ 2 (fun z => pKernel R z ξ) (x - x₀) :=
          ((pKernel_laplacian_zero hR hξ hxr).1).contDiffAt (isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff]))
        have hsh : iteratedFDeriv ℝ 2 (fun y => pKernel R (y - x₀) ξ) x =
            iteratedFDeriv ℝ 2 (fun z => pKernel R z ξ) (x - x₀) := by
          exact iteratedFDeriv_comp_sub (f := fun z => pKernel R z ξ) 2 x₀ x
        rw [hsh]
      rw [htr, h0]
  exact hk_harm φ hφ hsupp hsub

private lemma poissonOp_const_one (x₀ : Point) {R : ℝ} (hR : 0 < R) {x : Point}
    (hx : x ∈ ball x₀ R) : poissonOp x₀ R (fun _ => 1) x = 1 := by
  have : IsProbabilityMeasure sphMeas := sphMeas_prob
  have hrad : ∀ z₁ z₂ : Point, ‖z₁‖ = ‖z₂‖ → ‖z₁‖ < R →
      poissonOp x₀ R (fun _ => 1) (x₀ + z₁) = poissonOp x₀ R (fun _ => 1) (x₀ + z₂) := by
    intro z₁ z₂ hnorm _
    rcases eq_or_ne z₁ z₂ with rfl | hne
    · rfl
    · let L : Point ≃ₗᵢ[ℝ] Point := (ℝ ∙ (z₁ - z₂))ᗮ.reflection
      have hLz : L z₁ = z₂ := by
        have horth : z₁ + z₂ ∈ (ℝ ∙ (z₁ - z₂))ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left,
            inner_sub_right, inner_sub_right, real_inner_comm z₂ z₁,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
          ring
        have h1 : L (z₁ + z₂) = z₁ + z₂ := Submodule.reflection_mem_subspace_eq_self horth
        have h2 : L (z₁ - z₂) = -(z₁ - z₂) :=
          Submodule.reflection_orthogonalComplement_singleton_eq_neg (z₁ - z₂)
        have h3 : (2 : ℝ) • L z₁ = (2 : ℝ) • z₂ := by
          have : L (z₁ + z₂) + L (z₁ - z₂) = (z₁ + z₂) + -(z₁ - z₂) := by rw [h1, h2]
          rw [← map_add, show (z₁ + z₂) + (z₁ - z₂) = (2 : ℝ) • z₁ by module, map_smul,
            show (z₁ + z₂) + -(z₁ - z₂) = (2 : ℝ) • z₂ by module] at this
          exact this
        exact smul_right_injective Point two_ne_zero h3
      have hker : ∀ ξ, pKernel R z₂ (L ξ) = pKernel R z₁ ξ := fun ξ => by
        rw [← hLz]; simp only [pKernel, L.norm_map, ← map_smul, ← map_sub]
      simp only [poissonOp, mul_one, add_sub_cancel_left]
      have hmap_eq : ∫ ξ, pKernel R z₂ ξ ∂(Measure.map L sphMeas) =
          ∫ ξ, pKernel R z₂ (L ξ) ∂sphMeas :=
        integral_map L.continuous.aemeasurable (measurable_pKernel R z₂).aestronglyMeasurable
      rw [sphMeas_map_isometry L] at hmap_eq
      rw [hmap_eq]; exact integral_congr_ae (ae_of_all _ fun ξ => (hker ξ).symm)
  have h0 : poissonOp x₀ R (fun _ => 1) x₀ = 1 := by
    simp only [poissonOp, sub_self, mul_one]
    have hae : ∀ᵐ ξ ∂sphMeas, pKernel R 0 ξ = 1 := by
      filter_upwards [sphMeas_ae_norm_one] with ξ hξ
      simp only [pKernel, norm_zero, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos hR, hξ, mul_one]
      have hR' : R ≠ 0 := hR.ne'; field_simp; ring
    rw [integral_congr_ae hae]; simp
  rcases eq_or_ne x x₀ with rfl | hne
  · exact h0
  · let s := ‖x - x₀‖
    have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hs_lt : s < R := by simpa [s, mem_ball, dist_eq_norm] using hx
    obtain ⟨hc, hh⟩ := poissonOp_cont_harm hR (v := fun _ => (1 : ℝ)) continuousOn_const
    let c := poissonOp x₀ R (fun _ => 1) x
    have hbd : ∀ y ∈ frontier (ball x₀ s), poissonOp x₀ R (fun _ => 1) y - c = 0 := fun y hy => by
      rw [frontier_ball x₀ hs_pos.ne', mem_sphere, dist_eq_norm] at hy
      have heq := hrad (y - x₀) (x - x₀) hy (by rw [hy]; exact hs_lt)
      simp only [add_sub_cancel] at heq; exact sub_eq_zero.mpr heq
    have hsub_harm : WeakHarm (ball x₀ s) (fun y => poissonOp x₀ R (fun _ => 1) y - c) := by
      intro φ hφ hsupp hsub
      have hint1 := integrable_mul_laplacian isOpen_ball hc hφ hsupp
        (hsub.trans (ball_subset_ball hs_lt.le))
      have hint2 : Integrable (fun y => c * Laplacian.laplacian φ y) volume :=
        (continuous_const.mul (continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))))
          |>.integrable_of_hasCompactSupport (hasCompactSupport_laplacian hsupp).mul_left
      have hc0 : ∫ y, c * Laplacian.laplacian φ y = 0 := by
        rw [ibp_laplacian contDiff_const (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp]
        simp [laplacian_const c]
      simp_rw [sub_mul]
      rw [integral_sub hint1 hint2, hh φ hφ hsupp (hsub.trans (ball_subset_ball hs_lt.le)), hc0, sub_zero]
    have hcl : closure (ball x₀ s) ⊆ ball x₀ R := by
      rw [closure_ball x₀ hs_pos.ne']; exact closedBall_subset_ball hs_lt
    have hzero : poissonOp x₀ R (fun _ => 1) x₀ - c = 0 :=
      weakHarm_eq_zero isOpen_ball isBounded_ball
        ((hc.mono hcl).sub continuousOn_const) hsub_harm hbd x₀
        (subset_closure (mem_ball_self hs_pos))
    rw [sub_eq_zero] at hzero; exact hzero.symm.trans h0

private lemma poissonOp_boundary {x₀ : Point} {R : ℝ} (hR : 0 < R) {v : Point → ℝ}
    (hv : ContinuousOn v (sphere x₀ R)) {y₀ : Point} (hy₀ : y₀ ∈ sphere x₀ R) :
    Tendsto (poissonOp x₀ R v) (𝓝[ball x₀ R] y₀) (𝓝 (v y₀)) := by
  have : IsProbabilityMeasure sphMeas := sphMeas_prob
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ := (isCompact_sphere x₀ R).exists_bound_of_continuousOn hv
  let M' := max M 0 + |v y₀| + 1
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousOn_iff.mp hv y₀ hy₀ (ε / 3) (by positivity)
  have hyR : ‖y₀ - x₀‖ = R := by simpa [mem_sphere, dist_eq_norm] using hy₀
  let η : ℝ := min (δ / 2) ((ε / 3) * (δ / 2) ^ 3 / (2 * R ^ 2 * M'))
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by positivity)
  refine ⟨min η (R / 2), lt_min hη_pos (half_pos hR), fun x hx hxy => ?_⟩
  have hxr : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have hxy' : ‖x - y₀‖ < η := lt_of_lt_of_le (by simpa [dist_eq_norm] using hxy) (min_le_left _ _)
  have h1 := poissonOp_const_one x₀ hR hx
  have hdiff : poissonOp x₀ R v x - v y₀ =
      ∫ ξ, pKernel R (x - x₀) ξ * (v (x₀ + R • ξ) - v y₀) ∂sphMeas := by
    obtain ⟨V, hVc, hVeq⟩ := extClosed
      (s := sphere x₀ R) isClosed_sphere hv (p := fun _ => True) (fun _ _ => trivial)
    have hker_int : Integrable (fun ξ => pKernel R (x - x₀) ξ) sphMeas := by
      refine Integrable.mono' (integrable_const (R ^ 3 * ((R - ‖x - x₀‖) ^ 3)⁻¹))
        (((measurable_pKernel _ _)).aestronglyMeasurable)
        ?_
      filter_upwards [sphMeas_ae_norm_one] with ξ hξ
      rw [Real.norm_eq_abs]; exact pKernel_bound hR (norm_nonneg _) hxr le_rfl hξ
    have hkv_int : Integrable (fun ξ => pKernel R (x - x₀) ξ * v (x₀ + R • ξ)) sphMeas := by
      refine Integrable.mono' (hker_int.mul_const M') ?_ ?_
      · exact hker_int.aestronglyMeasurable.mul
          ((hVc.comp (continuous_add_smul_pt _ _)).aestronglyMeasurable.congr
            (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                exact hVeq (show x₀ + R • ξ ∈ sphere x₀ R by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ])))
      · filter_upwards [sphMeas_ae_norm_one] with ξ hξ
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pKernel_nonneg hR hxr)]
        refine mul_le_mul_of_nonneg_left ?_ (pKernel_nonneg hR hxr)
        have hm := hM (x₀ + R • ξ) (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ])
        linarith [le_max_left M 0, abs_nonneg (v y₀)]
    simp_rw [mul_sub]
    rw [integral_sub hkv_int (hker_int.mul_const _), integral_mul_const]
    simp only [poissonOp, mul_one] at h1 ⊢; rw [h1, one_mul]
  rw [Real.dist_eq, hdiff]
  calc |∫ ξ, pKernel R (x - x₀) ξ * (v (x₀ + R • ξ) - v y₀) ∂sphMeas|
      ≤ ∫ ξ, |pKernel R (x - x₀) ξ * (v (x₀ + R • ξ) - v y₀)| ∂sphMeas :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (pKernel R (x - x₀) ξ * (ε / 3) + (ε / 3)) ∂sphMeas := by
        have hker_int : Integrable (fun ξ => pKernel R (x - x₀) ξ) sphMeas :=
          Integrable.mono' (integrable_const (R ^ 3 * ((R - ‖x - x₀‖) ^ 3)⁻¹))
            (((measurable_pKernel _ _)).aestronglyMeasurable)
            (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                rw [Real.norm_eq_abs]; exact pKernel_bound hR (norm_nonneg _) hxr le_rfl hξ)
        obtain ⟨V, hVc, hVeq⟩ := extClosed
          (s := sphere x₀ R) isClosed_sphere hv (p := fun _ => True) (fun _ _ => trivial)
        have hintL : Integrable (fun ξ => |pKernel R (x - x₀) ξ * (v (x₀ + R • ξ) - v y₀)|) sphMeas := by
          refine (Integrable.mono' (hker_int.mul_const (2 * M')) ?_ ?_).abs
          · exact hker_int.aestronglyMeasurable.mul
              (((hVc.comp (continuous_add_smul_pt _ _)).sub continuous_const).aestronglyMeasurable.congr
                (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                    show V (x₀ + R • ξ) - v y₀ = v (x₀ + R • ξ) - v y₀
                    rw [hVeq (show x₀ + R • ξ ∈ sphere x₀ R by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ])]))
          · filter_upwards [sphMeas_ae_norm_one] with ξ hξ
            rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pKernel_nonneg hR hxr)]
            refine mul_le_mul_of_nonneg_left ?_ (pKernel_nonneg hR hxr)
            have hm := hM (x₀ + R • ξ) (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ])
            rw [Real.norm_eq_abs] at hm ⊢
            have hm1 : |v (x₀ + R • ξ)| ≤ max M 0 := hm.trans (le_max_left M 0)
            have htr : |v (x₀ + R • ξ) - v y₀| ≤ |v (x₀ + R • ξ)| + |v y₀| := abs_sub _ _
            have hM'd : M' = max M 0 + |v y₀| + 1 := rfl
            linarith [abs_nonneg (v y₀), le_max_right M 0]
        refine integral_mono_ae hintL ((hker_int.mul_const _).add (integrable_const _)) ?_
        filter_upwards [sphMeas_ae_norm_one] with ξ hξ
        have hsp : x₀ + R • ξ ∈ sphere x₀ R := by
          simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]
        have hpk := pKernel_nonneg hR (ξ := ξ) hxr
        rw [abs_mul, abs_of_nonneg hpk]
        by_cases hd : dist (x₀ + R • ξ) y₀ < δ
        · have ho : |v (x₀ + R • ξ) - v y₀| < ε / 3 := by simpa [Real.dist_eq] using hosc _ hsp hd
          linarith [mul_le_mul_of_nonneg_left ho.le hpk]
        · have hfar : δ / 2 ≤ ‖x - x₀ - R • ξ‖ := by
            have h1 : δ ≤ ‖x₀ + R • ξ - y₀‖ := by simpa [dist_eq_norm] using not_lt.mp hd
            have h2 : ‖x₀ + R • ξ - y₀‖ ≤ ‖x - x₀ - R • ξ‖ + ‖x - y₀‖ := by
              have := norm_add_le (x₀ + R • ξ - x) (x - y₀)
              rw [show x₀ + R • ξ - x + (x - y₀) = x₀ + R • ξ - y₀ by abel,
                norm_sub_rev (x₀ + R • ξ) x,
                show x - (x₀ + R • ξ) = x - x₀ - R • ξ by abel] at this
              exact this
            linarith [min_le_left (δ / 2) ((ε / 3) * (δ / 2) ^ 3 / (2 * R ^ 2 * M'))]
          have hnum : R ^ 2 - ‖x - x₀‖ ^ 2 ≤ 2 * R * η := by
            have : R - ‖x - x₀‖ ≤ ‖x - y₀‖ := by
              have := norm_sub_norm_le (y₀ - x₀) (x - x₀)
              rw [hyR, show y₀ - x₀ - (x - x₀) = y₀ - x by abel, norm_sub_rev y₀ x] at this; linarith
            have : R + ‖x - x₀‖ ≤ 2 * R := by linarith
            nlinarith [norm_nonneg (x - x₀), hR]
          have hpk_le : pKernel R (x - x₀) ξ ≤ 2 * R ^ 2 * η * ((δ / 2) ^ 3)⁻¹ := by
            dsimp only [pKernel]
            calc R * (R ^ 2 - ‖x - x₀‖ ^ 2) * (‖x - x₀ - R • ξ‖ ^ 3)⁻¹
                ≤ R * (2 * R * η) * ((δ / 2) ^ 3)⁻¹ :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hnum hR.le)
                    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hfar 3))
                    (by positivity) (by positivity)
              _ = 2 * R ^ 2 * η * ((δ / 2) ^ 3)⁻¹ := by ring
          have hv_le : |v (x₀ + R • ξ) - v y₀| ≤ M' := by
            have hm := hM _ hsp; rw [Real.norm_eq_abs] at hm
            linarith [abs_sub (v (x₀ + R • ξ)) (v y₀), le_max_left M 0]
          have hprod_le : pKernel R (x - x₀) ξ * |v (x₀ + R • ξ) - v y₀| ≤ ε / 3 := by
            have hη2 : η ≤ (ε / 3) * (δ / 2) ^ 3 / (2 * R ^ 2 * M') := min_le_right _ _
            have hM'p : 0 < M' := by positivity
            calc pKernel R (x - x₀) ξ * |v (x₀ + R • ξ) - v y₀|
                ≤ (2 * R ^ 2 * η * ((δ / 2) ^ 3)⁻¹) * M' :=
                  mul_le_mul hpk_le hv_le (abs_nonneg _) (by positivity)
              _ ≤ (2 * R ^ 2 * ((ε / 3) * (δ / 2) ^ 3 / (2 * R ^ 2 * M')) * ((δ / 2) ^ 3)⁻¹) * M' := by
                  gcongr
              _ = ε / 3 := by
                  have h1' : M' ≠ 0 := hM'p.ne'
                  have h2' : R ≠ 0 := hR.ne'
                  have h3' : δ ≠ 0 := hδ.ne'
                  field_simp
          linarith [mul_nonneg hpk (show (0 : ℝ) ≤ ε / 3 by positivity)]
    _ = 2 * ε / 3 := by
        have hker_int : Integrable (fun ξ => pKernel R (x - x₀) ξ) sphMeas :=
          Integrable.mono' (integrable_const (R ^ 3 * ((R - ‖x - x₀‖) ^ 3)⁻¹))
            (((measurable_pKernel _ _)).aestronglyMeasurable)
            (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                rw [Real.norm_eq_abs]; exact pKernel_bound hR (norm_nonneg _) hxr le_rfl hξ)
        rw [integral_add (hker_int.mul_const _) (integrable_const _), integral_mul_const]
        simp only [poissonOp, mul_one] at h1; rw [h1]; simp; ring
    _ < ε := by linarith

private noncomputable def poissonMod (x₀ : Point) (R : ℝ) (v : Point → ℝ) (x : Point) : ℝ :=
  if x ∈ ball x₀ R then poissonOp x₀ R v x else v x

private lemma poissonMod_continuousOn {Ω : Set Point} {x₀ : Point} {R : ℝ} (hR : 0 < R)
    (hsub : closedBall x₀ R ⊆ Ω) {v : Point → ℝ} (hv : ContinuousOn v (closure Ω)) :
    ContinuousOn (poissonMod x₀ R v) (closure Ω) := by
  have hvs : ContinuousOn v (sphere x₀ R) :=
    hv.mono (sphere_subset_closedBall.trans (hsub.trans subset_closure))
  obtain ⟨hpc, _⟩ := poissonOp_cont_harm hR hvs
  intro x hx
  by_cases hxb : x ∈ ball x₀ R
  · exact ((hpc.continuousAt (isOpen_ball.mem_nhds hxb)).congr (by
      filter_upwards [isOpen_ball.mem_nhds hxb] with y hy; simp [poissonMod, hy])).continuousWithinAt
  · by_cases hxc : x ∈ closedBall x₀ R
    · have hxs : x ∈ sphere x₀ R := by
        rw [mem_sphere]; exact le_antisymm hxc (not_lt.mp hxb)
      have hb := poissonOp_boundary hR hvs hxs
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.mp hv x hx ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hyd => ?_⟩
      simp only [poissonMod, if_neg hxb]
      split_ifs with hyb
      · exact h₁ hyb (lt_of_lt_of_le hyd (min_le_left _ _))
      · exact h₂ y hy (lt_of_lt_of_le hyd (min_le_right _ _))
    · exact (hv x hx).congr_of_eventuallyEq
        (by filter_upwards [nhdsWithin_le_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hxc)]
              with y hy; exact if_neg fun h => hy (ball_subset_closedBall h))
        (if_neg hxb)

private lemma poissonOp_mono {x₀ : Point} {R : ℝ} (hR : 0 < R) {v₁ v₂ : Point → ℝ}
    (hc₁ : ContinuousOn v₁ (sphere x₀ R)) (hc₂ : ContinuousOn v₂ (sphere x₀ R))
    (hle : ∀ y ∈ sphere x₀ R, v₁ y ≤ v₂ y) {x : Point} (hx : x ∈ ball x₀ R) :
    poissonOp x₀ R v₁ x ≤ poissonOp x₀ R v₂ x := by
  have : IsProbabilityMeasure sphMeas := sphMeas_prob
  have hxr : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
  have hint : ∀ v : Point → ℝ, ContinuousOn v (sphere x₀ R) →
      Integrable (fun ξ => pKernel R (x - x₀) ξ * v (x₀ + R • ξ)) sphMeas := fun v hv => by
    obtain ⟨M, hM⟩ := (isCompact_sphere x₀ R).exists_bound_of_continuousOn hv
    obtain ⟨V, hVc, hVeq⟩ := extClosed
      (s := sphere x₀ R) isClosed_sphere hv (p := fun _ => True) (fun _ _ => trivial)
    refine Integrable.mono' (integrable_const (R ^ 3 * ((R - ‖x - x₀‖) ^ 3)⁻¹ * max M 0))
      ((((measurable_pKernel _ _)).aestronglyMeasurable).mul
        ((hVc.comp (continuous_add_smul_pt _ _)).aestronglyMeasurable.congr
          (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
              exact hVeq (show x₀ + R • ξ ∈ sphere x₀ R by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]))))
      (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul (pKernel_bound hR (norm_nonneg _) hxr le_rfl hξ)
            ((hM _ (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ])).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity))
  refine integral_mono_ae (hint v₁ hc₁) (hint v₂ hc₂) ?_
  filter_upwards [sphMeas_ae_norm_one] with ξ hξ
  exact mul_le_mul_of_nonneg_left
    (hle _ (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]))
    (pKernel_nonneg hR hxr)

private def IsSubfn (Ω : Set Point) (g v : Point → ℝ) : Prop :=
  ContinuousOn v (closure Ω) ∧ (∀ x ∈ frontier Ω, v x ≤ g x) ∧
    ∀ (x₀ : Point) (R : ℝ), 0 < R → closedBall x₀ R ⊆ Ω →
      ∀ x ∈ ball x₀ R, v x ≤ poissonOp x₀ R v x

private lemma subfn_le_of_frontier_le {Ω : Set Point} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {v : Point → ℝ} (hc : ContinuousOn v (closure Ω))
    (hsub : ∀ (x₀ : Point) (R : ℝ), 0 < R → closedBall x₀ R ⊆ Ω →
      ∀ x ∈ ball x₀ R, v x ≤ poissonOp x₀ R v x)
    {M : ℝ} (hbd : ∀ x ∈ frontier Ω, v x ≤ M) :
    ∀ x ∈ closure Ω, v x ≤ M := by
  have : IsProbabilityMeasure sphMeas := sphMeas_prob
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨x₀, hx₀, hmax⟩ := hbdd.isCompact_closure.exists_isMaxOn hne hc
    suffices v x₀ ≤ M from fun x hx => (hmax hx).trans this
    by_cases hxΩ : x₀ ∈ Ω
    · let S : Set Point := {x ∈ Ω | v x = v x₀}
      have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun x ⟨hx_in, hxeq⟩ => by
        obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx_in
        refine ⟨R / 2, half_pos hR, fun y hy => ?_⟩
        have hyΩ : y ∈ Ω := hball (ball_subset_ball (by linarith) hy)
        refine ⟨hyΩ, le_antisymm (hmax (subset_closure hyΩ)) ?_⟩
        rcases eq_or_ne y x with rfl | hyx
        · exact hxeq.ge
        · by_contra hlt; have hlt' : v y < v x₀ := not_le.mp hlt
          let r := ‖y - x‖
          have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
          have hrR : r < R / 2 := by simpa [r, mem_ball, dist_eq_norm] using hy
          have hcb : closedBall x r ⊆ Ω := (closedBall_subset_ball (by linarith)).trans hball
          have hle := hsub x r hr hcb x (mem_ball_self hr)
          rw [hxeq] at hle
          have hker0 : ∀ᵐ ξ ∂sphMeas, pKernel r (x - x) ξ = 1 := by
            filter_upwards [sphMeas_ae_norm_one] with ξ hξ
            simp only [sub_self, pKernel, norm_zero, zero_sub, norm_neg, norm_smul,
              Real.norm_eq_abs, abs_of_pos hr, hξ, mul_one]
            have hr' : r ≠ 0 := hr.ne'; field_simp; ring
          let ξ₀ : Point := r⁻¹ • (y - x)
          have hξ₀ : ‖ξ₀‖ = 1 := by
            simp [ξ₀, norm_smul, abs_of_pos (inv_pos.mpr hr), r, inv_mul_cancel₀ hr.ne']
          have hy_eq : x + r • ξ₀ = y := by simp [ξ₀, smul_smul, mul_inv_cancel₀ hr.ne']
          let ε := (v x₀ - v y) / 2
          have hvs : ContinuousOn v (sphere x r) :=
            hc.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure))
          obtain ⟨δ, hδ, hosc⟩ := Metric.continuousOn_iff.mp hvs y
            (show y ∈ sphere x r by rw [mem_sphere, dist_eq_norm]) ε (by dsimp [ε]; linarith)
          have hbad : ∀ᵐ ξ ∂sphMeas,
              v (x + r • ξ) ≤ v x₀ - (ball ξ₀ (δ / r)).indicator (fun _ => ε) ξ := by
            filter_upwards [sphMeas_ae_norm_one] with ξ hξ
            have hsp : x + r • ξ ∈ sphere x r := by
              simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ]
            by_cases hb : ξ ∈ ball ξ₀ (δ / r)
            · simp only [indicator_of_mem hb]
              have hd : dist (x + r • ξ) y < δ := by
                rw [← hy_eq, dist_eq_norm, show x + r • ξ - (x + r • ξ₀) = r • (ξ - ξ₀) by
                  rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
                have hlt_d : ‖ξ - ξ₀‖ < δ / r := by simpa [mem_ball, dist_eq_norm] using hb
                linarith [(lt_div_iff₀ hr).mp hlt_d]
              have := hosc _ hsp hd; rw [Real.dist_eq] at this
              linarith [(abs_lt.mp this).2, show ε = (v x₀ - v y) / 2 from rfl]
            · simp only [indicator_of_notMem hb, sub_zero]
              exact hmax (subset_closure (hcb (sphere_subset_closedBall hsp)))
          have hv_int : Integrable (fun ξ => v (x + r • ξ)) sphMeas := by
            obtain ⟨Mv, hMv⟩ := (isCompact_sphere x r).exists_bound_of_continuousOn hvs
            obtain ⟨V, hVc, hVeq⟩ := extClosed
              (s := sphere x r) isClosed_sphere hvs (p := fun _ => True) (fun _ _ => trivial)
            exact Integrable.mono' (integrable_const (max Mv 0))
              ((hVc.comp (continuous_add_smul_pt _ _)).aestronglyMeasurable.congr
                (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                    exact hVeq (show x + r • ξ ∈ sphere x r by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ])))
              (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                  have hm : x + r • ξ ∈ sphere x r := by
                    simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ]
                  exact (hMv _ hm).trans (le_max_left _ _))
          have h1 : poissonOp x r v x = ∫ ξ, v (x + r • ξ) ∂sphMeas :=
            integral_congr_ae (by filter_upwards [hker0] with ξ hξ; show pKernel r (x - x) ξ * v (x + r • ξ) = v (x + r • ξ); rw [hξ, one_mul])
          have h2 : ∫ ξ, v (x + r • ξ) ∂sphMeas ≤
              v x₀ - ε * (sphMeas (ball ξ₀ (δ / r))).toReal := by
            have hind : Integrable ((ball ξ₀ (δ / r)).indicator (fun _ : Point => ε)) sphMeas :=
              (integrable_const ε).indicator isOpen_ball.measurableSet
            calc ∫ ξ, v (x + r • ξ) ∂sphMeas
                ≤ ∫ ξ, (v x₀ - (ball ξ₀ (δ / r)).indicator (fun _ => ε) ξ) ∂sphMeas :=
                  integral_mono_ae hv_int ((integrable_const _).sub hind) hbad
              _ = v x₀ - ε * (sphMeas (ball ξ₀ (δ / r))).toReal := by
                  rw [integral_sub (integrable_const _) hind, integral_indicator isOpen_ball.measurableSet]
                  simp [mul_comm, Measure.real]
          have hsp_pos : 0 < (sphMeas (ball ξ₀ (δ / r))).toReal :=
            ENNReal.toReal_pos (sphMeas_ball_pos hξ₀ (div_pos hδ hr)).ne' (measure_ne_top _ _)
          have : 0 < ε * (sphMeas (ball ξ₀ (δ / r))).toReal := mul_pos (by dsimp [ε]; linarith) hsp_pos
          linarith
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
      let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • eBasis 0 ∈ S}
      have hTbdd : BddAbove T := ⟨max R 0 + 1, fun t ⟨ht0, htS⟩ => by
        have hm := hR htS.1
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0, norm_eBasis, mul_one] at hm
        linarith [le_max_left R 0]⟩
      let t₁ := sSup T
      let y₁ := x₀ + t₁ • eBasis 0
      have hy₁_cl : y₁ ∈ closure S := Metric.mem_closure_iff.mpr fun ε hε => by
        obtain ⟨t, htT, hlt⟩ := exists_lt_of_lt_csSup (⟨0, le_rfl, by simp [S, hxΩ]⟩ : T.Nonempty)
          (sub_lt_self t₁ hε)
        refine ⟨x₀ + t • eBasis 0, htT.2, ?_⟩
        rw [dist_eq_norm, show y₁ - (x₀ + t • eBasis 0) = (t₁ - t) • eBasis 0 by
          dsimp [y₁]; rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, norm_eBasis, mul_one,
          abs_of_nonneg (sub_nonneg.mpr (le_csSup hTbdd htT))]; linarith
      have hy₁_clΩ : y₁ ∈ closure Ω := closure_mono (fun _ h => h.1) hy₁_cl
      have hy₁_eq : v y₁ = v x₀ := by
        have hcl : IsClosed {x ∈ closure Ω | v x = v x₀} :=
          IsSeqClosed.isClosed fun seq' lim' hseq hlim => by
            have hl : lim' ∈ closure Ω :=
              isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => (hseq n).1)
            exact ⟨hl, tendsto_nhds_unique
              ((hc lim' hl).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall fun n => (hseq n).1)))
              (tendsto_const_nhds.congr fun n => ((hseq n).2).symm)⟩
        have hsub_cl : S ⊆ {x ∈ closure Ω | v x = v x₀} := fun x hx => ⟨subset_closure hx.1, hx.2⟩
        exact (closure_minimal hsub_cl hcl hy₁_cl).2
      have hy₁_notΩ : y₁ ∉ Ω := fun hyΩ => by
        obtain ⟨δ, hδ, hsb⟩ := Metric.isOpen_iff.mp hS_open y₁ ⟨hyΩ, hy₁_eq⟩
        have h0T : (0 : ℝ) ∈ T := ⟨le_rfl, by simp [S, hxΩ]⟩
        have hm : t₁ + δ / 2 ∈ T := ⟨by have : 0 ≤ t₁ := le_csSup hTbdd h0T; linarith,
          hsb (by rw [mem_ball, dist_eq_norm, show x₀ + (t₁ + δ / 2) • eBasis 0 - y₁ =
            (δ / 2) • eBasis 0 by dsimp [y₁]; rw [add_smul]; abel, norm_smul, Real.norm_eq_abs,
            abs_of_pos (half_pos hδ), norm_eBasis, mul_one]; linarith)⟩
        linarith [le_csSup hTbdd hm]
      rw [← hy₁_eq]; exact hbd y₁ ⟨hy₁_clΩ, by rwa [hΩ.interior_eq]⟩
    · exact hbd x₀ ⟨hx₀, by rwa [hΩ.interior_eq]⟩
  · intro x hx; exact False.elim (hne ⟨x, hx⟩)

private lemma weakHarm_poisson_eq {U : Set Point} {h : Point → ℝ} (hc : ContinuousOn h U)
    (hh : WeakHarm U h) {x₀ : Point} {R : ℝ} (hR : 0 < R) (hcb : closedBall x₀ R ⊆ U)
    {x : Point} (hx : x ∈ ball x₀ R) : poissonOp x₀ R h x = h x := by
  let w := poissonMod x₀ R h
  have hcw : ContinuousOn w (closedBall x₀ R) := by
    have hvs : ContinuousOn h (sphere x₀ R) := hc.mono (sphere_subset_closedBall.trans hcb)
    obtain ⟨hpc, _⟩ := poissonOp_cont_harm hR hvs
    intro y hy
    by_cases hyb : y ∈ ball x₀ R
    · exact ((hpc.continuousAt (isOpen_ball.mem_nhds hyb)).congr (by
        filter_upwards [isOpen_ball.mem_nhds hyb] with z hz; simp [w, poissonMod, hz])).continuousWithinAt
    · have hys : y ∈ sphere x₀ R := mem_sphere.mpr (le_antisymm hy (not_lt.mp hyb))
      have hb := poissonOp_boundary hR hvs hys
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.mp (hc.mono hcb) y hy ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz hzd => ?_⟩
      simp only [w, poissonMod, if_neg hyb]
      split_ifs with hzb
      · exact h₁ hzb (lt_of_lt_of_le hzd (min_le_left _ _))
      · exact h₂ z hz (lt_of_lt_of_le hzd (min_le_right _ _))
  have hhw : WeakHarm (ball x₀ R) (fun y => w y - h y) := by
    obtain ⟨hpc, hph⟩ := poissonOp_cont_harm hR (hc.mono (sphere_subset_closedBall.trans hcb))
    intro φ hφ hsupp hsub
    have heq : ∫ y, w y * Laplacian.laplacian φ y =
        ∫ y, poissonOp x₀ R h y * Laplacian.laplacian φ y :=
      integral_congr_ae (ae_of_all _ fun y => by
        by_cases hy : y ∈ tsupport φ
        · simp [w, poissonMod, hsub hy]
        · simp [laplacian_eq_zero_of_notMem_tsupport hy])
    simp_rw [sub_mul]
    rw [integral_sub
        (integrable_mul_laplacian isOpen_ball (hcw.mono ball_subset_closedBall) hφ hsupp hsub)
        (integrable_mul_laplacian isOpen_ball (hc.mono (ball_subset_closedBall.trans hcb)) hφ hsupp hsub),
      heq, hph φ hφ hsupp hsub, hh φ hφ hsupp (hsub.trans (ball_subset_closedBall.trans hcb)), sub_zero]
  have hcl : closure (ball x₀ R) = closedBall x₀ R := closure_ball x₀ hR.ne'
  have h0 := weakHarm_eq_zero isOpen_ball isBounded_ball
    (by rw [hcl]; exact hcw.sub (hc.mono hcb)) hhw
    (fun y hy => by
      rw [frontier_ball x₀ hR.ne'] at hy
      have hnb : y ∉ ball x₀ R := by rw [mem_ball, mem_sphere.mp hy]; exact lt_irrefl _
      simp [w, poissonMod, hnb]) x (by rw [hcl]; exact ball_subset_closedBall hx)
  simp only [w, poissonMod, if_pos hx] at h0; linarith

private lemma isSubfn_max {Ω : Set Point} {g v₁ v₂ : Point → ℝ}
    (h₁ : IsSubfn Ω g v₁) (h₂ : IsSubfn Ω g v₂) : IsSubfn Ω g (fun x => max (v₁ x) (v₂ x)) :=
  ⟨h₁.1.sup h₂.1, fun x hx => max_le (h₁.2.1 x hx) (h₂.2.1 x hx),
    fun x₀ R hR hcb x hx => max_le
      ((h₁.2.2 x₀ R hR hcb x hx).trans (poissonOp_mono hR
        (h₁.1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
        ((h₁.1.sup h₂.1).mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
        (fun _ _ => le_max_left _ _) hx))
      ((h₂.2.2 x₀ R hR hcb x hx).trans (poissonOp_mono hR
        (h₂.1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
        ((h₁.1.sup h₂.1).mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
        (fun _ _ => le_max_right _ _) hx))⟩

private lemma isSubfn_poissonMod {Ω : Set Point} (hΩ : IsOpen Ω) {g v : Point → ℝ}
    (hv : IsSubfn Ω g v) {x₀ : Point} {R : ℝ} (hR : 0 < R) (hcb : closedBall x₀ R ⊆ Ω) :
    IsSubfn Ω g (poissonMod x₀ R v) ∧ ∀ x ∈ closure Ω, v x ≤ poissonMod x₀ R v x := by
  let w := poissonMod x₀ R v
  have hcw : ContinuousOn w (closure Ω) := poissonMod_continuousOn hR hcb hv.1
  have hge : ∀ x ∈ closure Ω, v x ≤ w x := fun x _ => by
    dsimp only [w, poissonMod]; split_ifs with hx
    · exact hv.2.2 x₀ R hR hcb x hx
    · exact le_rfl
  refine ⟨⟨hcw, fun x hx => by
    have hnb : x ∉ ball x₀ R := fun hb => hx.2 (by rw [hΩ.interior_eq]; exact hcb (ball_subset_closedBall hb))
    simp only [w, poissonMod, if_neg hnb]; exact hv.2.1 x hx, ?_⟩, hge⟩
  intro y₀ s hs hcb' x hx
  have hws : ContinuousOn w (sphere y₀ s) :=
    hcw.mono (sphere_subset_closedBall.trans (hcb'.trans subset_closure))
  have hvs : ContinuousOn v (sphere y₀ s) :=
    hv.1.mono (sphere_subset_closedBall.trans (hcb'.trans subset_closure))
  by_cases hxb : x ∈ ball x₀ R
  · let W := ball x₀ R ∩ ball y₀ s
    let pw := poissonMod y₀ s w
    have hcpw : ContinuousOn pw (closure Ω) := poissonMod_continuousOn hs hcb' hcw
    have hclW : closure W ⊆ closedBall x₀ R ∩ closedBall y₀ s :=
      subset_inter ((closure_mono inter_subset_left).trans (closure_ball x₀ hR.ne').subset)
        ((closure_mono inter_subset_right).trans (closure_ball y₀ hs.ne').subset)
    have hclW_Ω : closure W ⊆ closure Ω :=
      hclW.trans (inter_subset_left.trans (hcb.trans subset_closure))
    have hhW : WeakHarm W (fun z => w z - pw z) := by
      obtain ⟨hc1, hh1⟩ := poissonOp_cont_harm hR
        (hv.1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
      obtain ⟨hc2, hh2⟩ := poissonOp_cont_harm hs hws
      intro φ hφ hsupp hsub
      have h1 : tsupport φ ⊆ ball x₀ R := hsub.trans inter_subset_left
      have h2 : tsupport φ ⊆ ball y₀ s := hsub.trans inter_subset_right
      have he1 : ∫ z, w z * Laplacian.laplacian φ z =
          ∫ z, poissonOp x₀ R v z * Laplacian.laplacian φ z :=
        integral_congr_ae (ae_of_all _ fun z => by
          by_cases hz : z ∈ tsupport φ
          · simp [w, poissonMod, h1 hz]
          · simp [laplacian_eq_zero_of_notMem_tsupport hz])
      have he2 : ∫ z, pw z * Laplacian.laplacian φ z =
          ∫ z, poissonOp y₀ s w z * Laplacian.laplacian φ z :=
        integral_congr_ae (ae_of_all _ fun z => by
          by_cases hz : z ∈ tsupport φ
          · simp [pw, poissonMod, h2 hz]
          · simp [laplacian_eq_zero_of_notMem_tsupport hz])
      simp_rw [sub_mul]
      rw [integral_sub
          (integrable_mul_laplacian (isOpen_ball.inter isOpen_ball) (hcw.mono (subset_closure.trans hclW_Ω)) hφ hsupp hsub)
          (integrable_mul_laplacian (isOpen_ball.inter isOpen_ball) (hcpw.mono (subset_closure.trans hclW_Ω)) hφ hsupp hsub),
        he1, he2, hh1 φ hφ hsupp h1, hh2 φ hφ hsupp h2, sub_zero]
    have hbdW : ∀ z ∈ frontier W, w z - pw z ≤ 0 := fun z hz => by
      have hzc := hclW hz.1
      have hzn : z ∉ W := by have h2 := hz.2; rwa [(isOpen_ball.inter isOpen_ball).interior_eq] at h2
      by_cases hzs : z ∈ ball y₀ s
      · have hzr : z ∉ ball x₀ R := fun hr => hzn ⟨hr, hzs⟩
        simp only [w, pw, poissonMod, if_neg hzr, if_pos hzs, sub_nonpos]
        exact (hv.2.2 y₀ s hs hcb' z hzs).trans (poissonOp_mono hs hvs hws
          (fun u hu => hge u (subset_closure (hcb' (sphere_subset_closedBall hu)))) hzs)
      · have hpw : pw z = w z := if_neg hzs
        linarith
    have hle := weakSubharm_max_principle (isOpen_ball.inter isOpen_ball)
      (isBounded_ball.subset inter_subset_left) ((hcw.sub hcpw).mono hclW_Ω)
      (fun φ a b c _ => (hhW φ a b c).ge) hbdW x (subset_closure ⟨hxb, hx⟩)
    have hpw : pw x = poissonOp y₀ s w x := if_pos hx
    change w x - pw x ≤ 0 at hle; rw [hpw] at hle; linarith
  · simp only [w, poissonMod, if_neg hxb]
    exact (hv.2.2 y₀ s hs hcb' x hx).trans (poissonOp_mono hs hvs hws
      (fun u hu => hge u (subset_closure (hcb' (sphere_subset_closedBall hu)))) hx)

private lemma pKernel_lipschitz_half {R : ℝ} (hR : 0 < R) {ξ : Point} (hξ : ‖ξ‖ = 1)
    {z₁ z₂ : Point} (hz₁ : ‖z₁‖ ≤ R / 2) (hz₂ : ‖z₂‖ ≤ R / 2) :
    |pKernel R z₁ ξ - pKernel R z₂ ξ| ≤ 800 * R⁻¹ * ‖z₁ - z₂‖ := by
  let a₁ := ‖z₁ - R • ξ‖
  let a₂ := ‖z₂ - R • ξ‖
  have hlo : ∀ z : Point, ‖z‖ ≤ R / 2 → R / 2 ≤ ‖z - R • ξ‖ ∧ ‖z - R • ξ‖ ≤ 2 * R := fun z hz => by
    have h1 := norm_sub_norm_le (R • ξ) z
    have h2 := norm_sub_le z (R • ξ)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hξ, mul_one] at h1 h2
    rw [norm_sub_rev] at h1; constructor <;> linarith [norm_nonneg z]
  obtain ⟨ha₁_lo, ha₁_hi⟩ := hlo z₁ hz₁
  obtain ⟨ha₂_lo, ha₂_hi⟩ := hlo z₂ hz₂
  have ha₁_pos : 0 < a₁ := by linarith
  have ha₂_pos : 0 < a₂ := by linarith
  have hadiff : |a₁ - a₂| ≤ ‖z₁ - z₂‖ := by
    simpa [a₁, a₂, sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - R • ξ) (z₂ - R • ξ)
  have h1 : |(R ^ 2 - ‖z₁‖ ^ 2) - (R ^ 2 - ‖z₂‖ ^ 2)| ≤ R * ‖z₁ - z₂‖ := by
    have : (R ^ 2 - ‖z₁‖ ^ 2) - (R ^ 2 - ‖z₂‖ ^ 2) = (‖z₂‖ - ‖z₁‖) * (‖z₂‖ + ‖z₁‖) := by ring
    rw [this, abs_mul, abs_sub_comm, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    calc |‖z₁‖ - ‖z₂‖| * (‖z₂‖ + ‖z₁‖)
        ≤ ‖z₁ - z₂‖ * R := mul_le_mul (abs_norm_sub_norm_le z₁ z₂) (by linarith)
            (by positivity) (norm_nonneg _)
      _ = R * ‖z₁ - z₂‖ := mul_comm _ _
  have h2 : |(a₁ ^ 3)⁻¹ - (a₂ ^ 3)⁻¹| ≤ 768 * (R ^ 4)⁻¹ * ‖z₁ - z₂‖ := by
    have : (a₁ ^ 3)⁻¹ - (a₂ ^ 3)⁻¹ =
        (a₂ - a₁) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2) * (a₁ ^ 3 * a₂ ^ 3)⁻¹ := by
      field_simp; ring
    rw [this, abs_mul, abs_mul, abs_sub_comm, abs_of_nonneg (by nlinarith : 0 ≤ a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2), abs_of_pos (inv_pos.mpr (mul_pos (pow_pos ha₁_pos 3) (pow_pos ha₂_pos 3)))]
    have hnum : a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 ≤ 12 * R ^ 2 := by nlinarith
    have hden : (R / 2) ^ 6 ≤ a₁ ^ 3 * a₂ ^ 3 := by
      rw [show (R / 2) ^ 6 = (R / 2) ^ 3 * (R / 2) ^ 3 by ring]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha₁_lo 3)
        (pow_le_pow_left₀ (by positivity) ha₂_lo 3) (by positivity) (by positivity)
    calc |a₁ - a₂| * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2) * (a₁ ^ 3 * a₂ ^ 3)⁻¹
        ≤ ‖z₁ - z₂‖ * (12 * R ^ 2) * ((R / 2) ^ 6)⁻¹ :=
          mul_le_mul (mul_le_mul hadiff hnum (by positivity) (norm_nonneg _))
            (inv_anti₀ (by positivity) hden) (by positivity) (by positivity)
      _ = 768 * (R ^ 4)⁻¹ * ‖z₁ - z₂‖ := by field_simp; ring
  have hsplit : pKernel R z₁ ξ - pKernel R z₂ ξ =
      R * (((R ^ 2 - ‖z₁‖ ^ 2) - (R ^ 2 - ‖z₂‖ ^ 2)) * (a₁ ^ 3)⁻¹ +
        (R ^ 2 - ‖z₂‖ ^ 2) * ((a₁ ^ 3)⁻¹ - (a₂ ^ 3)⁻¹)) := by
    simp only [pKernel, a₁, a₂]; ring
  have ha₁_inv : (a₁ ^ 3)⁻¹ ≤ 8 * (R ^ 3)⁻¹ := by
    calc (a₁ ^ 3)⁻¹ ≤ ((R / 2) ^ 3)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ha₁_lo 3)
      _ = 8 * (R ^ 3)⁻¹ := by field_simp; ring
  have hp2 : |R ^ 2 - ‖z₂‖ ^ 2| ≤ R ^ 2 := by
    rw [abs_of_nonneg (by nlinarith [norm_nonneg z₂])]; nlinarith [sq_nonneg ‖z₂‖]
  rw [hsplit, abs_mul, abs_of_pos hR]
  have hsum := abs_add_le (((R ^ 2 - ‖z₁‖ ^ 2) - (R ^ 2 - ‖z₂‖ ^ 2)) * (a₁ ^ 3)⁻¹)
    ((R ^ 2 - ‖z₂‖ ^ 2) * ((a₁ ^ 3)⁻¹ - (a₂ ^ 3)⁻¹))
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (a₁ ^ 3)⁻¹)] at hsum
  have ht1 : |(R ^ 2 - ‖z₁‖ ^ 2) - (R ^ 2 - ‖z₂‖ ^ 2)| * (a₁ ^ 3)⁻¹ ≤ 8 * (R ^ 2)⁻¹ * ‖z₁ - z₂‖ :=
    (mul_le_mul h1 ha₁_inv (by positivity) (by positivity)).trans_eq (by field_simp)
  have ht2 : |R ^ 2 - ‖z₂‖ ^ 2| * |(a₁ ^ 3)⁻¹ - (a₂ ^ 3)⁻¹| ≤ 768 * (R ^ 2)⁻¹ * ‖z₁ - z₂‖ :=
    (mul_le_mul hp2 h2 (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  calc R * |((R ^ 2 - ‖z₁‖ ^ 2) - (R ^ 2 - ‖z₂‖ ^ 2)) * (a₁ ^ 3)⁻¹ +
          (R ^ 2 - ‖z₂‖ ^ 2) * ((a₁ ^ 3)⁻¹ - (a₂ ^ 3)⁻¹)|
      ≤ R * (776 * (R ^ 2)⁻¹ * ‖z₁ - z₂‖) :=
        mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hR.le
    _ = 776 * R⁻¹ * ‖z₁ - z₂‖ := by field_simp
    _ ≤ 800 * R⁻¹ * ‖z₁ - z₂‖ := by
        have : 0 ≤ R⁻¹ * ‖z₁ - z₂‖ := by positivity
        linarith

private lemma exterior_ball_of_smooth_boundary {Ω : Set Point} (hΩ : IsOpen Ω)
    (hsmooth : HasSmoothBoundary Ω) {x₀ : Point} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (c : Point) (a : ℝ), 0 < a ∧ dist x₀ c = a ∧
      ∀ y ∈ closure Ω, y ≠ x₀ → a < dist y c := by
  obtain ⟨U, ρ, hUo, hxU, hρ, hρ0, hdρ, hUΩ⟩ := hsmooth x₀ hx₀
  have hρ2 : ContDiffAt ℝ 2 ρ x₀ := (hρ.contDiffAt (hUo.mem_nhds hxU)).of_le (WithTop.coe_le_coe.mpr le_top)
  let L := fderiv ℝ ρ x₀
  let ν₀ : Point := (InnerProductSpace.toDual ℝ Point).symm L
  have hν₀_ne : ν₀ ≠ 0 := fun h => hdρ (by simpa [ν₀] using congrArg (InnerProductSpace.toDual ℝ Point) h)
  have hν_pos : 0 < ‖ν₀‖ := norm_pos_iff.mpr hν₀_ne
  let ν : Point := ‖ν₀‖⁻¹ • ν₀
  have hν1 : ‖ν‖ = 1 := by simp [ν, norm_smul, abs_of_pos (inv_pos.mpr hν_pos), inv_mul_cancel₀ hν_pos.ne']
  have hL_eq : ∀ v : Point, L v = ‖ν₀‖ * ⟪ν, v⟫_ℝ := fun v => by
    have : L v = ⟪ν₀, v⟫_ℝ := by
      change L v = (InnerProductSpace.toDual ℝ Point) ν₀ v; simp [ν₀]
    rw [this]; simp only [ν, real_inner_smul_left]; rw [← mul_assoc, mul_inv_cancel₀ hν_pos.ne', one_mul]
  obtain ⟨K, δ₁, hδ₁, hK⟩ : ∃ K δ₁ : ℝ, 0 < δ₁ ∧ closedBall x₀ δ₁ ⊆ U ∧
      ∀ y ∈ closedBall x₀ δ₁, |ρ y - L (y - x₀)| ≤ K * ‖y - x₀‖ ^ 2 := by
    obtain ⟨δ₀, hδ₀, hsb₀⟩ := Metric.isOpen_iff.mp hUo x₀ hxU
    let δ₁ := δ₀ / 2
    have hδ₁ : 0 < δ₁ := half_pos hδ₀
    have hcb : closedBall x₀ δ₁ ⊆ U := (closedBall_subset_ball (half_lt_self hδ₀)).trans hsb₀
    have hρ_on : ∀ z ∈ ball x₀ δ₀, ContDiffAt ℝ 2 ρ z := fun z hz =>
      (hρ.contDiffAt (hUo.mem_nhds (hsb₀ hz))).of_le (WithTop.coe_le_coe.mpr le_top)
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ ρ) (ball x₀ δ₀) := fun z hz =>
      ((hρ_on z hz).fderiv_right (m := 1) (by norm_num)).contDiffWithinAt
    have hf2_cont : ContinuousOn (fderiv ℝ (fderiv ℝ ρ)) (closedBall x₀ δ₁) :=
      (hf1.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
        (closedBall_subset_ball (half_lt_self hδ₀))
    obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall x₀ δ₁).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ ρ)) hf2_cont
    let K := max K₀ 0
    have hlip : ∀ z ∈ closedBall x₀ δ₁, ‖fderiv ℝ ρ z - L‖ ≤ K * ‖z - x₀‖ := fun z hz =>
      (convex_closedBall x₀ δ₁).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hf1.contDiffAt (isOpen_ball.mem_nhds
          (closedBall_subset_ball (half_lt_self hδ₀) hw))).differentiableAt one_ne_zero)
        (fun w hw => (hK₀ w hw).trans (le_max_left _ _))
        (mem_closedBall_self hδ₁.le) hz
    refine ⟨K, δ₁, hδ₁, hcb, fun y hy => ?_⟩
    let g : Point → ℝ := fun z => ρ z - L (z - x₀)
    have hg0 : g x₀ = 0 := by simp [g, hρ0]
    have hgd : ∀ z ∈ closedBall x₀ δ₁, HasFDerivAt g (fderiv ℝ ρ z - L) z := fun z hz =>
      ((hρ_on z (closedBall_subset_ball (half_lt_self hδ₀) hz)).differentiableAt (by simp)).hasFDerivAt.sub
        (L.hasFDerivAt.comp z (hasFDerivAt_id z |>.sub_const x₀))
    have hmv := (convex_segment x₀ y).norm_image_sub_le_of_norm_fderiv_le
      (s := segment ℝ x₀ y)
      (fun z hz => (hgd z ((convex_closedBall x₀ δ₁).segment_subset
        (mem_closedBall_self hδ₁.le) hy hz)).differentiableAt)
      (fun z hz => by
        rw [(hgd z ((convex_closedBall x₀ δ₁).segment_subset
          (mem_closedBall_self hδ₁.le) hy hz)).fderiv]
        have hz_le : ‖z - x₀‖ ≤ ‖y - x₀‖ := by
          rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
          rw [show a • x₀ + b • y - x₀ = b • (y - x₀) by
            calc a • x₀ + b • y - x₀ = a • x₀ + b • y - (a + b) • x₀ := by rw [hab, one_smul]
              _ = b • (y - x₀) := by rw [add_smul, smul_sub]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        exact (hlip z ((convex_closedBall x₀ δ₁).segment_subset
          (mem_closedBall_self hδ₁.le) hy hz)).trans
          (mul_le_mul_of_nonneg_left hz_le (le_max_right _ _)))
      (left_mem_segment ℝ x₀ y) (right_mem_segment ℝ x₀ y)
    rw [hg0, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv.trans_eq (by ring)
  let a : ℝ := min (δ₁ / 3) (‖ν₀‖ / (4 * (max K 0 + 1)))
  have ha : 0 < a := lt_min (by linarith) (by positivity)
  let c : Point := x₀ + a • ν
  refine ⟨c, a, ha, ?_, fun y hy hyx => ?_⟩
  · simp [c, dist_eq_norm, norm_smul, abs_of_pos ha, hν1]
  · by_contra hle; have hle' : ‖y - c‖ ≤ a := by simpa [dist_eq_norm] using not_lt.mp hle
    have hyx_norm : ‖y - x₀‖ ≤ 2 * a := by
      have := norm_add_le (y - c) (a • ν)
      rw [show y - c + a • ν = y - x₀ by dsimp [c]; abel, norm_smul, Real.norm_eq_abs,
        abs_of_pos ha, hν1, mul_one] at this; linarith
    have hy_in : y ∈ closedBall x₀ δ₁ := by
      rw [mem_closedBall, dist_eq_norm]; linarith [min_le_left (δ₁ / 3) (‖ν₀‖ / (4 * (max K 0 + 1)))]
    have hyU : y ∈ U := hK.1 hy_in
    have hρ_le : ρ y ≤ 0 := by
      have hcl : ∀ z ∈ U ∩ Ω, ρ z ≤ 0 := fun z hz => by
        have : z ∈ U ∩ {w | ρ w < 0} := hUΩ ▸ hz; exact this.2.le
      obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hy
      have hev : ∀ᶠ n in atTop, ρ (seq n) ≤ 0 := by
        filter_upwards [hlim (hUo.mem_nhds hyU)] with n hn
        exact hcl _ ⟨hn, hseq n⟩
      exact le_of_tendsto ((hρ.continuousOn.continuousAt (hUo.mem_nhds hyU)).tendsto.comp hlim) hev
    have hin : ‖y - x₀‖ ^ 2 ≤ 2 * a * ⟪ν, y - x₀⟫_ℝ := by
      have : ‖y - c‖ ^ 2 = ‖y - x₀‖ ^ 2 - 2 * a * ⟪ν, y - x₀⟫_ℝ + a ^ 2 := by
        rw [show y - c = (y - x₀) - a • ν by simp [c, sub_sub], norm_sub_sq_real,
          real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
          abs_of_pos ha, hν1, mul_one]; ring
      nlinarith [mul_self_le_mul_self (norm_nonneg _) hle']
    have hL_lb : (‖ν₀‖ / (2 * a)) * ‖y - x₀‖ ^ 2 ≤ L (y - x₀) := by
      rw [hL_eq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have : ‖ν₀‖ * ‖y - x₀‖ ^ 2 ≤ ‖ν₀‖ * (2 * a * ⟪ν, y - x₀⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hin hν_pos.le
      linarith
    have hrem_y := (abs_le.mp (hK.2 y hy_in)).1
    have ha2 : a ≤ ‖ν₀‖ / (4 * (max K 0 + 1)) := min_le_right _ _
    have hcoeff : max K 0 + 1 ≤ ‖ν₀‖ / (4 * a) := by
      rw [le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (max K 0 + 1))).mp ha2
      linarith
    have hpos_sq : 0 < ‖y - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx))
    have hK_le : K ≤ max K 0 := le_max_left _ _
    have : 0 < ρ y := by
      have : (max K 0 + 1) * ‖y - x₀‖ ^ 2 ≤ (‖ν₀‖ / (4 * a)) * ‖y - x₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff hpos_sq.le
      have : (‖ν₀‖ / (4 * a)) * ‖y - x₀‖ ^ 2 < (‖ν₀‖ / (2 * a)) * ‖y - x₀‖ ^ 2 :=
        mul_lt_mul_of_pos_right (by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith) hpos_sq
      nlinarith
    linarith

private lemma inv_norm_weakHarm (c : Point) :
    WeakHarm {x : Point | x ≠ c} (fun x => -‖x - c‖⁻¹) := by
  have hopen : IsOpen {x : Point | x ≠ c} := isOpen_ne
  have hfn : EqOn (fun x : Point => -‖x - c‖⁻¹)
      (fun x => -((‖x - c‖ ^ 2) ^ (-(1 / 2 : ℝ)))) {x | x ≠ c} := fun x hx => by
    dsimp; rw [rpow_sq_neg_half (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  have hcd : ContDiffOn ℝ 2 (fun x : Point => -‖x - c‖⁻¹) {x | x ≠ c} :=
    (ContDiffOn.neg fun x hx => (ContDiffAt.rpow_const_of_ne
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).ne').contDiffWithinAt).congr hfn
  refine weakHarm_of_laplacian_zero hopen hcd fun x (hx : x ≠ c) => ?_
  let z := x - c
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let b : ContDiffBump (0 : Point) := ⟨‖z‖ / 3, ‖z‖ / 2, by linarith, by linarith⟩
  let g : ℝ → ℝ := fun r => -((1 - Real.smoothTransition (4 * r / ‖z‖ ^ 2 - 1) |> fun _ =>
    if r ≤ 0 then 0 else r ^ (-(1 / 2 : ℝ))))
  -- smooth radial function agreeing with -(r^(-1/2)) on (‖z‖^2 / 2, ∞)
  let δ := ‖z‖ ^ 2 / 4
  have hδ : 0 < δ := by positivity
  let gr : ℝ → ℝ := fun r => -(max r δ |> fun _ => (r + δ * (1 - qStep (r / (2 * δ)))) ^ (-(1 / 2 : ℝ)))
  have hgr_pos : ∀ r, 0 ≤ r → 0 < r + δ * (1 - qStep (r / (2 * δ))) := fun r hr => by
    by_cases h1 : r ≤ δ
    · have : qStep (r / (2 * δ)) ≤ qStep (3 / 4) := qStep_mono (by rw [div_le_iff₀ (by positivity)]; linarith)
      have hq : r / (2 * δ) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
      by_cases h2 : r ≤ δ / 2
      · rw [qStep_eq_zero (by rw [div_le_iff₀ (by positivity)]; linarith)]; linarith
      · have hq1 : qStep (r / (2 * δ)) ≤ 1 := by rw [← qStep_eq_one (le_refl (3 / 4))]; exact this
        nlinarith
    · have hq1 : qStep (r / (2 * δ)) ≤ 1 := Real.smoothTransition.le_one _
      nlinarith
  have hgr_eq : ∀ r, 2 * δ < r → gr r = -(r ^ (-(1 / 2 : ℝ))) := fun r hr => by
    have : 3 / 4 ≤ r / (2 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    simp [gr, qStep_eq_one this]
  have hnhd : (fun y : Point => -‖y - c‖⁻¹) =ᶠ[𝓝 x] (fun y => gr (‖y - c‖ ^ 2)) := by
    have hlt : 2 * δ < ‖x - c‖ ^ 2 := by dsimp [δ, z]; linarith [sq_pos_of_pos hz]
    filter_upwards [((continuous_id.sub continuous_const).norm.pow 2).continuousAt.preimage_mem_nhds
      (lt_mem_nhds hlt)] with y (hy : 2 * δ < ‖y - c‖ ^ 2)
    have hny : 0 < ‖y - c‖ := by nlinarith [norm_nonneg (y - c)]
    change -‖y - c‖⁻¹ = gr (‖y - c‖ ^ 2); rw [hgr_eq _ hy, rpow_sq_neg_half hny]
  rw [(laplacian_congr_nhds hnhd).eq_of_nhds]
  have hcg : ContDiff ℝ 2 (fun u : Point => gr (‖u‖ ^ 2)) :=
    (ContDiff.rpow_const_of_ne ((contDiff_norm_sq ℝ).add
      (contDiff_const.mul (contDiff_const.sub
        ((qStep_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).comp ((contDiff_norm_sq ℝ).div_const _)))))
      fun u => (hgr_pos _ (sq_nonneg _)).ne').neg
  have hcg_tr : ContDiff ℝ 2 (fun y : Point => gr (‖y - c‖ ^ 2)) :=
    hcg.comp (contDiff_id.sub contDiff_const)
  have hshift : Laplacian.laplacian (fun y : Point => gr (‖y - c‖ ^ 2)) x =
      Laplacian.laplacian (fun u : Point => gr (‖u‖ ^ 2)) z := by
    rw [laplacian_eq_sum_lineDeriv hcg_tr x, laplacian_eq_sum_lineDeriv hcg z]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext t; congr 1; ext s; simp [z, sub_add_eq_add_sub]
  rw [hshift, laplacian_eq_sum_lineDeriv hcg z]
  have hterm : ∀ i : Fin 3,
      deriv (fun t : ℝ => deriv (fun s : ℝ => gr (‖z + s • eBasis i‖ ^ 2)) t) 0 =
        (‖z‖ ^ 2) ^ (-(3 / 2 : ℝ)) - 3 * (z.ofLp i) ^ 2 * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) := fun i => by
    let q : ℝ → ℝ := fun s => ‖z‖ ^ 2 + 2 * z.ofLp i * s + s ^ 2
    have hq_eq : ∀ s, ‖z + s • eBasis i‖ ^ 2 = q s := fun s => by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_eBasis,
        one_pow, mul_one, real_inner_smul_right, inner_eBasis]; ring
    have hq' : ∀ s, HasDerivAt q (2 * z.ofLp i + 2 * s) s := fun s =>
      ((((hasDerivAt_id s).const_mul (2 * z.ofLp i)).const_add (‖z‖ ^ 2)).add
        (hasDerivAt_pow 2 s)).congr_deriv (by ring)
    have hqc : Continuous q :=
      (continuous_const.add (continuous_const.mul continuous_id)).add (continuous_id.pow 2)
    have hq_gt : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * δ < q t :=
      hqc.continuousAt.preimage_mem_nhds (lt_mem_nhds (by dsimp [q, δ]; linarith [sq_pos_of_pos hz]))
    have hd1 : deriv (fun s => gr (‖z + s • eBasis i‖ ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => (1 / 2 : ℝ) * (q t) ^ (-(3 / 2 : ℝ)) * (2 * z.ofLp i + 2 * t) := by
      filter_upwards [hq_gt] with t ht
      have hev : (fun s => gr (‖z + s • eBasis i‖ ^ 2)) =ᶠ[𝓝 t]
          fun s => -((q s) ^ (-(1 / 2 : ℝ))) := by
        filter_upwards [hqc.continuousAt.preimage_mem_nhds (lt_mem_nhds ht)] with s hs
        change gr (‖z + s • eBasis i‖ ^ 2) = _; rw [hq_eq, hgr_eq _ hs]
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun s => -((q s) ^ (-(1 / 2 : ℝ))))
          ((1 / 2 : ℝ) * (q t) ^ (-(3 / 2 : ℝ)) * (2 * z.ofLp i + 2 * t)) t :=
        (((hq' t).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by linarith))).neg).congr_deriv
          (by norm_num; ring)
      exact hd.deriv
    rw [Filter.EventuallyEq.deriv_eq hd1]
    have hq0 : q 0 = ‖z‖ ^ 2 := by simp [q]
    have hq0p : 0 < q 0 := by rw [hq0]; positivity
    have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * (q t) ^ (-(3 / 2 : ℝ)))
        (-(3 / 4 : ℝ) * (q 0) ^ (-(5 / 2 : ℝ)) * (2 * z.ofLp i + 2 * 0)) 0 := by
      exact (((hq' 0).rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hq0p.ne')).const_mul (1 / 2 : ℝ)).congr_deriv
        (by norm_num; ring)
    have h2 : HasDerivAt (fun t : ℝ => 2 * z.ofLp i + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * z.ofLp i)
    have h12 : deriv (fun t => (1 / 2 : ℝ) * q t ^ (-(3 / 2 : ℝ)) * (2 * z.ofLp i + 2 * t)) 0 = _ :=
      (h1.mul h2).deriv
    rw [h12, hq0]; ring
  simp_rw [hterm]
  have hs := sum_sq_point z
  have h35 : (‖z‖ ^ 2) ^ (-(3 / 2 : ℝ)) = ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
    have := Real.rpow_add (sq_pos_of_pos hz) 1 (-(5 / 2 : ℝ))
    rw [Real.rpow_one] at this; norm_num at this; exact this
  simp only [Fin.sum_univ_three] at hs ⊢
  rw [h35]; linear_combination -3 * (‖z‖ ^ 2) ^ (-(5 / 2 : ℝ)) * hs

set_option maxHeartbeats 400000 in
private lemma dirichlet_solve {Ω : Set Point} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsmooth : HasSmoothBoundary Ω) (g : Point → ℝ) (hg : ContinuousOn g (closure Ω)) :
    ∃ H : Point → ℝ, ContinuousOn H (closure Ω) ∧ WeakHarm Ω H ∧
      (∀ x ∈ frontier Ω, H x = g x) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ x ∈ frontier Ω, |g x| ≤ M) → ∀ x ∈ closure Ω, |H x| ≤ M := by
  by_cases hne : (closure Ω).Nonempty
  · obtain ⟨Mg, hMg⟩ := hbdd.isCompact_closure.exists_bound_of_continuousOn hg
    let B := max Mg 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hg_bd : ∀ x ∈ closure Ω, |g x| ≤ B := fun x hx =>
      (Real.norm_eq_abs (g x) ▸ hMg x hx).trans (le_max_left _ _)
    have hconst_sub : IsSubfn Ω g (fun _ => -B) :=
      ⟨continuousOn_const, fun x hx => by linarith [(abs_le.mp (hg_bd x hx.1)).1],
        fun x₀ R hR _ x hx => by
          have := poissonOp_const_one x₀ hR hx
          simp only [poissonOp, mul_one] at this ⊢
          rw [integral_mul_const, this, one_mul]⟩
    have hsub_ub : ∀ v, IsSubfn Ω g v → ∀ x ∈ closure Ω, v x ≤ B := fun v hv =>
      subfn_le_of_frontier_le hΩ hbdd hv.1 hv.2.2
        fun x hx => (hv.2.1 x hx).trans (abs_le.mp (hg_bd x hx.1)).2
    let Sx : Point → Set ℝ := fun x => {y | ∃ v, IsSubfn Ω g v ∧ v x = y}
    have hSx_ne : ∀ x, (Sx x).Nonempty := fun x => ⟨-B, _, hconst_sub, rfl⟩
    have hSx_bdd : ∀ x ∈ closure Ω, BddAbove (Sx x) := fun x hx =>
      ⟨B, fun _ ⟨v, hv, hvy⟩ => hvy ▸ hsub_ub v hv x hx⟩
    let H : Point → ℝ := fun x => sSup (Sx x)
    have hH_abs : ∀ M : ℝ, 0 ≤ M → (∀ x ∈ frontier Ω, |g x| ≤ M) →
        ∀ x ∈ closure Ω, |H x| ≤ M := fun M hM hgM x hx => abs_le.mpr
      ⟨le_csSup (hSx_bdd x hx) ⟨fun _ => -M, ⟨continuousOn_const,
          fun y hy => (abs_le.mp (hgM y hy)).1, fun x₀ R hR _ y hy => by
            have := poissonOp_const_one x₀ hR hy
            simp only [poissonOp, mul_one] at this ⊢; rw [integral_mul_const, this, one_mul]⟩, rfl⟩,
        csSup_le (hSx_ne x) fun _ ⟨v, hv, hvy⟩ => hvy ▸
          subfn_le_of_frontier_le hΩ hbdd hv.1 hv.2.2
            (fun y hy => (hv.2.1 y hy).trans (abs_le.mp (hgM y hy)).2) x hx⟩
    -- Local continuity and harmonicity of H on every ball `ball x₀ (R/2)` when `closedBall x₀ R ⊆ Ω`
    have hloc : ∀ (x₀ : Point) (R : ℝ), 0 < R → closedBall x₀ R ⊆ Ω →
        ContinuousOn H (ball x₀ (R / 2)) ∧ WeakHarm (ball x₀ (R / 2)) H := by
      intro x₀ R hR hcb
      have : IsProbabilityMeasure sphMeas := sphMeas_prob
      have hlip_mod : ∀ v, IsSubfn Ω g v → (∀ x ∈ closure Ω, |v x| ≤ B) →
          ∀ y₁ ∈ ball x₀ (R / 2), ∀ y₂ ∈ ball x₀ (R / 2),
            |poissonOp x₀ R v y₁ - poissonOp x₀ R v y₂| ≤ 800 * R⁻¹ * B * ‖y₁ - y₂‖ := by
        intro v hv hvB y₁ hy₁ y₂ hy₂
        have hy1' : ‖y₁ - x₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hy₁
        have hy2' : ‖y₂ - x₀‖ < R / 2 := by simpa [mem_ball, dist_eq_norm] using hy₂
        have hint : ∀ y : Point, ‖y - x₀‖ < R →
            Integrable (fun ξ => pKernel R (y - x₀) ξ * v (x₀ + R • ξ)) sphMeas := fun y hy => by
          have hvs : ContinuousOn v (sphere x₀ R) :=
            hv.1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure))
          obtain ⟨V, hVc, hVeq⟩ := extClosed
            (s := sphere x₀ R) isClosed_sphere hvs (p := fun _ => True) (fun _ _ => trivial)
          exact Integrable.mono' (integrable_const (R ^ 3 * ((R - ‖y - x₀‖) ^ 3)⁻¹ * B))
            ((((measurable_pKernel _ _)).aestronglyMeasurable).mul
              ((hVc.comp (continuous_add_smul_pt _ _)).aestronglyMeasurable.congr
                (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                    exact hVeq (show x₀ + R • ξ ∈ sphere x₀ R by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]))))
            (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                exact mul_le_mul (pKernel_bound hR (norm_nonneg _) hy le_rfl hξ)
                  (hvB _ (subset_closure (hcb (sphere_subset_closedBall
                    (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ])))))
                  (abs_nonneg _) (by positivity))
        simp only [poissonOp]
        rw [← integral_sub (hint y₁ (by linarith)) (hint y₂ (by linarith))]
        calc |∫ ξ, (pKernel R (y₁ - x₀) ξ * v (x₀ + R • ξ) -
                pKernel R (y₂ - x₀) ξ * v (x₀ + R • ξ)) ∂sphMeas|
            ≤ ∫ ξ, |pKernel R (y₁ - x₀) ξ * v (x₀ + R • ξ) -
                pKernel R (y₂ - x₀) ξ * v (x₀ + R • ξ)| ∂sphMeas := abs_integral_le_integral_abs
          _ ≤ ∫ _, (800 * R⁻¹ * B * ‖y₁ - y₂‖) ∂sphMeas := by
              refine integral_mono_ae ((hint y₁ (by linarith)).sub (hint y₂ (by linarith))).abs
                (integrable_const _) ?_
              filter_upwards [sphMeas_ae_norm_one] with ξ hξ
              rw [← sub_mul, abs_mul]
              have hpk := pKernel_lipschitz_half hR hξ hy1'.le hy2'.le
              rw [sub_sub_sub_cancel_right] at hpk
              have hvb := hvB (x₀ + R • ξ) (subset_closure (hcb (sphere_subset_closedBall
                (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hR, hξ]))))
              calc |pKernel R (y₁ - x₀) ξ - pKernel R (y₂ - x₀) ξ| * |v (x₀ + R • ξ)|
                  ≤ (800 * R⁻¹ * ‖y₁ - y₂‖) * B :=
                    mul_le_mul hpk hvb (abs_nonneg _) (by positivity)
                _ = 800 * R⁻¹ * B * ‖y₁ - y₂‖ := by ring
          _ = 800 * R⁻¹ * B * ‖y₁ - y₂‖ := by simp
      -- Countable dense subset of ball x₀ (R / 2)
      obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (ball x₀ (R / 2))
      have : Nonempty (ball x₀ (R / 2)) := ⟨⟨x₀, mem_ball_self (half_pos hR)⟩⟩
      have hD_ne : D.Nonempty := hD_dense.nonempty
      obtain ⟨dseq, hdseq⟩ := hD_cnt.exists_eq_range hD_ne
      have hpick : ∀ p : ℕ × ℕ, ∃ v, IsSubfn Ω g v ∧
          (∀ x ∈ closure Ω, -B ≤ v x) ∧ H (dseq p.1).1 - ((p.2 : ℝ) + 1)⁻¹ ≤ v (dseq p.1).1 := by
        intro p
        have hdp : (dseq p.1).1 ∈ closure Ω :=
          subset_closure (hcb (ball_subset_closedBall (ball_subset_ball (by linarith) (dseq p.1).2)))
        obtain ⟨y, ⟨v, hv, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hSx_ne _)
          (sub_lt_self (H (dseq p.1).1) (show (0 : ℝ) < ((p.2 : ℝ) + 1)⁻¹ by positivity))
        exact ⟨_, isSubfn_max hv hconst_sub, fun _ _ => le_max_right _ _,
          hlt.le.trans (le_max_left _ _)⟩
      choose vpick hvpick_sub hvpick_lb hvpick_hi using hpick
      let uSeq : ℕ → Point → ℝ := Nat.rec
        (poissonMod x₀ R (vpick (Nat.unpair 0)))
        (fun n prev => poissonMod x₀ R (fun x => max (prev x) (vpick (Nat.unpair (n + 1)) x)))
      have hu_prop : ∀ n, IsSubfn Ω g (uSeq n) ∧ (∀ x ∈ closure Ω, |uSeq n x| ≤ B) ∧
          (∀ x ∈ closure Ω, vpick (Nat.unpair n) x ≤ uSeq n x) ∧
          (∀ y₁ ∈ ball x₀ (R / 2), ∀ y₂ ∈ ball x₀ (R / 2),
            |uSeq n y₁ - uSeq n y₂| ≤ 800 * R⁻¹ * B * ‖y₁ - y₂‖) ∧
          WeakHarm (ball x₀ R) (uSeq n) := by
        intro n; induction n with
        | zero =>
          obtain ⟨hs, hge⟩ := isSubfn_poissonMod hΩ (hvpick_sub _) hR hcb
          have hvb : ∀ x ∈ closure Ω, |vpick (Nat.unpair 0) x| ≤ B := fun x hx =>
            abs_le.mpr ⟨hvpick_lb _ x hx, hsub_ub _ (hvpick_sub _) x hx⟩
          have hub : ∀ x ∈ closure Ω, |uSeq 0 x| ≤ B := fun x hx =>
            abs_le.mpr ⟨(hvpick_lb _ x hx).trans (hge x hx), hsub_ub _ hs x hx⟩
          have ⟨_, hh⟩ := poissonOp_cont_harm hR
            ((hvpick_sub (Nat.unpair 0)).1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
          refine ⟨hs, hub, hge,
            fun y₁ hy₁ y₂ hy₂ => by
              have h1b : y₁ ∈ ball x₀ R := ball_subset_ball (by linarith) hy₁
              have h2b : y₂ ∈ ball x₀ R := ball_subset_ball (by linarith) hy₂
              change |poissonMod x₀ R (vpick (Nat.unpair 0)) y₁ - poissonMod x₀ R (vpick (Nat.unpair 0)) y₂| ≤ _
              simp only [poissonMod, if_pos h1b, if_pos h2b]
              exact hlip_mod _ (hvpick_sub _) hvb y₁ hy₁ y₂ hy₂,
            fun φ hφ hsupp hsub => by
              rw [show ∫ x, uSeq 0 x * Laplacian.laplacian φ x =
                ∫ x, poissonOp x₀ R (vpick (Nat.unpair 0)) x * Laplacian.laplacian φ x from
                integral_congr_ae (ae_of_all _ fun x => by
                  by_cases hx : x ∈ tsupport φ
                  · simp [uSeq, poissonMod, hsub hx]
                  · simp [laplacian_eq_zero_of_notMem_tsupport hx])]
              exact hh φ hφ hsupp hsub⟩
        | succ m ih =>
          let vm := fun x => max (uSeq m x) (vpick (Nat.unpair (m + 1)) x)
          have hvm : IsSubfn Ω g vm := isSubfn_max ih.1 (hvpick_sub _)
          have hvmb : ∀ x ∈ closure Ω, |vm x| ≤ B := fun x hx =>
            abs_le.mpr ⟨(hvpick_lb _ x hx).trans (le_max_right _ _), hsub_ub _ hvm x hx⟩
          obtain ⟨hs, hge⟩ := isSubfn_poissonMod hΩ hvm hR hcb
          have hub : ∀ x ∈ closure Ω, |uSeq (m + 1) x| ≤ B := fun x hx =>
            abs_le.mpr ⟨(hvpick_lb _ x hx).trans ((le_max_right _ _).trans (hge x hx)),
              hsub_ub _ hs x hx⟩
          have ⟨_, hh⟩ := poissonOp_cont_harm hR
            (hvm.1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
          refine ⟨hs, hub, fun x hx => (le_max_right _ _).trans (hge x hx),
            fun y₁ hy₁ y₂ hy₂ => by
              change |poissonMod x₀ R vm y₁ - poissonMod x₀ R vm y₂| ≤ _
              have h1b : y₁ ∈ ball x₀ R := ball_subset_ball (by linarith) hy₁
              have h2b : y₂ ∈ ball x₀ R := ball_subset_ball (by linarith) hy₂
              simp only [poissonMod, if_pos h1b, if_pos h2b]
              exact hlip_mod vm hvm hvmb y₁ hy₁ y₂ hy₂,
            fun φ hφ hsupp hsub => by
              rw [show ∫ x, uSeq (m + 1) x * Laplacian.laplacian φ x =
                ∫ x, poissonOp x₀ R vm x * Laplacian.laplacian φ x from
                integral_congr_ae (ae_of_all _ fun x => by
                  by_cases hx : x ∈ tsupport φ
                  · change poissonMod x₀ R vm x * _ = _; simp [poissonMod, hsub hx]
                  · simp [laplacian_eq_zero_of_notMem_tsupport hx])]
              exact hh φ hφ hsupp hsub⟩
      have hu_mono : ∀ x ∈ closure Ω, Monotone (fun n => uSeq n x) := fun x hx =>
        monotone_nat_of_le_succ fun n =>
          (le_max_left _ _).trans ((isSubfn_poissonMod hΩ
            (isSubfn_max (hu_prop n).1 (hvpick_sub _)) hR hcb).2 x hx)
      let Ulim : Point → ℝ := fun x => ⨆ n, uSeq n x
      have hU_tend : ∀ x ∈ closure Ω, Tendsto (fun n => uSeq n x) atTop (𝓝 (Ulim x)) :=
        fun x hx => tendsto_atTop_ciSup (hu_mono x hx)
          ⟨B, fun _ ⟨n, hn⟩ => hn ▸ (abs_le.mp ((hu_prop n).2.1 x hx)).2⟩
      have hsub_cl : ball x₀ (R / 2) ⊆ closure Ω :=
        (ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans (hcb.trans subset_closure))
      have hU_lip : ∀ y₁ ∈ ball x₀ (R / 2), ∀ y₂ ∈ ball x₀ (R / 2),
          |Ulim y₁ - Ulim y₂| ≤ 800 * R⁻¹ * B * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ =>
        le_of_tendsto (((hU_tend y₁ (hsub_cl hy₁)).sub (hU_tend y₂ (hsub_cl hy₂))).abs)
          (Eventually.of_forall fun n => (hu_prop n).2.2.2.1 y₁ hy₁ y₂ hy₂)
      have hU_cont : ContinuousOn Ulim (ball x₀ (R / 2)) := fun y hy =>
        Metric.continuousWithinAt_iff.mpr fun ε hε =>
          ⟨ε / (800 * R⁻¹ * B + 1), by positivity, fun z hz hzd => by
            rw [Real.dist_eq]
            calc |Ulim z - Ulim y| ≤ 800 * R⁻¹ * B * ‖z - y‖ := hU_lip z hz y hy
              _ ≤ (800 * R⁻¹ * B + 1) * ‖z - y‖ := by nlinarith [norm_nonneg (z - y)]
              _ < (800 * R⁻¹ * B + 1) * (ε / (800 * R⁻¹ * B + 1)) :=
                  mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hzd) (by positivity)
              _ = ε := mul_div_cancel₀ _ (by positivity)⟩
      have hU_eq_D : ∀ i : ℕ, Ulim (dseq i).1 = H (dseq i).1 := fun i => by
        have hdi := hsub_cl (dseq i).2
        refine le_antisymm
          (ciSup_le fun n => le_csSup (hSx_bdd _ hdi) ⟨_, (hu_prop n).1, rfl⟩) ?_
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
        have hinv : ((k : ℝ) + 1)⁻¹ ≤ ε := by
          rw [inv_le_comm₀ (by positivity) hε]; linarith
        let n := Nat.pair i k
        have hup : Nat.unpair n = (i, k) := Nat.unpair_pair i k
        have h1 : H (dseq i).1 - ((k : ℝ) + 1)⁻¹ ≤ uSeq n (dseq i).1 := by
          have := (hu_prop n).2.2.1 (dseq i).1 hdi
          rw [hup] at this; exact (hvpick_hi (i, k)).trans this
        have h2 : uSeq n (dseq i).1 ≤ Ulim (dseq i).1 :=
          le_ciSup ⟨B, fun _ ⟨m, hm⟩ => hm ▸ (abs_le.mp ((hu_prop m).2.1 _ hdi)).2⟩ n
        linarith
      -- H = Ulim everywhere on ball x₀ (R / 2)
      have hHU : ∀ y ∈ ball x₀ (R / 2), H y = Ulim y := fun y hy => by
        refine le_antisymm (csSup_le (hSx_ne y) fun _ ⟨v, hv, hvy⟩ => ?_)
          (ciSup_le fun n => le_csSup (hSx_bdd y (hsub_cl hy)) ⟨_, (hu_prop n).1, rfl⟩)
        subst hvy
        let wSeq : ℕ → Point → ℝ := fun n => poissonMod x₀ R (fun x => max (uSeq n x) (v x))
        have hw_sub : ∀ n, IsSubfn Ω g (wSeq n) ∧ (∀ x ∈ closure Ω, |wSeq n x| ≤ B) := fun n => by
          have hm := isSubfn_max (hu_prop n).1 hv
          obtain ⟨hs, hge⟩ := isSubfn_poissonMod hΩ hm hR hcb
          exact ⟨hs, fun x hx => abs_le.mpr
            ⟨(neg_le_of_abs_le ((hu_prop n).2.1 x hx)).trans ((le_max_left _ _).trans (hge x hx)),
              hsub_ub _ hs x hx⟩⟩
        have hw_mono : ∀ x ∈ closure Ω, Monotone (fun n => wSeq n x) := fun x hx n m hnm => by
          dsimp only [wSeq, poissonMod]; split_ifs with hxb
          · exact poissonOp_mono hR
              (((hu_prop n).1.1.sup hv.1).mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
              (((hu_prop m).1.1.sup hv.1).mono (sphere_subset_closedBall.trans (hcb.trans subset_closure)))
              (fun z hz => max_le_max_right _ (hu_mono z
                (subset_closure (hcb (sphere_subset_closedBall hz))) hnm)) hxb
          · exact max_le_max_right _ (hu_mono x hx hnm)
        let Wlim : Point → ℝ := fun x => ⨆ n, wSeq n x
        have hW_tend : ∀ x ∈ closure Ω, Tendsto (fun n => wSeq n x) atTop (𝓝 (Wlim x)) :=
          fun x hx => tendsto_atTop_ciSup (hw_mono x hx)
            ⟨B, fun _ ⟨n, hn⟩ => hn ▸ (abs_le.mp ((hw_sub n).2 x hx)).2⟩
        have hW_lip : ∀ y₁ ∈ ball x₀ (R / 2), ∀ y₂ ∈ ball x₀ (R / 2),
            |Wlim y₁ - Wlim y₂| ≤ 800 * R⁻¹ * B * ‖y₁ - y₂‖ := fun y₁ hy₁ y₂ hy₂ =>
          le_of_tendsto (((hW_tend y₁ (hsub_cl hy₁)).sub (hW_tend y₂ (hsub_cl hy₂))).abs)
            (Eventually.of_forall fun n => by
              have hmb : ∀ x ∈ closure Ω, |max (uSeq n x) (v x)| ≤ B := fun x hx =>
                abs_le.mpr ⟨(neg_le_of_abs_le ((hu_prop n).2.1 x hx)).trans (le_max_left _ _),
                  max_le (le_of_abs_le ((hu_prop n).2.1 x hx)) (hsub_ub v hv x hx)⟩
              have h1b : y₁ ∈ ball x₀ R := ball_subset_ball (by linarith) hy₁
              have h2b : y₂ ∈ ball x₀ R := ball_subset_ball (by linarith) hy₂
              simp only [wSeq, poissonMod, if_pos h1b, if_pos h2b]
              exact hlip_mod _ (isSubfn_max (hu_prop n).1 hv) hmb y₁ hy₁ y₂ hy₂)
        have hW_cont : ContinuousOn Wlim (ball x₀ (R / 2)) := fun z hz =>
          Metric.continuousWithinAt_iff.mpr fun ε hε =>
            ⟨ε / (800 * R⁻¹ * B + 1), by positivity, fun w hw hwd => by
              rw [Real.dist_eq]
              calc |Wlim w - Wlim z| ≤ (800 * R⁻¹ * B + 1) * ‖w - z‖ :=
                    (hW_lip w hw z hz).trans (by nlinarith [norm_nonneg (w - z)])
                _ < (800 * R⁻¹ * B + 1) * (ε / (800 * R⁻¹ * B + 1)) :=
                    mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hwd) (by positivity)
                _ = ε := mul_div_cancel₀ _ (by positivity)⟩
        have hWU_D : ∀ d ∈ D, Wlim d.1 = Ulim d.1 := fun d hd => by
          obtain ⟨i, rfl⟩ := hdseq ▸ hd
          have hdi := hsub_cl (dseq i).2
          rw [hU_eq_D i]
          refine le_antisymm
            (ciSup_le fun n => le_csSup (hSx_bdd _ hdi) ⟨_, (hw_sub n).1, rfl⟩) ?_
          rw [← hU_eq_D i]
          exact le_of_tendsto_of_tendsto (hU_tend _ hdi) (hW_tend _ hdi)
            (Eventually.of_forall fun n => (le_max_left _ _).trans
              ((isSubfn_poissonMod hΩ (isSubfn_max (hu_prop n).1 hv) hR hcb).2 _ hdi))
        have hWU : Wlim y = Ulim y := by
          by_contra hne_wu
          have hpos_wu : 0 < |Wlim y - Ulim y| := abs_pos.mpr (sub_ne_zero.mpr hne_wu)
          obtain ⟨δ₁, hδ₁, h1w⟩ := Metric.continuousWithinAt_iff.mp (hW_cont y hy)
            (|Wlim y - Ulim y| / 3) (by positivity)
          obtain ⟨δ₂, hδ₂, h2u⟩ := Metric.continuousWithinAt_iff.mp (hU_cont y hy)
            (|Wlim y - Ulim y| / 3) (by positivity)
          obtain ⟨d, hdD, hdy⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨y, hy⟩)
            (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
          have hdy' : dist d.1 y < min δ₁ δ₂ := by change dist y d.1 < _ at hdy; rwa [dist_comm]
          have hw1 : |Wlim d.1 - Wlim y| < |Wlim y - Ulim y| / 3 := by
            simpa [Real.dist_eq] using h1w d.2 (lt_of_lt_of_le hdy' (min_le_left _ _))
          have hu1 : |Ulim d.1 - Ulim y| < |Wlim y - Ulim y| / 3 := by
            simpa [Real.dist_eq] using h2u d.2 (lt_of_lt_of_le hdy' (min_le_right _ _))
          have heqd : Wlim d.1 = Ulim d.1 := hWU_D d hdD
          rw [heqd] at hw1
          have htr : |Wlim y - Ulim y| ≤ |Ulim d.1 - Wlim y| + |Ulim d.1 - Ulim y| := by
            rw [abs_sub_comm (Ulim d.1) (Wlim y)]; exact abs_sub_le _ _ _
          linarith
        rw [← hWU]
        have hv0 : v y ≤ wSeq 0 y := (le_max_right _ _).trans
          ((isSubfn_poissonMod hΩ (isSubfn_max (hu_prop 0).1 hv) hR hcb).2 y (hsub_cl hy))
        exact hv0.trans (le_ciSup ⟨B, fun _ ⟨n, hn⟩ => hn ▸ (abs_le.mp ((hw_sub n).2 y (hsub_cl hy))).2⟩ 0)
      have hH_cont : ContinuousOn H (ball x₀ (R / 2)) := hU_cont.congr hHU
      refine ⟨hH_cont, fun φ hφ hsupp hsub => ?_⟩
      have hdφ : Continuous (Laplacian.laplacian φ) := continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
      have htend_int : Tendsto (fun n => ∫ x, uSeq n x * Laplacian.laplacian φ x)
          atTop (𝓝 (∫ x, H x * Laplacian.laplacian φ x)) :=
        tendsto_integral_of_dominated_convergence
          (fun x => B * ‖Laplacian.laplacian φ x‖)
          (fun n => (integrable_mul_laplacian isOpen_ball
            ((hu_prop n).1.1.mono (ball_subset_closedBall.trans (hcb.trans subset_closure)))
            hφ hsupp (hsub.trans (ball_subset_ball (by linarith)))).aestronglyMeasurable)
          ((hdφ.norm.integrable_of_hasCompactSupport (hasCompactSupport_laplacian hsupp).norm).const_mul B)
          (fun n => ae_of_all _ fun x => by
            by_cases hx : x ∈ tsupport φ
            · rw [norm_mul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right
                ((hu_prop n).2.1 x (hsub_cl (hsub hx))) (norm_nonneg _)
            · simp [laplacian_eq_zero_of_notMem_tsupport hx])
          (ae_of_all _ fun x => by
            by_cases hx : x ∈ tsupport φ
            · rw [hHU x (hsub hx)]
              exact (hU_tend x (hsub_cl (hsub hx))).mul_const _
            · simp [laplacian_eq_zero_of_notMem_tsupport hx])
      have h0 : ∀ n, ∫ x, uSeq n x * Laplacian.laplacian φ x = 0 := fun n =>
        (hu_prop n).2.2.2.2 φ hφ hsupp (hsub.trans (ball_subset_ball (by linarith)))
      simp_rw [h0] at htend_int
      exact tendsto_nhds_unique htend_int tendsto_const_nhds
    -- Global harmonicity of H on Ω via smooth partition of unity on tsupport φ
    have hH_contΩ : ContinuousOn H Ω := fun x hx => by
      obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
      have hcb : closedBall x (R / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hR)).trans hball
      exact ((hloc x (R / 2) (half_pos hR) hcb).1.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self (by linarith)))).continuousWithinAt
    -- Boundary continuity & values via exterior ball barrier
    have hH_bdy : ∀ x₀ ∈ frontier Ω, H x₀ = g x₀ ∧ ContinuousWithinAt H (closure Ω) x₀ := by
      intro x₀ hx₀
      obtain ⟨c, a, ha, hxc, hfar⟩ := exterior_ball_of_smooth_boundary hΩ hsmooth hx₀
      let bar : Point → ℝ := fun y => a⁻¹ - ‖y - c‖⁻¹
      have hbar_c : ∀ y ∈ closure Ω, y ≠ c := fun y hy h0 => by
        subst h0
        rcases eq_or_ne y x₀ with rfl | hne
        · rw [dist_self] at hxc; linarith
        · have := hfar y hy hne; rw [dist_self] at this; linarith
      have hbar_cont : ContinuousOn bar (closure Ω) :=
        continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).norm.inv₀
          fun y hy => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hbar_c y hy)))
      have hbar0 : bar x₀ = 0 := by simp [bar, ← dist_eq_norm, hxc]
      have hbar_pos : ∀ y ∈ closure Ω, y ≠ x₀ → 0 < bar y := fun y hy hne =>
        sub_pos.mpr (inv_strictAnti₀ ha (by simpa [dist_eq_norm] using hfar y hy hne))
      have hbar_nn : ∀ y ∈ closure Ω, 0 ≤ bar y := fun y hy => by
        rcases eq_or_ne y x₀ with rfl | hne
        · exact hbar0.ge
        · exact (hbar_pos y hy hne).le
      have hbar_mean : ∀ (y₀ : Point) (r : ℝ), 0 < r → closedBall y₀ r ⊆ Ω →
          ∀ y ∈ ball y₀ r, poissonOp y₀ r bar y = bar y := by
        intro y₀ r hr hcb y hy
        have hcb_ne : closedBall y₀ r ⊆ {z | z ≠ c} :=
          fun z hz => hbar_c z (subset_closure (hcb hz))
        have hbar_harm : WeakHarm {z | z ≠ c} bar := fun φ hφ hsupp hsub => by
          have hc0 : ∫ z, a⁻¹ * Laplacian.laplacian φ z = 0 := by
            rw [ibp_laplacian contDiff_const (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp]
            simp [laplacian_const a⁻¹]
          have hint1 : Integrable (fun z => a⁻¹ * Laplacian.laplacian φ z) volume :=
            (continuous_const.mul (continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top)))).integrable_of_hasCompactSupport
              (hasCompactSupport_laplacian hsupp).mul_left
          have hint2 : Integrable (fun z => ‖z - c‖⁻¹ * Laplacian.laplacian φ z) volume :=
            integrable_mul_laplacian isOpen_ne
              ((continuousOn_id.sub continuousOn_const).norm.inv₀
                (fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))) hφ hsupp hsub
          simp_rw [bar, sub_mul]
          have hi0 : ∫ z, ‖z - c‖⁻¹ * Laplacian.laplacian φ z = 0 := by
            have h := inv_norm_weakHarm c φ hφ hsupp hsub
            simp only [neg_mul] at h; rwa [integral_neg, neg_eq_zero] at h
          rw [integral_sub hint1 hint2, hc0, hi0, sub_zero]
        exact weakHarm_poisson_eq
          (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).norm.inv₀
            fun z hz => norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)))
          hbar_harm hr hcb_ne hy
      have hbound : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ y ∈ closure Ω, dist y x₀ < δ → |H y - g x₀| < ε := by
        intro ε hε
        obtain ⟨δ₀, hδ₀, hosc⟩ := Metric.continuousOn_iff.mp hg x₀ hx₀.1 (ε / 2) (half_pos hε)
        let K := frontier Ω \ ball x₀ δ₀
        have hKc : IsCompact K :=
          (hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).diff isOpen_ball
        obtain ⟨C, hC_nn, hC_sep⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, 2 * B ≤ C * bar y := by
          by_cases hKne : K.Nonempty
          · obtain ⟨ym, hym, hmin⟩ := hKc.exists_isMinOn hKne (hbar_cont.mono
              (sdiff_subset.trans frontier_subset_closure))
            have hpm : 0 < bar ym := hbar_pos ym (frontier_subset_closure hym.1)
              fun h => hym.2 (by rw [h]; exact mem_ball_self hδ₀)
            refine ⟨2 * B / bar ym, by positivity, fun y hy => ?_⟩
            calc 2 * B = (2 * B / bar ym) * bar ym := (div_mul_cancel₀ _ hpm.ne').symm
              _ ≤ (2 * B / bar ym) * bar y := mul_le_mul_of_nonneg_left (hmin hy) (by positivity)
          · exact ⟨0, le_rfl, fun y hy => False.elim (hKne ⟨y, hy⟩)⟩
        let vLow : Point → ℝ := fun y => g x₀ - ε / 2 - C * bar y
        have hvLow : IsSubfn Ω g vLow := by
          refine ⟨(continuousOn_const.sub (continuousOn_const.mul hbar_cont)), fun y hy => ?_,
            fun y₀ r hr hcb y hy => ?_⟩
          · by_cases hyd : y ∈ ball x₀ δ₀
            · have ho := abs_lt.mp (by simpa [Real.dist_eq] using hosc y hy.1 hyd)
              dsimp only [vLow]; linarith [mul_nonneg hC_nn (hbar_nn y hy.1)]
            · have hs := hC_sep y ⟨hy, hyd⟩
              have h1 := (abs_le.mp (hg_bd x₀ hx₀.1)).2
              have h2 := (abs_le.mp (hg_bd y hy.1)).1
              dsimp only [vLow]; linarith
          · have h1 := poissonOp_const_one y₀ hr hy
            have h2 := hbar_mean y₀ r hr hcb y hy
            have hbar_int : Integrable (fun ξ => pKernel r (y - y₀) ξ * bar (y₀ + r • ξ)) sphMeas := by
              have : IsProbabilityMeasure sphMeas := sphMeas_prob
              have hyr : ‖y - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
              have hbs := hbar_cont.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure))
              obtain ⟨Mb, hMb⟩ := (isCompact_sphere y₀ r).exists_bound_of_continuousOn hbs
              exact Integrable.mono' (integrable_const (r ^ 3 * ((r - ‖y - y₀‖) ^ 3)⁻¹ * max Mb 0))
                ((((measurable_pKernel _ _)).mul
                  (measurable_const.sub ((measurable_add_smul_pt _ _).sub
                    measurable_const).norm.inv)).aestronglyMeasurable)
                (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                    rw [norm_mul, Real.norm_eq_abs]
                    exact mul_le_mul (pKernel_bound hr (norm_nonneg _) hyr le_rfl hξ)
                      ((hMb (y₀ + r • ξ) (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ])).trans (le_max_left _ _))
                      (norm_nonneg _) (by positivity))
            have hker_int : Integrable (fun ξ => pKernel r (y - y₀) ξ) sphMeas := by
              have : IsProbabilityMeasure sphMeas := sphMeas_prob
              have hyr : ‖y - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hy
              exact Integrable.mono' (integrable_const (r ^ 3 * ((r - ‖y - y₀‖) ^ 3)⁻¹))
                (((measurable_pKernel _ _)).aestronglyMeasurable)
                (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                    rw [Real.norm_eq_abs]; exact pKernel_bound hr (norm_nonneg _) hyr le_rfl hξ)
            have heq : poissonOp y₀ r vLow y = vLow y := by
              dsimp only [poissonOp, vLow]
              have hcon : (fun ξ => pKernel r (y - y₀) ξ * (g x₀ - ε / 2 - C * bar (y₀ + r • ξ))) =
                  fun ξ => pKernel r (y - y₀) ξ * (g x₀ - ε / 2) - C * (pKernel r (y - y₀) ξ * bar (y₀ + r • ξ)) := by
                ext ξ; ring
              rw [hcon, integral_sub (hker_int.mul_const _) (hbar_int.const_mul C),
                integral_mul_const, integral_const_mul]
              simp only [poissonOp, mul_one] at h1 h2; rw [h1, h2, one_mul]
            exact heq.ge
        have hH_hi : ∀ y ∈ closure Ω, H y ≤ g x₀ + ε / 2 + C * bar y := fun y hy =>
          csSup_le (hSx_ne y) fun _ ⟨v, hv, hvy⟩ => by
            subst hvy
            have hle_b := subfn_le_of_frontier_le (v := fun w => v w - C * bar w) (M := g x₀ + ε / 2) hΩ hbdd
              (hv.1.sub (continuousOn_const.mul hbar_cont))
              (fun y₀ r hr hcb z hz => by
                have : IsProbabilityMeasure sphMeas := sphMeas_prob
                have hzr : ‖z - y₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
                have hvs := hv.1.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure))
                obtain ⟨Mv, hMv⟩ := (isCompact_sphere y₀ r).exists_bound_of_continuousOn hvs
                obtain ⟨V, hVc, hVeq⟩ := extClosed
                  (s := sphere y₀ r) isClosed_sphere hvs (p := fun _ => True) (fun _ _ => trivial)
                have hv_int : Integrable (fun ξ => pKernel r (z - y₀) ξ * v (y₀ + r • ξ)) sphMeas :=
                  Integrable.mono' (integrable_const (r ^ 3 * ((r - ‖z - y₀‖) ^ 3)⁻¹ * max Mv 0))
                    ((((measurable_pKernel _ _)).aestronglyMeasurable).mul
                      ((hVc.comp (continuous_add_smul_pt _ _)).aestronglyMeasurable.congr
                        (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                            exact hVeq (show y₀ + r • ξ ∈ sphere y₀ r by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ]))))
                    (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                        rw [norm_mul, Real.norm_eq_abs]
                        exact mul_le_mul (pKernel_bound hr (norm_nonneg _) hzr le_rfl hξ)
                          ((hMv (y₀ + r • ξ) (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ])).trans (le_max_left _ _))
                          (norm_nonneg _) (by positivity))
                have hbs := hbar_cont.mono (sphere_subset_closedBall.trans (hcb.trans subset_closure))
                obtain ⟨Mb, hMb⟩ := (isCompact_sphere y₀ r).exists_bound_of_continuousOn hbs
                have hb_int : Integrable (fun ξ => pKernel r (z - y₀) ξ * bar (y₀ + r • ξ)) sphMeas :=
                  Integrable.mono' (integrable_const (r ^ 3 * ((r - ‖z - y₀‖) ^ 3)⁻¹ * max Mb 0))
                    ((((measurable_pKernel _ _)).mul
                      (measurable_const.sub ((measurable_add_smul_pt _ _).sub
                        measurable_const).norm.inv)).aestronglyMeasurable)
                    (by filter_upwards [sphMeas_ae_norm_one] with ξ hξ
                        rw [norm_mul, Real.norm_eq_abs]
                        exact mul_le_mul (pKernel_bound hr (norm_nonneg _) hzr le_rfl hξ)
                          ((hMb (y₀ + r • ξ) (by simp [mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hξ])).trans (le_max_left _ _))
                          (norm_nonneg _) (by positivity))
                have h2 := hbar_mean y₀ r hr hcb z hz
                have h1 := hv.2.2 y₀ r hr hcb z hz
                dsimp only [poissonOp] at h1 h2 ⊢
                have hcon : (fun ξ => pKernel r (z - y₀) ξ * (v (y₀ + r • ξ) - C * bar (y₀ + r • ξ))) =
                    fun ξ => pKernel r (z - y₀) ξ * v (y₀ + r • ξ) - C * (pKernel r (z - y₀) ξ * bar (y₀ + r • ξ)) := by
                  ext ξ; ring
                rw [hcon, integral_sub hv_int (hb_int.const_mul C), integral_const_mul, h2]
                linarith)
              (fun z hz => by
                by_cases hzd : z ∈ ball x₀ δ₀
                · have ho := abs_lt.mp (by simpa [Real.dist_eq] using hosc z hz.1 hzd)
                  change v z - C * bar z ≤ _; linarith [hv.2.1 z hz, mul_nonneg hC_nn (hbar_nn z hz.1)]
                · have hs := hC_sep z ⟨hz, hzd⟩
                  have h1 := (abs_le.mp (hg_bd x₀ hx₀.1)).1
                  have h2 := (abs_le.mp (hg_bd z hz.1)).2
                  change v z - C * bar z ≤ _; linarith [hv.2.1 z hz]) y hy
            linarith
        obtain ⟨δ₁, hδ₁, hb_sm⟩ := Metric.continuousOn_iff.mp hbar_cont x₀ hx₀.1
          ((ε / 2) / (C + 1)) (by positivity)
        refine ⟨δ₁, hδ₁, fun y hy hyd => abs_lt.mpr ?_⟩
        have hby : C * bar y < ε / 2 := by
          have hb1 : bar y < (ε / 2) / (C + 1) := by
            have := hb_sm y hy hyd
            rw [hbar0, Real.dist_eq, sub_zero, abs_of_nonneg (hbar_nn y hy)] at this; exact this
          calc C * bar y ≤ C * ((ε / 2) / (C + 1)) := mul_le_mul_of_nonneg_left hb1.le hC_nn
            _ < (C + 1) * ((ε / 2) / (C + 1)) :=
                mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
            _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
        have hlo : vLow y ≤ H y := le_csSup (hSx_bdd y hy) ⟨vLow, hvLow, rfl⟩
        have hhi := hH_hi y hy
        constructor <;> linarith [show vLow y = g x₀ - ε / 2 - C * bar y from rfl]
      have heq : H x₀ = g x₀ := by
        by_contra hne'
        have hp : 0 < |H x₀ - g x₀| := abs_pos.mpr (sub_ne_zero.mpr hne')
        obtain ⟨δ, hδ, hb⟩ := hbound _ hp
        exact lt_irrefl _ (hb x₀ hx₀.1 (by simp [hδ]))
      refine ⟨heq, Metric.continuousWithinAt_iff.mpr fun ε hε => ?_⟩
      obtain ⟨δ, hδ, hb⟩ := hbound ε hε
      exact ⟨δ, hδ, fun y hy hyd => by rw [heq, Real.dist_eq]; exact hb y hy hyd⟩
    have hH_cont : ContinuousOn H (closure Ω) := fun x hx => by
      by_cases hxΩ : x ∈ Ω
      · exact ((hH_contΩ.continuousAt (hΩ.mem_nhds hxΩ))).continuousWithinAt
      · exact (hH_bdy x ⟨hx, by rwa [hΩ.interior_eq]⟩).2
    -- Global WeakHarm Ω H by partition of unity on compact tsupport φ
    have hH_harm : WeakHarm Ω H := by
      intro φ hφ hsupp hsub
      have hrad : ∀ z : Point, ∃ r : ℝ, 0 < r ∧ (z ∈ tsupport φ → closedBall z (2 * r) ⊆ Ω) :=
        fun z => by
          by_cases hz : z ∈ tsupport φ
          · obtain ⟨δ, hδ, hsb⟩ := Metric.isOpen_iff.mp hΩ z (hsub hz)
            exact ⟨δ / 3, by linarith, fun _ => (closedBall_subset_ball (by linarith)).trans hsb⟩
          · exact ⟨1, zero_lt_one, fun h => False.elim (hz h)⟩
      choose rad hrad_pos hrad_sub using hrad
      obtain ⟨F, hFsub, hFfin, hFcov⟩ := hsupp.isCompact.elim_finite_subcover_image
        (fun z _ => (isOpen_ball : IsOpen (ball z (rad z / 2))))
        (fun z hz => mem_iUnion₂.mpr ⟨z, hz, mem_ball_self (half_pos (hrad_pos z))⟩)
      classical
      let L := hFfin.toFinset.toList
      have hbump : ∀ z : Point, ∃ b : Point → ℝ, ContDiff ℝ ∞ b ∧
          HasCompactSupport b ∧ (∀ x ∈ ball z (rad z / 2), b x = 1) ∧
          tsupport b ⊆ ball z (rad z) ∧ ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun z => by
        let cb : ContDiffBump z := ⟨rad z / 2, 3 / 4 * rad z, half_pos (hrad_pos z),
          by linarith [hrad_pos z]⟩
        exact ⟨cb, cb.contDiff, cb.hasCompactSupport,
          fun x hx => cb.one_of_mem_closedBall (ball_subset_closedBall hx),
          by rw [cb.tsupport_eq]; exact closedBall_subset_ball (show 3 / 4 * rad z < rad z by linarith [hrad_pos z]),
          fun x => ⟨cb.nonneg, cb.le_one⟩⟩
      choose bf hbf_sm hbf_supp hbf_one hbf_tsub _ using hbump
      -- telescopic decomposition φ = ∑ᵢ ψᵢ with tsupport ψᵢ ⊆ ball zᵢ (rad zᵢ)
      have htel : ∀ (l : List Point) (ψ : Point → ℝ),
          (∀ z ∈ l, z ∈ tsupport φ) → ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ ⋃ z ∈ l, ball z (rad z / 2) →
          ∫ x, H x * Laplacian.laplacian ψ x = 0 := by
        intro l; induction l with
        | nil =>
          intro ψ _ _ _ hts
          have h0 : ψ = 0 := funext fun x =>
            image_eq_zero_of_notMem_tsupport fun hm => by simpa using hts hm
          subst h0
          have h0l : Laplacian.laplacian (0 : Point → ℝ) = 0 := laplacian_const 0
          simp [h0l]
        | cons z zs ih =>
          intro ψ hzs hψ hψs hts
          let ψ₁ : Point → ℝ := fun x => bf z x * ψ x
          let ψ₂ : Point → ℝ := fun x => (1 - bf z x) * ψ x
          have hψ₁_sm : ContDiff ℝ ∞ ψ₁ := (hbf_sm z).mul hψ
          have hψ₂_sm : ContDiff ℝ ∞ ψ₂ := (contDiff_const.sub (hbf_sm z)).mul hψ
          have hψ₁_sp : HasCompactSupport ψ₁ := hψs.mul_left
          have hψ₂_sp : HasCompactSupport ψ₂ := hψs.mul_left
          have hψ₁_ts : tsupport ψ₁ ⊆ ball z (rad z) :=
            fun x hx => hbf_tsub z (closure_mono (Function.support_mul_subset_left (bf z) ψ) hx)
          have hψ₂_ts : tsupport ψ₂ ⊆ ⋃ w ∈ zs, ball w (rad w / 2) := fun x hx => by
            have hxψ : x ∈ tsupport ψ :=
              closure_mono (Function.support_mul_subset_right (fun y => 1 - bf z y) ψ) hx
            have hxz : x ∉ ball z (rad z / 2) := fun hb => by
              have h0 : ψ₂ =ᶠ[𝓝 x] 0 := by
                filter_upwards [isOpen_ball.mem_nhds hb] with y hy
                simp [ψ₂, hbf_one z y hy]
              exact (notMem_tsupport_iff_eventuallyEq.mpr h0) hx
            have hu := hts hxψ
            simp only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union] at hu
            exact hu.resolve_left hxz
          have hsum : ψ = ψ₁ + ψ₂ := funext fun x => by simp [ψ₁, ψ₂]; ring
          have hlap_add : Laplacian.laplacian ψ = Laplacian.laplacian ψ₁ + Laplacian.laplacian ψ₂ := by
            ext x; rw [hsum]
            exact ((hψ₁_sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt.laplacian_add (hψ₂_sm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt)
          have hts1Ω : tsupport ψ₁ ⊆ Ω :=
            hψ₁_ts.trans ((ball_subset_ball (by linarith [hrad_pos z])).trans
              (ball_subset_closedBall.trans (hrad_sub z (hzs z List.mem_cons_self))))
          have hts2Ω : tsupport ψ₂ ⊆ Ω := hψ₂_ts.trans fun w hw => by
            obtain ⟨u, hu, hwu⟩ := mem_iUnion₂.mp hw
            exact hrad_sub u (hzs u (List.mem_cons_of_mem z hu))
              (ball_subset_closedBall (ball_subset_ball (by linarith [hrad_pos u]) hwu))
          rw [hlap_add]; simp_rw [Pi.add_apply, mul_add]
          rw [integral_add
              (integrable_mul_laplacian hΩ hH_contΩ hψ₁_sm hψ₁_sp hts1Ω)
              (integrable_mul_laplacian hΩ hH_contΩ hψ₂_sm hψ₂_sp hts2Ω),
            (hloc z (2 * rad z) (by linarith [hrad_pos z])
              (hrad_sub z (hzs z List.mem_cons_self))).2 ψ₁ hψ₁_sm hψ₁_sp
              (by convert hψ₁_ts using 2; ring),
            ih ψ₂ (fun u hu => hzs u (List.mem_cons_of_mem z hu)) hψ₂_sm hψ₂_sp hψ₂_ts, add_zero]
      exact htel L φ (fun z hz => hFsub (hFfin.mem_toFinset.mp (Finset.mem_toList.mp hz)))
        hφ hsupp fun x hx => by
          obtain ⟨z, hzF, hxz⟩ := mem_iUnion₂.mp (hFcov hx)
          exact mem_iUnion₂.mpr ⟨z, Finset.mem_toList.mpr (hFfin.mem_toFinset.mpr hzF), hxz⟩
    exact ⟨H, hH_cont, hH_harm, fun x hx => (hH_bdy x hx).1, hH_abs⟩
  · exact ⟨0, continuousOn_const, fun φ _ _ hsub => by
      have : φ = 0 := funext fun x =>
        image_eq_zero_of_notMem_tsupport fun hm => hne ⟨x, subset_closure (hsub hm)⟩
      simp [this],
      fun x hx => False.elim (hne ⟨x, hx.1⟩),
      fun _ hM _ _ _ => by simpa using hM⟩

/-! ### Section 3: Newtonian potential, Green's operator, compact Fredholm resolvent, `main` -/

private noncomputable def newtonPot (Ω : Set Point) (f : Point → ℝ) (x : Point) : ℝ :=
  ∫ y in Ω, (-c3⁻¹ * ‖x - y‖⁻¹) * f y

private lemma newtonPot_props {Ω : Set Point} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ (f : Point → ℝ) (hf : MemLp f 2 (volume.restrict Ω)),
        Continuous (newtonPot Ω f) ∧
        (∀ x ∈ closure Ω, |newtonPot Ω f x| ≤ C₀ * ‖hf.toLp f‖) ∧
        (∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x in Ω, newtonPot Ω f x * Laplacian.laplacian φ x = ∫ x in Ω, f x * φ x)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (f : Point → ℝ) (hf : MemLp f 2 (volume.restrict Ω)),
          ∀ x₁ ∈ closure Ω, ∀ x₂ ∈ closure Ω, dist x₁ x₂ < δ →
            |newtonPot Ω f x₁ - newtonPot Ω f x₂| ≤ ε * ‖hf.toLp f‖) := by
  obtain ⟨R₀, hR₀⟩ := hbdd.closure.subset_closedBall (0 : Point)
  let D : ℝ := 2 * max R₀ 1 + 1
  have hD : 0 < D := by positivity
  have hv1 : 0 < vBall1 := vBall1_pos
  have hc3 : 0 < c3 := c3_pos
  have hsubD : ∀ x ∈ closure Ω, Ω ⊆ closedBall x D := fun x hx y hy => by
    have hx' : ‖x‖ ≤ max R₀ 1 := (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left _ _)
    have hy' : ‖y‖ ≤ max R₀ 1 := (mem_closedBall_zero_iff.mp (hR₀ (subset_closure hy))).trans (le_max_left _ _)
    rw [mem_closedBall, dist_eq_norm]
    have := norm_sub_le y x; linarith
  have hcs : ∀ (S : Set Point) (k f : Point → ℝ),
      IntegrableOn (fun y => (k y) ^ 2) S volume →
      ∀ (hf : MemLp f 2 (volume.restrict Ω)), S ⊆ Ω → MeasurableSet S →
      AEStronglyMeasurable k (volume.restrict Ω) →
      IntegrableOn (fun y => k y * f y) S volume ∧
        ∫ y in S, |k y * f y| ≤ Real.sqrt (∫ y in S, (k y) ^ 2) * ‖hf.toLp f‖ := by
    intro S k f hk2 hf hSΩ hSm hkm
    have hk_lp : MemLp k 2 (volume.restrict S) :=
      (memLp_two_iff_integrable_sq (hkm.mono_set hSΩ)).mpr hk2
    have hf_lp : MemLp f 2 (volume.restrict S) := hf.restrict S |> fun h => by
      rwa [Measure.restrict_restrict_of_subset hSΩ] at h
    have hint : IntegrableOn (fun y => k y * f y) S volume := hk_lp.integrable_mul hf_lp
    refine ⟨hint, ?_⟩
    have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (show (2 : ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff]; norm_num)
      (by simpa using hk_lp.norm : MemLp (fun y => ‖k y‖) (ENNReal.ofReal 2) (volume.restrict S))
      (by simpa using hf_lp.norm : MemLp (fun y => ‖f y‖) (ENNReal.ofReal 2) (volume.restrict S))
    have hk_norm : (∫ y in S, ‖k y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ y in S, (k y) ^ 2) := by
      rw [Real.sqrt_eq_rpow]; congr 1
      exact integral_congr_ae (ae_of_all _ fun y => by simp [Real.rpow_two])
    have hf_norm : (∫ y in S, ‖f y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ ‖hf.toLp f‖ := by
      have hf2 : IntegrableOn (fun y => ‖f y‖ ^ 2) Ω volume :=
        (memLp_two_iff_integrable_sq hf.1.norm).mp hf.norm
      have h1 : ∫ y in S, ‖f y‖ ^ (2 : ℝ) ≤ ∫ y in Ω, ‖f y‖ ^ (2 : ℝ) :=
        setIntegral_mono_set (by simpa [Real.rpow_two] using hf2)
          (ae_of_all _ fun _ => by positivity) hSΩ.eventuallyLE
      have h2 : (∫ y in Ω, ‖f y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖hf.toLp f‖ := by
        rw [Lp.norm_toLp, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.toReal_rpow]
        refine congrArg (fun t : ℝ => t ^ (2⁻¹ : ℝ)) ?_
        rw [integral_eq_lintegral_of_nonneg_ae (f := fun y : Point => ‖f y‖ ^ (2 : ℝ))
          (ae_of_all _ fun _ => by positivity)
          (hf2.aestronglyMeasurable.congr (ae_of_all _ fun y => by simp [Real.rpow_two]))]
        refine congrArg ENNReal.toReal (lintegral_congr fun y => ?_)
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity), ofReal_norm_eq_enorm]
      rw [← h2]; exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) h1 (by positivity)
    calc ∫ y in S, |k y * f y|
        = ∫ y in S, ‖k y‖ * ‖f y‖ := integral_congr_ae (ae_of_all _ fun y => by
            simp [Real.norm_eq_abs, abs_mul])
      _ ≤ (∫ y in S, ‖k y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∫ y in S, ‖f y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by simpa using hholder
      _ ≤ Real.sqrt (∫ y in S, (k y) ^ 2) * ‖hf.toLp f‖ := by
          rw [hk_norm]; exact mul_le_mul_of_nonneg_left hf_norm (Real.sqrt_nonneg _)
  let volΩ : ℝ := (volume Ω).toReal
  have hvol_nn : 0 ≤ volΩ := ENNReal.toReal_nonneg
  have hvol_fin : volume Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono (subset_closure.trans hR₀)) measure_closedBall_lt_top
  -- Equicontinuity estimate on any bounded set
  have hequi : ∀ (x₁ x₂ : Point) (η : ℝ), 0 < η → ‖x₁ - x₂‖ ≤ η →
      ∀ (f : Point → ℝ) (hf : MemLp f 2 (volume.restrict Ω)),
        |newtonPot Ω f x₁ - newtonPot Ω f x₂| ≤
          c3⁻¹ * (2 * Real.sqrt (24 * vBall1 * η) +
            Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) * ‖hf.toLp f‖ := by
    intro x₁ x₂ η hη hdist f hf
    let k₁ : Point → ℝ := fun y => ‖x₁ - y‖⁻¹
    let k₂ : Point → ℝ := fun y => ‖x₂ - y‖⁻¹
    have hk1m : AEStronglyMeasurable k₁ (volume.restrict Ω) :=
      ((measurable_const.sub measurable_id).norm.inv).aestronglyMeasurable
    have hk2m : AEStronglyMeasurable k₂ (volume.restrict Ω) :=
      ((measurable_const.sub measurable_id).norm.inv).aestronglyMeasurable
    obtain ⟨R₁, hR₁⟩ := hbdd.subset_closedBall x₁
    obtain ⟨R₂, hR₂⟩ := hbdd.subset_closedBall x₂
    have hi1 := (hcs Ω k₁ f (integral_inv_norm_sq_le x₁ (lt_max_of_lt_right zero_lt_one)
      (hR₁.trans (closedBall_subset_closedBall (le_max_left R₁ 1)))).1 hf Subset.rfl hΩ.measurableSet hk1m).1
    have hi2 := (hcs Ω k₂ f (integral_inv_norm_sq_le x₂ (lt_max_of_lt_right zero_lt_one)
      (hR₂.trans (closedBall_subset_closedBall (le_max_left R₂ 1)))).1 hf Subset.rfl hΩ.measurableSet hk2m).1
    have hdiff : newtonPot Ω f x₁ - newtonPot Ω f x₂ =
        -c3⁻¹ * ∫ y in Ω, (k₁ y - k₂ y) * f y := by
      simp only [newtonPot, mul_assoc]
      rw [integral_const_mul, integral_const_mul, ← mul_sub, ← integral_sub hi1 hi2]
      congr 1; exact integral_congr_ae (ae_of_all _ fun y => by ring)
    let Uη := closedBall x₁ (2 * η) ∪ closedBall x₂ (2 * η)
    let S₁ := Ω ∩ Uη
    let S₂ := Ω \ Uη
    have hUηm : MeasurableSet Uη := measurableSet_closedBall.union measurableSet_closedBall
    have hS1m : MeasurableSet S₁ := hΩ.measurableSet.inter hUηm
    have hS2m : MeasurableSet S₂ := hΩ.measurableSet.diff hUηm
    have hnear : ∀ (x : Point) (k : Point → ℝ), (∀ y, k y = ‖x - y‖⁻¹) →
        (x = x₁ ∨ x = x₂) →
        ∫ y in S₁, |k y * f y| ≤ Real.sqrt (24 * vBall1 * η) * ‖hf.toLp f‖ := by
      intro x k hk hxx
      have hcb3 : S₁ ⊆ closedBall x (3 * η) := fun y ⟨_, hy⟩ => by
        rcases hxx with rfl | rfl <;> rcases hy with h1 | h2
        · exact closedBall_subset_closedBall (by linarith) h1
        · rw [mem_closedBall, dist_eq_norm] at h2 ⊢
          have htri := norm_sub_le (y - x₂) (x - x₂)
          rw [sub_sub_sub_cancel_right] at htri; linarith
        · rw [mem_closedBall, dist_eq_norm] at h1 ⊢
          have htri := norm_add_le (y - x₁) (x₁ - x)
          rw [sub_add_sub_cancel] at htri; linarith
        · exact closedBall_subset_closedBall (by linarith) h2
      have hsq := integral_inv_norm_sq_le x (show 0 < 3 * η by positivity) hcb3
      have hsq1 : IntegrableOn (fun y => (k y) ^ 2) S₁ volume := by simpa only [← hk] using hsq.1
      have hc := (hcs S₁ k f hsq1 hf inter_subset_left hS1m
        (((measurable_const.sub measurable_id).norm.inv).aestronglyMeasurable.congr (ae_of_all _ fun y => (hk y).symm))).2
      exact hc.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt ((by simpa only [← hk] using hsq.2 : ∫ y in S₁, k y ^ 2 ≤ _).trans_eq (by ring))) (norm_nonneg _))
    have hfar_bd : ∀ y ∈ S₂, |k₁ y - k₂ y| ≤ (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖ := fun y ⟨_, hy⟩ => by
      have hd1 : 2 * η < ‖x₁ - y‖ := by
        rw [← dist_eq_norm, dist_comm]; exact not_le.mp fun h => hy (Or.inl h)
      have hd2 : 2 * η < ‖x₂ - y‖ := by
        rw [← dist_eq_norm, dist_comm]; exact not_le.mp fun h => hy (Or.inr h)
      have heq : k₁ y - k₂ y = (‖x₂ - y‖ - ‖x₁ - y‖) * (‖x₁ - y‖ * ‖x₂ - y‖)⁻¹ := by
        have h1ne : ‖x₁ - y‖ ≠ 0 := (lt_trans (by positivity) hd1).ne'
        have h2ne : ‖x₂ - y‖ ≠ 0 := (lt_trans (by positivity) hd2).ne'
        dsimp [k₁, k₂]; field_simp
      rw [heq, abs_mul, abs_sub_comm, abs_of_pos (inv_pos.mpr (mul_pos (lt_trans (by positivity) hd1) (lt_trans (by positivity) hd2)))]
      have h1 : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
        simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
      have h2 : (‖x₁ - y‖ * ‖x₂ - y‖)⁻¹ ≤ (4 * η ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      calc |‖x₁ - y‖ - ‖x₂ - y‖| * (‖x₁ - y‖ * ‖x₂ - y‖)⁻¹
          ≤ ‖x₁ - x₂‖ * (4 * η ^ 2)⁻¹ := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
        _ = (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖ := mul_comm _ _
    have : IsFiniteMeasure (volume.restrict S₂) :=
      ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono sdiff_subset) hvol_fin⟩
    have hfar_sq : IntegrableOn (fun y => (k₁ y - k₂ y) ^ 2) S₂ volume ∧
        ∫ y in S₂, (k₁ y - k₂ y) ^ 2 ≤ volΩ * ((4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) ^ 2 := by
      have hi : IntegrableOn (fun y => (k₁ y - k₂ y) ^ 2) S₂ volume :=
        Integrable.mono' (integrable_const (((4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) ^ 2))
          (((hk1m.sub hk2m).mono_set sdiff_subset).pow 2)
          (ae_restrict_of_forall_mem hS2m fun y hy => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hfar_bd y hy) 2)
      refine ⟨hi, ?_⟩
      calc ∫ y in S₂, (k₁ y - k₂ y) ^ 2
          ≤ ∫ _ in S₂, ((4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) ^ 2 :=
            setIntegral_mono_on hi (integrable_const _) hS2m fun y hy => by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfar_bd y hy) 2
        _ = (volume S₂).toReal * ((4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) ^ 2 := by simp [Measure.real]
        _ ≤ volΩ * ((4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (ENNReal.toReal_mono hvol_fin.ne (measure_mono sdiff_subset)) (sq_nonneg _)
    have hfar : ∫ y in S₂, |(k₁ y - k₂ y) * f y| ≤
        Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖ * ‖hf.toLp f‖ := by
      have hc := (hcs S₂ (fun y => k₁ y - k₂ y) f hfar_sq.1 hf sdiff_subset hS2m (hk1m.sub hk2m)).2
      refine hc.trans ?_
      have hsr : Real.sqrt (∫ y in S₂, (k₁ y - k₂ y) ^ 2) ≤
          Real.sqrt volΩ * ((4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) :=
        (Real.sqrt_le_sqrt hfar_sq.2).trans_eq
          (by rw [Real.sqrt_mul hvol_nn, Real.sqrt_sq (by positivity)])
      exact (mul_le_mul_of_nonneg_right hsr (norm_nonneg _)).trans_eq (by ring)
    have hpart : Ω = S₁ ∪ S₂ := (Set.inter_union_diff Ω Uη).symm
    have hdisj : Disjoint S₁ S₂ := disjoint_sdiff_self_right.mono_left inter_subset_right
    have hint_abs : IntegrableOn (fun y => |(k₁ y - k₂ y) * f y|) Ω volume :=
      ((hi1.sub hi2).congr (ae_of_all _ fun y => (sub_mul (k₁ y) (k₂ y) (f y)).symm)).abs
    have hsplit_int : ∫ y in Ω, |(k₁ y - k₂ y) * f y| =
        (∫ y in S₁, |(k₁ y - k₂ y) * f y|) + ∫ y in S₂, |(k₁ y - k₂ y) * f y| := by
      conv_lhs => rw [hpart]
      exact setIntegral_union hdisj hS2m (IntegrableOn.mono_set hint_abs inter_subset_left)
        (IntegrableOn.mono_set hint_abs sdiff_subset)
    have hS1_le : ∫ y in S₁, |(k₁ y - k₂ y) * f y| ≤
        2 * Real.sqrt (24 * vBall1 * η) * ‖hf.toLp f‖ := by
      calc ∫ y in S₁, |(k₁ y - k₂ y) * f y|
          ≤ ∫ y in S₁, (|k₁ y * f y| + |k₂ y * f y|) :=
            setIntegral_mono_on (IntegrableOn.mono_set hint_abs inter_subset_left)
              ((IntegrableOn.mono_set hi1.abs inter_subset_left).add (IntegrableOn.mono_set hi2.abs inter_subset_left))
              hS1m fun y _ => by rw [sub_mul]; exact abs_sub _ _
        _ = (∫ y in S₁, |k₁ y * f y|) + ∫ y in S₁, |k₂ y * f y| :=
            integral_add (IntegrableOn.mono_set hi1.abs inter_subset_left) (IntegrableOn.mono_set hi2.abs inter_subset_left)
        _ ≤ 2 * Real.sqrt (24 * vBall1 * η) * ‖hf.toLp f‖ := by
            linarith [hnear x₁ k₁ (fun _ => rfl) (Or.inl rfl),
              hnear x₂ k₂ (fun _ => rfl) (Or.inr rfl)]
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc3)]
    calc c3⁻¹ * |∫ y in Ω, (k₁ y - k₂ y) * f y|
        ≤ c3⁻¹ * ∫ y in Ω, |(k₁ y - k₂ y) * f y| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ ≤ c3⁻¹ * (2 * Real.sqrt (24 * vBall1 * η) * ‖hf.toLp f‖ +
            Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖ * ‖hf.toLp f‖) := by
          rw [hsplit_int]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hequi_eps : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (x₁ x₂ : Point) (f : Point → ℝ) (hf : MemLp f 2 (volume.restrict Ω)),
        dist x₁ x₂ < δ → |newtonPot Ω f x₁ - newtonPot Ω f x₂| ≤ ε * ‖hf.toLp f‖ := by
    intro ε hε
    let η : ℝ := ((c3 * ε / 4) ^ 2) / (24 * vBall1)
    have hη : 0 < η := by positivity
    have hterm1 : 2 * Real.sqrt (24 * vBall1 * η) = c3 * ε / 2 := by
      have : 24 * vBall1 * η = (c3 * ε / 4) ^ 2 := by dsimp [η]; field_simp
      rw [this, Real.sqrt_sq (by positivity)]; ring
    let δ : ℝ := min η ((c3 * ε / 2) * (4 * η ^ 2) / (Real.sqrt volΩ + 1))
    refine ⟨δ, lt_min hη (by positivity), fun x₁ x₂ f hf hd => ?_⟩
    have hd' : ‖x₁ - x₂‖ < δ := by simpa [dist_eq_norm] using hd
    have h1 := hequi x₁ x₂ η hη (hd'.le.trans (min_le_left _ _)) f hf
    have hterm2 : Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖ ≤ c3 * ε / 2 := by
      have hd2 : ‖x₁ - x₂‖ ≤ (c3 * ε / 2) * (4 * η ^ 2) / (Real.sqrt volΩ + 1) :=
        hd'.le.trans (min_le_right _ _)
      calc Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖
          ≤ (Real.sqrt volΩ + 1) * (4 * η ^ 2)⁻¹ *
              ((c3 * ε / 2) * (4 * η ^ 2) / (Real.sqrt volΩ + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hd2
              (norm_nonneg _) (by positivity)
        _ = c3 * ε / 2 := by field_simp
    refine h1.trans ?_
    have : c3⁻¹ * (2 * Real.sqrt (24 * vBall1 * η) +
        Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖) ≤ ε := by
      rw [hterm1]
      calc c3⁻¹ * (c3 * ε / 2 + Real.sqrt volΩ * (4 * η ^ 2)⁻¹ * ‖x₁ - x₂‖)
          ≤ c3⁻¹ * (c3 * ε / 2 + c3 * ε / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε := by field_simp; ring
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  let C₀ : ℝ := c3⁻¹ * Real.sqrt (8 * vBall1 * D) + 1
  refine ⟨C₀, by positivity, fun f hf => ⟨?_, ?_, ?_⟩,
    fun ε hε => let ⟨δ, hδ, h⟩ := hequi_eps ε hε
      ⟨δ, hδ, fun f hf x₁ _ x₂ _ hd => h x₁ x₂ f hf hd⟩⟩
  · rw [Metric.continuous_iff]; intro x ε hε
    obtain ⟨δ, hδ, h⟩ := hequi_eps (ε / (‖hf.toLp f‖ + 1)) (by positivity)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Real.dist_eq]
    calc |newtonPot Ω f y - newtonPot Ω f x|
        ≤ (ε / (‖hf.toLp f‖ + 1)) * ‖hf.toLp f‖ := h y x f hf hy
      _ < (ε / (‖hf.toLp f‖ + 1)) * (‖hf.toLp f‖ + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · intro x hx
    have hsq := integral_inv_norm_sq_le x hD (hsubD x hx)
    have hc := (hcs Ω (fun y => ‖x - y‖⁻¹) f hsq.1 hf Subset.rfl hΩ.measurableSet
      ((measurable_const.sub measurable_id).norm.inv).aestronglyMeasurable).2
    simp only [newtonPot, mul_assoc]
    rw [integral_const_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc3)]
    calc c3⁻¹ * |∫ y in Ω, ‖x - y‖⁻¹ * f y|
        ≤ c3⁻¹ * (Real.sqrt (8 * vBall1 * D) * ‖hf.toLp f‖) :=
          mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
            (hc.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq.2) (norm_nonneg _))))
            (by positivity)
      _ ≤ C₀ * ‖hf.toLp f‖ := by dsimp [C₀]; nlinarith [norm_nonneg (hf.toLp f)]
  · intro φ hφ hsupp hsub
    have hdφ : Continuous (Laplacian.laplacian φ) := continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
    obtain ⟨M2, hM2⟩ := hsupp.isCompact.exists_bound_of_continuousOn hdφ.continuousOn
    let μΩ := volume.restrict Ω
    have hprod : Integrable (fun p : Point × Point =>
        ((-c3⁻¹ * ‖p.1 - p.2‖⁻¹) * f p.2) * Laplacian.laplacian φ p.1) (μΩ.prod μΩ) := by
      have hsm : AEStronglyMeasurable (fun p : Point × Point =>
          ((-c3⁻¹ * ‖p.1 - p.2‖⁻¹) * f p.2) * Laplacian.laplacian φ p.1) (μΩ.prod μΩ) :=
        (((measurable_const.mul (measurable_fst.sub measurable_snd).norm.inv).aestronglyMeasurable.mul
          hf.1.comp_snd).mul (hdφ.aestronglyMeasurable.comp_fst))
      have hton : ∫⁻ p : Point × Point,
          ‖((-c3⁻¹ * ‖p.1 - p.2‖⁻¹) * f p.2) * Laplacian.laplacian φ p.1‖ₑ ∂(μΩ.prod μΩ) < ⊤ := by
        rw [lintegral_prod_symm _ hsm.enorm]
        have : IsFiniteMeasure μΩ := ⟨by rwa [Measure.restrict_apply_univ]⟩
        have hf1 : Integrable f μΩ := hf.integrable one_le_two
        have hle : ∀ y ∈ Ω, ∫⁻ x, ‖((-c3⁻¹ * ‖x - y‖⁻¹) * f y) * Laplacian.laplacian φ x‖ₑ ∂μΩ ≤
            ENNReal.ofReal (c3⁻¹ * max M2 0 * (8 * vBall1 * D + volΩ)) * ‖f y‖ₑ := fun y hy => by
          have hint_k : IntegrableOn (fun x => ‖x - y‖⁻¹) Ω volume ∧
              ∫ x in Ω, ‖x - y‖⁻¹ ≤ 8 * vBall1 * D + volΩ := by
            have hsq := integral_inv_norm_sq_le y hD (hsubD y (subset_closure hy))
            have hsq' : IntegrableOn (fun x => ‖x - y‖⁻¹ ^ 2) Ω volume := by
              simpa [norm_sub_rev] using hsq.1
            have hi : IntegrableOn (fun x => ‖x - y‖⁻¹) Ω volume := by
              simpa [norm_sub_rev] using integrableOn_inv_norm y hbdd
            refine ⟨hi, ?_⟩
            calc ∫ x in Ω, ‖x - y‖⁻¹
                ≤ ∫ x in Ω, (‖x - y‖⁻¹ ^ 2 + 1) :=
                  setIntegral_mono_on hi (hsq'.add (integrable_const 1)) hΩ.measurableSet
                    fun x _ => by nlinarith [sq_nonneg (‖x - y‖⁻¹ - 1)]
              _ = (∫ x in Ω, ‖y - x‖⁻¹ ^ 2) + volΩ := by
                  rw [integral_add hsq' (integrable_const 1)]
                  simp [norm_sub_rev, volΩ, Measure.real]
              _ ≤ 8 * vBall1 * D + volΩ := by linarith [hsq.2]
          calc ∫⁻ x, ‖((-c3⁻¹ * ‖x - y‖⁻¹) * f y) * Laplacian.laplacian φ x‖ₑ ∂μΩ
              ≤ ∫⁻ x, (ENNReal.ofReal (c3⁻¹ * max M2 0 * ‖x - y‖⁻¹) * ‖f y‖ₑ) ∂μΩ :=
                lintegral_mono fun x => by
                  simp only [enorm_mul]
                  rw [mul_assoc, mul_comm ‖f y‖ₑ, ← mul_assoc]
                  gcongr
                  have hmb : ‖Laplacian.laplacian φ x‖ ≤ max M2 0 := by
                    by_cases hx : x ∈ tsupport φ
                    · exact (hM2 x hx).trans (le_max_left _ _)
                    · simp [laplacian_eq_zero_of_notMem_tsupport hx]
                  have heq_en : ‖-c3⁻¹ * ‖x - y‖⁻¹ * Laplacian.laplacian φ x‖ₑ =
                      ENNReal.ofReal ‖-c3⁻¹ * ‖x - y‖⁻¹ * Laplacian.laplacian φ x‖ :=
                    (ofReal_norm_eq_enorm _).symm
                  rw [← enorm_mul (-c3⁻¹) (‖x - y‖⁻¹), ← enorm_mul (-c3⁻¹ * ‖x - y‖⁻¹) (Laplacian.laplacian φ x), heq_en]
                  refine ENNReal.ofReal_le_ofReal ?_
                  rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg (inv_pos.mpr hc3).le,
                    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_assoc,
                    mul_comm ‖x - y‖⁻¹ ‖Laplacian.laplacian φ x‖, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hmb (inv_pos.mpr hc3).le) (inv_nonneg.mpr (norm_nonneg _))
            _ = (∫⁻ x, ENNReal.ofReal (c3⁻¹ * max M2 0 * ‖x - y‖⁻¹) ∂μΩ) * ‖f y‖ₑ :=
                lintegral_mul_const _ ((measurable_const.mul (measurable_id.sub measurable_const).norm.inv).ennreal_ofReal)
            _ ≤ ENNReal.ofReal (c3⁻¹ * max M2 0 * (8 * vBall1 * D + volΩ)) * ‖f y‖ₑ := by
                gcongr
                rw [← ofReal_integral_eq_lintegral_ofReal (hint_k.1.const_mul _)
                  (ae_of_all _ fun _ => by positivity), integral_const_mul]
                exact ENNReal.ofReal_le_ofReal
                  (mul_le_mul_of_nonneg_left hint_k.2 (by positivity))
        calc ∫⁻ y, (∫⁻ x, ‖((-c3⁻¹ * ‖x - y‖⁻¹) * f y) * Laplacian.laplacian φ x‖ₑ ∂μΩ) ∂μΩ
            ≤ ∫⁻ y, (ENNReal.ofReal (c3⁻¹ * max M2 0 * (8 * vBall1 * D + volΩ)) * ‖f y‖ₑ) ∂μΩ :=
              lintegral_mono_ae (ae_restrict_of_forall_mem hΩ.measurableSet hle)
          _ = ENNReal.ofReal (c3⁻¹ * max M2 0 * (8 * vBall1 * D + volΩ)) * ∫⁻ y, ‖f y‖ₑ ∂μΩ :=
              lintegral_const_mul'' _ hf1.1.aemeasurable.enorm
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf1.2
      exact ⟨hsm, hton⟩
    have hlhs : ∫ x in Ω, newtonPot Ω f x * Laplacian.laplacian φ x =
        ∫ p, ((-c3⁻¹ * ‖p.1 - p.2‖⁻¹) * f p.2) * Laplacian.laplacian φ p.1 ∂(μΩ.prod μΩ) := by
      rw [MeasureTheory.integral_prod _ hprod]
      exact integral_congr_ae (ae_of_all _ fun x => by simp [newtonPot, μΩ, ← integral_mul_const])
    rw [hlhs, MeasureTheory.integral_prod_symm _ hprod]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hrew : (fun x : Point => (-c3⁻¹ * ‖x - y‖⁻¹ * f y) * Laplacian.laplacian φ x) =
        fun x => f y * ((-c3⁻¹ * ‖x - y‖⁻¹) * Laplacian.laplacian φ x) := by ext x; ring
    simp_rw [hrew]
    rw [integral_const_mul, setIntegral_laplacian_eq hΩ hsub, fundamental_solution hφ hsupp y]

/-! ### Section 3b: Compact operator spectral theory & analytic identity principle -/

private lemma compact_spectrum_countable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    Set.Countable {z : ℂ | ¬ IsUnit (1 + z • T)} := by
  have hfin : ∀ N : ℕ, ({z : ℂ | ¬ IsUnit (1 + z • T)} ∩ closedBall 0 (N : ℝ)).Finite := by
    intro N; by_contra hinf
    obtain ⟨seq, hseq_inj, hseq_mem⟩ : ∃ seq : ℕ → ℂ, Function.Injective seq ∧
        ∀ n, seq n ∈ {z : ℂ | ¬ IsUnit (1 + z • T)} ∩ closedBall 0 (N : ℝ) := by
      have hI := Set.Infinite.natEmbedding _ (Set.not_finite.mp hinf)
      exact ⟨fun n => (hI n).1, fun a b h => hI.injective (Subtype.ext h), fun n => (hI n).2⟩
    have hne0 : ∀ n, seq n ≠ 0 := fun n h0 =>
      (hseq_mem n).1 (by simp [h0])
    have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (norm_pos_iff.mpr (hne0 0))
      (by simpa using (hseq_mem 0).2)
    let μ : ℕ → ℂ := fun n => -(seq n)⁻¹
    have hμ_ne : ∀ n, μ n ≠ 0 := fun n => neg_ne_zero.mpr (inv_ne_zero (hne0 n))
    have hμ_inj : Function.Injective μ := fun a b h =>
      inv_injective (neg_injective h) |> hseq_inj
    have hμ_lb : ∀ n, (N : ℝ)⁻¹ ≤ ‖μ n‖ := fun n => by
      simp only [μ, norm_neg, norm_inv]
      exact inv_anti₀ (norm_pos_iff.mpr (hne0 n)) (by simpa using (hseq_mem n).2)
    have heig : ∀ n, Module.End.HasEigenvalue (T : Module.End ℂ E) (μ n) := fun n => by
      rw [hT.hasEigenvalue_iff_mem_spectrum (hμ_ne n)]
      intro hres
      have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) (μ n) - T) := hres
      have heq : 1 + seq n • T = (-seq n) • (algebraMap ℂ (E →L[ℂ] E) (μ n) - T) := by
        simp [μ, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
          mul_inv_cancel₀ (hne0 n)]
      refine (hseq_mem n).1 ?_
      rw [heq]; obtain ⟨u0, hu0⟩ := hu
      exact ⟨⟨(-seq n) • u0.1, (-seq n)⁻¹ • u0⁻¹.1,
        by simp [smul_mul_smul_comm, hne0 n],
        by simp [smul_mul_smul_comm, hne0 n]⟩, by dsimp; rw [hu0]⟩
    have hvec : ∀ n, ∃ v : E, v ∈ Module.End.eigenspace (T : Module.End ℂ E) (μ n) ∧ v ≠ 0 :=
      fun n => Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp (heig n))
    choose ev hev_mem hev_ne using hvec
    have hTev : ∀ n, T (ev n) = μ n • ev n := fun n => Module.End.mem_eigenspace_iff.mp (hev_mem n)
    have hli : LinearIndependent ℂ ev :=
      Module.End.eigenvectors_linearIndependent' (T : Module.End ℂ E) μ hμ_inj ev (fun n => ⟨hev_mem n, hev_ne n⟩)
    let V : ℕ → Submodule ℂ E := fun n => Submodule.span ℂ (ev '' Finset.range (n + 1))
    have hV_fin : ∀ n, FiniteDimensional ℂ (V n) := fun n =>
      FiniteDimensional.span_of_finite ℂ ((Finset.range (n + 1)).finite_toSet.image ev)
    have hV_cl : ∀ n, IsClosed (V n : Set E) := fun n => (V n).closed_of_finiteDimensional
    have hV_mono : Monotone V := fun a b hab =>
      Submodule.span_mono (Set.image_mono (Finset.range_mono (Nat.add_le_add_right hab 1)))
    have hV_strict : ∀ n, ∃ x ∈ V (n + 1), x ∉ V n := fun n =>
      ⟨ev (n + 1), Submodule.subset_span ⟨n + 1, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩,
        fun hm => by
          have hli_fin : LinearIndependent ℂ (fun i : Fin (n + 2) => ev i.1) :=
            hli.comp (fun i : Fin (n + 2) => i.1) Fin.val_injective
          have hmem : ev (n + 1) ∈ Submodule.span ℂ
              (Set.range fun i : Fin (n + 1) => ev i.1) := by
            refine Submodule.span_mono ?_ hm
            rintro _ ⟨k, hk, rfl⟩
            exact ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩
          rw [Submodule.mem_span_range_iff_exists_fun ℂ] at hmem
          obtain ⟨c, hc⟩ := hmem
          let d : Fin (n + 2) → ℂ := fun j =>
            if h : j.1 < n + 1 then c ⟨j.1, h⟩ else -1
          have hsum : ∑ j : Fin (n + 2), d j • ev j.1 = 0 := by
            rw [Fin.sum_univ_castSucc]
            have hlast : d (Fin.last (n + 1)) = -1 := dif_neg (Nat.lt_irrefl _)
            have hinit : ∑ i : Fin (n + 1), d i.castSucc • ev i.castSucc.1 =
                ∑ i : Fin (n + 1), c i • ev i.1 :=
              Finset.sum_congr rfl fun i _ => by dsimp only [d, Fin.val_castSucc]; rw [dif_pos i.2]
            rw [hinit, hc, hlast, Fin.val_last, neg_one_smul, add_neg_cancel]
          have h0 := Fintype.linearIndependent_iff.mp hli_fin d hsum (Fin.last (n + 1))
          simp [d] at h0⟩
    have hV_inv : ∀ n, ∀ x ∈ V (n + 1), T x - μ (n + 1) • x ∈ V n := fun n x hx => by
      refine Submodule.span_induction (p := fun y _ => T y - μ (n + 1) • y ∈ V n)
        (fun y hy => ?_) (by simp)
        (fun a b _ _ ha hb => by rw [map_add, smul_add, add_sub_add_comm]; exact (V n).add_mem ha hb)
        (fun c a _ ha => by rw [map_smul, smul_comm (μ (n + 1)) c, ← smul_sub]; exact (V n).smul_mem c ha) hx
      rcases hy with ⟨k, hk, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      rcases eq_or_ne k (n + 1) with rfl | hne
      · simp [hTev (n + 1)]
      · rw [hTev k, ← sub_smul]
        exact (V n).smul_mem _ (Submodule.subset_span ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
    have hTV : ∀ n, ∀ x ∈ V n, T x ∈ V n := fun n x hx =>
      Submodule.span_induction (p := fun y _ => T y ∈ V n)
        (fun _ hy => by rcases hy with ⟨k, hk, rfl⟩; rw [hTev k]; exact (V n).smul_mem _ (Submodule.subset_span ⟨k, hk, rfl⟩))
        (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact (V n).add_mem ha hb)
        (fun c _ _ ha => by rw [map_smul]; exact (V n).smul_mem c ha) hx
    have hriesz : ∀ n, ∃ y : E, y ∈ V (n + 1) ∧ ‖y‖ = 1 ∧ ∀ z ∈ V n, (2⁻¹ : ℝ) ≤ ‖y - z‖ := by
      intro n
      let W : Submodule ℂ (V (n + 1)) := (V n).comap (V (n + 1)).subtype
      have hWc : IsClosed (W : Set (V (n + 1))) := (hV_cl n).preimage continuous_subtype_val
      obtain ⟨w, hw1, hw0⟩ := hV_strict n
      obtain ⟨y, hyW, hyfar⟩ := riesz_lemma (F := W) hWc ⟨⟨w, hw1⟩, hw0⟩ (show (2⁻¹ : ℝ) < 1 by norm_num)
      have hy0 : y.1 ≠ 0 := fun h0 => hyW (by
        have : y = 0 := Subtype.ext h0
        rw [this]; exact W.zero_mem)
      have hynp : 0 < ‖y.1‖ := norm_pos_iff.mpr hy0
      refine ⟨‖y.1‖⁻¹ • y.1, (V (n + 1)).smul_mem _ y.2, by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hynp.ne'], fun z hz => ?_⟩
      have hf := hyfar ((‖y.1‖ : ℂ) • ⟨z, hV_mono (Nat.le_succ n) hz⟩) (W.smul_mem _ hz)
      have hsub_eq : ‖‖y.1‖⁻¹ • y.1 - z‖ = ‖y.1‖⁻¹ * ‖y - (‖y.1‖ : ℂ) • ⟨z, hV_mono (Nat.le_succ n) hz⟩‖ := by
        change _ = ‖y.1‖⁻¹ * ‖y.1 - (‖y.1‖ : ℂ) • z‖
        have : ‖y.1‖⁻¹ • y.1 - z = (‖y.1‖⁻¹ : ℂ) • (y.1 - (‖y.1‖ : ℂ) • z) := by
          have hnec : (‖y.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hynp.ne'
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hnec, one_smul, ← Complex.ofReal_inv]; rfl
        rw [this, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hynp.le]
      rw [hsub_eq]; change 2⁻¹ * ‖y.1‖ ≤ _ at hf
      exact (le_inv_mul_iff₀ hynp).mpr (by linarith)
    choose y hy_mem hy_norm hy_far using hriesz
    obtain ⟨K, hKc, hKsub⟩ := hT.image_closedBall_subset_compact 1
    obtain ⟨lim, _, sub, hsub_mono, hsub_lim⟩ := hKc.tendsto_subseq fun n =>
      hKsub ⟨y n, by simp [hy_norm n], rfl⟩
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff'.mp hsub_lim.cauchySeq ((2 * (N : ℝ))⁻¹) (by positivity)
    have hlt : ‖T (y (sub (M + 1))) - T (y (sub M))‖ < (2 * (N : ℝ))⁻¹ := by
      simpa [dist_eq_norm] using hM (M + 1) (Nat.le_succ M)
    have hmn : sub M < sub (M + 1) := hsub_mono (Nat.lt_succ_self M)
    let b := sub (M + 1); let a := sub M
    let z : E := (μ (b + 1))⁻¹ • (T (y a) - (T (y b) - μ (b + 1) • y b))
    have hzV : z ∈ V b := (V b).smul_mem _ ((V b).sub_mem
      (hV_mono (by omega : a + 1 ≤ b) (hTV (a + 1) (y a) (hy_mem a)))
      (hV_inv b (y b) (hy_mem b)))
    have hid : T (y b) - T (y a) = μ (b + 1) • (y b - z) := by
      simp [z, smul_sub, smul_inv_smul₀ (hμ_ne (b + 1))]; abel
    have hge : (2 * (N : ℝ))⁻¹ ≤ ‖T (y b) - T (y a)‖ := by
      rw [hid, norm_smul]
      calc (2 * (N : ℝ))⁻¹ = (N : ℝ)⁻¹ * 2⁻¹ := by rw [mul_inv, mul_comm]
        _ ≤ ‖μ (b + 1)‖ * ‖y b - z‖ :=
            mul_le_mul (hμ_lb (b + 1)) (hy_far b z hzV) (by positivity) (norm_nonneg _)
    linarith
  have heq : {z : ℂ | ¬ IsUnit (1 + z • T)} =
      ⋃ N : ℕ, ({z : ℂ | ¬ IsUnit (1 + z • T)} ∩ closedBall 0 (N : ℝ)) := by
    ext z; simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    exact ⟨fun hz => let ⟨N, hN⟩ := exists_nat_ge ‖z‖; ⟨N, hz, hN⟩, fun ⟨_, hz, _⟩ => hz⟩
  rw [heq]; exact Set.countable_iUnion fun N => (hfin N).countable

private lemma isOpen_setOf_isUnit_clm {R : Type*} [NormedRing R] [CompleteSpace R] :
    IsOpen {x : R | IsUnit x} :=
  Metric.isOpen_iff.mpr fun x ⟨u, hu⟩ => by
    by_cases h0 : (‖(↑u⁻¹ : R)‖ : ℝ) = 0
    · refine ⟨1, zero_lt_one, fun y _ => ⟨u, ?_⟩⟩
      have hi : (↑u⁻¹ : R) = 0 := norm_eq_zero.mp h0
      have h1 : (0 : R) = 1 := by have := u.mul_inv; rwa [hi, mul_zero] at this
      have : Subsingleton R := subsingleton_of_zero_eq_one h1
      exact Subsingleton.elim _ _
    · have hp : 0 < ‖(↑u⁻¹ : R)‖⁻¹ := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      refine ⟨‖(↑u⁻¹ : R)‖⁻¹, hp, fun y hy => ?_⟩
      rw [mem_ball, dist_eq_norm, ← hu] at hy
      simpa [add_sub_cancel] using (Units.add u (y - u.1) hy).isUnit

private lemma analyticAt_inverse_one_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) {z₀ : ℂ} (hz₀ : IsUnit (1 + z₀ • T)) :
    AnalyticAt ℂ (fun z : ℂ => Ring.inverse (1 + z • T)) z₀ := by
  obtain ⟨u, hu⟩ := hz₀
  let A : E →L[ℂ] E := -(↑u⁻¹ * T)
  have hps : AnalyticAt ℂ (fun w : ℂ => Ring.inverse (1 - w • A)) 0 :=
    ⟨_, _, spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ A⟩
  let mulR : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (↑u⁻¹ : E →L[ℂ] E)
  have hsub_an : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ := analyticAt_id.sub analyticAt_const
  have hps' : AnalyticAt ℂ (fun z : ℂ => Ring.inverse (1 - (z - z₀) • A)) z₀ :=
    AnalyticAt.comp_of_eq hps hsub_an (sub_self z₀)
  have h1 : AnalyticAt ℂ (fun z : ℂ => mulR (Ring.inverse (1 - (z - z₀) • A))) z₀ :=
    (mulR.analyticAt _).comp hps'
  refine h1.congr ?_
  have hev : ∀ᶠ z : ℂ in 𝓝 z₀, IsUnit (1 - (z - z₀) • A) := by
    have hc : Continuous (fun z : ℂ => 1 - (z - z₀) • A) :=
      continuous_const.sub ((continuous_id.sub continuous_const).smul continuous_const)
    exact hc.continuousAt.preimage_mem_nhds (isOpen_setOf_isUnit_clm.mem_nhds (by simp))
  filter_upwards [hev] with z hz
  obtain ⟨v, hv⟩ := hz
  have hfac : 1 + z • T = (u * v : (E →L[ℂ] E)ˣ) := by
    calc (1 : E →L[ℂ] E) + z • T
        = (1 + z₀ • T) + (z - z₀) • T := by rw [sub_smul]; abel
      _ = u.1 + (z - z₀) • (u.1 * (↑u⁻¹ * T)) := by rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
      _ = u.1 * (1 - (z - z₀) • A) := by simp [A, mul_add, mul_smul_comm]
      _ = (u * v : (E →L[ℂ] E)ˣ) := by rw [← hv, Units.val_mul]
  have hinv_uv : ((u * v)⁻¹ : (E →L[ℂ] E)ˣ) = v⁻¹ * u⁻¹ := mul_inv_rev u v
  change (Ring.inverse (1 - (z - z₀) • A)) * (↑u⁻¹ : E →L[ℂ] E) = Ring.inverse (1 + z • T)
  rw [hfac, ← hv, Ring.inverse_unit, Ring.inverse_unit, hinv_uv, Units.val_mul]

private noncomputable def clmCompLp {μ : Measure Point} (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
    Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (L.comp_memLp' (Lp.memLp u)).toLp _
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp (u + v))),
          Lp.coeFn_add u v,
          Lp.coeFn_add ((L.comp_memLp' (Lp.memLp u)).toLp _)
            ((L.comp_memLp' (Lp.memLp v)).toLp _),
          MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp u)),
          MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp v))] with x h1 h2 h3 h4 h5
        exact h1.trans ((congrArg L h2).trans ((map_add L _ _).trans ((congrArg₂ (· + ·) h4.symm h5.symm).trans h3.symm)))
      map_smul' := fun (a : ℝ) u => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp (a • u))),
          Lp.coeFn_smul a u,
          Lp.coeFn_smul a ((L.comp_memLp' (Lp.memLp u)).toLp _),
          MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp u))] with x h1 h2 h3 h4
        exact h1.trans ((congrArg L h2).trans ((L.map_smul a _).trans ((congrArg (a • ·) h4.symm).trans h3.symm))) }
    1 fun u => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      refine (eLpNorm_congr_ae (MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp u)))).le.trans ?_
      exact eLpNorm_mono_ae (ae_of_all _ fun x => by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hL (u x))

private lemma clmCompLp_norm_le {μ : Measure Point} (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (u : Lp ℂ 2 μ) : ‖clmCompLp L hL u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
  refine (eLpNorm_congr_ae (MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp u)))).le.trans ?_
  exact
    (eLpNorm_mono_ae (ae_of_all _ fun x => by
      simpa only [Function.comp_apply, Real.norm_eq_abs] using hL (u x)))

private lemma clmCompLp_coeFn {μ : Measure Point} (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (u : Lp ℂ 2 μ) : clmCompLp L hL u =ᵐ[μ] fun x => L (u x) :=
  MemLp.coeFn_toLp (L.comp_memLp' (Lp.memLp u))

private noncomputable def ofRealCompLp {μ : Measure Point} : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun u => (Complex.ofRealCLM.comp_memLp' (Lp.memLp u)).toLp _
      map_add' := fun u v => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp (u + v))),
          Lp.coeFn_add u v,
          Lp.coeFn_add ((Complex.ofRealCLM.comp_memLp' (Lp.memLp u)).toLp _)
            ((Complex.ofRealCLM.comp_memLp' (Lp.memLp v)).toLp _),
          MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp u)),
          MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp v))] with x h1 h2 h3 h4 h5
        exact h1.trans ((congrArg Complex.ofRealCLM h2).trans ((map_add Complex.ofRealCLM _ _).trans
          ((congrArg₂ (· + ·) h4.symm h5.symm).trans h3.symm)))
      map_smul' := fun (a : ℝ) u => by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp (a • u))),
          Lp.coeFn_smul a u,
          Lp.coeFn_smul a ((Complex.ofRealCLM.comp_memLp' (Lp.memLp u)).toLp _),
          MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp u))] with x h1 h2 h3 h4
        exact h1.trans ((congrArg Complex.ofRealCLM h2).trans ((Complex.ofRealCLM.map_smul a _).trans
          ((congrArg (a • ·) h4.symm).trans h3.symm))) }
    1 fun u => by
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) ?_
      refine (eLpNorm_congr_ae (MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp u)))).le.trans ?_
      exact eLpNorm_mono_ae (ae_of_all _ fun x => by simp [Complex.ofRealCLM])

private lemma ofRealCompLp_coeFn {μ : Measure Point} (u : Lp ℝ 2 μ) :
    ofRealCompLp u =ᵐ[μ] fun x => ((u x : ℝ) : ℂ) :=
  MemLp.coeFn_toLp (Complex.ofRealCLM.comp_memLp' (Lp.memLp u))

private lemma units_apply_inv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : (F →L[ℂ] F)ˣ) (x : F) : u.1 ((↑u⁻¹ : F →L[ℂ] F) x) = x := by
  change (u.1 * (↑u⁻¹ : F →L[ℂ] F)) x = x; rw [Units.mul_inv]; rfl

private lemma units_inv_apply_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : (F →L[ℂ] F)ˣ) (x : F) : (↑u⁻¹ : F →L[ℂ] F) (u.1 x) = x := by
  change ((↑u⁻¹ : F →L[ℂ] F) * u.1) x = x; rw [Units.inv_mul]; rfl

set_option maxHeartbeats 600000 in
theorem main_proof :
    ∀ Ω : Set Point, IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      HasSmoothBoundary Ω → (0 : Point) ∈ Ω →
      ∀ lower lam upper : ℝ, lower < lam → lam < upper →
        IsDirichletEigenvalue Ω lower → IsDirichletEigenvalue Ω upper →
        (∀ t ∈ Set.Ioo lower upper, ¬ IsDirichletEigenvalue Ω t) →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ lam - lower ∧
          ∀ᵐ ε ∂volume.restrict (Set.Ico 0 ε₁),
            ∃ u : Point → ℝ, WeakDirichlet Ω (lam - ε) (fun x => ‖x‖⁻¹) u ∧
              u 0 ≠ 0 ∧ ∀ v : Point → ℝ,
                WeakDirichlet Ω (lam - ε) (fun x => ‖x‖⁻¹) v → v = u := by
  intro Ω hΩ _ hbdd hsmooth h0Ω lower lam upper hlow hup _ _ hnoeig
  let μΩ := volume.restrict Ω
  obtain ⟨C₀, hC₀, hN_props, hN_equi⟩ := newtonPot_props hΩ hbdd
  -- Green's function operator on real L²(Ω)
  have hHarm_ext : ∀ g : Point → ℝ, ContinuousOn g (closure Ω) →
      ∃ H : Point → ℝ, ContinuousOn H (closure Ω) ∧ WeakHarm Ω H ∧
        (∀ x ∈ frontier Ω, H x = g x) ∧
        ∀ M : ℝ, 0 ≤ M → (∀ x ∈ frontier Ω, |g x| ≤ M) → ∀ x ∈ closure Ω, |H x| ≤ M :=
    dirichlet_solve hΩ hbdd hsmooth
  let greenFn : ∀ (f : Point → ℝ), MemLp f 2 μΩ → Point → ℝ := fun f hf =>
    let N := newtonPot Ω f
    let H := Classical.choose (hHarm_ext N (hN_props f hf).1.continuousOn)
    fun x => if x ∈ closure Ω then N x - H x else 0
  have hgreen : ∀ (f : Point → ℝ) (hf : MemLp f 2 μΩ),
      Continuous (greenFn f hf) ∧ EqOn (greenFn f hf) 0 Ωᶜ ∧
      (∀ x, |greenFn f hf x| ≤ 2 * C₀ * ‖hf.toLp f‖) ∧
      (∀ φ : Point → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, greenFn f hf x * Laplacian.laplacian φ x = ∫ x in Ω, f x * φ x) := by
    intro f hf
    let N := newtonPot Ω f
    obtain ⟨hNc, hNbd, hNlap⟩ := hN_props f hf
    have hHspec := Classical.choose_spec (hHarm_ext N hNc.continuousOn)
    let H := Classical.choose (hHarm_ext N hNc.continuousOn)
    obtain ⟨hHc, hHharm, hHbdy, hHmax⟩ := hHspec
    have hzero_compl : ∀ x ∈ Ωᶜ, greenFn f hf x = 0 := fun x hx => by
      by_cases hxc : x ∈ closure Ω
      · have hxf : x ∈ frontier Ω := ⟨hxc, by rw [hΩ.interior_eq]; exact hx⟩
        have hg : greenFn f hf x = N x - H x := if_pos hxc
        have hb : H x = N x := hHbdy x hxf
        rw [hg, hb, sub_self]
      · change (if x ∈ closure Ω then N x - H x else 0) = 0; simp [hxc]
    have hcont : Continuous (greenFn f hf) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      by_cases hxΩ : x ∈ Ω
      · exact ((hNc.continuousOn.sub hHc).continuousAt
          (Filter.mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure)).congr
          (by filter_upwards [hΩ.mem_nhds hxΩ] with y hy
              exact (if_pos (subset_closure hy)).symm)
      · by_cases hxc : x ∈ closure Ω
        · rw [Metric.continuousAt_iff]; intro ε hε
          have h0x : greenFn f hf x = 0 := hzero_compl x hxΩ
          have hsub_c : ContinuousWithinAt (fun y => N y - H y) (closure Ω) x :=
            (hNc.continuousOn.sub hHc) x hxc
          have hsub0 : N x - H x = 0 := sub_eq_zero.mpr (hHbdy x ⟨hxc, by rwa [hΩ.interior_eq]⟩).symm
          obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp hsub_c ε hε
          refine ⟨δ, hδ, fun y hy => ?_⟩
          rw [h0x]
          by_cases hyc : y ∈ closure Ω
          · have := hd hyc hy; rw [hsub0] at this
            change dist (if y ∈ closure Ω then N y - H y else 0) 0 < ε; simpa [hyc] using this
          · change dist (if y ∈ closure Ω then N y - H y else 0) 0 < ε; simp [hyc, hε]
        · exact continuousAt_const.congr (by
            filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with y hy
            exact (hzero_compl y fun h => hy (subset_closure h)).symm)
    have hbd : ∀ x, |greenFn f hf x| ≤ 2 * C₀ * ‖hf.toLp f‖ := fun x => by
      by_cases hxc : x ∈ closure Ω
      · change |if x ∈ closure Ω then N x - H x else 0| ≤ _; simp only [if_pos hxc]
        have h1 := hNbd x hxc
        have h2 := hHmax (C₀ * ‖hf.toLp f‖) (by positivity)
          (fun y hy => hNbd y hy.1) x hxc
        linarith [abs_sub (N x) (H x)]
      · change |if x ∈ closure Ω then N x - H x else 0| ≤ _; simp only [if_neg hxc, abs_zero]
        positivity
    refine ⟨hcont, hzero_compl, hbd, fun φ hφ hsupp hsub => ?_⟩
    have heq : ∀ x ∈ Ω, greenFn f hf x = N x - H x := fun x hx => if_pos (subset_closure hx)
    have hiN : IntegrableOn (fun x => N x * Laplacian.laplacian φ x) Ω volume :=
      (integrable_mul_laplacian hΩ hNc.continuousOn hφ hsupp hsub).integrableOn
    have hiH : IntegrableOn (fun x => H x * Laplacian.laplacian φ x) Ω volume :=
      (integrable_mul_laplacian hΩ (hHc.mono subset_closure) hφ hsupp hsub).integrableOn
    rw [setIntegral_congr_fun hΩ.measurableSet (fun x hx => show greenFn f hf x * Laplacian.laplacian φ x = N x * Laplacian.laplacian φ x - H x * Laplacian.laplacian φ x by rw [heq x hx, sub_mul]),
      integral_sub hiN hiH, hNlap φ hφ hsupp hsub,
      setIntegral_laplacian_eq hΩ hsub H, hHharm φ hφ hsupp hsub, sub_zero]
  -- Linearity & a.e. invariance of greenFn (by uniqueness of Dirichlet problem)
  have hgreen_add : ∀ f₁ hf₁ f₂ hf₂,
      greenFn (f₁ + f₂) (hf₁.add hf₂) = greenFn f₁ hf₁ + greenFn f₂ hf₂ := by
    intro f₁ hf₁ f₂ hf₂
    let d := greenFn (f₁ + f₂) (hf₁.add hf₂) - (greenFn f₁ hf₁ + greenFn f₂ hf₂)
    have hdc : Continuous d := (hgreen (f₁ + f₂) (hf₁.add hf₂)).1.sub ((hgreen f₁ hf₁).1.add (hgreen f₂ hf₂).1)
    have hd0 : ∀ x ∈ Ωᶜ, d x = 0 := fun x hx => by
      simp [d, (hgreen _ _).2.1 hx]
    have hdh : WeakHarm Ω d := by
      intro φ hφ hsupp hsub
      rw [← setIntegral_laplacian_eq hΩ hsub]
      have h1 := (hgreen (f₁ + f₂) (hf₁.add hf₂)).2.2.2 φ hφ hsupp hsub
      have h2 := (hgreen f₁ hf₁).2.2.2 φ hφ hsupp hsub
      have h3 := (hgreen f₂ hf₂).2.2.2 φ hφ hsupp hsub
      have hi : ∀ g : Point → ℝ, Continuous g →
          IntegrableOn (fun x => g x * Laplacian.laplacian φ x) Ω volume := fun g hg =>
        (integrable_mul_laplacian hΩ hg.continuousOn hφ hsupp hsub).integrableOn
      have hif : ∀ (g : Point → ℝ), MemLp g 2 μΩ → IntegrableOn (fun x => g x * φ x) Ω volume :=
        fun g hg => by
          obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
          have : IsFiniteMeasure μΩ :=
            ⟨lt_of_le_of_lt (by rw [Measure.restrict_apply_univ]; exact measure_mono hR)
              measure_closedBall_lt_top⟩
          obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
          exact Integrable.mono' ((hg.integrable one_le_two).norm.mul_const (max M 0))
            (hg.1.mul hφ.continuous.aestronglyMeasurable)
            (ae_of_all _ fun x => by
              rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              by_cases hx : x ∈ tsupport φ
              · exact (hM x hx).trans (le_max_left _ _)
              · simp [image_eq_zero_of_notMem_tsupport hx])
      have h1' : ∫ x in Ω, greenFn (f₁ + f₂) (hf₁.add hf₂) x * Laplacian.laplacian φ x =
          (∫ x in Ω, f₁ x * φ x) + ∫ x in Ω, f₂ x * φ x := by
        rw [h1, ← integral_add (hif f₁ hf₁) (hif f₂ hf₂)]
        exact integral_congr_ae (ae_of_all _ fun x => by simp [Pi.add_apply, add_mul])
      have hd_eq : ∫ x in Ω, d x * Laplacian.laplacian φ x =
          (∫ x in Ω, greenFn (f₁ + f₂) (hf₁.add hf₂) x * Laplacian.laplacian φ x) -
            ((∫ x in Ω, greenFn f₁ hf₁ x * Laplacian.laplacian φ x) +
              ∫ x in Ω, greenFn f₂ hf₂ x * Laplacian.laplacian φ x) := by
        have hfg : IntegrableOn (fun x => greenFn f₁ hf₁ x * Laplacian.laplacian φ x +
            greenFn f₂ hf₂ x * Laplacian.laplacian φ x) Ω volume :=
          (hi _ (hgreen f₁ hf₁).1).add (hi _ (hgreen f₂ hf₂).1)
        calc ∫ x in Ω, d x * Laplacian.laplacian φ x
            = ∫ x in Ω, (greenFn (f₁ + f₂) (hf₁.add hf₂) x * Laplacian.laplacian φ x -
                (greenFn f₁ hf₁ x * Laplacian.laplacian φ x +
                  greenFn f₂ hf₂ x * Laplacian.laplacian φ x)) :=
              integral_congr_ae (ae_of_all _ fun x => by dsimp [d]; ring)
          _ = _ := by
              rw [integral_sub (hi _ (hgreen (f₁ + f₂) (hf₁.add hf₂)).1) hfg,
                integral_add (hi _ (hgreen f₁ hf₁).1) (hi _ (hgreen f₂ hf₂).1)]
      rw [hd_eq, h1', h2, h3]; ring
    have hall : ∀ x, d x = 0 := fun x => by
      by_cases hxc : x ∈ closure Ω
      · exact weakHarm_eq_zero hΩ hbdd hdc.continuousOn hdh
          (fun y hy => hd0 y (by have h2 := hy.2; rwa [hΩ.interior_eq] at h2)) x hxc
      · exact hd0 x fun h => hxc (subset_closure h)
    ext x; exact sub_eq_zero.mp (hall x)
  have hgreen_smul : ∀ (a : ℝ) f hf,
      greenFn (a • f) (hf.const_smul a) = a • greenFn f hf := by
    intro a f hf
    let d := greenFn (a • f) (hf.const_smul a) - a • greenFn f hf
    have hdc : Continuous d := (hgreen (a • f) (hf.const_smul a)).1.sub (continuous_const.smul (hgreen f hf).1)
    have hd0 : ∀ x ∈ Ωᶜ, d x = 0 := fun x hx => by simp [d, (hgreen _ _).2.1 hx]
    have hdh : WeakHarm Ω d := by
      intro φ hφ hsupp hsub
      rw [← setIntegral_laplacian_eq hΩ hsub]
      have h1 := (hgreen (a • f) (hf.const_smul a)).2.2.2 φ hφ hsupp hsub
      have h2 := (hgreen f hf).2.2.2 φ hφ hsupp hsub
      simp only [d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc] at h1 ⊢
      rw [integral_sub
          (integrable_mul_laplacian hΩ (hgreen (a • f) (hf.const_smul a)).1.continuousOn hφ hsupp hsub).integrableOn
          ((integrable_mul_laplacian hΩ (hgreen f hf).1.continuousOn hφ hsupp hsub).integrableOn.const_mul a),
        integral_const_mul, h1, integral_const_mul, h2, sub_self]
    ext x; refine sub_eq_zero.mp ?_
    by_cases hxc : x ∈ closure Ω
    · exact weakHarm_eq_zero hΩ hbdd hdc.continuousOn hdh
        (fun y hy => hd0 y (by have := hy.2; rwa [hΩ.interior_eq] at this)) x hxc
    · exact hd0 x fun h => hxc (subset_closure h)
  have hgreen_congr : ∀ f₁ hf₁ f₂ hf₂, f₁ =ᵐ[μΩ] f₂ → greenFn f₁ hf₁ = greenFn f₂ hf₂ := by
    intro f₁ hf₁ f₂ hf₂ hae
    have h0 : ‖(hf₁.sub hf₂).toLp (f₁ - f₂)‖ = 0 := by
      rw [norm_eq_zero, Lp.ext_iff]
      filter_upwards [MemLp.coeFn_toLp (hf₁.sub hf₂), Lp.coeFn_zero ℝ 2 μΩ, hae] with x a b c
      rw [a, b]; simp [c]
    have heq : greenFn (f₁ - f₂) (hf₁.sub hf₂) = greenFn f₁ hf₁ - greenFn f₂ hf₂ := by
      have h1 := hgreen_add f₁ hf₁ ((-1 : ℝ) • f₂) (hf₂.const_smul (-1 : ℝ))
      have h2 := hgreen_smul (-1 : ℝ) f₂ hf₂
      ext x
      have hfn : f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ := by ext y; simp [sub_eq_add_neg]
      have h1' : greenFn (f₁ - f₂) (hf₁.sub hf₂) = greenFn (f₁ + (-1 : ℝ) • f₂) (hf₁.add (hf₂.const_smul (-1 : ℝ))) := by
        generalize_proofs p1 p2; revert p1 p2; rw [hfn]; intros; rfl
      rw [congrFun h1' x, congrFun h1 x, Pi.add_apply, congrFun h2 x, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    ext x
    have hb := (hgreen (f₁ - f₂) (hf₁.sub hf₂)).2.2.1 x
    rw [h0, mul_zero, heq, Pi.sub_apply, abs_nonpos_iff, sub_eq_zero] at hb; exact hb
  -- Define greenLp on real and complex L²(Ω)
  obtain ⟨RΩ, hRΩ⟩ := hbdd.subset_closedBall (0 : Point)
  have hvol_fin : volume Ω < ⊤ := lt_of_le_of_lt (measure_mono hRΩ) measure_closedBall_lt_top
  have : IsFiniteMeasure μΩ := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let E := Lp ℂ 2 μΩ
  let greenR : Lp ℝ 2 μΩ → Point → ℝ := fun u => greenFn u (Lp.memLp u)
  have hgreenR_cont : ∀ u, Continuous (greenR u) := fun u => (hgreen u (Lp.memLp u)).1
  have hgreenR_zero : ∀ u, Set.EqOn (greenR u) 0 Ωᶜ := fun u => (hgreen u (Lp.memLp u)).2.1
  have hgreenR_add : ∀ u v, greenR (u + v) = greenR u + greenR v := fun u v =>
    (hgreen_congr ↑(u + v) (Lp.memLp (u + v)) (↑u + ↑v) ((Lp.memLp u).add (Lp.memLp v)) (Lp.coeFn_add u v)).trans
      (hgreen_add ↑u (Lp.memLp u) ↑v (Lp.memLp v))
  have hgreenR_smul : ∀ (a : ℝ) u, greenR (a • u) = a • greenR u := fun a u =>
    (hgreen_congr ↑(a • u) (Lp.memLp (a • u)) (a • ↑u) ((Lp.memLp u).const_smul a) (Lp.coeFn_smul a u)).trans
      (hgreen_smul a ↑u (Lp.memLp u))
  have hgreenR_bd : ∀ u x, |greenR u x| ≤ 2 * C₀ * ‖u‖ := fun u x => by
    have := (hgreen u (Lp.memLp u)).2.2.1 x
    rwa [Lp.toLp_coeFn] at this
  let reLp : E →L[ℝ] Lp ℝ 2 μΩ := clmCompLp Complex.reCLM Complex.abs_re_le_norm
  let imLp : E →L[ℝ] Lp ℝ 2 μΩ := clmCompLp Complex.imCLM Complex.abs_im_le_norm
  let greenC : E → Point → ℂ := fun u x =>
    ((greenR (reLp u) x : ℂ) + (greenR (imLp u) x : ℂ) * Complex.I)
  have hgreenC_cont : ∀ u, Continuous (greenC u) := fun u =>
    (Complex.continuous_ofReal.comp (hgreenR_cont (reLp u))).add
      ((Complex.continuous_ofReal.comp (hgreenR_cont (imLp u))).mul continuous_const)
  have hre_le : ∀ u : E, ‖reLp u‖ ≤ ‖u‖ := clmCompLp_norm_le Complex.reCLM Complex.abs_re_le_norm
  have him_le : ∀ u : E, ‖imLp u‖ ≤ ‖u‖ := clmCompLp_norm_le Complex.imCLM Complex.abs_im_le_norm
  have hreLp_ae : ∀ u : E, reLp u =ᵐ[μΩ] fun x => (u x).re :=
    clmCompLp_coeFn Complex.reCLM Complex.abs_re_le_norm
  have himLp_ae : ∀ u : E, imLp u =ᵐ[μΩ] fun x => (u x).im :=
    clmCompLp_coeFn Complex.imCLM Complex.abs_im_le_norm
  have hgreenC_bd : ∀ u x, ‖greenC u x‖ ≤ 4 * C₀ * ‖u‖ := fun u x => by
    have h1 := hre_le u
    have h2 := him_le u
    calc ‖greenC u x‖
        ≤ |greenR (reLp u) x| + |greenR (imLp u) x| := by
          refine (norm_add_le _ _).trans ?_
          simp [Complex.norm_real]
      _ ≤ 2 * C₀ * ‖reLp u‖ + 2 * C₀ * ‖imLp u‖ :=
          add_le_add (hgreenR_bd _ x) (hgreenR_bd _ x)
      _ ≤ 4 * C₀ * ‖u‖ := by nlinarith [hC₀]
  have hgreenC_memLp : ∀ u, MemLp (greenC u) 2 μΩ := fun u =>
    MemLp.of_bound (hgreenC_cont u).aestronglyMeasurable (4 * C₀ * ‖u‖)
      (ae_of_all _ fun x => hgreenC_bd u x)
  have hgreenC_add : ∀ u v, greenC (u + v) = greenC u + greenC v := fun u v => by
    ext x; simp [greenC, map_add, hgreenR_add]; ring
  have hgreenC_smul : ∀ (z : ℂ) u, greenC (z • u) = z • greenC u := fun z u => by
    have hre_ae : ∀ w : E, reLp w =ᵐ[μΩ] fun x => (w x).re := fun w =>
      hreLp_ae w
    have him_ae : ∀ w : E, imLp w =ᵐ[μΩ] fun x => (w x).im := fun w =>
      himLp_ae w
    have hre : reLp (z • u) = z.re • reLp u - z.im • imLp u := by
      rw [Lp.ext_iff]
      filter_upwards [hre_ae (z • u), Lp.coeFn_smul z u,
        Lp.coeFn_sub (z.re • reLp u) (z.im • imLp u),
        Lp.coeFn_smul z.re (reLp u), Lp.coeFn_smul z.im (imLp u),
        hre_ae u, him_ae u] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h3, Pi.sub_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, h2]
      simp [Complex.mul_re]
    have him : imLp (z • u) = z.re • imLp u + z.im • reLp u := by
      rw [Lp.ext_iff]
      filter_upwards [him_ae (z • u), Lp.coeFn_smul z u,
        Lp.coeFn_add (z.re • imLp u) (z.im • reLp u),
        Lp.coeFn_smul z.re (imLp u), Lp.coeFn_smul z.im (reLp u),
        him_ae u, hre_ae u] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7, h2]
      simp [Complex.mul_im]
    ext x
    have hsubR : ∀ a b, greenR (a - b) = greenR a - greenR b := fun a b => by
      rw [sub_eq_add_neg, show -b = (-1 : ℝ) • b by simp, hgreenR_add, hgreenR_smul]
      ext y; simp [sub_eq_add_neg]
    simp only [greenC, hre, him, hsubR, hgreenR_add, hgreenR_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring_nf; simp [Complex.I_sq]; ring
  let cVol : ℝ := (μΩ Set.univ).toReal ^ (1 / (2 : ℝ))
  let T : E →L[ℂ] E := LinearMap.mkContinuous
    { toFun := fun u => (hgreenC_memLp u).toLp (greenC u)
      map_add' := fun u v => by
        rw [Lp.ext_iff]; filter_upwards [MemLp.coeFn_toLp (hgreenC_memLp (u + v)),
          Lp.coeFn_add ((hgreenC_memLp u).toLp _) ((hgreenC_memLp v).toLp _),
          MemLp.coeFn_toLp (hgreenC_memLp u), MemLp.coeFn_toLp (hgreenC_memLp v)] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, hgreenC_add, Pi.add_apply]
      map_smul' := fun z u => by
        rw [Lp.ext_iff]; filter_upwards [MemLp.coeFn_toLp (hgreenC_memLp (z • u)),
          Lp.coeFn_smul z ((hgreenC_memLp u).toLp _),
          MemLp.coeFn_toLp (hgreenC_memLp u)] with x h1 h2 h3
        exact h1.trans ((congrFun (hgreenC_smul z u) x).trans
          ((congrArg (z • ·) h3.symm).trans h2.symm)) }
    (4 * C₀ * cVol) fun u => by
      have hle := eLpNorm_le_of_ae_bound (μ := μΩ) (p := 2)
        (C := 4 * C₀ * ‖u‖) (ae_of_all _ fun x => hgreenC_bd u x)
      change ‖(hgreenC_memLp u).toLp (greenC u)‖ ≤ _
      rw [Lp.norm_toLp]
      calc (eLpNorm (greenC u) 2 μΩ).toReal
          ≤ (μΩ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (4 * C₀ * ‖u‖)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
              (measure_ne_top _ _)) ENNReal.ofReal_ne_top) (by simpa using hle)
        _ = 4 * C₀ * cVol * ‖u‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
              ← ENNReal.toReal_rpow]; dsimp [cVol]; ring
  -- Compactness of T via Arzelà-Ascoli on closure Ω
  have hT_compact : IsCompactOperator T := by
    have hKΩ : CompactSpace ↥(closure Ω) := isCompact_iff_compactSpace.mp hbdd.isCompact_closure
    have hR_subseq : ∀ seq : ℕ → Lp ℝ 2 μΩ, (∀ n, ‖seq n‖ ≤ 1) →
        ∃ (w : C(↥(closure Ω), ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            ∀ x : ↥(closure Ω), |greenR (seq (φ k)) x.1 - w x| < ε := by
      intro seq hseq
      let bseq : ℕ → BoundedContinuousFunction ↥(closure Ω) ℝ := fun n =>
        BoundedContinuousFunction.mkOfCompact
          ⟨fun x => newtonPot Ω (seq n) x.1,
            ((hN_props _ (Lp.memLp (seq n))).1).comp continuous_subtype_val⟩
      let A : Set (BoundedContinuousFunction ↥(closure Ω) ℝ) := Set.range bseq
      have hA_bd : ∀ f ∈ A, ∀ x : ↥(closure Ω), f x ∈ Set.Icc (-C₀) C₀ := by
        rintro _ ⟨n, rfl⟩ x
        have hb := (hN_props _ (Lp.memLp (seq n))).2.1 x.1 x.2
        rw [Lp.toLp_coeFn] at hb
        exact abs_le.mp (hb.trans (mul_le_of_le_one_right hC₀.le (hseq n)))
      have hA_eq : Equicontinuous (fun (f : A) (x : ↥(closure Ω)) => f.1 x) := by
        intro x; rw [Metric.equicontinuousAt_iff]; intro ε hε
        obtain ⟨δ, hδ, hd⟩ := hN_equi (ε / 2) (half_pos hε)
        refine ⟨δ, hδ, fun y hy ⟨_, n, rfl⟩ => ?_⟩
        have hyd : dist x.1 y.1 < δ := by change dist y.1 x.1 < δ at hy; rwa [dist_comm]
        have hb := hd _ (Lp.memLp (seq n)) x.1 x.2 y.1 y.2 hyd
        rw [Lp.toLp_coeFn] at hb
        have hlt : |newtonPot Ω (seq n) x.1 - newtonPot Ω (seq n) y.1| < ε :=
          calc |newtonPot Ω (seq n) x.1 - newtonPot Ω (seq n) y.1|
            ≤ (ε / 2) * ‖seq n‖ := hb
          _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left (hseq n) (by positivity)
          _ < ε := by linarith
        have hbx : (bseq n : ↥(closure Ω) → ℝ) x = newtonPot Ω (seq n) x.1 := rfl
        have hby : (bseq n : ↥(closure Ω) → ℝ) y = newtonPot Ω (seq n) y.1 := rfl
        change dist ((bseq n : ↥(closure Ω) → ℝ) x) ((bseq n : ↥(closure Ω) → ℝ) y) < ε
        rwa [hbx, hby, Real.dist_eq]
      have hcomp := BoundedContinuousFunction.arzela_ascoli (Set.Icc (-C₀) C₀) isCompact_Icc A
        (fun f x hf => hA_bd f hf x) hA_eq
      obtain ⟨w₀, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n => subset_closure ⟨n, rfl⟩
      obtain ⟨Hw, hHwc, _, hHwb, _⟩ := hHarm_ext (fun x => if hx : x ∈ closure Ω then w₀ ⟨x, hx⟩ else 0)
        (fun x hx => Metric.continuousWithinAt_iff.mpr fun ε hε => by
          obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (w₀.continuous.continuousAt (x := ⟨x, hx⟩)) ε hε
          refine ⟨δ, hδ, fun y hy hyd => ?_⟩
          have hdy : dist (⟨y, hy⟩ : ↥(closure Ω)) ⟨x, hx⟩ < δ := hyd
          simpa only [dif_pos hx, dif_pos hy] using hd hdy)
      refine ⟨⟨fun x => w₀ x - Hw x.1,
        w₀.continuous.sub (continuousOn_iff_continuous_restrict.mp hHwc)⟩, φ, hφ, fun ε hε => ?_⟩
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim (ε / 3) (by positivity))] with k hk
      have hsupN : ∀ y : ↥(closure Ω), |newtonPot Ω (seq (φ k)) y.1 - w₀ y| ≤ ε / 3 := fun y => by
        have hd0 : dist (bseq (φ k) y) (w₀ y) ≤ dist (bseq (φ k)) w₀ :=
          BoundedContinuousFunction.dist_coe_le_dist y
        rw [Real.dist_eq] at hd0; exact hd0.trans hk.le
      let Hk := Classical.choose (hHarm_ext (newtonPot Ω (seq (φ k)))
        (hN_props _ (Lp.memLp (seq (φ k)))).1.continuousOn)
      have hHk := Classical.choose_spec (hHarm_ext (newtonPot Ω (seq (φ k)))
        (hN_props _ (Lp.memLp (seq (φ k)))).1.continuousOn)
      have hHdiff : ∀ y ∈ closure Ω, |Hk y - Hw y| ≤ ε / 3 := fun y hy => abs_le.mpr
        ⟨neg_le_sub_iff_le_add'.mp <| by
            have := weakSubharm_max_principle hΩ hbdd (hHwc.sub hHk.1)
              (fun ψ h1 h2 h3 _ => by
                have hdiff_i : ∫ x, (Hw x - Hk x) * Laplacian.laplacian ψ x = 0 := by
                  simp_rw [sub_mul]
                  rw [integral_sub
                      (integrable_mul_laplacian hΩ (hHwc.mono subset_closure) h1 h2 h3)
                      (integrable_mul_laplacian hΩ (hHk.1.mono subset_closure) h1 h2 h3),
                    ‹WeakHarm Ω Hw› ψ h1 h2 h3, hHk.2.1 ψ h1 h2 h3, sub_zero]
                exact hdiff_i.ge)
              (fun z hz => by
                change Hw z - Hk z ≤ ε / 3
                have h1z : Hw z = w₀ ⟨z, hz.1⟩ := (hHwb z hz).trans (dif_pos hz.1)
                have h2z : Hk z = newtonPot Ω (seq (φ k)) z := hHk.2.2.1 z hz
                rw [h1z, h2z]
                linarith [(abs_le.mp (hsupN ⟨z, hz.1⟩)).1]) y hy
            change Hw y - Hk y ≤ ε / 3 at this; linarith,
          by
            have := weakSubharm_max_principle hΩ hbdd (hHk.1.sub hHwc)
              (fun ψ h1 h2 h3 _ => by
                have hdiff_i : ∫ x, (Hk x - Hw x) * Laplacian.laplacian ψ x = 0 := by
                  simp_rw [sub_mul]
                  rw [integral_sub
                      (integrable_mul_laplacian hΩ (hHk.1.mono subset_closure) h1 h2 h3)
                      (integrable_mul_laplacian hΩ (hHwc.mono subset_closure) h1 h2 h3),
                    hHk.2.1 ψ h1 h2 h3, ‹WeakHarm Ω Hw› ψ h1 h2 h3, sub_zero]
                exact hdiff_i.ge)
              (fun z hz => by
                change Hk z - Hw z ≤ ε / 3
                have h1z : Hw z = w₀ ⟨z, hz.1⟩ := (hHwb z hz).trans (dif_pos hz.1)
                have h2z : Hk z = newtonPot Ω (seq (φ k)) z := hHk.2.2.1 z hz
                rw [h2z, h1z]
                exact (abs_le.mp (hsupN ⟨z, hz.1⟩)).2) y hy
            exact this⟩
      intro x
      have hgx : greenR (seq (φ k)) x.1 = newtonPot Ω (seq (φ k)) x.1 - Hk x.1 := if_pos x.2
      have hwx : (⟨fun x : ↥(closure Ω) => w₀ x - Hw x.1,
          w₀.continuous.sub (continuousOn_iff_continuous_restrict.mp hHwc)⟩ : C(↥(closure Ω), ℝ)) x =
          w₀ x - Hw x.1 := rfl
      rw [hgx, hwx, show (newtonPot Ω (seq (φ k)) x.1 - Hk x.1) - (w₀ x - Hw x.1) =
        (newtonPot Ω (seq (φ k)) x.1 - w₀ x) - (Hk x.1 - Hw x.1) by ring]
      linarith [abs_sub (newtonPot Ω (seq (φ k)) x.1 - w₀ x) (Hk x.1 - Hw x.1),
        hsupN x, hHdiff x.1 x.2]
    change IsCompactOperator (T.toLinearMap : E → E)
    rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap (r := 1) one_pos]
    refine IsSeqCompact.isCompact fun y hy => ?_
    have hcl : ∀ n, ∃ u : E, ‖u‖ ≤ 1 ∧ dist (T u) (y n) < ((n : ℝ) + 1)⁻¹ := fun n => by
      obtain ⟨z, ⟨u, hu, rfl⟩, hzy⟩ := Metric.mem_closure_iff.mp (hy n) ((n : ℝ) + 1)⁻¹ (by positivity)
      exact ⟨u, by simpa using hu, by rwa [dist_comm]⟩
    choose u hu hdist using hcl
    obtain ⟨w₁, φ₁, hφ₁, hlim₁⟩ := hR_subseq (fun n => reLp (u n))
      fun n => (hre_le (u n)).trans (hu n)
    obtain ⟨w₂, φ₂, hφ₂, hlim₂⟩ := hR_subseq (fun k => imLp (u (φ₁ k)))
      fun k => (him_le (u (φ₁ k))).trans (hu (φ₁ k))
    let wC : Point → ℂ := fun x =>
      if hx : x ∈ closure Ω then (w₁ ⟨x, hx⟩ : ℂ) + (w₂ ⟨x, hx⟩ : ℂ) * Complex.I else 0
    obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn w₁.continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn w₂.continuous.continuousOn
    have hwC_c : ContinuousOn wC (closure Ω) :=
      continuousOn_iff_continuous_restrict.mpr
        (((Complex.continuous_ofReal.comp w₁.continuous).add
          ((Complex.continuous_ofReal.comp w₂.continuous).mul continuous_const)).congr
          fun x => by show ((w₁ x : ℂ) + (w₂ x : ℂ) * Complex.I) = wC x.1; simp only [wC, dif_pos x.2])
    have hwC_lp : MemLp wC 2 μΩ :=
      MemLp.of_bound ((hwC_c.mono subset_closure).aestronglyMeasurable hΩ.measurableSet)
      (max M₁ 0 + max M₂ 0)
      (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx => by
        simp only [wC, dif_pos (subset_closure hx)]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
        exact add_le_add ((hM₁ ⟨x, subset_closure hx⟩ trivial).trans (le_max_left _ _))
          ((hM₂ ⟨x, subset_closure hx⟩ trivial).trans (le_max_left _ _)))
    let wLp : E := hwC_lp.toLp wC
    have hTlim : Tendsto (fun k => T (u (φ₁ (φ₂ k)))) atTop (𝓝 wLp) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let δ := ε / (2 * (cVol + 1))
      have hδ : 0 < δ := by positivity
      have hev1 : ∀ᶠ k in atTop, ∀ x : ↥(closure Ω),
          |greenR (reLp (u (φ₁ (φ₂ k)))) x.1 - w₁ x| < δ := hφ₂.tendsto_atTop.eventually (hlim₁ δ hδ)
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [hev1, hlim₂ δ hδ] with k hk1 hk2
      rw [dist_eq_norm]
      have hae : ∀ᵐ x ∂μΩ, ‖(T (u (φ₁ (φ₂ k)))) x - wLp x‖ ≤ 2 * δ := by
        filter_upwards [MemLp.coeFn_toLp (hgreenC_memLp (u (φ₁ (φ₂ k)))),
          MemLp.coeFn_toLp hwC_lp, ae_restrict_mem hΩ.measurableSet] with x hx1 hx2 hxΩ
        change ‖((hgreenC_memLp _).toLp _) x - _‖ ≤ _
        rw [hx1, hx2]; simp only [greenC, wC, dif_pos (subset_closure hxΩ)]
        rw [show ((greenR (reLp _) x : ℂ) + (greenR (imLp _) x : ℂ) * Complex.I) -
            ((w₁ ⟨x, subset_closure hxΩ⟩ : ℂ) + (w₂ ⟨x, subset_closure hxΩ⟩ : ℂ) * Complex.I) =
            ((greenR (reLp _) x - w₁ ⟨x, subset_closure hxΩ⟩ : ℝ) : ℂ) +
              ((greenR (imLp _) x - w₂ ⟨x, subset_closure hxΩ⟩ : ℝ) : ℂ) * Complex.I by push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        linarith [hk1 ⟨x, subset_closure hxΩ⟩, hk2 ⟨x, subset_closure hxΩ⟩]
      have hae_sub : ∀ᵐ x ∂μΩ, ‖(T (u (φ₁ (φ₂ k))) - wLp) x‖ ≤ 2 * δ := by
        filter_upwards [Lp.coeFn_sub (T (u (φ₁ (φ₂ k)))) wLp, hae] with x h1 h2
        rw [h1, Pi.sub_apply]; exact h2
      have hle := eLpNorm_le_of_ae_bound (μ := μΩ) (p := 2) hae_sub
      rw [Lp.norm_def]
      calc (eLpNorm (⇑(T (u (φ₁ (φ₂ k))) - wLp)) 2 μΩ).toReal
          ≤ (μΩ Set.univ ^ (2 : ℝ)⁻¹ * ENNReal.ofReal (2 * δ)).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
              ENNReal.ofReal_ne_top) (by simpa using hle)
        _ = cVol * (2 * δ) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow]
            dsimp [cVol]; ring
        _ < (cVol + 1) * (2 * δ) := mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε := by
            have hc1 : 2 * (cVol + 1) ≠ 0 := by dsimp [cVol]; positivity
            dsimp only [δ]
            calc (cVol + 1) * (2 * (ε / (2 * (cVol + 1))))
                = ε * ((2 * (cVol + 1)) / (2 * (cVol + 1))) := by ring
              _ = ε := by rw [div_self hc1, mul_one]
    have hylim : Tendsto (fun k => y (φ₁ (φ₂ k))) atTop (𝓝 wLp) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have hinv : Tendsto (fun k : ℕ => (((φ₁ (φ₂ k) : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
          (hφ₁.comp hφ₂).tendsto_atTop
      refine Filter.eventually_atTop.mp ?_
      filter_upwards [Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hTlim (ε / 2) (half_pos hε)),
        (tendsto_order.mp hinv).2 (ε / 2) (half_pos hε)] with k hk1 hk2
      calc dist (y (φ₁ (φ₂ k))) wLp
          ≤ dist (y (φ₁ (φ₂ k))) (T (u (φ₁ (φ₂ k)))) + dist (T (u (φ₁ (φ₂ k)))) wLp := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (by rw [dist_comm]; exact (hdist _).trans hk2) hk1
        _ = ε := add_halves ε
    exact ⟨wLp, isClosed_closure.mem_of_tendsto hylim (Eventually.of_forall fun k => hy _),
      φ₁ ∘ φ₂, hφ₁.comp hφ₂, hylim⟩
  -- Real t with ¬ IsUnit (1 + t • T) is a Dirichlet eigenvalue
  have hreal_unit : ∀ t : ℝ, ¬ IsDirichletEigenvalue Ω t → IsUnit (1 + (t : ℂ) • T) := by
    intro t hnot; by_contra hnu
    have ht0 : t ≠ 0 := fun h => hnu (by simp [h])
    let μ : ℂ := -((t : ℂ)⁻¹)
    have hμ0 : μ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr ht0))
    have hspec : μ ∈ spectrum ℂ T := fun hres => hnu (by
      have heq : 1 + (t : ℂ) • T = (-(t : ℂ)) • (algebraMap ℂ (E →L[ℂ] E) μ - T) := by
        simp [μ, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
          Complex.ofReal_ne_zero.mpr ht0]
      rw [heq]
      obtain ⟨u0, hu0⟩ := hres
      exact ⟨⟨(-(t : ℂ)) • u0.1, (-(t : ℂ))⁻¹ • u0⁻¹.1,
        by rw [smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht0)), one_smul, u0.mul_inv],
        by rw [smul_mul_smul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht0)), one_smul, u0.inv_mul]⟩, by dsimp; rw [hu0]⟩)
    have heig := (IsCompactOperator.hasEigenvalue_iff_mem_spectrum hT_compact hμ0).mpr hspec
    obtain ⟨v, hv_eig, hv_ne⟩ : ∃ v : E, T v = μ • v ∧ v ≠ 0 := by
      by_contra hall; push Not at hall
      exact (Module.End.hasEigenvalue_iff.mp heig) ((Submodule.eq_bot_iff _).mpr fun v hv =>
        by by_contra hne; exact hne (hall v (Module.End.mem_eigenspace_iff.mp hv)))
    have htv : v = (-t : ℝ) • T v := by
      have hsm : (-t : ℝ) • (μ • v) = ((-(t : ℂ)) * μ) • v := by
        calc (-t : ℝ) • (μ • v) = ((-t : ℝ) : ℂ) • (μ • v) := rfl
          _ = ((-(t : ℂ)) * μ) • v := by rw [Complex.ofReal_neg, smul_smul]
      have hprod : (-(t : ℂ)) * μ = 1 := by
        dsimp [μ]; rw [neg_mul_neg]; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht0)
      rw [hv_eig, hsm, hprod, one_smul]
    have hex_w : ∃ w : Lp ℝ 2 μΩ, w ≠ 0 ∧ ∀ᵐ x ∂μΩ, w x = -t * greenR w x := by
      have hre_eq : ∀ᵐ x ∂μΩ, (reLp v) x = -t * greenR (reLp v) x := by
        have h1 : reLp v = (-t) • reLp (T v) := by
          exact (congrArg reLp htv).trans (reLp.map_smul (-t) (T v))
        filter_upwards [(show (reLp v : Point → ℝ) =ᵐ[μΩ] ↑((-t) • reLp (T v)) by rw [h1]),
          Lp.coeFn_smul (-t) (reLp (T v)),
          hreLp_ae (T v), MemLp.coeFn_toLp (hgreenC_memLp v)] with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
        have hx4' : (T v : Point → ℂ) x = greenC v x := hx4
        rw [hx4']; simp [greenC]
      have him_eq : ∀ᵐ x ∂μΩ, (imLp v) x = -t * greenR (imLp v) x := by
        have h1 : imLp v = (-t) • imLp (T v) := by
          exact (congrArg imLp htv).trans (imLp.map_smul (-t) (T v))
        filter_upwards [(show (imLp v : Point → ℝ) =ᵐ[μΩ] ↑((-t) • imLp (T v)) by rw [h1]),
          Lp.coeFn_smul (-t) (imLp (T v)),
          himLp_ae (T v), MemLp.coeFn_toLp (hgreenC_memLp v)] with x hx1 hx2 hx3 hx4
        rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3]
        have hx4' : (T v : Point → ℂ) x = greenC v x := hx4
        rw [hx4']; simp [greenC]
      by_cases hre0 : reLp v ≠ 0
      · exact ⟨reLp v, hre0, hre_eq⟩
      · refine ⟨imLp v, fun him0 => hv_ne ?_, him_eq⟩
        push Not at hre0
        rw [Lp.ext_iff]
        filter_upwards [(show reLp v =ᵐ[μΩ] (0 : Lp ℝ 2 μΩ) by rw [hre0]),
          (show imLp v =ᵐ[μΩ] (0 : Lp ℝ 2 μΩ) by rw [him0]),
          Lp.coeFn_zero ℝ 2 μΩ, Lp.coeFn_zero ℂ 2 μΩ,
          hreLp_ae v,
          himLp_ae v] with x a b c d e f
        have hr : (v x).re = 0 := by
          have : (reLp v) x = 0 := a.trans c; rwa [show (reLp v) x = (v x).re from e] at this
        have hi : (v x).im = 0 := by
          have : (imLp v) x = 0 := b.trans c; rwa [show (imLp v) x = (v x).im from f] at this
        rw [d]; exact Complex.ext hr hi
    obtain ⟨w, hw_ne, hw_ae⟩ := hex_w
    let ueig : Point → ℝ := fun x => -t * greenR w x
    refine hnot ⟨ueig, fun h0 => hw_ne ?_,
      continuous_const.mul (hgreenR_cont w),
      fun x hx => by simp [ueig, hgreenR_zero w hx],
      fun φ hφ hsupp hsub => ?_⟩
    · rw [Lp.ext_iff]; filter_upwards [hw_ae, Lp.coeFn_zero ℝ 2 μΩ] with x hx hz
      rw [hx, hz]; exact congrFun h0 x
    · simp_rw [mul_add, ueig, mul_assoc]
      have hi1 : IntegrableOn (fun x => -t * (greenR w x * Laplacian.laplacian φ x)) Ω volume :=
        ((integrable_mul_laplacian hΩ (hgreenR_cont w).continuousOn hφ hsupp hsub).integrableOn (s := Ω)).const_mul (-t)
      have hi2 : IntegrableOn (fun x => -t * (greenR w x * (t * φ x))) Ω volume :=
        ((continuous_const.mul ((hgreenR_cont w).mul (continuous_const.mul hφ.continuous))).integrable_of_hasCompactSupport hsupp.mul_left.mul_left.mul_left).integrableOn
      rw [integral_add hi1 hi2, integral_const_mul, (hgreen w (Lp.memLp w)).2.2.2 φ hφ hsupp hsub]
      have heq2 : ∫ x in Ω, -t * (greenR w x * (t * φ x)) = t * ∫ x in Ω, w x * φ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [hw_ae] with x hx; rw [hx]; ring
      rw [heq2]; simp
  -- Holomorphic evaluation function F(z) = u_z(0) on U = {z | IsUnit (1 + z • T)}
  let f₀ : Point → ℝ := fun x => ‖x‖⁻¹
  have hf₀ : MemLp f₀ 2 μΩ := by
    simpa [f₀, zero_sub, norm_neg] using memLp_inv_norm_two 0 hbdd
  let f₀R : Lp ℝ 2 μΩ := hf₀.toLp f₀
  have hf₀C : MemLp (fun x : Point => (f₀ x : ℂ)) 2 μΩ := Complex.ofRealCLM.comp_memLp' hf₀
  let f₀E : E := hf₀C.toLp (fun x => (f₀ x : ℂ))
  let eval0 : E →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun u => greenC u 0
      map_add' := fun u v => by rw [hgreenC_add]; rfl
      map_smul' := fun z u => by rw [hgreenC_smul]; rfl }
    (4 * C₀) fun u => hgreenC_bd u 0
  let Uset : Set ℂ := {z : ℂ | IsUnit (1 + z • T)}
  have hU_open : IsOpen Uset := isOpen_setOf_isUnit_clm.preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have hU_conn : IsPreconnected Uset := by
    have hcnt : Usetᶜ.Countable := (compact_spectrum_countable T hT_compact).mono fun _ h => h
    have hrk : (1 : Cardinal) < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Module.finrank_eq_card_basis Complex.basisOneI]; norm_num
    have hconn : IsConnected (Usetᶜ)ᶜ := Set.Countable.isConnected_compl_of_one_lt_rank hrk hcnt
    rw [compl_compl] at hconn
    exact hconn.isPreconnected
  let F : ℂ → ℂ := fun z =>
    (greenFn f₀ hf₀ 0 : ℂ) - z * eval0 (Ring.inverse (1 + z • T) (T f₀E))
  have hF_an : AnalyticOnNhd ℂ F Uset := fun z hz => by
    have hinv := analyticAt_inverse_one_add_smul T hz
    let evv : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E (T f₀E)
    exact analyticAt_const.sub (analyticAt_id.mul ((eval0.analyticAt _).comp ((evv.analyticAt _).comp hinv)))
  -- F(0) = greenFn f₀ hf₀ 0 < 0
  have h0U : (0 : ℂ) ∈ Uset := by simp [Uset]
  have hF0_ne : F 0 ≠ 0 := by
    simp only [F, zero_mul, sub_zero, ne_eq, Complex.ofReal_eq_zero]
    let g₀ := greenFn f₀ hf₀
    obtain ⟨hg₀c, hg₀0, _, hg₀lap⟩ := hgreen f₀ hf₀
    have hg₀_nonpos : ∀ x ∈ closure Ω, g₀ x ≤ 0 :=
      weakSubharm_max_principle hΩ hbdd hg₀c.continuousOn
        (fun φ hφ hsupp hsub hnn => by
          rw [← setIntegral_laplacian_eq hΩ hsub, hg₀lap φ hφ hsupp hsub]
          exact setIntegral_nonneg hΩ.measurableSet fun x _ => mul_nonneg (by positivity) (hnn x))
        fun x hx => (hg₀0 (by have := hx.2; rwa [hΩ.interior_eq] at this)).le
    obtain ⟨r₀, hr₀, hbr₀⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
    let r := r₀ / 2
    have hr : 0 < r := half_pos hr₀
    have hcbr : closedBall (0 : Point) r ⊆ Ω := (closedBall_subset_ball (half_lt_self hr₀)).trans hbr₀
    let hcmp : Point → ℝ := fun x => g₀ x - (2⁻¹ : ℝ) * (‖x‖ - r)
    have hhcmp : WeakHarm (ball 0 r) hcmp := by
      intro φ hφ hsupp hsub
      have hsubΩ : tsupport φ ⊆ Ω := hsub.trans (ball_subset_closedBall.trans hcbr)
      have hc_zero : ∫ x, ((2⁻¹ : ℝ) * r) * Laplacian.laplacian φ x = 0 := by
        rw [ibp_laplacian contDiff_const (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hsupp]
        simp [laplacian_const ((2⁻¹ : ℝ) * r)]
      have hg_eq : ∫ x, g₀ x * Laplacian.laplacian φ x = ∫ x, ‖x‖⁻¹ * φ x := by
        rw [← setIntegral_laplacian_eq hΩ hsubΩ, hg₀lap φ hφ hsupp hsubΩ, ← integral_indicator hΩ.measurableSet]
        congr 1; ext x
        by_cases hx : x ∈ Ω
        · simp [hx, f₀]
        · simp [hx, image_eq_zero_of_notMem_tsupport fun hm => hx (hsubΩ hm)]
      have heq_fn : (fun x => hcmp x * Laplacian.laplacian φ x) =
          fun x => (g₀ x * Laplacian.laplacian φ x - ((2⁻¹ : ℝ) * ‖x‖) * Laplacian.laplacian φ x) +
            ((2⁻¹ : ℝ) * r) * Laplacian.laplacian φ x := by ext x; dsimp [hcmp]; ring
      have hdφ := continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))
      have hsd := hasCompactSupport_laplacian hsupp
      have hig : Integrable (fun x => g₀ x * Laplacian.laplacian φ x) volume :=
        (hg₀c.mul hdφ).integrable_of_hasCompactSupport hsd.mul_left
      have hin : Integrable (fun x => ((2⁻¹ : ℝ) * ‖x‖) * Laplacian.laplacian φ x) volume :=
        ((continuous_const.mul continuous_norm).mul hdφ).integrable_of_hasCompactSupport hsd.mul_left
      have hic : Integrable (fun x => ((2⁻¹ : ℝ) * r) * Laplacian.laplacian φ x) volume :=
        (continuous_const.mul hdφ).integrable_of_hasCompactSupport hsd.mul_left
      have hadd1 : ∫ x, (g₀ x * Laplacian.laplacian φ x - (2⁻¹ : ℝ) * ‖x‖ * Laplacian.laplacian φ x +
          (2⁻¹ : ℝ) * r * Laplacian.laplacian φ x) =
          (∫ x, (g₀ x * Laplacian.laplacian φ x - (2⁻¹ : ℝ) * ‖x‖ * Laplacian.laplacian φ x)) +
            ∫ x, (2⁻¹ : ℝ) * r * Laplacian.laplacian φ x :=
        integral_add (hig.sub hin) hic
      rw [heq_fn, hadd1, integral_sub hig hin,
        hg_eq, half_norm_laplacian hφ hsupp, hc_zero, sub_self, add_zero]
    have hle0 := weakSubharm_max_principle isOpen_ball isBounded_ball
      (hg₀c.sub (continuous_const.mul (continuous_norm.sub continuous_const))).continuousOn
      (fun φ a b c _ => (hhcmp φ a b c).ge)
      (fun x hx => by
        rw [frontier_ball 0 hr.ne', mem_sphere_zero_iff_norm] at hx
        change g₀ x - 2⁻¹ * (‖x‖ - r) ≤ 0; rw [hx, sub_self, mul_zero, sub_zero]
        exact hg₀_nonpos x (subset_closure (hcbr (by simp [hx]))))
      0 (subset_closure (mem_ball_self hr))
    change g₀ 0 - 2⁻¹ * (‖(0 : Point)‖ - r) ≤ 0 at hle0
    rw [norm_zero, zero_sub] at hle0; linarith
  -- Analyticity at z = lam ∈ Ioo lower upper ⊆ Uset
  have hlamU : (lam : ℂ) ∈ Uset := hreal_unit lam (hnoeig lam ⟨hlow, hup⟩)
  have hne_ev : ∀ᶠ z : ℂ in 𝓝[≠] (lam : ℂ), F z ≠ 0 :=
    (hF_an lam hlamU).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero =>
      hF0_ne (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hlamU hzero h0U)
  obtain ⟨δ, hδ, hFne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne_ev)
  let ε₁ : ℝ := min (lam - lower) (δ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (sub_pos.mpr hlow) (half_pos hδ)
  -- For every t ∈ Ioo lower upper, construct unique WeakDirichlet solution u_t with (u_t 0 : ℂ) = F t
  have hsolve : ∀ t ∈ Set.Ioo lower upper,
      ∃ u : Point → ℝ, WeakDirichlet Ω t f₀ u ∧ (u 0 : ℂ) = F t ∧
        ∀ v : Point → ℝ, WeakDirichlet Ω t f₀ v → v = u := by
    intro t ht
    have htU : (t : ℂ) ∈ Uset := hreal_unit t (hnoeig t ht)
    obtain ⟨unit_t, hunit_t⟩ := htU
    let wE : E := (↑unit_t⁻¹ : E →L[ℂ] E) (T f₀E)
    have hwE_eq : wE + (t : ℂ) • T wE = T f₀E := by
      have h1u : (1 + (t : ℂ) • T) wE = T f₀E := by
        have h2u : unit_t.1 wE = T f₀E := units_apply_inv_apply unit_t (T f₀E)
        rwa [hunit_t] at h2u
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply] using h1u
    let wR : Lp ℝ 2 μΩ := reLp wE
    have hre_f₀E : reLp f₀E = f₀R := by
      rw [Lp.ext_iff]
      filter_upwards [hreLp_ae f₀E,
        MemLp.coeFn_toLp hf₀C, MemLp.coeFn_toLp hf₀] with x h1 h2 h3
      rw [h1, h3]
      change (((hf₀C.toLp _) x)).re = _; rw [h2]; simp
    have him_f₀E : imLp f₀E = 0 := by
      rw [Lp.ext_iff]
      filter_upwards [himLp_ae f₀E,
        MemLp.coeFn_toLp hf₀C, Lp.coeFn_zero ℝ 2 μΩ] with x h1 h2 h3
      rw [h1, h3]
      change (((hf₀C.toLp _) x)).im = _; rw [h2]; simp
    have him_wE : imLp wE = 0 := by
      have h0 : (1 + (t : ℂ) • T) (ofRealCompLp (imLp wE)) = 0 := by
        let iw := imLp wE
        let iwE : E := ofRealCompLp iw
        have hre_iw : reLp iwE = iw := by
          rw [Lp.ext_iff]
          filter_upwards [hreLp_ae iwE,
            ofRealCompLp_coeFn iw] with x h1 h2
          rw [h1]
          rw [h2]; simp
        have him_iw : imLp iwE = 0 := by
          rw [Lp.ext_iff]
          filter_upwards [himLp_ae iwE,
            ofRealCompLp_coeFn iw,
            Lp.coeFn_zero ℝ 2 μΩ] with x h1 h2 h3
          rw [h1, h3]
          rw [h2]; simp
        have him_eq : imLp wE + t • imLp (T wE) = imLp (T f₀E) := by
          have := congrArg imLp hwE_eq
          rw [map_add, show ((t : ℂ) • T wE) = t • T wE from rfl, map_smul] at this
          exact this
        have him_Tf : imLp (T f₀E) = 0 := by
          rw [Lp.ext_iff]
          filter_upwards [himLp_ae (T f₀E),
            MemLp.coeFn_toLp (hgreenC_memLp f₀E), Lp.coeFn_zero ℝ 2 μΩ] with x h1 h2 h3
          rw [h1, h3]
          change ((hgreenC_memLp f₀E).toLp _ x).im = _; rw [h2]
          simp [greenC, him_f₀E, show greenR 0 x = 0 by
            simpa using congrFun (hgreenR_smul 0 (0 : Lp ℝ 2 μΩ)) x]
        rw [him_Tf] at him_eq
        rw [Lp.ext_iff]
        filter_upwards [Lp.coeFn_add iwE ((t : ℂ) • T iwE), Lp.coeFn_smul (t : ℂ) (T iwE),
          ofRealCompLp_coeFn iw,
          MemLp.coeFn_toLp (hgreenC_memLp iwE), Lp.coeFn_zero ℂ 2 μΩ,
          (show iw + t • imLp (T wE) =ᵐ[μΩ] (0 : Lp ℝ 2 μΩ) by rw [him_eq]),
          Lp.coeFn_add iw (t • imLp (T wE)), Lp.coeFn_smul t (imLp (T wE)),
          himLp_ae (T wE),
          MemLp.coeFn_toLp (hgreenC_memLp wE), Lp.coeFn_zero ℝ 2 μΩ]
          with x a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6
        change (iwE + (t : ℂ) • T iwE) x = _
        rw [a1, Pi.add_apply, a2, Pi.smul_apply, smul_eq_mul, a5]
        rw [a3]; change _ + (t : ℂ) * ((hgreenC_memLp iwE).toLp _ x) = 0
        rw [a4]; simp only [greenC, hre_iw, him_iw, show greenR 0 x = 0 by
          simpa using congrFun (hgreenR_smul 0 (0 : Lp ℝ 2 μΩ)) x, Complex.ofReal_zero, zero_mul, add_zero]
        have hreal : iw x + t * greenR iw x = 0 := by
          have := b1.trans b6
          rw [b2, Pi.add_apply, b3, Pi.smul_apply, smul_eq_mul] at this
          have h4' : (imLp (T wE)) x = greenR iw x := by
            rw [b4]; change ((hgreenC_memLp wE).toLp _ x).im = _; rw [b5]; simp [greenC, iw]
          rwa [h4'] at this
        exact_mod_cast hreal
      have hzero_iwE : ofRealCompLp (imLp wE) = 0 := by
        rw [← hunit_t] at h0
        have h0' : (↑unit_t⁻¹ : E →L[ℂ] E) (unit_t.1 (ofRealCompLp (imLp wE))) =
            (↑unit_t⁻¹ : E →L[ℂ] E) 0 := congrArg _ h0
        rw [map_zero, units_inv_apply_apply] at h0'
        exact h0'
      rw [Lp.ext_iff]
      filter_upwards [(show ofRealCompLp (imLp wE) =ᵐ[μΩ] (0 : E) by rw [hzero_iwE]),
        ofRealCompLp_coeFn (imLp wE),
        Lp.coeFn_zero ℂ 2 μΩ, Lp.coeFn_zero ℝ 2 μΩ] with x h1 h2 h3 h4
      have := (h2.symm.trans h1).trans h3; rw [h4]; exact Complex.ofReal_eq_zero.mp this
    have hwR_ae : ∀ᵐ x ∂μΩ, wR x = greenR (f₀R - t • wR) x := by
      have hre_eq : wR + t • reLp (T wE) = reLp (T f₀E) := by
        have := congrArg reLp hwE_eq
        rw [map_add, show ((t : ℂ) • T wE) = t • T wE from rfl, map_smul] at this
        exact this
      have h1 : wR = reLp (T f₀E) - t • reLp (T wE) := eq_sub_of_add_eq hre_eq
      have hsub : greenR (f₀R - t • wR) = greenR f₀R - t • greenR wR := by
        rw [sub_eq_add_neg, show -(t • wR) = (-t) • wR by simp, hgreenR_add, hgreenR_smul]
        ext y; simp [sub_eq_add_neg]
      filter_upwards [(show (wR : Point → ℝ) =ᵐ[μΩ] ↑(reLp (T f₀E) - t • reLp (T wE)) by rw [h1]),
        Lp.coeFn_sub (reLp (T f₀E)) (t • reLp (T wE)), Lp.coeFn_smul t (reLp (T wE)),
        hreLp_ae (T f₀E),
        MemLp.coeFn_toLp (hgreenC_memLp f₀E),
        hreLp_ae (T wE),
        MemLp.coeFn_toLp (hgreenC_memLp wE)] with x a1 a2 a3 a4 a5 a6 a7
      rw [a1, a2, Pi.sub_apply, a3, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hf' : (reLp (T f₀E)) x = greenR f₀R x := by
        rw [a4]
        change ((hgreenC_memLp f₀E).toLp _ x).re = _; rw [a5]; simp [greenC, hre_f₀E]
      have hw' : (reLp (T wE)) x = greenR wR x := by
        rw [a6]
        change ((hgreenC_memLp wE).toLp _ x).re = _; rw [a7]; simp [greenC, wR]
      rw [hf', hw']
    let ut : Point → ℝ := greenR (f₀R - t • wR)
    have hut_wd : WeakDirichlet Ω t f₀ ut := by
      refine ⟨hgreenR_cont (f₀R - t • wR), hgreenR_zero (f₀R - t • wR), fun φ hφ hsupp hsub => ?_⟩
      simp_rw [mul_add]
      have hi1 : IntegrableOn (fun x => ut x * Laplacian.laplacian φ x) Ω volume :=
        (integrable_mul_laplacian hΩ (hgreenR_cont (f₀R - t • wR)).continuousOn hφ hsupp hsub).integrableOn (s := Ω)
      have hi2 : IntegrableOn (fun x => ut x * (t * φ x)) Ω volume :=
        (((hgreenR_cont (f₀R - t • wR)).mul (continuous_const.mul hφ.continuous)).integrable_of_hasCompactSupport hsupp.mul_left.mul_left).integrableOn
      obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
      have hif : ∀ g : Point → ℝ, MemLp g 2 μΩ → IntegrableOn (fun x => g x * φ x) Ω volume :=
        fun g hg => Integrable.mono' ((hg.integrable one_le_two).norm.mul_const (max M 0))
          (hg.1.mul hφ.continuous.aestronglyMeasurable)
          (ae_of_all _ fun x => by
            rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            by_cases hx : x ∈ tsupport φ
            · exact (hM x hx).trans (le_max_left _ _)
            · simp [image_eq_zero_of_notMem_tsupport hx])
      rw [integral_add hi1 hi2, (hgreen _ (Lp.memLp (f₀R - t • wR))).2.2.2 φ hφ hsupp hsub]
      have h1 : ∫ x in Ω, (f₀R - t • wR) x * φ x =
          (∫ x in Ω, f₀ x * φ x) - ∫ x in Ω, t * wR x * φ x := by
        rw [← integral_sub (hif f₀ hf₀) (hif (fun x => t * wR x) ((Lp.memLp wR).const_smul t))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f₀R (t • wR), Lp.coeFn_smul t wR, MemLp.coeFn_toLp hf₀]
          with x a b c
        have c' : (f₀R : Point → ℝ) x = f₀ x := c
        rw [a, Pi.sub_apply, b, Pi.smul_apply, smul_eq_mul, c']; ring
      have h2 : ∫ x in Ω, ut x * (t * φ x) = ∫ x in Ω, t * wR x * φ x :=
        integral_congr_ae (by filter_upwards [hwR_ae] with x hx; dsimp [ut]; rw [← hx]; ring)
      rw [h1, h2]; ring
    have hut_F : (ut 0 : ℂ) = F t := by
      have hinv_eq : Ring.inverse (1 + (t : ℂ) • T) (T f₀E) = wE := by
        rw [← hunit_t, Ring.inverse_unit]
      have hev : eval0 wE = (greenR wR 0 : ℂ) := by
        simp [eval0, greenC, wR, him_wE, show greenR 0 0 = 0 by
          simpa using congrFun (hgreenR_smul 0 (0 : Lp ℝ 2 μΩ)) 0]
      have hgf : greenR f₀R 0 = greenFn f₀ hf₀ 0 :=
        congrFun (hgreen_congr ↑f₀R (Lp.memLp f₀R) f₀ hf₀ (MemLp.coeFn_toLp hf₀)) 0
      have hsub : ut 0 = greenR f₀R 0 - t * greenR wR 0 := by
        dsimp [ut]
        rw [sub_eq_add_neg, show -(t • wR) = (-t) • wR by simp, hgreenR_add, hgreenR_smul]
        simp [sub_eq_add_neg]
      simp only [F, hinv_eq, hev, hsub, hgf, Complex.ofReal_sub, Complex.ofReal_mul]
    have huniq : ∀ v : Point → ℝ, WeakDirichlet Ω t f₀ v → v = ut := fun v hv => by
      by_contra hne
      refine hnoeig t ht ⟨v - ut, sub_ne_zero.mpr hne, hv.1.sub hut_wd.1,
        fun x hx => by simp [hv.2.1 hx, hut_wd.2.1 hx], fun φ hφ hsupp hsub => ?_⟩
      have h0r : ∫ x in Ω, (0 : Point → ℝ) x * φ x = 0 := by simp
      have hc : Continuous (fun x => Laplacian.laplacian φ x + t * φ x) :=
        (continuous_laplacian (hφ.of_le (WithTop.coe_le_coe.mpr le_top))).add (continuous_const.mul hφ.continuous)
      have hs : HasCompactSupport (fun x => Laplacian.laplacian φ x + t * φ x) :=
        (hasCompactSupport_laplacian hsupp).add hsupp.mul_left
      have hiv : IntegrableOn (fun x => v x * (Laplacian.laplacian φ x + t * φ x)) Ω volume :=
        ((hv.1.mul hc).integrable_of_hasCompactSupport hs.mul_left).integrableOn
      have hiu : IntegrableOn (fun x => ut x * (Laplacian.laplacian φ x + t * φ x)) Ω volume :=
        ((hut_wd.1.mul hc).integrable_of_hasCompactSupport hs.mul_left).integrableOn
      have hsi : ∫ x in Ω, (v x * (Laplacian.laplacian φ x + t * φ x) -
          ut x * (Laplacian.laplacian φ x + t * φ x)) =
          (∫ x in Ω, v x * (Laplacian.laplacian φ x + t * φ x)) -
            ∫ x in Ω, ut x * (Laplacian.laplacian φ x + t * φ x) := integral_sub hiv hiu
      simp_rw [Pi.sub_apply, sub_mul]
      rw [h0r, hsi, hv.2.2 φ hφ hsupp hsub, hut_wd.2.2 φ hφ hsupp hsub, sub_self]
    exact ⟨ut, hut_wd, hut_F, huniq⟩
  refine ⟨ε₁, hε₁_pos, min_le_left _ _, ?_⟩
  have hne0 : ∀ᵐ ε : ℝ ∂volume.restrict (Set.Ico 0 ε₁), ε ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  filter_upwards [hne0, ae_restrict_mem measurableSet_Ico] with ε hε0 ⟨hε_nn, hε_lt⟩
  have hε_pos : 0 < ε := lt_of_le_of_ne hε_nn hε0.symm
  have ht_mem : lam - ε ∈ Set.Ioo lower upper :=
    ⟨by linarith [min_le_left (lam - lower) (δ / 2)], by linarith⟩
  obtain ⟨u, hu_wd, hu_F, hu_uniq⟩ := hsolve (lam - ε) ht_mem
  refine ⟨u, hu_wd, fun hu0 => ?_, hu_uniq⟩
  have hFnz : F ((lam - ε : ℝ) : ℂ) ≠ 0 := hFne
    (by rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : |lam - ε - lam| = ε := by rw [show lam - ε - lam = -ε by ring, abs_neg, abs_of_pos hε_pos]
        rw [this]; linarith [min_le_right (lam - lower) (δ / 2)])
    (show ((lam - ε : ℝ) : ℂ) ≠ (lam : ℂ) from fun h => hε0 (by
      have := Complex.ofReal_injective h; linarith))
  exact hFnz (by rw [← hu_F, hu0, Complex.ofReal_zero])

end Mo396756

theorem OMA.solution : type_of% @OMA.S_mo_396756.main :=
  Mo396756.main_proof
