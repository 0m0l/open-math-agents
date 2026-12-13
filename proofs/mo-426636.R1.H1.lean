import OMAReductions.R_mo_426636_R1
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped Topology

namespace SobolevSharp

theorem radial_power_integral {δ u : ℝ} (hu : 0 < u) :
    (∫ r in (0 : ℝ)..δ, r ^ (u - 1)) = δ ^ u / u := by
  rw [integral_rpow (Or.inl (by linarith : -1 < u - 1)), sub_add_cancel,
    Real.zero_rpow hu.ne', sub_zero]

/-- Error in a normalized radial integral for a test with a Hölder estimate at zero. -/
theorem radial_error_bound {δ u α C L : ℝ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hα : 0 < α)
    (hf : IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * f r) volume 0 δ)
    (error : ∀ r ∈ Ioo (0 : ℝ) δ, |f r - L| ≤ C * r ^ α) :
    |u * (∫ r in (0 : ℝ)..δ, r ^ (u - 1) * f r) - δ ^ u * L| ≤
      u * C * δ ^ (u + α) / (u + α) := by
  have hg : IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * L) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (by linarith : -1 < u - 1)).mul_const L
  have hdiff : IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * (f r - L)) volume 0 δ := by
    simpa only [mul_sub] using hf.sub hg
  have hupper : IntervalIntegrable (fun r : ℝ => C * r ^ (u + α - 1)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
      (by linarith : -1 < u + α - 1)).const_mul C
  have hmeasure :
      (∫ r in (0 : ℝ)..δ, |r ^ (u - 1) * (f r - L)|) ≤
        ∫ r in (0 : ℝ)..δ, C * r ^ (u + α - 1) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hdiff.abs hupper
    intro r hr
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]
    calc
      r ^ (u - 1) * |f r - L| ≤ r ^ (u - 1) * (C * r ^ α) :=
        mul_le_mul_of_nonneg_left (error r hr) (Real.rpow_nonneg hr.1.le _)
      _ = C * r ^ (u + α - 1) := by
        rw [show u + α - 1 = u - 1 + α by ring, Real.rpow_add hr.1]
        ring
  have hconstant : u * (∫ r in (0 : ℝ)..δ, r ^ (u - 1) * L) = δ ^ u * L := by
    rw [intervalIntegral.integral_mul_const, radial_power_integral hu]
    field_simp [hu.ne']
  rw [← hconstant, ← mul_sub, ← intervalIntegral.integral_sub hf hg, abs_mul,
    abs_of_pos hu]
  simp_rw [← mul_sub]
  calc
    _ ≤ u * (∫ r in (0 : ℝ)..δ, |r ^ (u - 1) * (f r - L)|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hδ.le) hu.le
    _ ≤ u * (∫ r in (0 : ℝ)..δ, C * r ^ (u + α - 1)) :=
      mul_le_mul_of_nonneg_left hmeasure hu.le
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, radial_power_integral (add_pos hu hα)]
      ring

/-- The radial kernels `u * r^(u-1)` concentrate at zero from the right. -/
theorem tendsto_radial_integral {δ α C L : ℝ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hα : 0 < α)
    (hf : ∀ (u : ℝ), 0 < u → IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * f r) volume 0 δ)
    (error : ∀ r ∈ Ioo (0 : ℝ) δ, |f r - L| ≤ C * r ^ α) :
    Tendsto (fun u : ℝ => u * (∫ r in (0 : ℝ)..δ, r ^ (u - 1) * f r))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hpow : Continuous (fun u : ℝ => δ ^ u) := Real.continuous_const_rpow hδ.ne'
  have hshift : Continuous (fun u : ℝ => u + α) := continuous_id.add continuous_const
  have herror : ContinuousAt (fun u : ℝ => u * C * δ ^ (u + α) / (u + α)) 0 :=
    (((continuous_id.mul continuous_const).mul (hpow.comp hshift)).continuousAt).div
      hshift.continuousAt (by simpa using hα.ne')
  have hbound : Tendsto (fun u : ℝ => u * C * δ ^ (u + α) / (u + α))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      herror.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hdiff : Tendsto (fun u : ℝ => u * (∫ r in (0 : ℝ)..δ, r ^ (u - 1) * f r) - δ ^ u * L)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero_norm' _ hbound
    filter_upwards [self_mem_nhdsWithin] with u hu
    simpa only [Real.norm_eq_abs] using radial_error_bound hδ hu hα (hf u hu) error
  have htermContinuous : ContinuousAt (fun u : ℝ => δ ^ u * L) 0 :=
    (hpow.mul continuous_const).continuousAt
  have hterm : Tendsto (fun u : ℝ => δ ^ u * L) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [Real.rpow_zero, one_mul] using
      htermContinuous.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hterm

end SobolevSharp

open Filter MeasureTheory Metric Set

namespace SobolevSharp

/-- Polar integration with full angular dependence and Lebesgue radial weight. -/
theorem integral_radial_angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ ω : sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * f (r • (ω : E))) ∂μ.toSphere := by
  let d := Module.finrank ℝ E - 1
  let polar := homeomorphUnitSphereProd E
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun z => f (polar.symm z).val
  have hset : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  have hcomp : g ∘ polar = (f ∘ Subtype.val : ({0}ᶜ : Set E) → ℝ) := by
    funext x
    simp [g]
  have hrestricted : Integrable (f ∘ Subtype.val : ({0}ᶜ : Set E) → ℝ) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hset).mp hf.integrableOn
  have hpreserving : MeasurePreserving polar (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow d)) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hme : MeasurableEmbedding polar := Homeomorph.measurableEmbedding polar
  have hg : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow d)) := by
    apply (hpreserving.integrable_comp_emb hme).mp
    rwa [hcomp]
  calc
    (∫ x, f x ∂μ) = ∫ x : ({0}ᶜ : Set E), f x.val ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap hset f, restrict_compl_singleton]
    _ = ∫ z, g z ∂μ.toSphere.prod (Measure.volumeIoiPow d) := by
      simpa [g] using hpreserving.integral_comp hme g
    _ = ∫ ω, ∫ r, g (ω, r) ∂Measure.volumeIoiPow d ∂μ.toSphere := integral_prod g hg
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by
        simp only [g, polar, homeomorphUnitSphereProd_symm_apply_coe,
          Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul]
        · rw [integral_subtype_comap measurableSet_Ioi
            (fun r : ℝ => Real.toNNReal (r ^ d) • f (r • (ω : E)))]
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
          rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
        · fun_prop

/-- The one-coordinate Gaussian moment used to identify the angular factor. -/
theorem gaussian_abs_moment {q : ℝ} (hq : -1 < q) :
    (∫ x : ℝ, |x| ^ q * Real.exp (-(x ^ 2))) = Real.Gamma ((q + 1) / 2) := by
  calc
    _ = ∫ x : ℝ, |x| ^ q * Real.exp (- (|x| ^ (2 : ℝ))) := by
      simp only [Real.rpow_two, sq_abs]
    _ = 2 * ∫ x in Ioi (0 : ℝ), x ^ q * Real.exp (-(x ^ (2 : ℝ))) := by
      simpa only using (integral_comp_abs (f := fun x => x ^ q * Real.exp (-(x ^ (2 : ℝ)))))
    _ = _ := by
      rw [integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2) hq]
      ring

private theorem integrable_gaussian_abs_moment {q : ℝ} (hq : -1 < q) :
    Integrable (fun x : ℝ => |x| ^ q * Real.exp (-(x ^ 2))) := by
  have hpos : IntegrableOn (fun x : ℝ => x ^ q * Real.exp (-(x ^ 2))) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one hq
  have heven_pos : IntegrableOn (fun x : ℝ => |x| ^ q * Real.exp (-(x ^ 2))) (Ioi 0) := by
    apply hpos.congr_fun _ measurableSet_Ioi
    intro x hx
    change x ^ q * Real.exp (-(x ^ 2)) = |x| ^ q * Real.exp (-(x ^ 2))
    rw [abs_of_pos (mem_Ioi.mp hx)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, heven_pos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_sq, Set.neg_preimage, neg_Iio, neg_zero]
    using heven_pos

private theorem gaussian_coordinate_product (m : ℕ) {q : ℝ} (hq : -1 < q) :
    let f := fun x : EuclideanSpace ℝ (Fin (m + 1)) => |x 0| ^ q * Real.exp (-(‖x‖ ^ 2))
    Integrable f ∧ (∫ x, f x) = Real.Gamma ((q + 1) / 2) * (Real.sqrt Real.pi) ^ m := by
  let f := fun x : EuclideanSpace ℝ (Fin (m + 1)) => |x 0| ^ q * Real.exp (-(‖x‖ ^ 2))
  let factors := fun (i : Fin (m + 1)) (x : ℝ) =>
    if i = 0 then |x| ^ q * Real.exp (-(x ^ 2)) else Real.exp (-(x ^ 2))
  have hfactors : ∀ i, Integrable (factors i) := by
    intro i
    by_cases hi : i = 0
    · simpa [factors, hi] using integrable_gaussian_abs_moment hq
    · simpa [factors, hi] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hprod : ∀ x : Fin (m + 1) → ℝ, f (WithLp.toLp 2 x) = ∏ i, factors i (x i) := by
    intro x
    have hgaussian : Real.exp (-(∑ i, (x i) ^ 2)) = ∏ i, Real.exp (-(x i ^ 2)) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    change |x 0| ^ q * Real.exp (-(‖WithLp.toLp 2 x‖ ^ 2)) = _
    rw [EuclideanSpace.real_norm_sq_eq, show (∑ i, ((WithLp.toLp 2 x) i) ^ 2) =
      ∑ i, (x i) ^ 2 by rfl, hgaussian, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [factors, mul_assoc]
  have hmap := PiLp.volume_preserving_toLp (Fin (m + 1))
  have hemb := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding
  change Integrable f ∧ _
  constructor
  · rw [← hmap.integrable_comp_emb hemb]
    simp only [Function.comp_def, hprod]
    exact Integrable.fintype_prod hfactors
  · rw [← hmap.integral_comp hemb, show (fun x => f (WithLp.toLp 2 x)) =
      (fun x => ∏ i, factors i (x i)) from funext hprod, integral_fintype_prod_volume_eq_prod,
      Fin.prod_univ_succ]
    have hintegral : (∫ x : ℝ, Real.exp (-(x ^ 2))) = Real.sqrt Real.pi := by
      simpa using integral_gaussian 1
    simp [factors, gaussian_abs_moment hq, hintegral]

/-- Coordinate moment of the angular measure associated to Lebesgue measure. -/
theorem angular_coordinate_moment (m : ℕ) {q : ℝ} (hq : -1 < q) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    (∫ ω : sphere (0 : E) 1, |(ω : E) 0| ^ q ∂(volume : Measure E).toSphere) =
      2 * (Real.sqrt Real.pi) ^ m * Real.Gamma ((q + 1) / 2) /
        Real.Gamma (((m : ℝ) + 1 + q) / 2) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let f := fun x : E => |x 0| ^ q * Real.exp (-(‖x‖ ^ 2))
  let c := Real.Gamma (((m : ℝ) + 1 + q) / 2)
  have hc : 0 < c := by
    apply Real.Gamma_pos_of_pos
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    linarith
  have hradial :
      (∫ r in Ioi (0 : ℝ), r ^ ((m : ℝ) + q) * Real.exp (-(r ^ 2))) = c / 2 := by
    have hmq : -1 < (m : ℝ) + q := by
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      _ = ∫ r in Ioi (0 : ℝ), r ^ ((m : ℝ) + q) * Real.exp (-(r ^ (2 : ℝ))) := by
        simp only [Real.rpow_two]
      _ = c / 2 := by
        rw [integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2) hmq]
        simp only [c]
        rw [show (m : ℝ) + q + 1 = (m : ℝ) + 1 + q by ring]
        ring
  have hd : Module.finrank ℝ E - 1 = m := by simp [E]
  have hpoint (ω : sphere (0 : E) 1) :
      (∫ r in Ioi (0 : ℝ), r ^ m * f (r • (ω : E))) = |(ω : E) 0| ^ q * (c / 2) := by
    rw [← hradial, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hrpos : 0 < r := mem_Ioi.mp hr
    have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.property
    change r ^ m * (|r * (ω : E) 0| ^ q * Real.exp (-(‖r • (ω : E)‖ ^ 2))) = _
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos hrpos, abs_mul,
      abs_of_pos hrpos, Real.mul_rpow hrpos.le (abs_nonneg _), ← Real.rpow_natCast,
      Real.rpow_add hrpos]
    ring
  obtain ⟨hfi, hcartesian⟩ := gaussian_coordinate_product m hq
  change Integrable f at hfi
  change (∫ x, f x) = _ at hcartesian
  have hpolar := integral_radial_angular (volume : Measure E) hfi
  simp only [hd, hpoint, integral_mul_const] at hpolar
  rw [hcartesian] at hpolar
  change (∫ ω : sphere (0 : E) 1, |(ω : E) 0| ^ q ∂(volume : Measure E).toSphere) = _
  apply (eq_div_iff hc.ne').mpr
  change _ = 2 * (Real.sqrt Real.pi) ^ m * Real.Gamma ((q + 1) / 2)
  linarith only [hpolar, mul_comm (Real.Gamma ((q + 1) / 2)) ((Real.sqrt Real.pi) ^ m)]

end SobolevSharp

open scoped Pointwise InnerProductSpace

namespace SobolevSharp

noncomputable section

private def sphereIsometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  U.toHomeomorph.subtype fun x => by
    change x ∈ sphere (0 : E) 1 ↔ U x ∈ sphere (0 : E) 1
    simp only [mem_sphere_zero_iff_norm, U.norm_map]

/-- Orthogonal maps preserve the angular measure associated to Lebesgue measure. -/
private theorem sphereIsometry_measurePreserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereIsometry U) (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  let V := sphereIsometry U
  refine ⟨V.continuous.measurable, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply V.continuous.measurable hA,
    Measure.toSphere_apply' _ (V.continuous.measurable hA), Measure.toSphere_apply' _ hA]
  congr 1
  have hcone :
      Ioo (0 : ℝ) 1 • (Subtype.val '' (V ⁻¹' A)) =
        U ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, U (ω : E), ⟨V ω, hω, rfl⟩, (U.map_smul r _).symm⟩
    · intro hx
      change U x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' A) at hx
      rcases hx with ⟨r, hr, _, ⟨ω, hω, rfl⟩, hx⟩
      refine ⟨r, hr, (V.symm ω : E), ⟨V.symm ω, ?_, rfl⟩, U.injective ?_⟩
      · simpa only [mem_preimage, V.apply_symm_apply] using hω
      · rw [U.map_smul]
        change r • (V (V.symm ω) : E) = U x
        rwa [V.apply_symm_apply]
  rw [hcone, U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]

/-- The angular moment of any real functional is its operator norm to the same power
times the first-coordinate moment. The formula uses the ordinary surface measure. -/
theorem angular_directional_moment (m : ℕ) {q : ℝ} (hq : 0 < q)
    (T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :
    let E := EuclideanSpace ℝ (Fin (m + 1))
    (∫ ω : sphere (0 : E) 1, |T (ω : E)| ^ q ∂(volume : Measure E).toSphere) =
      ‖T‖ ^ q * (2 * Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((q + 1) / 2) /
        Real.Gamma (((m : ℝ) + 1 + q) / 2)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  by_cases hT : T = 0
  · simp [hT, Real.zero_rpow hq.ne']
  let v : E := (InnerProductSpace.toDual ℝ E).symm T
  have hv : ‖v‖ = ‖T‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map T
  have hvpos : 0 < ‖v‖ := by
    rw [hv]
    exact norm_pos_iff.mpr hT
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖‖v‖⁻¹‖ * ‖v‖ by exact norm_smul _ _,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hvpos.ne']
  have hvu : v = ‖v‖ • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
  let e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 :=
    (PiLp.norm_single (p := 2) (β := fun _ : Fin (m + 1) => ℝ) 0 (1 : ℝ)).trans norm_one
  let U : E ≃ₗᵢ[ℝ] E := ((ℝ ∙ (u - e))ᗮ).reflection
  have hU : U u = e := Submodule.reflection_sub (hu.trans he.symm)
  have heval (x : E) : T x = ‖T‖ * (U x) 0 := by
    calc
      T x = ⟪v, x⟫_ℝ := (InnerProductSpace.toDual_symm_apply (x := x) (y := T)).symm
      _ = ‖v‖ * ⟪u, x⟫_ℝ := by
        simpa only [real_inner_smul_left] using congrArg (fun w : E => ⟪w, x⟫_ℝ) hvu
      _ = ‖T‖ * (U x) 0 := by
        rw [hv, ← U.inner_map_map u x, hU]
        have hinner : ⟪e, U x⟫_ℝ = (U x) 0 := by
          simpa only [map_one, one_mul] using
            EuclideanSpace.inner_single_left (0 : Fin (m + 1)) (1 : ℝ) (U x)
        rw [hinner]
  let F : sphere (0 : E) 1 → ℝ := fun ω => |(ω : E) 0| ^ q
  have hfun (ω : sphere (0 : E) 1) :
      |T (ω : E)| ^ q = ‖T‖ ^ q * F (sphereIsometry U ω) := by
    rw [heval, abs_mul, abs_of_nonneg (norm_nonneg T), Real.mul_rpow (norm_nonneg T) (abs_nonneg _)]
    rfl
  have hcomp := (sphereIsometry_measurePreserving U).integral_comp
    (sphereIsometry U).measurableEmbedding F
  change (∫ ω : sphere (0 : E) 1, |T (ω : E)| ^ q ∂(volume : Measure E).toSphere) = _
  simp only [hfun]
  rw [integral_const_mul, hcomp]
  change ‖T‖ ^ q * (∫ ω : sphere (0 : E) 1, |(ω : E) 0| ^ q
      ∂(volume : Measure E).toSphere) = _
  rw [angular_coordinate_moment m (by linarith : -1 < q), Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast Real.pi_pos.le]
  rw [show (1 / (2 : ℝ)) * m = (m : ℝ) / 2 by ring]

end

end SobolevSharp

open scoped Topology

namespace SobolevSharp

/-- Uniform angular Hölder errors can be integrated before the radial limit. -/
theorem tendsto_integrated_radial {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {δ α C : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    {F : X → ℝ → ℝ} {L : X → ℝ}
    (hL : Integrable L μ)
    (hF : ∀ r ∈ Ioo (0 : ℝ) δ, Integrable (fun x => F x r) μ)
    (hprod : ∀ u : ℝ, 0 < u →
      Integrable (fun z : X × ℝ => z.2 ^ (u - 1) * F z.1 z.2)
        (μ.prod (volume.restrict (Ioc 0 δ))))
    (herror : ∀ r ∈ Ioo (0 : ℝ) δ, ∀ᵐ x ∂μ, |F x r - L x| ≤ C * r ^ α) :
    Tendsto (fun u : ℝ => u * (∫ x, (∫ r in (0 : ℝ)..δ, r ^ (u - 1) * F x r) ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, L x ∂μ)) := by
  let A (r : ℝ) := ∫ x, F x r ∂μ
  let K (u : ℝ) (z : X × ℝ) := z.2 ^ (u - 1) * F z.1 z.2
  have hradial (u : ℝ) (hu : 0 < u) :
      IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * A r) volume 0 δ := by
    rw [intervalIntegrable_iff, uIoc_of_le hδ.le]
    simpa only [IntegrableOn, A, ← integral_const_mul] using (hprod u hu).integral_prod_right
  have hA (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) δ) :
      |A r - (∫ x, L x ∂μ)| ≤ (C * μ.real univ) * r ^ α := by
    change |(∫ x, F x r ∂μ) - (∫ x, L x ∂μ)| ≤ _
    rw [← integral_sub (hF r hr) hL]
    rw [← Real.norm_eq_abs, mul_right_comm C]
    apply norm_integral_le_of_norm_le_const
    simpa only [Real.norm_eq_abs] using herror r hr
  have hswap (u : ℝ) (hu : 0 < u) :
      (∫ x, (∫ r in (0 : ℝ)..δ, r ^ (u - 1) * F x r) ∂μ) =
        ∫ r in (0 : ℝ)..δ, r ^ (u - 1) * A r := by
    simpa only [K, A, intervalIntegral.integral_of_le hδ.le, integral_const_mul] using
      (integral_prod (K u) (hprod u hu)).symm.trans (integral_prod_symm (K u) (hprod u hu))
  refine (tendsto_radial_integral hδ hα hradial hA).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [hswap u hu]

end SobolevSharp

open Metric Set
open scoped ContDiff NNReal

namespace SobolevSharp

/-- Uniform first-order control for a finite difference of a function with Lipschitz derivative. -/
theorem finite_difference_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) {K : ℝ≥0}
    (hK : LipschitzWith K (fderiv ℝ f)) (x v : E) (hv : ‖v‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    |(f (x + r • v) - f x) / r - fderiv ℝ f x v| ≤ (K : ℝ) * r := by
  have hstep : x + r • v - x = r • v := by abel
  have hrad : ‖x + r • v - x‖ ≤ r := by
    rw [hstep, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hv hr.le
  have hy : x + r • v ∈ closedBall x r := by
    simpa only [mem_closedBall, dist_eq_norm] using hrad
  have hD (z : E) (hz : z ∈ closedBall x r) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (K : ℝ) * r := by
    simpa only [dist_eq_norm] using hK.dist_le_mul_of_le (mem_closedBall.mp hz)
  have hTaylor := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf z) hD (mem_closedBall_self hr.le) hy
  have hequiv : (f (x + r • v) - f x) / r - fderiv ℝ f x v =
      (f (x + r • v) - f x - r * fderiv ℝ f x v) / r := by
    field_simp [hr.ne']
  rw [hequiv, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  calc
    _ ≤ (K : ℝ) * r * ‖x + r • v - x‖ := by
      simpa only [hstep, map_smul, smul_eq_mul, Real.norm_eq_abs] using hTaylor
    _ ≤ _ := mul_le_mul_of_nonneg_left hrad (mul_nonneg K.coe_nonneg hr.le)

private theorem rpow_difference_bound {p R a b : ℝ} (hp : 1 < p)
    (ha : a ∈ Icc (0 : ℝ) R) (hb : b ∈ Icc (0 : ℝ) R) :
    |a ^ p - b ^ p| ≤ (p * R ^ (p - 1)) * |a - b| := by
  have hD (t : ℝ) (_ : t ∈ Icc (0 : ℝ) R) :
      HasDerivWithinAt (fun z : ℝ => z ^ p) (p * t ^ (p - 1)) (Icc 0 R) t :=
    (Real.hasDerivAt_rpow_const (Or.inr hp.le)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) R) :
      ‖p * t ^ (p - 1)‖ ≤ p * R ^ (p - 1) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg ht.1 _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) (by linarith)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc 0 R).norm_image_sub_le_of_norm_hasDerivWithin_le hD hbound hb ha

/-- The near-field BBM profiles of a compactly supported smooth test are uniformly bounded
and converge to the directional derivative profile at a linear rate in the radius. -/
theorem smooth_test_profile_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    {p : ℝ} (hp : 1 < p) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (x v : E) (r : ℝ), ‖v‖ ≤ 1 → 0 < r → r ≤ 1 →
        |(f (x + r • v) - f x) / r| ^ p ≤ B ∧
        |fderiv ℝ f x v| ^ p ≤ B ∧
        abs (|(f (x + r • v) - f x) / r| ^ p - |fderiv ℝ f x v| ^ p) ≤ C * r := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) :=
    contDiff_infty.mp (contDiff_infty_iff_fderiv.mp hf).2 1
  have hsDf := hcs.fderiv ℝ
  obtain ⟨K, hK⟩ := hDf.lipschitzWith_of_hasCompactSupport hsDf (by simp)
  obtain ⟨D, hD⟩ := hsDf.exists_bound_of_continuous hDf.continuous
  let R : ℝ := max D 0 + (K : ℝ)
  have hR : 0 ≤ R := add_nonneg (le_max_right _ _) K.coe_nonneg
  have hp0 : 0 ≤ p := by linarith
  have hC : 0 ≤ p * R ^ (p - 1) := mul_nonneg hp0 (Real.rpow_nonneg hR _)
  refine ⟨R ^ p, p * R ^ (p - 1) * K, Real.rpow_nonneg hR _, mul_nonneg hC K.coe_nonneg, ?_⟩
  intro x v r hv hr hr1
  let a := (f (x + r • v) - f x) / r
  let b := fderiv ℝ f x v
  have herr : |a - b| ≤ (K : ℝ) * r :=
    finite_difference_error (hf.differentiable (by simp)) hK x v hv hr
  have hb : |b| ≤ max D 0 := by
    calc
      _ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := by
        simpa only [b, Real.norm_eq_abs] using (fderiv ℝ f x).le_opNorm v
      _ ≤ ‖fderiv ℝ f x‖ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ _ := (hD x).trans (le_max_left _ _)
  have ha : |a| ≤ R := by
    calc
      _ = |(a - b) + b| := by rw [sub_add_cancel]
      _ ≤ |a - b| + |b| := abs_add_le _ _
      _ ≤ (K : ℝ) * r + max D 0 := add_le_add herr hb
      _ ≤ _ := by
        unfold R
        rw [add_comm]
        apply add_le_add (le_refl _)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1 K.coe_nonneg
  have hbR : |b| ≤ R := hb.trans (le_add_of_nonneg_right K.coe_nonneg)
  refine ⟨Real.rpow_le_rpow (abs_nonneg _) ha hp0,
    Real.rpow_le_rpow (abs_nonneg _) hbR hp0, ?_⟩
  calc
    _ ≤ (p * R ^ (p - 1)) * abs (|a| - |b|) :=
      rpow_difference_bound hp ⟨abs_nonneg _, ha⟩ ⟨abs_nonneg _, hbR⟩
    _ ≤ (p * R ^ (p - 1)) * |a - b| :=
      mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) hC
    _ ≤ (p * R ^ (p - 1)) * ((K : ℝ) * r) := mul_le_mul_of_nonneg_left herr hC
    _ = _ := by ring

end SobolevSharp

open Filter MeasureTheory Set
open scoped Topology

namespace SobolevSharp

/-- Quantitative large-radius estimate for the normalized radial profile. -/
theorem radial_tail_bound {p u C : ℝ} (hu : 0 < u) (hup : u < p) {A : ℝ → ℝ}
    (hA : ∀ r ∈ Ioi (1 : ℝ), |A r| ≤ C * r ^ (-p)) :
    |u * (∫ r in Ioi (1 : ℝ), r ^ (u - 1) * A r)| ≤ u * C / (p - u) := by
  have hexp : u - 1 - p < -1 := by linarith
  have hI : IntegrableOn (fun r : ℝ => C * r ^ (u - 1 - p)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num : (0 : ℝ) < 1)).const_mul _
  have hcompare : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioi 1),
      ‖r ^ (u - 1) * A r‖ ≤ C * r ^ (u - 1 - p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hrpos : 0 < r := zero_lt_one.trans (mem_Ioi.mp hr)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hrpos.le _)]
    calc
      _ ≤ r ^ (u - 1) * (C * r ^ (-p)) :=
        mul_le_mul_of_nonneg_left (hA r hr) (Real.rpow_nonneg hrpos.le _)
      _ = _ := by
        rw [sub_eq_add_neg (u - 1), Real.rpow_add hrpos]
        ring
  have hint := norm_integral_le_of_norm_le hI hcompare
  simp only [Real.norm_eq_abs, integral_const_mul, integral_Ioi_rpow_of_lt hexp
    (by norm_num : (0 : ℝ) < 1), Real.one_rpow] at hint
  rw [abs_mul, abs_of_pos hu]
  calc
    _ ≤ u * (C * (-1 / (u - 1 - p + 1))) := mul_le_mul_of_nonneg_left hint hu.le
    _ = _ := by
      rw [show u - 1 - p + 1 = -(p - u) by ring, div_neg, neg_div, neg_neg]
      ring

/-- The large-radius energy vanishes as the BBM normalizer tends to zero. -/
theorem tendsto_radial_tail {p C : ℝ} (hp : 0 < p) {A : ℝ → ℝ}
    (hA : ∀ r ∈ Ioi (1 : ℝ), |A r| ≤ C * r ^ (-p)) :
    Tendsto (fun u : ℝ => u * (∫ r in Ioi (1 : ℝ), r ^ (u - 1) * A r))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hcontinuous : ContinuousAt (fun u : ℝ => u * C / (p - u)) 0 :=
    (continuous_id.mul continuous_const).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by simpa using hp.ne')
  have hbound : Tendsto (fun u : ℝ => u * C / (p - u)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul, zero_div] using
      hcontinuous.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  apply squeeze_zero_norm' _ hbound
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with u hu hup
  simpa only [Real.norm_eq_abs] using radial_tail_bound hu hup hA

end SobolevSharp

open Function MeasureTheory

namespace SobolevSharp

/-- Convert an ordered-pair integral to displacement coordinates and put displacement first. -/
theorem integral_pair_sub_swap {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd E] (μ : Measure E) [SFinite μ] [μ.IsAddRightInvariant]
    {G : E → E → ℝ} (hG : Integrable (uncurry G) (μ.prod μ)) :
    (∫ x, ∫ y, G x (y - x) ∂μ ∂μ) = ∫ z, ∫ x, G x z ∂μ ∂μ := by
  calc
    _ = ∫ x, ∫ z, G x z ∂μ ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (μ := μ) (G x) (-x)
    _ = _ := integral_integral_swap hG

private theorem abs_sub_rpow_le {a b p : ℝ} (hp : 0 ≤ p) :
    |a - b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  let m := max |a| |b|
  have hm : 0 ≤ m := (abs_nonneg a).trans (le_max_left _ _)
  have htriangle : |a - b| ≤ |a| + |b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have hsum : |a| + |b| ≤ 2 * m := by
    simpa only [two_mul] using add_le_add (le_max_left |a| |b|) (le_max_right |a| |b|)
  have hmax : m ^ p ≤ |a| ^ p + |b| ^ p := by
    change (max |a| |b|) ^ p ≤ _
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) _)
  calc
    _ ≤ (2 * m) ^ p := Real.rpow_le_rpow (abs_nonneg _) (htriangle.trans hsum) hp
    _ = 2 ^ p * m ^ p := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) _)

/-- A translation-independent integral bound for the (p)-th power of a displacement. -/
theorem translated_power_integral_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : Continuous f) {p : ℝ} (hp : 0 ≤ p)
    (hI : Integrable (fun x => |f x| ^ p) μ) (z : E) :
    Integrable (fun x => |f (x + z) - f x| ^ p) μ ∧
      (∫ x, |f (x + z) - f x| ^ p ∂μ) ≤
        (2 : ℝ) ^ p * (2 * ∫ x, |f x| ^ p ∂μ) := by
  have hshift : Integrable (fun x => |f (x + z)| ^ p) μ :=
    (measurePreserving_add_right μ z).integrable_comp_of_integrable hI
  have hdom : Integrable (fun x => (2 : ℝ) ^ p * (|f (x + z)| ^ p + |f x| ^ p)) μ :=
    (hshift.add hI).const_mul _
  have hcont : Continuous (fun x => |f (x + z) - f x| ^ p) :=
    (((hf.comp (continuous_id.add continuous_const)).sub hf).abs).rpow_const (fun _ => Or.inr hp)
  have hstep : Integrable (fun x => |f (x + z) - f x| ^ p) μ := by
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact abs_sub_rpow_le hp
  refine ⟨hstep, ?_⟩
  calc
    _ ≤ ∫ x, (2 : ℝ) ^ p * (|f (x + z)| ^ p + |f x| ^ p) ∂μ :=
      integral_mono hstep hdom (fun _ => abs_sub_rpow_le hp)
    _ = _ := by
      rw [integral_const_mul, integral_add hshift hI,
        integral_add_right_eq_self (μ := μ) (fun x => |f x| ^ p) z, two_mul]

/-- The spatially integrated difference quotient decays like (r^{-p}) on each ray. -/
theorem ray_profile_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd E]
    (μ : Measure E) [μ.IsAddRightInvariant] {f : E → ℝ} (hf : Continuous f)
    {p : ℝ} (hp : 0 ≤ p) (hI : Integrable (fun x => |f x| ^ p) μ)
    (v : E) {r : ℝ} (hr : 0 < r) :
    (∫ x, |(f (x + r • v) - f x) / r| ^ p ∂μ) ≤
      ((2 : ℝ) ^ p * (2 * ∫ x, |f x| ^ p ∂μ)) * r ^ (-p) := by
  have hbound := (translated_power_integral_bound μ hf hp hI (r • v)).2
  have heq (x : E) : |(f (x + r • v) - f x) / r| ^ p =
      |f (x + r • v) - f x| ^ p * r ^ (-p) := by
    rw [abs_div, abs_of_pos hr, Real.div_rpow (abs_nonneg _) hr.le,
      Real.rpow_neg hr.le, div_eq_mul_inv]
  simp only [heq, integral_mul_const]
  exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hr.le _)

end SobolevSharp

open Filter MeasureTheory Set
open scoped Topology

namespace SobolevSharp

/-- Assemble the near-origin limit and the integrable large-radius tail. -/
theorem tendsto_full_radial_of_decay {p Cnear Ctail L : ℝ} (hp : 0 < p) {A : ℝ → ℝ}
    (hnear : ∀ u : ℝ, 0 < u →
      IntervalIntegrable (fun r : ℝ => r ^ (u - 1) * A r) volume 0 1)
    (hne : ∀ r ∈ Ioo (0 : ℝ) 1, |A r - L| ≤ Cnear * r)
    (hfar : ∀ u : ℝ, 0 < u → u < p →
      IntegrableOn (fun r : ℝ => r ^ (u - 1) * A r) (Ioi 1))
    (hfe : ∀ r ∈ Ioi (1 : ℝ), |A r| ≤ Ctail * r ^ (-p)) :
    Tendsto (fun u : ℝ => u * (∫ r in Ioi (0 : ℝ), r ^ (u - 1) * A r))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  have hlimNear := tendsto_radial_integral (α := 1) (C := Cnear) zero_lt_one zero_lt_one hnear
    (fun r hr => by simpa only [Real.rpow_one] using hne r hr)
  have hlimFar := tendsto_radial_tail hp hfe
  have hlim : Tendsto (fun u : ℝ =>
      u * (∫ r in (0 : ℝ)..1, r ^ (u - 1) * A r) +
        u * (∫ r in Ioi (1 : ℝ), r ^ (u - 1) * A r))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [add_zero] using hlimNear.add hlimFar
  have hdisjoint : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    exact Set.disjoint_left.mpr fun _ hr hr' => (not_lt_of_ge hr.2) hr'
  have hunion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext r
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (hr | hr)
      · exact hr.1
      · exact zero_lt_one.trans hr
    · intro hr
      by_cases hr1 : r ≤ 1
      · exact Or.inl ⟨hr, hr1⟩
      · exact Or.inr (lt_of_not_ge hr1)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hp)] with u hu hup
  rw [← hunion, setIntegral_union hdisjoint measurableSet_Ioi (hnear u hu).1 (hfar u hu hup),
    intervalIntegral.integral_of_le zero_le_one, mul_add]

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace SobolevSharp

/-- Every near-field difference of a test supported in a ball is supported in its unit enlargement. -/
theorem finite_difference_outside_support_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {R : ℝ}
    (hcs : tsupport f ⊆ closedBall (0 : E) R)
    (x v : E) (hx : R + 1 < ‖x‖) (hv : ‖v‖ ≤ 1) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    f (x + r • v) - f x = 0 ∧ fderiv ℝ f x v = 0 := by
  have hzero (y : E) (hy : R < ‖y‖) : f y = 0 := by
    by_contra hne
    have hs : y ∈ closedBall (0 : E) R := hcs (subset_closure (mem_support.mpr hne))
    exact (not_le_of_gt hy) (by simpa only [mem_closedBall, dist_zero_right] using hs)
  have hvStep : ‖r • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    have := mul_le_mul_of_nonneg_left hv hr
    linarith
  have hxShifted : R < ‖x + r • v‖ := by
    have htriangle := norm_sub_le (x + r • v) (r • v)
    rw [add_sub_cancel_right] at htriangle
    linarith
  have hderiv : fderiv ℝ f x = 0 := by
    by_contra hne
    have hs := hcs (support_fderiv_subset ℝ (mem_support.mpr hne))
    have hnorm : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs
    linarith
  constructor
  · rw [hzero _ hxShifted, hzero x (by linarith), sub_self]
  · rw [hderiv, zero_apply]

/-- Measurability and a uniform bound supply the product-integrability hypotheses
for the finite-measure, near-field calculation. -/
theorem tendsto_bounded_radial_profile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {B C : ℝ} {F : X → ℝ → ℝ} {L : X → ℝ}
    (hF : Measurable (uncurry F)) (hL : Integrable L μ)
    (hB : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ x, |F x r| ≤ B)
    (hC : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂μ, |F x r - L x| ≤ C * r) :
    Tendsto (fun u : ℝ => u * (∫ x, (∫ r in (0 : ℝ)..1, r ^ (u - 1) * F x r) ∂μ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x, L x ∂μ)) := by
  refine tendsto_integrated_radial (α := 1) (C := C) μ zero_lt_one zero_lt_one hL ?_ ?_ ?_
  · intro r hr
    exact (integrable_const B).mono' (hF.comp measurable_prodMk_right).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hB r ⟨hr.1, hr.2.le⟩ x)
  · intro u hu
    let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
    have hI : Integrable (fun r : ℝ => r ^ (u - 1)) ν :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < u - 1)).1
    have hdom := (integrable_const (μ := μ) B).mul_prod hI
    refine hdom.mono' ?_ ?_
    · have hkernel : Measurable (fun z : X × ℝ => z.2 ^ (u - 1)) :=
        measurable_snd.pow measurable_const
      exact (hkernel.mul hF).aestronglyMeasurable
    · have hr : ∀ᵐ z ∂μ.prod ν, z.2 ∈ Ioc (0 : ℝ) 1 :=
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hr] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hz.1.le _)]
      calc
        _ ≤ z.2 ^ (u - 1) * B :=
          mul_le_mul_of_nonneg_left (hB z.2 hz z.1) (Real.rpow_nonneg hz.1.le _)
        _ = _ := mul_comm _ _
  · simpa only [Real.rpow_one] using hC

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped ContDiff

namespace SobolevSharp

abbrev TestSpace (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

noncomputable def shiftMass {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (f : E → ℝ) (p : ℝ) (h : E) : ℝ :=
  ∫ x, |f (x + h) - f x| ^ p

noncomputable def rayTestProfile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E → ℝ) (p : ℝ) (v : E) (r : ℝ) : ℝ :=
  ∫ x, |(f (x + r • v) - f x) / r| ^ p

noncomputable def rayTangentProfile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E → ℝ) (p : ℝ) (v : E) : ℝ :=
  ∫ x, |fderiv ℝ f x v| ^ p

theorem integrable_abs_rpow_of_hasCompactSupport {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {g : E → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => |g x| ^ p) μ := by
  have hcont : Continuous (fun x => ‖g x‖ ^ p) :=
    hg.norm.rpow_const (fun _ => Or.inr hp.le)
  simpa only [Real.norm_eq_abs] using
    hcont.integrable_of_hasCompactSupport (μ := μ) (hs.norm.rpow_const hp.ne')

theorem rayTestProfile_eq_shiftMass_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (f : E → ℝ) (p : ℝ) (v : E) {r : ℝ} (hr : 0 < r) :
    rayTestProfile f p v r = shiftMass f p (r • v) / r ^ p := by
  have heq (x : E) : |(f (x + r • v) - f x) / r| ^ p =
      |f (x + r • v) - f x| ^ p / r ^ p := by
    rw [abs_div, abs_of_pos hr, Real.div_rpow (abs_nonneg _) hr.le]
  simp_rw [rayTestProfile, shiftMass, heq, integral_div]

theorem shiftMass_measurable {m : ℕ} {f : TestSpace m → ℝ} (hf : Continuous f) (p : ℝ) :
    Measurable (shiftMass f p) := by
  have hg : Measurable (fun z : TestSpace m × TestSpace m => |f (z.2 + z.1) - f z.2| ^ p) :=
    (continuous_abs.measurable.comp ((hf.measurable.comp (measurable_snd.add measurable_fst)).sub
      (hf.measurable.comp measurable_snd))).pow measurable_const
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem shiftMass_nonneg {m : ℕ} (f : TestSpace m → ℝ) (p : ℝ) (h : TestSpace m) :
    0 ≤ shiftMass f p h :=
  integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem shiftMass_bound {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    ∃ B ≥ 0, ∀ h : TestSpace m, shiftMass f p h ≤ B := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hI := integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure (TestSpace m)))
    hf hcs hp0
  let B := (2 : ℝ) ^ p * (2 * ∫ x, |f x| ^ p)
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)))
  exact ⟨B, hB, fun h => (translated_power_integral_bound volume hf hp0.le hI h).2⟩

/-- Integrating in space preserves a uniform near-field bound and its first-order error. -/
theorem spatial_test_profile_estimates {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (v : TestSpace m) (r : ℝ), ‖v‖ ≤ 1 → 0 < r → r ≤ 1 →
        rayTestProfile f p v r ≤ B ∧ |rayTestProfile f p v r - rayTangentProfile f p v| ≤ C * r := by
  obtain ⟨B, C, hB, hC, hbound⟩ := smooth_test_profile_bounds hf hcs hp
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : TestSpace m)).mp hcs.isBounded
  let K := closedBall (0 : TestSpace m) (R + 1)
  let μ := (volume : Measure (TestSpace m)).restrict K
  have : IsFiniteMeasure μ := ⟨by
    change (volume : Measure (TestSpace m)).restrict K univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨B * μ.real univ, C * μ.real univ, mul_nonneg hB ENNReal.toReal_nonneg,
    mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro v r hv hr hr1
  let A (x : TestSpace m) := |(f (x + r • v) - f x) / r| ^ p
  let L (x : TestSpace m) := |fderiv ℝ f x v| ^ p
  have hz (x : TestSpace m) (hx : x ∉ K) : A x = 0 ∧ L x = 0 := by
    have hnorm : R + 1 < ‖x‖ := lt_of_not_ge (by
      simpa only [K, mem_closedBall, dist_zero_right] using hx)
    obtain ⟨h₁, h₂⟩ := finite_difference_outside_support_ball hR x v hnorm hv hr.le hr1
    simp [A, L, h₁, h₂, Real.zero_rpow hp0.ne']
  have hrestrictA : rayTestProfile f p v r = ∫ x, A x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => (hz x hx).1)).symm
  have hrestrictL : rayTangentProfile f p v = ∫ x, L x ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => (hz x hx).2)).symm
  have hsub : Continuous (fun x => f (x + r • v) - f x) :=
    (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
  have hcontA : Continuous A := (hsub.div_const r).abs.rpow_const (fun _ => Or.inr hp0.le)
  have hcontL : Continuous L :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).abs.rpow_const
      (fun _ => Or.inr hp0.le)
  have hnonnegA x : 0 ≤ A x := Real.rpow_nonneg (abs_nonneg _) _
  have hnonnegL x : 0 ≤ L x := Real.rpow_nonneg (abs_nonneg _) _
  have hintA : Integrable A μ := (integrable_const B).mono' hcontA.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonnegA x)]
      exact (hbound x v r hv hr hr1).1)
  have hintL : Integrable L μ := (integrable_const B).mono' hcontL.aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonnegL x)]
      exact (hbound x v r hv hr hr1).2.1)
  rw [hrestrictA, hrestrictL, ← integral_sub hintA hintL]
  constructor
  · apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnonnegA x)]
      exact (hbound x v r hv hr hr1).1
  · rw [← Real.norm_eq_abs, mul_right_comm C]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using (hbound x v r hv hr hr1).2.2

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace SobolevSharp

abbrev UnitDirections (m : ℕ) := sphere (0 : TestSpace m) 1

noncomputable def directionSurface (m : ℕ) : Measure (UnitDirections m) :=
  (volume : Measure (TestSpace m)).toSphere

noncomputable def averagedTestProfile {m : ℕ} (f : TestSpace m → ℝ) (p r : ℝ) : ℝ :=
  ∫ w : UnitDirections m, rayTestProfile f p (w : TestSpace m) r ∂directionSurface m

noncomputable def directionalGammaFactor (m : ℕ) (p : ℝ) : ℝ :=
  2 * Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((p + 1) / 2) /
    Real.Gamma (((m : ℝ) + 1 + p) / 2)

theorem measurable_averagedTestProfile {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (p : ℝ) : Measurable (averagedTestProfile f p) := by
  have : IsFiniteMeasure (directionSurface m) := by
    unfold directionSurface
    infer_instance
  have hray (r : ℝ) (v : TestSpace m) :
      rayTestProfile f p v r = shiftMass f p (r • v) / |r| ^ p := by
    have heq (x : TestSpace m) : |(f (x + r • v) - f x) / r| ^ p =
        |f (x + r • v) - f x| ^ p / |r| ^ p := by
      rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _)]
    simp_rw [rayTestProfile, shiftMass, heq, integral_div]
  have hg : Measurable (fun z : ℝ × UnitDirections m =>
      shiftMass f p (z.1 • (z.2 : TestSpace m)) / |z.1| ^ p) := by
    have hz : Measurable (fun z : ℝ × UnitDirections m => z.1 • (z.2 : TestSpace m)) :=
      measurable_fst.smul (measurable_subtype_coe.comp measurable_snd)
    exact ((shiftMass_measurable hf p).comp hz).div
      ((continuous_abs.measurable.comp measurable_fst).pow measurable_const)
  change Measurable (fun r : ℝ => ∫ w : UnitDirections m,
    rayTestProfile f p (w : TestSpace m) r ∂directionSurface m)
  simpa only [hray] using
    (hg.stronglyMeasurable.integral_prod_right' (ν := directionSurface m)).measurable

/-- Integrability and the exact integrated angular coefficient for a smooth compact test. -/
theorem tangent_surface_integral {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 0 < p) :
    Integrable (fun w : UnitDirections m => rayTangentProfile f p (w : TestSpace m))
      (directionSurface m) ∧
    (∫ w : UnitDirections m, rayTangentProfile f p (w : TestSpace m) ∂directionSurface m) =
      directionalGammaFactor m p * ∫ x, ‖fderiv ℝ f x‖ ^ p := by
  let σ := directionSurface m
  have : IsFiniteMeasure σ := by
    change IsFiniteMeasure (volume : Measure (TestSpace m)).toSphere
    infer_instance
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hpow : Integrable (fun x => ‖fderiv ℝ f x‖ ^ p) := by
    exact (hD.norm.rpow_const (fun _ => Or.inr hp.le)).integrable_of_hasCompactSupport
      ((hcs.fderiv ℝ).norm.rpow_const hp.ne')
  let G (z : UnitDirections m × TestSpace m) := |fderiv ℝ f z.2 (z.1 : TestSpace m)| ^ p
  have hDapply : Continuous (fun z : UnitDirections m × TestSpace m =>
      fderiv ℝ f z.2 (z.1 : TestSpace m)) :=
    (hD.comp continuous_snd).clm_apply (continuous_subtype_val.comp continuous_fst)
  have hGcont : Continuous G := hDapply.abs.rpow_const (fun _ => Or.inr hp.le)
  have hdom := (integrable_const (μ := σ) (1 : ℝ)).mul_prod hpow
  have hint : Integrable G (σ.prod volume) := by
    refine hdom.mono' hGcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hw : ‖(z.1 : TestSpace m)‖ = 1 := mem_sphere_zero_iff_norm.mp z.1.property
    have hb : |fderiv ℝ f z.2 (z.1 : TestSpace m)| ≤ ‖fderiv ℝ f z.2‖ := by
      simpa only [hw, mul_one, Real.norm_eq_abs] using
        (fderiv ℝ f z.2).le_opNorm (z.1 : TestSpace m)
    simpa only [G, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), one_mul]
      using Real.rpow_le_rpow (abs_nonneg _) hb hp.le
  refine ⟨hint.integral_prod_left, ?_⟩
  calc
    _ = ∫ x, ∫ w : UnitDirections m, |fderiv ℝ f x (w : TestSpace m)| ^ p ∂σ :=
      integral_integral_swap hint
    _ = ∫ x, ‖fderiv ℝ f x‖ ^ p * directionalGammaFactor m p := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => angular_directional_moment m hp (fderiv ℝ f x)
    _ = _ := by rw [integral_mul_const, mul_comm]

/-- A power envelope controls weighted integrability on a measurable positive-radius set. -/
private theorem integrable_weighted_radial {A : ℝ → ℝ} (hA : Measurable A)
    {S : Set ℝ} (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0)
    {q b C : ℝ} (hbound : ∀ r ∈ S, |A r| ≤ C * r ^ b)
    (hpow : IntegrableOn (fun r : ℝ => r ^ (q + b)) S) :
    IntegrableOn (fun r : ℝ => r ^ q * A r) S := by
  have hkernel : Measurable (fun r : ℝ => r ^ q * A r) :=
    (measurable_id.pow measurable_const).mul hA
  refine (hpow.const_mul C).mono' hkernel.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hS] with r hr
  have hr0 : 0 < r := hpos hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr0.le q)]
  calc
    _ ≤ r ^ q * (C * r ^ b) := mul_le_mul_of_nonneg_left (hbound r hr)
      (Real.rpow_nonneg hr0.le _)
    _ = _ := by rw [Real.rpow_add hr0]; ring

set_option maxHeartbeats 500000 in
/-- The averaged spatial and angular profile has the fixed-test radial limit. -/
theorem tendsto_averaged_test_profile {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun u : ℝ => u * (∫ r in Ioi (0 : ℝ), r ^ (u - 1) * averagedTestProfile f p r))
      (𝓝[>] (0 : ℝ))
      (𝓝 (directionalGammaFactor m p * ∫ x, ‖fderiv ℝ f x‖ ^ p)) := by
  let σ := directionSurface m
  have : IsFiniteMeasure σ := by
    change IsFiniteMeasure (volume : Measure (TestSpace m)).toSphere
    infer_instance
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨B, C, _, _, hnear⟩ := spatial_test_profile_estimates hf hcs hp
  obtain ⟨D, _, hfar⟩ := shiftMass_bound hf.continuous hcs hp
  obtain ⟨hTan, hTanEq⟩ := tangent_surface_integral hf hcs hp0
  have hmeas := measurable_averagedTestProfile hf.continuous p
  have hRayMeas (r : ℝ) (hr : 0 < r) :
      Measurable (fun w : UnitDirections m => rayTestProfile f p (w : TestSpace m) r) := by
    simp_rw [rayTestProfile_eq_shiftMass_div f p _ hr]
    have hscale : Measurable (fun w : UnitDirections m => r • (w : TestSpace m)) :=
      ((continuous_const : Continuous (fun _ : UnitDirections m => r)).smul
        continuous_subtype_val).measurable
    exact ((shiftMass_measurable hf.continuous p).comp hscale).div measurable_const
  have hRayNonneg (v : TestSpace m) (r : ℝ) : 0 ≤ rayTestProfile f p v r :=
    integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hw (w : UnitDirections m) : ‖(w : TestSpace m)‖ ≤ 1 :=
    (mem_sphere_zero_iff_norm.mp w.property).le
  have hnearB (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) : |averagedTestProfile f p r| ≤ B * σ.real univ := by
    change |∫ w : UnitDirections m, rayTestProfile f p (w : TestSpace m) r ∂σ| ≤ _
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRayNonneg _ _)]
      exact (hnear _ _ (hw w) hr.1 hr.2).1
  have hnearC (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      |averagedTestProfile f p r -
        (∫ w : UnitDirections m, rayTangentProfile f p (w : TestSpace m) ∂σ)| ≤ C * σ.real univ * r := by
    have hI : Integrable (fun w : UnitDirections m => rayTestProfile f p (w : TestSpace m) r) σ :=
      (integrable_const B).mono' (hRayMeas r hr.1).aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hRayNonneg _ _)]
        exact (hnear _ _ (hw w) hr.1 hr.2.le).1)
    change |(∫ w : UnitDirections m, rayTestProfile f p (w : TestSpace m) r ∂σ) - _| ≤ _
    rw [← integral_sub hI hTan, ← Real.norm_eq_abs, mul_right_comm C]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun w => by
      simpa only [Real.norm_eq_abs] using (hnear _ _ (hw w) hr.1 hr.2.le).2
  have hfarB (r : ℝ) (hr : r ∈ Ioi (1 : ℝ)) : |averagedTestProfile f p r| ≤ D * σ.real univ * r ^ (-p) := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    change |∫ w : UnitDirections m, rayTestProfile f p (w : TestSpace m) r ∂σ| ≤ _
    rw [← Real.norm_eq_abs, mul_right_comm D]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hRayNonneg _ _), rayTestProfile_eq_shiftMass_div f p _ hr0,
        Real.rpow_neg hr0.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hfar _) (inv_nonneg.mpr (Real.rpow_nonneg hr0.le _))
  rw [← hTanEq]
  apply tendsto_full_radial_of_decay hp0 ?_ hnearC ?_ hfarB
  · intro u hu
    rw [intervalIntegrable_iff, uIoc_of_le zero_le_one]
    refine integrable_weighted_radial hmeas measurableSet_Ioc (fun _ hr => hr.1) (b := 0)
      (fun r hr => by simpa only [Real.rpow_zero, mul_one] using hnearB r hr) ?_
    simpa only [add_zero] using
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < u - 1)).1
  · intro u hu hup
    have hpos : Ioi (1 : ℝ) ⊆ Ioi 0 := by
      intro r hr
      exact mem_Ioi.mpr (zero_lt_one.trans (mem_Ioi.mp hr))
    exact integrable_weighted_radial hmeas measurableSet_Ioi hpos
      hfarB (integrableOn_Ioi_rpow_of_lt (by linarith : u - 1 + (-p) < -1) zero_lt_one)

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace SobolevSharp

noncomputable def displacementKernel {m : ℕ} (f : TestSpace m → ℝ) (p s : ℝ)
    (h : TestSpace m) : ℝ :=
  shiftMass f p h / ‖h‖ ^ ((m : ℝ) + 1 + s * p)

theorem shiftMass_small_radius {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    ∃ B ≥ 0, ∀ h : TestSpace m, ‖h‖ ≤ 1 → shiftMass f p h ≤ B * ‖h‖ ^ p := by
  obtain ⟨B, _, hB, _, hprofile⟩ := spatial_test_profile_estimates hf hcs hp
  refine ⟨B, hB, fun h hh => ?_⟩
  by_cases hz : h = 0
  · simp [hz, shiftMass, Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hr : 0 < ‖h‖ := norm_pos_iff.mpr hz
    let v := ‖h‖⁻¹ • h
    have hv : ‖v‖ ≤ 1 := by
      change ‖‖h‖⁻¹ • h‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hr.ne']
    have hdir : ‖h‖ • v = h := by
      dsimp [v]
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hquot := (hprofile v ‖h‖ hv hr hh).1
    rw [rayTestProfile_eq_shiftMass_div f p v hr, hdir] at hquot
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mp hquot

private theorem split_positive_radii : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
  ext r
  simp only [mem_union, mem_Ioc, mem_Ioi]
  constructor
  · rintro (hr | hr)
    · exact hr.1
    · exact zero_lt_one.trans hr
  · intro hr
    by_cases h : r ≤ 1
    · exact Or.inl ⟨hr, h⟩
    · exact Or.inr (lt_of_not_ge h)

/-- The displacement energy is integrable for every fixed smooth compact test. -/
theorem integrable_displacement_kernel {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p s : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hs₁ : s < 1) :
    Integrable (displacementKernel f p s) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨B, hB, hnear⟩ := shiftMass_small_radius hf hcs hp
  obtain ⟨C, hC, hfar⟩ := shiftMass_bound hf.continuous hcs hp
  let d : ℝ := (m : ℝ) + 1 + s * p
  let u := p * (1 - s)
  let F (r : ℝ) := if r ≤ 1 then B * r ^ (p - d) else C * r ^ (-d)
  let H (r : ℝ) := if r ≤ 1 then B * r ^ (u - 1) else C * r ^ (-1 - s * p)
  have hu : 0 < u := mul_pos hp0 (sub_pos.mpr hs₁)
  have hsp : 0 < s * p := mul_pos hs hp0
  have hH : IntegrableOn H (Ioi 0) := by
    rw [← split_positive_radii, integrableOn_union]
    constructor
    · have hI : IntervalIntegrable (fun r : ℝ => r ^ (u - 1)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < u - 1)
      have hI' : IntegrableOn (fun r : ℝ => B * r ^ (u - 1)) (Ioc 0 1) := hI.1.const_mul B
      refine hI'.congr_fun ?_ measurableSet_Ioc
      intro r hr
      simp [H, hr.2]
    · have hI : IntegrableOn (fun r : ℝ => C * r ^ (-1 - s * p)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - s * p < -1) zero_lt_one).const_mul C
      refine hI.congr_fun ?_ measurableSet_Ioi
      intro r hr
      simp [H, not_le_of_gt (mem_Ioi.mp hr)]
  have hdim : Module.finrank ℝ (TestSpace m) - 1 = m := by simp [TestSpace]
  have hF : Integrable (fun h : TestSpace m => F ‖h‖) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (TestSpace m))).mpr
    refine hH.congr_fun ?_ measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [hdim]
    change H r = r ^ m • F r
    rw [smul_eq_mul, ← Real.rpow_natCast]
    by_cases h : r ≤ 1
    · simp only [H, F, if_pos h]
      calc
        B * r ^ (u - 1) = B * (r ^ (m : ℝ) * r ^ (p - d)) := by
          rw [← Real.rpow_add hr0, show (m : ℝ) + (p - d) = u - 1 by dsimp [d, u]; ring]
        _ = _ := by ring
    · simp only [H, F, if_neg h]
      calc
        C * r ^ (-1 - s * p) = C * (r ^ (m : ℝ) * r ^ (-d)) := by
          rw [← Real.rpow_add hr0, show (m : ℝ) + (-d) = -1 - s * p by dsimp [d]; ring]
        _ = _ := by ring
  have hme : Measurable (displacementKernel f p s) :=
    (shiftMass_measurable hf.continuous p).div (measurable_norm.pow measurable_const)
  refine hF.mono' hme.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
  change ‖shiftMass f p h / ‖h‖ ^ d‖ ≤ F ‖h‖
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (shiftMass_nonneg f p h) (Real.rpow_nonneg (norm_nonneg h) _))]
  by_cases hzero : h = 0
  · subst h
    have hShift : shiftMass f p (0 : TestSpace m) = 0 := by
      simp [shiftMass, Real.zero_rpow hp0.ne']
    simp only [hShift, zero_div, norm_zero, F, zero_le_one, if_true]
    exact mul_nonneg hB (Real.rpow_nonneg le_rfl _)
  · have hr : 0 < ‖h‖ := norm_pos_iff.mpr hzero
    by_cases hsmall : ‖h‖ ≤ 1
    · simp only [F, if_pos hsmall]
      rw [Real.rpow_sub hr, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hnear h hsmall) (Real.rpow_nonneg hr.le _)
    · simp only [F, if_neg hsmall]
      rw [Real.rpow_neg hr.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hfar h) (Real.rpow_nonneg hr.le _)

theorem integrable_ordered_displacement_kernel {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p s : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hs₁ : s < 1) :
    Integrable (fun z : TestSpace m × TestSpace m =>
      |f (z.1 + z.2) - f z.1| ^ p / ‖z.2‖ ^ ((m : ℝ) + 1 + s * p))
      ((volume : Measure (TestSpace m)).prod volume) := by
  let d : ℝ := (m : ℝ) + 1 + s * p
  let G (z : TestSpace m × TestSpace m) := |f (z.1 + z.2) - f z.1| ^ p / ‖z.2‖ ^ d
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hI := integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure (TestSpace m)))
    hf.continuous hcs hp0
  have hdif : Measurable (fun z : TestSpace m × TestSpace m => f (z.1 + z.2) - f z.1) :=
    (hf.continuous.measurable.comp (measurable_fst.add measurable_snd)).sub
      (hf.continuous.measurable.comp measurable_fst)
  have hme : Measurable G :=
    ((continuous_abs.measurable.comp hdif).pow measurable_const).div
      ((measurable_norm.comp measurable_snd).pow measurable_const)
  refine (integrable_prod_iff' hme.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun h =>
      (translated_power_integral_bound volume hf.continuous hp0.le hI h).1.div_const (‖h‖ ^ d)
  · have hEq (x h : TestSpace m) :
        ‖G (x, h)‖ = |f (x + h) - f x| ^ p / ‖h‖ ^ d := by
      rw [Real.norm_eq_abs]
      exact abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    simp_rw [hEq, integral_div]
    exact integrable_displacement_kernel hf hcs hp hs hs₁

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology NNReal

namespace SobolevSharp

/-- Polar integration with the radius as the outer variable. -/
theorem integral_radius_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) *
      (∫ w : sphere (0 : E) 1, f (r • (w : E)) ∂μ.toSphere) := by
  let d := Module.finrank ℝ E - 1
  let polar := homeomorphUnitSphereProd E
  let g : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ := fun z => f (polar.symm z).val
  have hset : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton _).compl
  have hcomp : g ∘ polar = (f ∘ Subtype.val : ({0}ᶜ : Set E) → ℝ) := by
    funext x
    simp [g]
  have hrestricted : Integrable (f ∘ Subtype.val : ({0}ᶜ : Set E) → ℝ) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hset).mp hf.integrableOn
  have hpreserving : MeasurePreserving polar (μ.comap Subtype.val)
      (μ.toSphere.prod (Measure.volumeIoiPow d)) :=
    μ.measurePreserving_homeomorphUnitSphereProd
  have hme : MeasurableEmbedding polar := Homeomorph.measurableEmbedding polar
  have hg : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow d)) := by
    apply (hpreserving.integrable_comp_emb hme).mp
    rwa [hcomp]
  calc
    (∫ x, f x ∂μ) = ∫ x : ({0}ᶜ : Set E), f x.val ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap hset f, restrict_compl_singleton]
    _ = ∫ z, g z ∂μ.toSphere.prod (Measure.volumeIoiPow d) := by
      simpa [g] using hpreserving.integral_comp hme g
    _ = ∫ r, ∫ w, g (w, r) ∂μ.toSphere ∂Measure.volumeIoiPow d := integral_prod_symm g hg
    _ = _ := by
      simp only [g, polar, homeomorphUnitSphereProd_symm_apply_coe,
        Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · rw [integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r ^ d) • ∫ w : sphere (0 : E) 1,
            f (r • (w : E)) ∂μ.toSphere)]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
      · fun_prop

/-- Translate ordered pairs to displacements, use polar coordinates, and divide
each radial finite difference by its radius. -/
theorem test_energy_eq_radial {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p s : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hs₁ : s < 1) :
    (∫ x, ∫ y, |f x - f y| ^ p / ‖x - y‖ ^ ((m : ℝ) + 1 + s * p)) =
      ∫ r in Ioi (0 : ℝ), r ^ (p * (1 - s) - 1) * averagedTestProfile f p r := by
  let d : ℝ := (m : ℝ) + 1 + s * p
  let G (x h : TestSpace m) := |f (x + h) - f x| ^ p / ‖h‖ ^ d
  have hG : Integrable (uncurry G) ((volume : Measure (TestSpace m)).prod volume) :=
    integrable_ordered_displacement_kernel hf hcs hp hs hs₁
  have hdim : Module.finrank ℝ (TestSpace m) - 1 = m := by simp [TestSpace]
  calc
    _ = ∫ x, ∫ y, G x (y - x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          have hxy : x + (y - x) = y := by abel
          simp only [G, d, hxy, norm_sub_rev y x, abs_sub_comm (f y) (f x)]
    _ = ∫ h, ∫ x, G x h := integral_pair_sub_swap volume hG
    _ = ∫ h, displacementKernel f p s h := by
      simp only [G, d, displacementKernel, shiftMass, integral_div]
    _ = ∫ r in Ioi (0 : ℝ), r ^ m * (∫ w : UnitDirections m,
        displacementKernel f p s (r • (w : TestSpace m)) ∂directionSurface m) := by
      simpa only [hdim, directionSurface] using integral_radius_first volume
        (integrable_displacement_kernel hf hcs hp hs hs₁)
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hr0 : 0 < r := mem_Ioi.mp hr
      have hray (w : UnitDirections m) :
          displacementKernel f p s (r • (w : TestSpace m)) =
            r ^ (p - d) * rayTestProfile f p (w : TestSpace m) r := by
        have hw : ‖(w : TestSpace m)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
        rw [displacementKernel, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hr0,
          rayTestProfile_eq_shiftMass_div f p _ hr0, Real.rpow_sub hr0]
        change shiftMass f p (r • (w : TestSpace m)) / r ^ d =
          (r ^ p / r ^ d) * (shiftMass f p (r • (w : TestSpace m)) / r ^ p)
        field_simp [(Real.rpow_pos_of_pos hr0 p).ne', (Real.rpow_pos_of_pos hr0 d).ne']
      simp only [hray, integral_const_mul, averagedTestProfile, ← mul_assoc]
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0,
        show (m : ℝ) + (p - d) = p * (1 - s) - 1 by dsimp [d]; ring]

/-- Bourgain–Brezis–Mironescu limit for the ordered-pair energy used by the target. -/
theorem tendsto_fixed_test_energy {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p) :
    Tendsto (fun s : ℝ => (1 - s) *
        (∫ x, ∫ y, |f x - f y| ^ p / ‖x - y‖ ^ ((m : ℝ) + 1 + s * p)))
      (𝓝[<] (1 : ℝ))
      (𝓝 ((directionalGammaFactor m p / p) * ∫ x, ‖fderiv ℝ f x‖ ^ p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hparam : Tendsto (fun s : ℝ => p * (1 - s)) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun s : ℝ => p * (1 - s)) :=
        continuous_const.mul (continuous_const.sub continuous_id)
      have hcontAt : ContinuousAt (fun s : ℝ => p * (1 - s)) 1 := hcont.continuousAt
      simpa only [sub_self, mul_zero] using
        hcontAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hp0 (sub_pos.mpr hs)
  have hconstT : Tendsto (fun _ : ℝ => p⁻¹) (𝓝[<] (1 : ℝ)) (𝓝 (p⁻¹)) :=
    tendsto_const_nhds
  have hlim := hconstT.mul ((tendsto_averaged_test_profile hf hcs hp).comp hparam)
  have hconst : p⁻¹ * (directionalGammaFactor m p * ∫ x, ‖fderiv ℝ f x‖ ^ p) =
      (directionalGammaFactor m p / p) * ∫ x, ‖fderiv ℝ f x‖ ^ p := by ring
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)]
    with s hs₁ hs
  change p⁻¹ * (p * (1 - s) *
      (∫ r in Ioi (0 : ℝ), r ^ (p * (1 - s) - 1) * averagedTestProfile f p r)) = _
  rw [test_energy_eq_radial hf hcs hp hs hs₁]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hp0.ne', one_mul]

end SobolevSharp

open Filter Function MeasureTheory Set
open scoped Topology

namespace SobolevSharp

/-- The `p`-th power of a fixed compactly supported function's norm varies
continuously with its positive Lebesgue exponent. -/
theorem tendsto_test_normPower_of_exponents {ι E : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {q : ι → ℝ} {q₀ p : ℝ} (hq : Tendsto q l (𝓝 q₀)) (hq₀ : 0 < q₀) (hp : 0 < p)
    {f : E → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    Tendsto (fun j => (∫ x, |f x| ^ q j ∂μ) ^ (p / q j)) l
      (𝓝 ((∫ x, |f x| ^ q₀ ∂μ) ^ (p / q₀))) := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hf
  let M := max 1 B
  let majorant : E → ℝ := (tsupport f).indicator (fun _ => M ^ (q₀ + 1))
  have hmajorant : Integrable majorant μ := by
    have hfinite : μ (tsupport f) < ⊤ := IsCompact.measure_lt_top hcs
    apply (integrable_indicator_iff isClosed_closure.measurableSet).mpr
    exact integrableOn_const hfinite.ne
  have hmass : Tendsto (fun j => ∫ x, |f x| ^ q j ∂μ) l (𝓝 (∫ x, |f x| ^ q₀ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence majorant ?_ ?_ hmajorant ?_
    · exact Eventually.of_forall fun j =>
        ((continuous_abs.measurable.comp hf.measurable).pow measurable_const).aestronglyMeasurable
    · filter_upwards [hq.eventually (Ioo_mem_nhds hq₀ (lt_add_one q₀))] with j hj
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ tsupport f
      · rw [show majorant x = M ^ (q₀ + 1) from indicator_of_mem hx _,
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hbound : |f x| ≤ M := by
          rw [← Real.norm_eq_abs]
          exact (hB x).trans (le_max_right _ _)
        exact (Real.rpow_le_rpow (abs_nonneg _) hbound hj.1.le).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hj.2.le)
      · have hz : f x = 0 := by
          by_contra hn
          exact hx (subset_closure (mem_support.mpr hn))
        simp only [majorant, indicator_of_notMem hx, hz, abs_zero, Real.zero_rpow hj.1.ne', norm_zero,
          le_refl]
    · exact Eventually.of_forall fun x => tendsto_const_nhds.rpow hq (Or.inr hq₀)
  exact hmass.rpow (tendsto_const_nhds.div hq hq₀.ne') (Or.inr (div_pos hp hq₀))

end SobolevSharp

open Filter Set
open scoped Topology

namespace SobolevSharp

/-- Positivity of the limiting norm of one fixed test suffices to compare its
limiting quotient with the eventual infimum. -/
theorem eventually_energyInf_lt {ι α : Type*} {l : Filter ι} {P : α → Prop}
    {N E : ι → α → ℝ} {N₀ E₀ : α → ℝ} {κ c : ℝ}
    (hκ : 0 < κ) (htest : ∃ x, P x ∧ 0 < N₀ x)
    (hEnonneg : ∀ᶠ j in l, ∀ x, P x → 0 ≤ E j x)
    (hN : ∀ x, P x → Tendsto (fun j => N j x) l (𝓝 (N₀ x)))
    (hE : ∀ x, P x → Tendsto (fun j => E j x) l (𝓝 (κ * E₀ x)))
    (hc : κ * sInf {r : ℝ | ∃ x, P x ∧ 0 < N₀ x ∧ r = E₀ x / N₀ x} < c) :
    ∀ᶠ j in l, sInf {r : ℝ | ∃ x, P x ∧ 0 < N j x ∧ r = E j x / N j x} < c := by
  let R₀ : Set ℝ := {r | ∃ x, P x ∧ 0 < N₀ x ∧ r = E₀ x / N₀ x}
  have hR₀ : R₀.Nonempty := by
    obtain ⟨x, hx, hn⟩ := htest
    exact ⟨E₀ x / N₀ x, x, hx, hn, rfl⟩
  have hc' : sInf R₀ < c / κ := (lt_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hc)
  obtain ⟨r, ⟨x, hx, hn, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hR₀ hc'
  have hratio : (κ * E₀ x) / N₀ x < c := by
    rw [mul_div_assoc]
    simpa only [mul_comm] using (lt_div_iff₀ hκ).mp hr
  have hlim := (hE x hx).div (hN x hx) hn.ne'
  filter_upwards [hEnonneg, (hN x hx).eventually (Ioi_mem_nhds hn),
    hlim.eventually (Iio_mem_nhds hratio)] with j hEn hnpos hj
  have hbelow : BddBelow {r : ℝ | ∃ y, P y ∧ 0 < N j y ∧ r = E j y / N j y} := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, hy, hNy, rfl⟩
    exact div_nonneg (hEn y hy) hNy.le
  exact (csInf_le hbelow ⟨x, hx, hnpos, rfl⟩).trans_lt hj

end SobolevSharp

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace SobolevSharp

open OMA.S_mo_426636

theorem bbmFactor_succ (m : ℕ) (p : ℝ) :
    bbmFactor (m + 1) p = directionalGammaFactor m p / p := by
  simp only [bbmFactor, directionalGammaFactor, Nat.cast_succ, add_sub_cancel_right, div_div]
  rw [mul_comm p]

theorem tendsto_canonical_fixed_test_energy {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {f : Space n → ℝ} (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) :
    Tendsto (fun s : ℝ => fractionalEnergy p s f) (𝓝[<] (1 : ℝ))
      (𝓝 (bbmFactor n p * gradientEnergy p f)) := by
  cases n with
  | zero => omega
  | succ m =>
    simpa only [fractionalEnergy, gradientEnergy, Nat.cast_succ, bbmFactor_succ] using
      tendsto_fixed_test_energy (m := m) hf hcs hp

theorem tendsto_canonical_fixed_test_norm {n : ℕ} {p : ℝ} (hp : 0 < p) (hpn : p < n)
    {f : Space n → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    Tendsto (fun s : ℝ => normPower p (critical n p s) f) (𝓝[<] (1 : ℝ))
      (𝓝 (normPower p (critical n p 1) f)) := by
  have hden : 0 < (n : ℝ) - 1 * p := by simpa only [one_mul] using sub_pos.mpr hpn
  have hq₀ : 0 < critical n p 1 := div_pos (mul_pos (hp.trans hpn) hp) hden
  have hcont : ContinuousAt (critical n p) (1 : ℝ) := by
    unfold critical
    exact continuousAt_const.div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hden.ne'
  exact tendsto_test_normPower_of_exponents
    (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))) hq₀ hp hf hcs

theorem bbmFactor_pos {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    0 < bbmFactor n p := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold bbmFactor
  exact div_pos
    (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos hp (Real.Gamma_pos_of_pos (by positivity)))

theorem exists_positive_test_norm (n : ℕ) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ f : Space n → ℝ, (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hd : ContDiff ℝ ∞ (b : Space n → ℝ) := b.contDiff
  have hf := hd.continuous
  have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hcont : Continuous (fun x : Space n => |b x| ^ q) := by
    simpa only [Real.norm_eq_abs] using hf.norm.rpow_const (fun _ => Or.inr hq.le)
  have hint := integrable_abs_rpow_of_hasCompactSupport
    (μ := (volume : Measure (Space n))) hf b.hasCompactSupport hq
  have hpos : 0 < ∫ x : Space n, |b x| ^ q :=
    integral_pos_of_integrable_nonneg_nonzero hcont hint
      (fun x => Real.rpow_nonneg (abs_nonneg (b x)) q) (x := 0) (by simp [hb])
  exact ⟨b, ⟨hd, b.hasCompactSupport⟩, Real.rpow_pos_of_pos hpos _⟩

/-- The fixed-test limits give the upper bound for the infimum of normalized energies. -/
theorem eventually_canonical_energyInf_lt {n : ℕ} {p c : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : bbmFactor n p * sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
        r = gradientEnergy p f / normPower p (critical n p 1) f} < c) :
    ∀ᶠ s in 𝓝[<] (1 : ℝ), sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
        r = fractionalEnergy p s f / normPower p (critical n p s) f} < c := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (hp₀.trans hpn)
  have hq : 0 < critical n p 1 := by
    unfold critical
    rw [one_mul]
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr hpn)
  apply eventually_energyInf_lt (bbmFactor_pos hn hp₀) (exists_positive_test_norm n p hq) _ _ _ hc
  · filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ))] with s hs f _
    exact mul_nonneg (sub_nonneg.mpr (mem_Iio.mp hs).le)
      (integral_nonneg fun x => integral_nonneg fun y =>
        div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  · exact fun _ hf => tendsto_canonical_fixed_test_norm hp₀ hpn hf.1.continuous hf.2
  · exact fun _ hf => tendsto_canonical_fixed_test_energy hn hp hf.1 hf.2

end SobolevSharp

theorem OMA.solution : OMA.R_mo_426636_R1.H1 := by
  intro n p hp hpn classicalRatios fractionalRatios c hc
  exact SobolevSharp.eventually_canonical_energyInf_lt hp hpn hc
