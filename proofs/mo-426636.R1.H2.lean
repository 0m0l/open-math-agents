import OMAReductions.R_mo_426636_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

namespace V2MO426636



open Filter MeasureTheory Set
open scoped Topology

namespace SobolevSharp

theorem radial_power_integral {δ u : ℝ} (hu : 0 < u) :
    (∫ r in (0 : ℝ)..δ, r ^ (u - 1)) = δ ^ u / u := by
  rw [integral_rpow (Or.inl (by linarith : -1 < u - 1)), sub_add_cancel,
    Real.zero_rpow hu.ne', sub_zero]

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

end SobolevSharp
open Filter MeasureTheory Set
open scoped Topology

namespace SobolevSharp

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
open Function MeasureTheory
open scoped NNReal

namespace SobolevSharp

private theorem abs_add_rpow_two {a b p : ℝ} (hp : 1 ≤ p) :
    |a + b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow
    (⟨|a|, abs_nonneg a⟩ : ℝ≥0) (⟨|b|, abs_nonneg b⟩ : ℝ≥0) hp
  calc
    _ ≤ (|a| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (by linarith)
    _ ≤ _ := by exact_mod_cast h

theorem translated_power_double {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableAdd E] (μ : Measure E) [μ.IsAddRightInvariant]
    {f : E → ℝ} (hf : Continuous f) {p : ℝ} (hp : 1 ≤ p)
    (hI : Integrable (fun x => |f x| ^ p) μ) (z : E) :
    (∫ x, |f (x + (z + z)) - f x| ^ p ∂μ) ≤
      (2 : ℝ) ^ p * ∫ x, |f (x + z) - f x| ^ p ∂μ := by
  have hp0 : 0 ≤ p := by linarith
  let A (x : E) := |f (x + z) - f x| ^ p
  have hA : Integrable A μ := (translated_power_integral_bound μ hf hp0 hI z).1
  have hshift : Integrable (fun x => A (x + z)) μ :=
    (measurePreserving_add_right μ z).integrable_comp_of_integrable hA
  have hsum : Integrable (fun x => (2 : ℝ) ^ (p - 1) * (A (x + z) + A x)) μ :=
    (hshift.add hA).const_mul _
  have hpoint (x : E) : |f (x + (z + z)) - f x| ^ p ≤
      (2 : ℝ) ^ (p - 1) * (A (x + z) + A x) := by
    have hsplit :
        f (x + (z + z)) - f x =
          (f ((x + z) + z) - f (x + z)) + (f (x + z) - f x) := by
      rw [← add_assoc]
      ring
    rw [hsplit]
    exact abs_add_rpow_two hp
  have hcoeff : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    calc
      _ = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
  calc
    _ ≤ ∫ x, (2 : ℝ) ^ (p - 1) * (A (x + z) + A x) ∂μ :=
      integral_mono (translated_power_integral_bound μ hf hp0 hI (z + z)).1 hsum hpoint
    _ = _ := by
      rw [integral_const_mul, integral_add hshift hA, integral_add_right_eq_self (μ := μ) A z,
        ← two_mul, ← mul_assoc, hcoeff]

theorem normalized_dyadic_geometric_bound {p s J : ℝ} (hp : 0 < p) (hs : s < 1)
    (hJ : 0 ≤ J) :
    J / (p * Real.log 2) ≤
      (1 - s) * ∑' j : ℕ, J * Real.exp (-(p * (1 - s) * Real.log 2)) ^ j := by
  let a := p * (1 - s) * Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hspos : 0 < 1 - s := sub_pos.mpr hs
  have ha : 0 < a := mul_pos (mul_pos hp hspos) hlog
  have hratio : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have hden : 0 < 1 - Real.exp (-a) := sub_pos.mpr hratio
  have hcompare : 1 - Real.exp (-a) ≤ a := by
    linarith [Real.add_one_le_exp (-a)]
  change _ ≤ (1 - s) * ∑' j : ℕ, J * Real.exp (-a) ^ j
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le hratio]
  calc
    _ = ((1 - s) * J) / a := by
      dsimp [a]
      field_simp [hp.ne', hspos.ne', hlog.ne']
    _ ≤ ((1 - s) * J) / (1 - Real.exp (-a)) :=
      div_le_div_of_nonneg_left (mul_nonneg hspos.le hJ) hden hcompare
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]

theorem adjacent_level_sum_lower_bound (b : ℤ → ℝ) (hb : ∀ k, 0 ≤ b k)
    {a : ℝ} (ha : 0 ≤ a) (hs : Summable b) (hS : 0 < ∑' k, b k)
    (hzero : ∀ k, b k = 0 → b (k + 1) = 0)
    (hweighted : Summable (fun k : ℤ => b (k + 1) * b k ^ (-a))) :
    (∑' k, b k) ^ (1 - a) ≤ ∑' k : ℤ, b (k + 1) * b k ^ (-a) := by
  let S := ∑' k, b k
  let shift := Equiv.addRight (1 : ℤ)
  have hss : Summable (fun k : ℤ => b (k + 1)) := shift.summable_iff.mpr hs
  have hsum : (∑' k : ℤ, b (k + 1)) = S := shift.tsum_eq b
  have hterm (k : ℤ) : b (k + 1) * S ^ (-a) ≤ b (k + 1) * b k ^ (-a) := by
    by_cases hz : b k = 0
    · simp [hzero k hz]
    · have hpos : 0 < b k := lt_of_le_of_ne (hb k) (Ne.symm hz)
      have hle : b k ≤ S := hs.le_tsum k (fun j _ => hb j)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr ha)) (hb (k + 1))
  change S ^ (1 - a) ≤ _
  calc
    _ = S * S ^ (-a) := by rw [sub_eq_add_neg, Real.rpow_add hS, Real.rpow_one]
    _ = ∑' k : ℤ, b (k + 1) * S ^ (-a) := by rw [tsum_mul_right, hsum]
    _ ≤ _ := (hss.mul_right _).tsum_le_tsum hterm hweighted

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

theorem radial_kernel_scaling {D : ℝ → ℝ} {p s : ℝ}
    (hD : ∀ r > 0, D (2 * r) ≤ (2 : ℝ) ^ p * D r) {r : ℝ} (hr : 0 < r) :
    (2 : ℝ) ^ (1 - p * (1 - s)) * ((2 * r) ^ (-1 - s * p) * D (2 * r)) ≤
      r ^ (-1 - s * p) * D r := by
  have htwo : 0 < (2 : ℝ) := by norm_num
  calc
    _ ≤ (2 : ℝ) ^ (1 - p * (1 - s)) * ((2 * r) ^ (-1 - s * p) * (2 ^ p * D r)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hD r hr) (Real.rpow_nonneg (mul_nonneg htwo.le hr.le) _))
        (Real.rpow_nonneg htwo.le _)
    _ = _ := by
      rw [Real.mul_rpow htwo.le hr.le]
      have hfactor : (2 : ℝ) ^ (1 - p * (1 - s)) * 2 ^ (-1 - s * p) * 2 ^ p = 1 := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo,
          show (1 - p * (1 - s)) + (-1 - s * p) + p = 0 by ring, Real.rpow_zero]
      calc
        _ = ((2 : ℝ) ^ (1 - p * (1 - s)) * 2 ^ (-1 - s * p) * 2 ^ p) *
            (r ^ (-1 - s * p) * D r) := by ring
        _ = _ := by rw [hfactor, one_mul]

theorem dyadic_annulus_step {K : ℝ → ℝ} {a R : ℝ} (hR : 0 < R)
    (hI : IntegrableOn K (Ioi 0))
    (hscale : ∀ r > 0, (2 : ℝ) ^ (1 - a) * K (2 * r) ≤ K r) :
    (2 : ℝ) ^ (-a) * (∫ r in Ioc R (2 * R), K r) ≤ ∫ r in Ioc (R / 2) R, K r := by
  have hlarge : R ≤ 2 * R := by linarith
  have hsmall : R / 2 ≤ R := by linarith
  have hlargeI : IntegrableOn K (Ioc R (2 * R)) :=
    hI.mono_set fun _ hx => hR.trans hx.1
  have hsmallI : IntegrableOn K (Ioc (R / 2) R) :=
    hI.mono_set fun _ hx => (half_pos hR).trans hx.1
  have hscaleI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hlarge).mpr hlargeI
  have hcompI : IntegrableOn (fun r => K (2 * r)) (Ioc (R / 2) R) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hsmall).mp
    simpa only [mul_div_cancel_left₀ R (by norm_num : (2 : ℝ) ≠ 0)] using hscaleI.comp_mul_left (c := 2)
  have hsub : (∫ r in Ioc R (2 * R), K r) = 2 * ∫ r in Ioc (R / 2) R, K (2 * r) := by
    rw [← intervalIntegral.integral_of_le hlarge, ← intervalIntegral.integral_of_le hsmall,
      intervalIntegral.mul_integral_comp_mul_left]
    congr 1
    ring
  have hfactor : (2 : ℝ) ^ (-a) * 2 = 2 ^ (1 - a) := by
    calc
      _ = (2 : ℝ) ^ (-a) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -a + 1 = 1 - a by ring]
  calc
    _ = (2 : ℝ) ^ (1 - a) * ∫ r in Ioc (R / 2) R, K (2 * r) := by
      rw [hsub, ← mul_assoc, hfactor]
    _ = ∫ r in Ioc (R / 2) R, (2 : ℝ) ^ (1 - a) * K (2 * r) := by rw [integral_const_mul]
    _ ≤ _ := setIntegral_mono_on (hcompI.const_mul _) hsmallI measurableSet_Ioc
      fun r hr => hscale r ((half_pos hR).trans hr.1)

theorem normalized_dyadic_annular_control {K : ℝ → ℝ} {p s R : ℝ} (hp : 0 < p) (hs : s < 1)
    (hR : 0 < R) (hI : IntegrableOn K (Ioi 0)) (hnonneg : ∀ r > 0, 0 ≤ K r)
    (hscale : ∀ r > 0, (2 : ℝ) ^ (1 - p * (1 - s)) * K (2 * r) ≤ K r) :
    (∫ r in Ioc R (2 * R), K r) / (p * Real.log 2) ≤ (1 - s) * ∫ r in Ioi (0 : ℝ), K r := by
  let a := p * (1 - s)
  let u := Real.exp (-(a * Real.log 2))
  let radius (j : ℕ) := R / (2 : ℝ) ^ j
  let annulus (j : ℕ) := Ioc (radius j) (2 * radius j)
  let J (j : ℕ) := ∫ r in annulus j, K r
  have hpos (j : ℕ) : 0 < radius j := div_pos hR (pow_pos (by norm_num) _)
  have hmono : Antitone radius := fun i j hij =>
    div_le_div_of_nonneg_left hR.le (pow_pos (by norm_num) _) (pow_le_pow_right₀ (by norm_num) hij)
  have hnext (j : ℕ) : radius (j + 1) = radius j / 2 := by
    dsimp [radius]
    rw [pow_succ, div_div]
  have hupper (j : ℕ) : 2 * radius (j + 1) = radius j := by rw [hnext]; ring
  have hbefore {i j : ℕ} (hij : i < j) : Disjoint (annulus i) (annulus j) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    refine Set.disjoint_left.mpr fun r hr ht => ?_
    have hle : r ≤ radius i := ht.2.trans ((hupper k).le.trans (hmono (show i ≤ k by omega)))
    exact (not_lt_of_ge hle) hr.1
  have hdisjoint : Pairwise (Disjoint on annulus) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hbefore h
    · exact (hbefore h).symm
  have hsubset : (⋃ j, annulus j) ⊆ Ioi 0 := by
    intro r hr
    obtain ⟨j, hj⟩ := mem_iUnion.mp hr
    exact (hpos j).trans hj.1
  have hJ0 : 0 ≤ J 0 := setIntegral_nonneg measurableSet_Ioc fun r hr =>
    hnonneg r ((hpos 0).trans hr.1)
  have hratio : (2 : ℝ) ^ (-a) = u := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp [u]
    congr 1
    ring
  have hjnext (j : ℕ) : u * J j ≤ J (j + 1) := by
    have h := dyadic_annulus_step (hpos j) hI hscale
    rw [hratio] at h
    simp only [J, annulus]
    rwa [hupper j, hnext j]
  have hjcompare (j : ℕ) : J 0 * u ^ j ≤ J j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, mul_comm (J 0 * u ^ j)]
      exact (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans (hjnext j)
  have hsum : HasSum J (∫ r in ⋃ j, annulus j, K r) :=
    hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdisjoint (hI.mono_set hsubset)
  have hu : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (mul_pos (mul_pos hp (sub_pos.mpr hs)) (Real.log_pos (by norm_num))))
  have hgeom : Summable (fun j : ℕ => J 0 * u ^ j) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hu).mul_left _
  have hnonneg_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using hnonneg r hr
  have hbase : J 0 = ∫ r in Ioc R (2 * R), K r := by simp [J, annulus, radius]
  rw [← hbase]
  calc
    _ ≤ (1 - s) * ∑' j : ℕ, J 0 * u ^ j := normalized_dyadic_geometric_bound hp hs hJ0
    _ ≤ (1 - s) * ∑' j : ℕ, J j :=
      mul_le_mul_of_nonneg_left (hgeom.tsum_le_tsum hjcompare hsum.summable) (sub_nonneg.mpr hs.le)
    _ ≤ _ := by
      rw [hsum.tsum_eq]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hI hnonneg_ae
        (Eventually.of_forall hsubset)) (sub_nonneg.mpr hs.le)

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped NNReal

namespace SobolevSharp

theorem integrable_radius_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ} (hf : Integrable f μ) :
    IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) *
      ∫ w : sphere (0 : E) 1, f (r • (w : E)) ∂μ.toSphere) (Ioi 0) := by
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
  have hg : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow d)) := by
    apply (hpreserving.integrable_comp_emb (Homeomorph.measurableEmbedding polar)).mp
    rwa [hcomp]
  let weight (r : Ioi (0 : ℝ)) := Real.toNNReal ((r : ℝ) ^ d)
  have hweight : Measurable weight := by dsimp [weight]; fun_prop
  have hweighted : Integrable (fun r : Ioi (0 : ℝ) =>
      (weight r : ℝ) • ∫ w : sphere (0 : E) 1, g (w, r) ∂μ.toSphere)
      ((volume : Measure ℝ).comap Subtype.val) := by
    apply (integrable_withDensity_iff_integrable_coe_smul hweight).mp
    simpa only [weight, Measure.volumeIoiPow, ENNReal.ofReal] using hg.integral_prod_right
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  refine hweighted.congr (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, weight, Real.coe_toNNReal _ (pow_nonneg r.property.out.le _),
    smul_eq_mul, g, polar, homeomorphUnitSphereProd_symm_apply_coe, d]

noncomputable def angularShiftMass {m : ℕ} (f : TestSpace m → ℝ) (p r : ℝ) : ℝ :=
  ∫ w : UnitDirections m, shiftMass f p (r • (w : TestSpace m)) ∂directionSurface m

theorem angularShiftMass_double {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p) (r : ℝ) :
    angularShiftMass f p (2 * r) ≤ (2 : ℝ) ^ p * angularShiftMass f p r := by
  have : IsFiniteMeasure (directionSurface m) := by unfold directionSurface; infer_instance
  obtain ⟨B, _, hB⟩ := shiftMass_bound hf hcs hp
  have hA (t : ℝ) : Integrable (fun w : UnitDirections m => shiftMass f p (t • (w : TestSpace m)))
      (directionSurface m) := by
    have hts : Measurable (fun _ : UnitDirections m => t) := measurable_const
    have hme := (shiftMass_measurable hf p).comp (hts.smul measurable_subtype_coe)
    refine (integrable_const B).mono' hme.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (shiftMass_nonneg f p _)]
    exact hB _
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hI := integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure (TestSpace m))) hf hcs hp₀
  unfold angularShiftMass
  rw [← integral_const_mul]
  refine integral_mono (hA (2 * r)) ((hA r).const_mul _) fun w => ?_
  have hdouble : (2 * r) • (w : TestSpace m) = r • (w : TestSpace m) + r • (w : TestSpace m) := by
    rw [two_mul, add_smul]
  rw [hdouble]
  exact translated_power_double volume hf hp.le hI _

theorem fractional_annulus_le_normalized_displacement {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p s R : ℝ} (hp : 1 < p) (hs : s < 1)
    (hR : 0 < R) (hint : Integrable (displacementKernel f p s)) :
    (∫ h in {h : TestSpace m | ‖h‖ ∈ Ioc R (2 * R)}, displacementKernel f p s h) /
        (p * Real.log 2) ≤ (1 - s) * ∫ h, displacementKernel f p s h := by
  let A : Set (TestSpace m) := {h | ‖h‖ ∈ Ioc R (2 * R)}
  let K (r : ℝ) := r ^ (-1 - s * p) * angularShiftMass f p r
  let G := displacementKernel f p s
  have hdim : Module.finrank ℝ (TestSpace m) - 1 = m := by simp [TestSpace]
  have hnorm (r : ℝ) (hr : 0 < r) (w : UnitDirections m) : ‖r • (w : TestSpace m)‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp w.property, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hprofile (r : ℝ) (hr : 0 < r) :
      r ^ m * (∫ w : UnitDirections m, G (r • (w : TestSpace m)) ∂directionSurface m) = K r := by
    simp only [G, displacementKernel, hnorm r hr, integral_div, K, angularShiftMass]
    rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hr.le]
    rw [show (r ^ (m : ℝ)) * ((∫ w : UnitDirections m,
        shiftMass f p (r • (w : TestSpace m)) ∂directionSurface m) *
        r ^ (-((m : ℝ) + 1 + s * p))) = (r ^ (m : ℝ) * r ^ (-((m : ℝ) + 1 + s * p))) *
          (∫ w : UnitDirections m, shiftMass f p (r • (w : TestSpace m)) ∂directionSurface m) by ring]
    rw [← Real.rpow_add hr, show (m : ℝ) + (-((m : ℝ) + 1 + s * p)) = -1 - s * p by ring]
  have hKr : IntegrableOn K (Ioi 0) := by
    have h := integrable_radius_first (volume : Measure (TestSpace m)) hint
    rw [hdim] at h
    exact h.congr_fun (fun r hr => hprofile r hr) measurableSet_Ioi
  have hK0 (r : ℝ) (hr : 0 < r) : 0 ≤ K r :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg (fun _ => shiftMass_nonneg f p _))
  have hscale (r : ℝ) (hr : 0 < r) : (2 : ℝ) ^ (1 - p * (1 - s)) * K (2 * r) ≤ K r :=
    radial_kernel_scaling (fun r _ => angularShiftMass_double hf hcs hp r) hr
  have hfull : (∫ h, G h) = ∫ r in Ioi (0 : ℝ), K r := by
    rw [integral_radius_first (volume : Measure (TestSpace m)) hint, hdim]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => hprofile r hr
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioc
  have hsubset : Ioc R (2 * R) ⊆ Ioi 0 := fun _ h => hR.trans h.1
  have hann : (∫ h in A, G h) = ∫ r in Ioc R (2 * R), K r := by
    rw [← integral_indicator hA, integral_radius_first (volume : Measure (TestSpace m)) (hint.indicator hA), hdim]
    conv_rhs => rw [← Set.inter_eq_right.mpr hsubset, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    change r ^ m * (∫ w : UnitDirections m, A.indicator G (r • (w : TestSpace m)) ∂directionSurface m) =
      (Ioc R (2 * R)).indicator K r
    by_cases h : r ∈ Ioc R (2 * R)
    · have hremove (w : UnitDirections m) : A.indicator G (r • (w : TestSpace m)) = G (r • (w : TestSpace m)) := by
        exact indicator_of_mem (by simpa [A, hnorm r hr w] using h) _
      simp only [indicator_of_mem h, hremove]
      exact hprofile r hr
    · have hzero (w : UnitDirections m) : A.indicator G (r • (w : TestSpace m)) = 0 := by
        exact indicator_of_notMem (by simpa [A, hnorm r hr w] using h) _
      simp only [indicator_of_notMem h, hzero, integral_zero, mul_zero]
  change (∫ h in A, G h) / (p * Real.log 2) ≤ (1 - s) * ∫ h, G h
  rw [hann, hfull]
  exact normalized_dyadic_annular_control (zero_lt_one.trans hp) hs hR hKr hK0 hscale

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped NNReal

namespace SobolevSharp

theorem measureReal_sdiff_preimage_ge {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {T : E → E} {A D : Set E} (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hAf : μ A ≠ ⊤) (hDf : μ D ≠ ⊤)
    (hlarge : 2 * μ.real A ≤ μ.real D) : μ.real A ≤ μ.real (D \ T ⁻¹' A) := by
  have hpre : μ (T ⁻¹' A) = μ A := by
    rw [← Measure.map_apply hT.measurable hA, hT.map_eq]
  have hpreal : μ.real (T ⁻¹' A) = μ.real A := by simp only [Measure.real, hpre]
  have hpref : μ (T ⁻¹' A) ≠ ⊤ := by simpa only [hpre] using hAf
  have hbad : μ.real (D ∩ T ⁻¹' A) ≤ μ.real A :=
    (measureReal_mono inter_subset_right hpref).trans_eq hpreal
  have hsum := measureReal_sdiff_add_inter (μ := μ) (s := D) (hT.measurable hA) hDf
  linarith

theorem measureReal_dyadic_annulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) :
    μ.real {h : E | ‖h‖ ∈ Ioc R (2 * R)} = R ^ Module.finrank ℝ E *
      (((2 : ℝ) ^ Module.finrank ℝ E - 1) * μ.real (ball (0 : E) 1)) := by
  have hset : {h : E | ‖h‖ ∈ Ioc R (2 * R)} = closedBall (0 : E) (2 * R) \ closedBall 0 R := by
    ext h
    simp only [Set.mem_ofPred_eq, mem_Ioc, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le, and_comm]
  have hfinite : μ (closedBall (0 : E) (2 * R)) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  rw [hset, measureReal_sdiff (closedBall_subset_closedBall (by linarith)) isClosed_closedBall.measurableSet hfinite,
    μ.addHaar_real_closedBall _ (by positivity), μ.addHaar_real_closedBall _ hR.le, mul_pow]
  ring

theorem exists_dyadic_annulus_of_double_measure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (hE : 0 < Module.finrank ℝ E) {a : ℝ} (ha : 0 < a) :
    ∃ R > 0, μ.real {h : E | ‖h‖ ∈ Ioc R (2 * R)} = 2 * a := by
  let d := Module.finrank ℝ E
  let C := ((2 : ℝ) ^ d - 1) * μ.real (ball (0 : E) 1)
  have hball : 0 < μ.real (ball (0 : E) 1) := by
    have hpos : 0 < μ (ball (0 : E) 1) :=
      isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)
    exact ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne
  have hC : 0 < C := mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) hE.ne')) hball
  let R := (2 * a / C) ^ (1 / (d : ℝ))
  have hbase : 0 < 2 * a / C := div_pos (by linarith) hC
  have hR : 0 < R := Real.rpow_pos_of_pos hbase _
  refine ⟨R, hR, ?_⟩
  rw [measureReal_dyadic_annulus μ hR]
  change R ^ d * C = 2 * a
  have hd : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hE).ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le, one_div_mul_cancel hd, Real.rpow_one,
    div_mul_cancel₀ _ hC.ne']

end SobolevSharp

open Finset
open scoped BigOperators

namespace SobolevSharp

noncomputable def dyadicLevelCut (k : ℤ) (t : ℝ) : ℝ :=
  min (max (t - (2 : ℝ) ^ k) 0) ((2 : ℝ) ^ k)

theorem monotone_dyadicLevelCut (k : ℤ) : Monotone (dyadicLevelCut k) :=
  fun _ _ hab => min_le_min_right _ (max_le_max_right _ (sub_le_sub_right hab _))

theorem dyadicLevelCut_eq_min_sub (k : ℤ) (t : ℝ) :
    dyadicLevelCut k t = min t ((2 : ℝ) ^ (k + 1)) - min t ((2 : ℝ) ^ k) := by
  let a := (2 : ℝ) ^ k
  have ha : 0 < a := zpow_pos (by norm_num) _
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
  change min (max (t - a) 0) a = min t (a * 2) - min t a
  by_cases h₁ : t ≤ a
  · rw [max_eq_right (sub_nonpos.mpr h₁), min_eq_left ha.le,
      min_eq_left (show t ≤ a * 2 by linarith), min_eq_left h₁, sub_self]
  · have h₁' : a ≤ t := le_of_lt (lt_of_not_ge h₁)
    rw [max_eq_left (sub_nonneg.mpr h₁'), min_eq_right h₁']
    by_cases h₂ : t ≤ a * 2
    · rw [min_eq_left (show t - a ≤ a by linarith), min_eq_left h₂]
    · rw [min_eq_right (show a ≤ t - a by linarith), min_eq_right (le_of_not_ge h₂)]
      ring

theorem sum_dyadicLevelCut_increment_le (S : Finset ℤ) {a b : ℝ} (hab : a ≤ b) :
    (∑ k ∈ S, (dyadicLevelCut k b - dyadicLevelCut k a)) ≤ b - a := by
  let D (k : ℤ) := min b ((2 : ℝ) ^ k) - min a ((2 : ℝ) ^ k)
  have hD₀ (k : ℤ) : 0 ≤ D k := sub_nonneg.mpr (min_le_min_right _ hab)
  have hD₁ (k : ℤ) : D k ≤ b - a := by
    change min b ((2 : ℝ) ^ k) - min a ((2 : ℝ) ^ k) ≤ b - a
    by_cases h : a ≤ (2 : ℝ) ^ k
    · rw [min_eq_left h]
      exact sub_le_sub_right (min_le_left _ _) _
    · have h' := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (h'.trans hab), sub_self]
      exact sub_nonneg.mpr hab
  have hcut (k : ℤ) : dyadicLevelCut k b - dyadicLevelCut k a = D (k + 1) - D k := by
    simp only [dyadicLevelCut_eq_min_sub, D]
    ring
  have hnonneg (k : ℤ) : 0 ≤ dyadicLevelCut k b - dyadicLevelCut k a :=
    sub_nonneg.mpr (monotone_dyadicLevelCut k hab)
  let N := S.sup Int.natAbs + 1
  have hbound : S ⊆ Finset.Ico (-(N : ℤ)) N := by
    intro k hk
    have h := Finset.le_sup (f := Int.natAbs) hk
    rw [Finset.mem_Ico]
    dsimp [N]
    omega
  calc
    _ ≤ ∑ k ∈ Finset.Ico (-(N : ℤ)) N, (dyadicLevelCut k b - dyadicLevelCut k a) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbound (fun k _ _ => hnonneg k)
    _ = -(∑ k ∈ Finset.Ico (-(N : ℤ)) N, (D k - D (k + 1))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hcut]; ring
    _ = D N - D (-(N : ℤ)) := by
      rw [sum_Ico_int_sub, neg_sub]
    _ ≤ _ := (sub_le_self _ (hD₀ _)).trans (hD₁ _)

theorem sum_dyadicLevelCut_power_le (S : Finset ℤ) {a b p : ℝ} (hp : 1 ≤ p) :
    (∑ k ∈ S, |dyadicLevelCut k b - dyadicLevelCut k a| ^ p) ≤ |b - a| ^ p := by
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  suffices ordered : ∀ {a b : ℝ}, a ≤ b →
      (∑ k ∈ S, |dyadicLevelCut k b - dyadicLevelCut k a| ^ p) ≤ |b - a| ^ p by
    rcases le_total a b with h | h
    · exact ordered h
    · simpa only [abs_sub_comm] using ordered h
  intro a b hab
  let δ (k : ℤ) := dyadicLevelCut k b - dyadicLevelCut k a
  have hδ (k : ℤ) : 0 ≤ δ k := sub_nonneg.mpr (monotone_dyadicLevelCut k hab)
  have hsum : ∑ k ∈ S, δ k ≤ b - a := sum_dyadicLevelCut_increment_le S hab
  have hpoint (k : ℤ) (hk : k ∈ S) : δ k ^ p ≤ δ k * (b - a) ^ (p - 1) := by
    by_cases hz : δ k = 0
    · simp [hz, Real.zero_rpow hp₀.ne']
    · have hpos : 0 < δ k := (hδ k).lt_of_ne (Ne.symm hz)
      have hδle := (Finset.single_le_sum (fun j _ => hδ j) hk).trans hsum
      calc
        _ = δ k ^ (1 + (p - 1)) := by congr 1; ring
        _ = δ k * δ k ^ (p - 1) := by rw [Real.rpow_add hpos, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hδ k) hδle (sub_nonneg.mpr hp)) (hδ k)
  change (∑ k ∈ S, |δ k| ^ p) ≤ |b - a| ^ p
  simp only [abs_of_nonneg (sub_nonneg.mpr hab), show ∀ k, |δ k| = δ k from fun k => abs_of_nonneg (hδ k)]
  calc
    _ ≤ ∑ k ∈ S, δ k * (b - a) ^ (p - 1) := Finset.sum_le_sum hpoint
    _ ≤ (b - a) * (b - a) ^ (p - 1) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (sub_nonneg.mpr hab) _)
    _ = _ := by
      rcases lt_or_eq_of_le hab with h | rfl
      · calc
          _ = (b - a) ^ (1 + (p - 1)) := by rw [Real.rpow_add (sub_pos.mpr h), Real.rpow_one]
          _ = _ := by congr 1; ring
      · simp [Real.zero_rpow hp₀.ne']

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped BigOperators

namespace SobolevSharp

noncomputable def levelCutFunction {E : Type*} (f : E → ℝ) (k : ℤ) (x : E) : ℝ :=
  dyadicLevelCut k |f x|

theorem continuous_levelCutFunction {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : Continuous f) (k : ℤ) : Continuous (levelCutFunction f k) := by
  unfold levelCutFunction dyadicLevelCut
  exact ((hf.abs.sub continuous_const).max continuous_const).min continuous_const

theorem hasCompactSupport_levelCutFunction {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hf : HasCompactSupport f) (k : ℤ) : HasCompactSupport (levelCutFunction f k) := by
  apply hf.comp_left (g := fun a : ℝ => dyadicLevelCut k |a|)
  have hk : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  simp [dyadicLevelCut, hk.le]

theorem levelCutFunction_eq_zero {E : Type*} {f : E → ℝ} {x : E} {k : ℤ}
    (hx : |f x| ≤ (2 : ℝ) ^ k) : levelCutFunction f k x = 0 := by
  have hk : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  unfold levelCutFunction dyadicLevelCut
  rw [max_eq_right (sub_nonpos.mpr hx), min_eq_left hk.le]

theorem levelCutFunction_eq_height {E : Type*} {f : E → ℝ} {x : E} {k : ℤ}
    (hx : (2 : ℝ) ^ (k + 1) ≤ |f x|) : levelCutFunction f k x = (2 : ℝ) ^ k := by
  have hk : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)] at hx
  unfold levelCutFunction dyadicLevelCut
  rw [min_eq_right ((show (2 : ℝ) ^ k ≤ |f x| - (2 : ℝ) ^ k by linarith).trans (le_max_left _ _))]

noncomputable def orderedDisplacementKernel {m : ℕ} (f : TestSpace m → ℝ) (p s : ℝ)
    (z : TestSpace m × TestSpace m) : ℝ :=
  |f (z.1 + z.2) - f z.1| ^ p / ‖z.2‖ ^ ((m : ℝ) + 1 + s * p)

theorem orderedDisplacementKernel_nonneg {m : ℕ} (f : TestSpace m → ℝ) (p s : ℝ)
    (z : TestSpace m × TestSpace m) : 0 ≤ orderedDisplacementKernel f p s z :=
  div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem measurable_orderedDisplacementKernel {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (p s : ℝ) : Measurable (orderedDisplacementKernel f p s) := by
  unfold orderedDisplacementKernel
  have hdif : Measurable (fun z : TestSpace m × TestSpace m => f (z.1 + z.2) - f z.1) :=
    (hf.measurable.comp (measurable_fst.add measurable_snd)).sub (hf.measurable.comp measurable_fst)
  exact ((continuous_abs.measurable.comp hdif).pow measurable_const).div
    ((measurable_norm.comp measurable_snd).pow measurable_const)

theorem sum_orderedLevelKernel_le {m : ℕ} (f : TestSpace m → ℝ) {p : ℝ} (hp : 1 ≤ p) (s : ℝ)
    (S : Finset ℤ) (z : TestSpace m × TestSpace m) :
    (∑ k ∈ S, orderedDisplacementKernel (levelCutFunction f k) p s z) ≤ orderedDisplacementKernel f p s z := by
  unfold orderedDisplacementKernel
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  exact (sum_dyadicLevelCut_power_le S hp).trans
    (Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) (zero_le_one.trans hp))

theorem integrable_orderedLevelKernel {m : ℕ} {f : TestSpace m → ℝ} (hf : Continuous f)
    {p s : ℝ} (hp : 1 ≤ p) (k : ℤ)
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    Integrable (orderedDisplacementKernel (levelCutFunction f k) p s)
      ((volume : Measure (TestSpace m)).prod volume) := by
  refine hI.mono' (measurable_orderedDisplacementKernel (continuous_levelCutFunction hf k) p s).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (orderedDisplacementKernel_nonneg _ _ _ _)]
  simpa only [Finset.sum_singleton] using sum_orderedLevelKernel_le f hp s {k} z

theorem integrable_displacement_of_ordered {m : ℕ} {f : TestSpace m → ℝ} {p s : ℝ}
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    Integrable (displacementKernel f p s) := by
  change Integrable (fun h => displacementKernel f p s h)
  simpa only [orderedDisplacementKernel, displacementKernel, shiftMass, integral_div] using hI.integral_prod_right

theorem integral_displacement_eq_prod {m : ℕ} {f : TestSpace m → ℝ} {p s : ℝ}
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    (∫ h, displacementKernel f p s h) =
      ∫ z, orderedDisplacementKernel f p s z ∂(volume : Measure (TestSpace m)).prod volume := by
  simpa only [orderedDisplacementKernel, displacementKernel, shiftMass, integral_div] using
    (integral_prod_symm _ hI).symm

theorem sum_displacementLevelEnergy_le {m : ℕ} {f : TestSpace m → ℝ} (hf : Continuous f)
    {p s : ℝ} (hp : 1 ≤ p) (hs : s ≤ 1) (S : Finset ℤ)
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    (∑ k ∈ S, (1 - s) * ∫ h, displacementKernel (levelCutFunction f k) p s h) ≤
      (1 - s) * ∫ h, displacementKernel f p s h := by
  let μ := (volume : Measure (TestSpace m)).prod (volume : Measure (TestSpace m))
  have hlevel (k : ℤ) (_ : k ∈ S) : Integrable (orderedDisplacementKernel (levelCutFunction f k) p s) μ :=
    integrable_orderedLevelKernel hf hp k hI
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs)
  calc
    _ = ∑ k ∈ S, ∫ z, orderedDisplacementKernel (levelCutFunction f k) p s z ∂μ :=
      Finset.sum_congr rfl fun k hk => integral_displacement_eq_prod (hlevel k hk)
    _ = ∫ z, ∑ k ∈ S, orderedDisplacementKernel (levelCutFunction f k) p s z ∂μ :=
      (integral_finsetSum S hlevel).symm
    _ ≤ ∫ z, orderedDisplacementKernel f p s z ∂μ :=
      integral_mono (integrable_finsetSum S hlevel) hI (sum_orderedLevelKernel_le f hp s S)
    _ = _ := (integral_displacement_eq_prod hI).symm

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

theorem integral_prod_ge_from_sections {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]
    {K : X × Y → ℝ} {B : Set X} {D : Set Y} {good : X → Set Y} {a c : ℝ}
    (hK : Integrable K (μ.prod ν)) (hK₀ : ∀ z, 0 ≤ K z) (hc : 0 ≤ c)
    (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤) (hDfin : ν D ≠ ⊤)
    (hgood : ∀ x, MeasurableSet (good x)) (hsub : ∀ x, good x ⊆ D)
    (hvol : ∀ x ∈ B, a ≤ ν.real (good x)) (hpoint : ∀ x ∈ B, ∀ y ∈ good x, c ≤ K (x, y)) :
    μ.real B * (a * c) ≤ ∫ y in D, ∫ x, K (x, y) ∂μ ∂ν := by
  have hKD : Integrable K (μ.prod (ν.restrict D)) :=
    hK.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hsections : ∀ᵐ x ∂μ, x ∈ B → a * c ≤ ∫ y in D, K (x, y) ∂ν := by
    filter_upwards [hKD.prod_right_ae] with x hx hxB
    have hxD : IntegrableOn (fun y => K (x, y)) D ν := hx
    have hcut : IntegrableOn (fun y => K (x, y)) (good x) ν := hxD.mono_set (hsub x)
    have hconst : IntegrableOn (fun _ : Y => c) (good x) ν :=
      integrableOn_const (measure_ne_top_of_subset (hsub x) hDfin)
    calc
      _ ≤ ν.real (good x) * c := mul_le_mul_of_nonneg_right (hvol x hxB) hc
      _ = ∫ y in good x, c ∂ν := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in good x, K (x, y) ∂ν := setIntegral_mono_on hconst hcut (hgood x) (hpoint x hxB)
      _ ≤ _ := setIntegral_mono_set hxD (Eventually.of_forall fun y => hK₀ (x, y))
        (Eventually.of_forall (hsub x))
  calc
    _ = ∫ x in B, (a * c) ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in B, (∫ y in D, K (x, y) ∂ν) ∂μ :=
      setIntegral_mono_on_ae (integrableOn_const hBfin) hKD.integral_prod_left.integrableOn hB hsections
    _ ≤ ∫ x, (∫ y in D, K (x, y) ∂ν) ∂μ :=
      setIntegral_le_integral hKD.integral_prod_left
        (Eventually.of_forall fun x => integral_nonneg fun y => hK₀ (x, y))
    _ = _ := integral_integral_swap hKD

noncomputable def dyadicLevelSet {E : Type*} (f : E → ℝ) (k : ℤ) : Set E :=
  {x | (2 : ℝ) ^ k < |f x|}

theorem measurableSet_dyadicLevelSet {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {f : E → ℝ} (hf : Continuous f) (k : ℤ) : MeasurableSet (dyadicLevelSet f k) :=
  measurableSet_lt measurable_const hf.abs.measurable

theorem volume_dyadicLevelSet_ne_top {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] {f : E → ℝ} (hf : HasCompactSupport f) (k : ℤ) :
    volume (dyadicLevelSet f k) ≠ ⊤ := by
  refine measure_ne_top_of_subset (t := dyadicLevelSet f k) (s := tsupport f) ?_ hf.measure_lt_top.ne
  intro x hx
  apply subset_tsupport f
  have hx' : 0 < |f x| := (zpow_pos (by norm_num : (0 : ℝ) < 2) k).trans hx
  exact mem_support.mpr (abs_pos.mp hx')

theorem annular_levelCut_energy_lower {m : ℕ} {f : TestSpace m → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) {p s : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hs₁ : s < 1)
    (k : ℤ) (ha : 0 < (volume : Measure (TestSpace m)).real (dyadicLevelSet f k))
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    ∃ R : ℝ, 0 < R ∧ (volume : Measure (TestSpace m)).real {h | ‖h‖ ∈ Set.Ioc R (2 * R)} =
        2 * (volume : Measure (TestSpace m)).real (dyadicLevelSet f k) ∧
      ((volume : Measure (TestSpace m)).real (dyadicLevelSet f (k + 1)) *
          ((volume : Measure (TestSpace m)).real (dyadicLevelSet f k) *
            (((2 : ℝ) ^ k) ^ p / (2 * R) ^ ((m : ℝ) + 1 + s * p)))) / (p * Real.log 2) ≤
        (1 - s) * ∫ h, displacementKernel (levelCutFunction f k) p s h := by
  let μ : Measure (TestSpace m) := volume
  let A := dyadicLevelSet f k
  let B := dyadicLevelSet f (k + 1)
  have hdim : 0 < Module.finrank ℝ (TestSpace m) := by simp [TestSpace]
  obtain ⟨R, hR, hvolume⟩ := exists_dyadic_annulus_of_double_measure μ hdim ha
  let D : Set (TestSpace m) := {h | ‖h‖ ∈ Set.Ioc R (2 * R)}
  let T (x h : TestSpace m) := x + h
  let good (x : TestSpace m) := D \ (T x) ⁻¹' A
  let q := (m : ℝ) + 1 + s * p
  let c := ((2 : ℝ) ^ k) ^ p / (2 * R) ^ q
  let g := levelCutFunction f k
  have hAm : MeasurableSet A := measurableSet_dyadicLevelSet hf k
  have hBm : MeasurableSet B := measurableSet_dyadicLevelSet hf (k + 1)
  have hDm : MeasurableSet D := measurable_norm measurableSet_Ioc
  have hAfin : μ A ≠ ⊤ := volume_dyadicLevelSet_ne_top hcs k
  have hBfin : μ B ≠ ⊤ := volume_dyadicLevelSet_ne_top hcs (k + 1)
  have hDfin : μ D ≠ ⊤ := measure_ne_top_of_subset (s := closedBall 0 (2 * R))
    (fun h hh => by simpa only [mem_closedBall, dist_zero_right] using hh.2)
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hTm (x : TestSpace m) : MeasurePreserving (T x) μ μ := measurePreserving_add_left μ x
  have hgood (x : TestSpace m) : MeasurableSet (good x) := hDm.diff ((hTm x).measurable hAm)
  have hvol (x : TestSpace m) (_ : x ∈ B) : μ.real A ≤ μ.real (good x) :=
    measureReal_sdiff_preimage_ge (hTm x) hAm hAfin hDfin hvolume.ge
  have hheight : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have hc : 0 ≤ c := div_nonneg (Real.rpow_nonneg hheight.le _) (Real.rpow_nonneg (by positivity) _)
  have hpoint (x : TestSpace m) (hx : x ∈ B) (h : TestSpace m) (hh : h ∈ good x) :
      c ≤ orderedDisplacementKernel g p s (x, h) := by
    have hx' : (2 : ℝ) ^ (k + 1) < |f x| := hx
    have hh' : ¬ (2 : ℝ) ^ k < |f (x + h)| := hh.2
    have hxg : g x = (2 : ℝ) ^ k := levelCutFunction_eq_height hx'.le
    have hhg : g (x + h) = 0 := levelCutFunction_eq_zero (le_of_not_gt hh')
    have hnormpos : 0 < ‖h‖ := hR.trans hh.1.1
    change c ≤ |g (x + h) - g x| ^ p / ‖h‖ ^ q
    rw [hxg, hhg, zero_sub, abs_neg, abs_of_pos hheight]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hheight.le _) (Real.rpow_pos_of_pos hnormpos _)
      (Real.rpow_le_rpow hnormpos.le hh.1.2 (by dsimp [q]; positivity))
  have hlevelI := integrable_orderedLevelKernel hf hp.le k hI
  have hlower : μ.real B * (μ.real A * c) ≤
      ∫ h in D, ∫ x, orderedDisplacementKernel g p s (x, h) ∂μ ∂μ :=
    integral_prod_ge_from_sections hlevelI (orderedDisplacementKernel_nonneg g p s)
      hc hBm hBfin hDfin hgood (fun _ => sdiff_subset) hvol hpoint
  have hrewrite (h : TestSpace m) : (∫ x, orderedDisplacementKernel g p s (x, h) ∂μ) =
      displacementKernel g p s h := by simp only [orderedDisplacementKernel, displacementKernel, shiftMass, integral_div, μ]
  have hlower' : μ.real B * (μ.real A * c) ≤ ∫ h in D, displacementKernel g p s h ∂μ :=
    hlower.trans_eq (setIntegral_congr_fun hDm fun h _ => hrewrite h)
  refine ⟨R, hR, hvolume, ?_⟩
  exact (div_le_div_of_nonneg_right hlower' (mul_nonneg (zero_lt_one.trans hp).le
    (Real.log_pos (by norm_num)).le)).trans
    (fractional_annulus_le_normalized_displacement (continuous_levelCutFunction hf k)
      (hasCompactSupport_levelCutFunction hcs k) hp hs₁ hR (integrable_displacement_of_ordered hlevelI))

end SobolevSharp

namespace SobolevSharp

theorem annulus_radius_weight {n p s R a C : ℝ} (hn : 0 < n) (hR : 0 < R)
    (ha : 0 < a) (hC : 0 < C) (hvol : R ^ n * C = 2 * a) :
    a / (2 * R) ^ (n + s * p) =
      (2 ^ (n + s * p) * (2 / C) ^ (1 + s * p / n))⁻¹ * a ^ (-(s * p / n)) := by
  let t := s * p / n
  let q := n + s * p
  have hq : n * (1 + t) = q := by
    dsimp [t, q]
    field_simp [hn.ne']
  have hRn : R ^ n = (2 / C) * a := by
    calc
      _ = 2 * a / C := (eq_div_iff hC.ne').mpr hvol
      _ = _ := by ring
  have hRq : R ^ q = ((2 / C) * a) ^ (1 + t) := by
    rw [← hq, Real.rpow_mul hR.le, hRn]
  have hpower : a / a ^ (1 + t) = a ^ (-t) := by
    calc
      _ = a ^ (1 : ℝ) / a ^ (1 + t) := by rw [Real.rpow_one]
      _ = a ^ (1 - (1 + t)) := (Real.rpow_sub ha _ _).symm
      _ = _ := by congr 1; ring
  change a / (2 * R) ^ q = (2 ^ q * (2 / C) ^ (1 + t))⁻¹ * a ^ (-t)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le, hRq,
    Real.mul_rpow (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC.le) ha.le]
  calc
    _ = (a / a ^ (1 + t)) / (2 ^ q * (2 / C) ^ (1 + t)) := by rw [div_div]; congr 1; ring
    _ = _ := by rw [hpower, div_eq_mul_inv, mul_comm]

theorem reweight_adjacent_dyadic_levels {p q t : ℝ} (hpq : p = q * (1 - t))
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) (k : ℤ) :
    ((2 : ℝ) ^ k) ^ p * a (k + 1) * (a k) ^ (-t) =
      (2 : ℝ) ^ (-q) * (((2 : ℝ) ^ (k + 1)) ^ q * a (k + 1)) *
        (((2 : ℝ) ^ k) ^ q * a k) ^ (-t) := by
  let Z := (2 : ℝ) ^ k
  have hZ : 0 < Z := zpow_pos (by norm_num) _
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hnext : (2 : ℝ) ^ (k + 1) = Z * 2 := zpow_add_one₀ htwo.ne' k
  have hcoeff : (2 : ℝ) ^ (-q) * 2 ^ q = 1 := by
    rw [← Real.rpow_add htwo, neg_add_cancel, Real.rpow_zero]
  have hZpow : Z ^ q * (Z ^ q) ^ (-t) = Z ^ p := by
    rw [← Real.rpow_mul hZ.le, ← Real.rpow_add hZ, hpq]
    congr 1
    ring
  rw [hnext]
  change Z ^ p * a (k + 1) * (a k) ^ (-t) =
    (2 : ℝ) ^ (-q) * ((Z * 2) ^ q * a (k + 1)) * (Z ^ q * a k) ^ (-t)
  rw [Real.mul_rpow hZ.le htwo.le, Real.mul_rpow (Real.rpow_nonneg hZ.le _) (ha k), ← hZpow]
  calc
    _ = 1 * (Z ^ q * (Z ^ q) ^ (-t) * a (k + 1) * (a k) ^ (-t)) := by ring
    _ = _ := by rw [← hcoeff]; ring

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped ENNReal

theorem exists_dyadic_level_below {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, (2 : ℝ) ^ k < t ∧ t ≤ 2 * (2 : ℝ) ^ k := by
  let k := Int.clog 2 t - 1
  have hbase : 1 < (2 : ℕ) := by norm_num
  have hk : (2 : ℝ) ^ k < t := by simpa only [k, Nat.cast_ofNat] using Int.zpow_pred_clog_lt_self hbase ht
  have hnext : k + 1 = Int.clog 2 t := by simp [k]
  have htop : t ≤ (2 : ℝ) ^ (k + 1) := by
    rw [hnext]
    simpa only [Nat.cast_ofNat] using Int.self_le_zpow_clog hbase t
  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] at htop
  exact ⟨k, hk, htop⟩

noncomputable def dyadicLevelMass {E : Type*} [MeasureSpace E]
    (f : E → ℝ) (q : ℝ) (k : ℤ) : ℝ := ((2 : ℝ) ^ k) ^ q * volume.real (dyadicLevelSet f k)

theorem dyadicLevelMass_nonneg {E : Type*} [MeasureSpace E] (f : E → ℝ) (q : ℝ) (k : ℤ) :
    0 ≤ dyadicLevelMass f q k := mul_nonneg (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _) ENNReal.toReal_nonneg

theorem integral_power_le_dyadicLevelMass {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {f : E → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) {q : ℝ} (hq : 0 < q)
    (hSum : Summable (dyadicLevelMass f q)) :
    (∫ x, |f x| ^ q) / (2 : ℝ) ^ q ≤ ∑' k : ℤ, dyadicLevelMass f q k := by
  let F (k : ℤ) : E → ℝ≥0∞ := (dyadicLevelSet f k).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ k) ^ q))
  have hF (k : ℤ) : Measurable (F k) := measurable_const.indicator (measurableSet_dyadicLevelSet hf k)
  have hI := (integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure E)) hf hcs hq).div_const
    ((2 : ℝ) ^ q)
  have hnonneg (x : E) : 0 ≤ |f x| ^ q / (2 : ℝ) ^ q :=
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (by norm_num) _)
  have hpoint (x : E) : ENNReal.ofReal (|f x| ^ q / (2 : ℝ) ^ q) ≤ ∑' k : ℤ, F k x := by
    by_cases hz : f x = 0
    · simp [hz, Real.zero_rpow hq.ne']
    · obtain ⟨k, hk, htop⟩ := exists_dyadic_level_below (abs_pos.mpr hz)
      have hmem : x ∈ dyadicLevelSet f k := hk
      have hQ : |f x| ^ q ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ k) ^ q := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zpow_nonneg (by norm_num) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) htop hq.le
      have hqpos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
      calc
        _ ≤ F k x := by
          dsimp only [F]
          rw [indicator_of_mem hmem]
          exact ENNReal.ofReal_le_ofReal (by exact (div_le_iff₀ hqpos).mpr (by simpa only [mul_comm] using hQ))
        _ ≤ _ := ENNReal.le_tsum k
  have hlin (k : ℤ) : (∫⁻ x, F k x) = ENNReal.ofReal (dyadicLevelMass f q k) := by
    dsimp only [F]
    rw [lintegral_indicator_const (measurableSet_dyadicLevelSet hf k), dyadicLevelMass,
      ENNReal.ofReal_mul (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _)]
    rw [Measure.real, ENNReal.ofReal_toReal (volume_dyadicLevelSet_ne_top hcs k)]
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (dyadicLevelMass_nonneg f q))).mp
  calc
    _ = ∫⁻ x, ENNReal.ofReal (|f x| ^ q / (2 : ℝ) ^ q) := by
      rw [← integral_div, ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnonneg)]
    _ ≤ ∫⁻ x, ∑' k : ℤ, F k x := lintegral_mono hpoint
    _ = ∑' k : ℤ, ∫⁻ x, F k x := lintegral_tsum fun k => (hF k).aemeasurable
    _ = _ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (dyadicLevelMass_nonneg f q) hSum]
      simp_rw [hlin]

theorem summable_of_weighted_adjacent {b : ℤ → ℝ} {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t)
    (hb : ∀ k, 0 ≤ b k) (hbound : ∀ k, b k ≤ M) (hzero : ∀ k, b k = 0 → b (k + 1) = 0)
    (hw : Summable (fun k : ℤ => b (k + 1) * b k ^ (-t))) : Summable b := by
  have hpoint (k : ℤ) : b (k + 1) * M ^ (-t) ≤ b (k + 1) * b k ^ (-t) := by
    by_cases hk : b k = 0
    · simp [hzero k hk]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ((hb k).lt_of_ne (Ne.symm hk)) (hbound k) (neg_nonpos.mpr ht)) (hb (k + 1))
  have hscaled := hw.of_nonneg_of_le
    (fun k => mul_nonneg (hb (k + 1)) (Real.rpow_nonneg hM.le _)) hpoint
  apply (Equiv.addRight (1 : ℤ)).summable_iff.mp
  have hmul := hscaled.mul_right (M ^ t)
  refine hmul.congr fun k => ?_
  change b (k + 1) * M ^ (-t) * M ^ t = b (k + 1)
  rw [mul_assoc, ← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero, mul_one]

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff

namespace SobolevSharp

theorem annularCoefficient_pos {m : ℕ} (μ : Measure (TestSpace m)) [μ.IsAddHaarMeasure] :
    0 < ((2 : ℝ) ^ (m + 1) - 1) * μ.real (ball 0 1) := by
  have hball : 0 < μ (ball (0 : TestSpace m) 1) :=
    isOpen_ball.measure_pos μ (nonempty_ball.mpr zero_lt_one)
  exact mul_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero m)))
    (ENNReal.toReal_pos hball.ne' measure_ball_lt_top.ne)

theorem dyadicLevelMass_zero_next {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] {f : E → ℝ} (hcs : HasCompactSupport f)
    (q : ℝ) (k : ℤ) (hk : dyadicLevelMass f q k = 0) : dyadicLevelMass f q (k + 1) = 0 := by
  let μ : Measure E := volume
  have hpos : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) _
  have hmass : μ.real (dyadicLevelSet f k) = 0 :=
    (mul_eq_zero.mp hk).resolve_left (Real.rpow_pos_of_pos hpos _).ne'
  have hsubset : dyadicLevelSet f (k + 1) ⊆ dyadicLevelSet f k := by
    intro x hx
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      linarith
    exact hpow.trans_lt hx
  have hmass' := measureReal_mono_null (μ := μ) hsubset hmass (volume_dyadicLevelSet_ne_top hcs k)
  unfold dyadicLevelMass
  rw [hmass', mul_zero]

theorem exists_dyadicLevelMass_bound {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] {f : E → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) {q : ℝ} (hq : 0 < q) :
    ∃ B > 0, ∀ k : ℤ, dyadicLevelMass f q k ≤ B := by
  obtain ⟨L, hL⟩ := hcs.exists_bound_of_continuous hf
  let μ : Measure E := volume
  let U := (max 1 L) ^ q * μ.real (tsupport f)
  refine ⟨max 1 U, zero_lt_one.trans_le (le_max_left _ _), fun k => ?_⟩
  have hfin : μ (tsupport f) ≠ ⊤ := (IsCompact.measure_lt_top hcs).ne
  have hvol : μ.real (dyadicLevelSet f k) ≤ μ.real (tsupport f) := by
    apply measureReal_mono _ hfin
    intro x hx
    apply subset_tsupport f
    exact mem_support.mpr (abs_pos.mp ((zpow_pos (by norm_num : (0 : ℝ) < 2) k).trans hx))
  by_cases ne : (dyadicLevelSet f k).Nonempty
  · obtain ⟨x, hx⟩ := ne
    have hk : (2 : ℝ) ^ k ≤ max 1 L := hx.le.trans
      ((by simpa only [Real.norm_eq_abs] using hL x : |f x| ≤ L).trans (le_max_right _ _))
    exact (mul_le_mul (Real.rpow_le_rpow (zpow_nonneg (by norm_num) _) hk hq.le) hvol
      ENNReal.toReal_nonneg (Real.rpow_nonneg (zero_le_one.trans (le_max_left _ _)) _)).trans (le_max_right _ _)
  · have hempty := Set.not_nonempty_iff_eq_empty.mp ne
    simp only [dyadicLevelMass, hempty, measureReal_empty, mul_zero]
    exact zero_le_one.trans (le_max_left _ _)

theorem fractional_displacement_coercivity {m : ℕ} {f : TestSpace m → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) {p s : ℝ} (hp : 1 < p) (hpn : p < (m : ℝ) + 1) (hs : 0 < s) (hs₁ : s < 1)
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    let n : ℝ := (m : ℝ) + 1
    let q := n * p / (n - s * p)
    let C := ((2 : ℝ) ^ (m + 1) - 1) * (volume : Measure (TestSpace m)).real (ball 0 1)
    let factor := (2 ^ (n + s * p) * (2 / C) ^ (1 + s * p / n))⁻¹ / (p * Real.log 2)
    (factor * (2 : ℝ) ^ (-q - p)) * (∫ x, |f x| ^ q) ^ (p / q) ≤
      (1 - s) * ∫ h, displacementKernel f p s h := by
  intro n q C factor
  let μ : Measure (TestSpace m) := volume
  let t := s * p / n
  let b := dyadicLevelMass f q
  let E := (1 - s) * ∫ h, displacementKernel f p s h
  let cutEnergy (k : ℤ) := (1 - s) * ∫ h, displacementKernel (levelCutFunction f k) p s h
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := by dsimp [n]; positivity
  have hsp : s * p < n := (mul_lt_mul_of_pos_right hs₁ hp₀).trans (by simpa only [one_mul] using hpn)
  have hden : 0 < n - s * p := sub_pos.mpr hsp
  have hq : 0 < q := div_pos (mul_pos hn hp₀) hden
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hs.le hp₀.le) hn.le
  have hqp : p = q * (1 - t) := by
    dsimp [q, t]
    have hratio : 1 - s * p / n = (n - s * p) / n := by
      rw [sub_div, div_self hn.ne']
    rw [hratio, div_mul_div_comm]
    exact (eq_div_iff (mul_ne_zero hden.ne' hn.ne')).mpr (by ring)
  have hθ : p / q = 1 - t := (div_eq_iff hq.ne').mpr (hqp.trans (mul_comm _ _))
  have hC : 0 < C := annularCoefficient_pos μ
  have hF : 0 < factor := by
    dsimp [factor]
    exact div_pos (inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (div_pos (by norm_num) hC) _))) (mul_pos hp₀ (Real.log_pos (by norm_num)))
  let F := factor * (2 : ℝ) ^ (-q)
  have hF₀ : 0 < F := mul_pos hF (Real.rpow_pos_of_pos (by norm_num) _)
  have hcut₀ (k : ℤ) : 0 ≤ cutEnergy k := mul_nonneg (sub_nonneg.mpr hs₁.le)
    (integral_nonneg fun h => div_nonneg (shiftMass_nonneg _ _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hcut (k : ℤ) : F * (b (k + 1) * b k ^ (-t)) ≤ cutEnergy k := by
    let a (j : ℤ) := μ.real (dyadicLevelSet f j)
    by_cases ha : a k = 0
    · have hzero : b k = 0 := by
        change ((2 : ℝ) ^ k) ^ q * a k = 0
        rw [ha, mul_zero]
      have hnext : b (k + 1) = 0 := dyadicLevelMass_zero_next hcs q k hzero
      rw [hnext, zero_mul, mul_zero]
      exact hcut₀ k
    · have ha₀ : 0 < a k := ENNReal.toReal_nonneg.lt_of_ne (Ne.symm ha)
      obtain ⟨R, hR, hvol, hlower⟩ := annular_levelCut_energy_lower hf hcs hp hs.le hs₁ k ha₀ hI
      have hvolume := measureReal_dyadic_annulus μ hR
      have hdim : Module.finrank ℝ (TestSpace m) = m + 1 := by simp [TestSpace]
      have hRn : R ^ n * C = 2 * a k := by
        rw [show n = ((m + 1 : ℕ) : ℝ) by simp [n], Real.rpow_natCast]
        simpa only [μ, C, a, hdim] using hvolume.symm.trans hvol
      have hweight := annulus_radius_weight (p := p) (s := s) hn hR ha₀ hC hRn
      have hrew := reweight_adjacent_dyadic_levels hqp a (fun _ => ENNReal.toReal_nonneg) k
      calc
        _ = factor * (((2 : ℝ) ^ k) ^ p * a (k + 1) * (a k) ^ (-t)) := by
          rw [hrew]
          dsimp [F, b, dyadicLevelMass, a, μ]
          ring
        _ = a (k + 1) * (a k * (((2 : ℝ) ^ k) ^ p / (2 * R) ^ (n + s * p))) / (p * Real.log 2) := by
          calc
            _ = (((2 : ℝ) ^ k) ^ p * a (k + 1) / (p * Real.log 2)) *
                ((2 ^ (n + s * p) * (2 / C) ^ (1 + t))⁻¹ * a k ^ (-t)) := by dsimp [factor, t]; ring
            _ = _ := by dsimp [t]; rw [← hweight]; ring
        _ ≤ _ := hlower
  have hw : Summable (fun k : ℤ => b (k + 1) * b k ^ (-t)) := by
    apply summable_of_sum_le (fun k => mul_nonneg (dyadicLevelMass_nonneg f q (k + 1)) (Real.rpow_nonneg
      (dyadicLevelMass_nonneg f q k) _)) (c := E / F)
    intro S
    apply (le_div_iff₀ hF₀).mpr
    rw [mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum (fun k _ => hcut k)).trans (sum_displacementLevelEnergy_le hf hp.le hs₁.le S hI)
  obtain ⟨M, hM, hbound⟩ := exists_dyadicLevelMass_bound hf hcs hq
  have hzero (k : ℤ) : b k = 0 → b (k + 1) = 0 := dyadicLevelMass_zero_next hcs q k
  have hB := summable_of_weighted_adjacent hM ht (dyadicLevelMass_nonneg f q) hbound hzero hw
  let L : ℝ := ∫ x, |f x| ^ q
  have hL₀ : 0 ≤ L := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  by_cases hL : L = 0
  · rw [show (∫ x, |f x| ^ q) = 0 from hL, Real.zero_rpow (div_pos hp₀ hq).ne', mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hs₁.le) (integral_nonneg fun h =>
      div_nonneg (shiftMass_nonneg f p h) (Real.rpow_nonneg (norm_nonneg _) _))
  have hLpos : 0 < L := hL₀.lt_of_ne (Ne.symm hL)
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
  have hmass : L / (2 : ℝ) ^ q ≤ ∑' k, b k := integral_power_le_dyadicLevelMass hf hcs hq hB
  have hsumPos : 0 < ∑' k, b k := (div_pos hLpos h2q).trans_le hmass
  have hwlower := adjacent_level_sum_lower_bound b (dyadicLevelMass_nonneg f q) ht hB hsumPos hzero hw
  have hwupper : ∑' k, b (k + 1) * b k ^ (-t) ≤ E / F := by
    apply Real.tsum_le_of_sum_le (fun k => mul_nonneg (dyadicLevelMass_nonneg f q (k + 1))
      (Real.rpow_nonneg (dyadicLevelMass_nonneg f q k) _))
    intro S
    apply (le_div_iff₀ hF₀).mpr
    rw [mul_comm, Finset.mul_sum]
    exact (Finset.sum_le_sum (fun k _ => hcut k)).trans (sum_displacementLevelEnergy_le hf hp.le hs₁.le S hI)
  have hmain : (L / (2 : ℝ) ^ q) ^ (p / q) ≤ E / F := by
    have hval := Real.rpow_le_rpow (div_nonneg hL₀ h2q.le) hmass (div_pos hp₀ hq).le
    rw [hθ] at hval ⊢
    exact hval.trans (hwlower.trans hwupper)
  have hpow : ((2 : ℝ) ^ q) ^ (p / q) = (2 : ℝ) ^ p := by
    rw [← Real.rpow_mul (by norm_num), show q * (p / q) = p by field_simp [hq.ne']]
  have hfinal := (le_div_iff₀ hF₀).mp hmain
  rw [Real.div_rpow hL₀ h2q.le, hpow, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hfinal
  change (factor * (2 : ℝ) ^ (-q - p)) * L ^ (p / q) ≤ E
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  simpa only [F, mul_comm, mul_left_comm, mul_assoc] using hfinal

theorem ordered_pair_integral_eq_displacement {m : ℕ} {f : TestSpace m → ℝ} {p s : ℝ}
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    (∫ x, ∫ y, |f x - f y| ^ p / ‖x - y‖ ^ ((m : ℝ) + 1 + s * p)) =
      ∫ h, displacementKernel f p s h := by
  let G (x h : TestSpace m) := orderedDisplacementKernel f p s (x, h)
  calc
    _ = ∫ x, ∫ y, G x (y - x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          simp only [G, orderedDisplacementKernel, show x + (y - x) = y by abel,
            norm_sub_rev y x, abs_sub_comm (f y) (f x)]
    _ = ∫ h, ∫ x, G x h := integral_pair_sub_swap volume hI
    _ = _ := by simp only [G, orderedDisplacementKernel, displacementKernel, shiftMass, integral_div]

/-- The critical fractional Sobolev coercivity factor has a uniform positive lower bound
over the whole range of orders below one. -/
theorem uniform_fractional_coercivity {m : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < (m : ℝ) + 1) :
    ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ f : TestSpace m → ℝ,
      ContDiff ℝ ∞ f → HasCompactSupport f →
      let n : ℝ := (m : ℝ) + 1
      let q := n * p / (n - s * p)
      δ * (∫ x, |f x| ^ q) ^ (p / q) ≤
        (1 - s) * ∫ x, ∫ y, |f x - f y| ^ p / ‖x - y‖ ^ (n + s * p) := by
  let n : ℝ := (m : ℝ) + 1
  let C := ((2 : ℝ) ^ (m + 1) - 1) * (volume : Measure (TestSpace m)).real (ball 0 1)
  let q (s : ℝ) := n * p / (n - s * p)
  let D (s : ℝ) := (2 : ℝ) ^ (n + s * p) * (2 / C) ^ (1 + s * p / n)
  let F (s : ℝ) := (D s)⁻¹ / (p * Real.log 2) * (2 : ℝ) ^ (-q s - p)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hC : 0 < C := annularCoefficient_pos (volume : Measure (TestSpace m))
  have htwo : 0 < (2 : ℝ) := by norm_num
  have hden (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 < n - s * p := by
    have hle : s * p ≤ p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 hp₀.le
    exact sub_pos.mpr (hle.trans_lt hpn)
  have hcontQ : ContinuousOn q (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div (by fun_prop) fun s hs => (hden s hs).ne'
  have hcontD : Continuous D := by
    have hfirst : Continuous (fun s : ℝ => n + s * p) := by fun_prop
    have hsecond : Continuous (fun s : ℝ => 1 + s * p / n) := by fun_prop
    exact ((Real.continuous_const_rpow htwo.ne').comp hfirst).mul
      ((Real.continuous_const_rpow (div_pos htwo hC).ne').comp hsecond)
  have hposD (s : ℝ) : 0 < D s := mul_pos (Real.rpow_pos_of_pos htwo _)
    (Real.rpow_pos_of_pos (div_pos htwo hC) _)
  have hpLog : 0 < p * Real.log 2 := mul_pos hp₀ (Real.log_pos (by norm_num))
  have hcontF : ContinuousOn F (Set.Icc (0 : ℝ) 1) := by
    refine ((hcontD.continuousOn.inv₀ fun s _ => (hposD s).ne').div_const _).mul ?_
    exact (Real.continuous_const_rpow htwo.ne').comp_continuousOn (hcontQ.neg.sub continuousOn_const)
  have hposF (s : ℝ) (_ : s ∈ Set.Icc (0 : ℝ) 1) : 0 < F s :=
    mul_pos (div_pos (inv_pos.mpr (hposD s)) hpLog) (Real.rpow_pos_of_pos htwo _)
  obtain ⟨δ, hδ, hmin⟩ := isCompact_Icc.exists_forall_le' hcontF hposF
  refine ⟨δ, hδ, fun s hs f hf hcs => ?_⟩
  have hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume) :=
    integrable_ordered_displacement_kernel hf hcs hp hs.1 hs.2
  have hbound := fractional_displacement_coercivity hf.continuous hcs hp hpn hs.1 hs.2 hI
  change δ * (∫ x, |f x| ^ (q s)) ^ (p / q s) ≤
    (1 - s) * ∫ x, ∫ y, |f x - f y| ^ p / ‖x - y‖ ^ (n + s * p)
  rw [ordered_pair_integral_eq_displacement hI]
  exact (mul_le_mul_of_nonneg_right (hmin s ⟨hs.1.le, hs.2.le⟩)
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)).trans hbound

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

theorem shiftMass_two_displacements {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 ≤ p) (h k : TestSpace m) :
    shiftMass f p h ≤ (2 : ℝ) ^ (p - 1) * (shiftMass f p k + shiftMass f p (h + k)) := by
  let μ : Measure (TestSpace m) := volume
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  have hI := integrable_abs_rpow_of_hasCompactSupport (μ := μ) hf hcs hp₀
  let A (x : TestSpace m) := |f (x + k) - f x| ^ p
  let B (x : TestSpace m) := |f (x + (h + k)) - f x| ^ p
  have ha : Integrable A μ := (translated_power_integral_bound μ hf hp₀.le hI k).1
  have hb : Integrable B μ := (translated_power_integral_bound μ hf hp₀.le hI (h + k)).1
  have hat : Integrable (fun x => A (x + h)) μ :=
    (measurePreserving_add_right μ h).integrable_comp_of_integrable ha
  have hpoint (x : TestSpace m) : |f (x + h) - f x| ^ p ≤
      (2 : ℝ) ^ (p - 1) * (A (x + h) + B x) := by
    have hsplit : f (x + h) - f x =
        (f (x + h) - f ((x + h) + k)) + (f (x + (h + k)) - f x) := by
      rw [add_assoc]
      ring
    rw [hsplit]
    simpa only [A, B, abs_sub_comm (f (x + h)) (f ((x + h) + k))] using
      (abs_add_rpow_two (a := f (x + h) - f ((x + h) + k))
        (b := f (x + (h + k)) - f x) hp)
  calc
    _ ≤ ∫ x, (2 : ℝ) ^ (p - 1) * (A (x + h) + B x) ∂μ :=
      integral_mono (translated_power_integral_bound μ hf hp₀.le hI h).1 ((hat.add hb).const_mul _) hpoint
    _ = _ := by
      rw [integral_const_mul, integral_add hat hb, integral_add_right_eq_self (μ := μ) A h]
      rfl

theorem integrableOn_shiftMass_of_finite_volume {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p)
    {D : Set (TestSpace m)} (hD : (volume : Measure (TestSpace m)) D ≠ ⊤) :
    IntegrableOn (shiftMass f p) D := by
  obtain ⟨B, _, hB⟩ := shiftMass_bound hf hcs hp
  exact (integrableOn_const hD (C := B)).mono'
    (shiftMass_measurable hf p).aestronglyMeasurable (Eventually.of_forall fun h => by
      rw [Real.norm_of_nonneg (shiftMass_nonneg f p h)]
      exact hB h)

theorem shiftMass_integral_annulus_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p s R : ℝ} (hp : 1 < p) (hs : 0 ≤ s)
    (hs₁ : s < 1) (hR : 0 < R) (hI : Integrable (displacementKernel f p s)) :
    (∫ h in {h : TestSpace m | ‖h‖ ∈ Ioc R (2 * R)}, shiftMass f p h) ≤
      ((2 * R) ^ ((m : ℝ) + 1 + s * p) * (p * Real.log 2)) *
        ((1 - s) * ∫ h, displacementKernel f p s h) := by
  let q := (m : ℝ) + 1 + s * p
  let D : Set (TestSpace m) := {h | ‖h‖ ∈ Ioc R (2 * R)}
  let A := (2 * R) ^ q
  have hD : MeasurableSet D := measurable_norm measurableSet_Ioc
  have hfin : (volume : Measure (TestSpace m)) D ≠ ⊤ :=
    measure_ne_top_of_subset (s := closedBall 0 (2 * R))
      (fun h hh => by simpa only [mem_closedBall, dist_zero_right] using hh.2)
      (isCompact_closedBall _ _).measure_lt_top.ne
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  have hlog : 0 < p * Real.log 2 := mul_pos (zero_lt_one.trans hp) (Real.log_pos (by norm_num))
  have hpoint (h : TestSpace m) (hh : h ∈ D) : shiftMass f p h ≤ A * displacementKernel f p s h := by
    have hn : 0 < ‖h‖ := hR.trans hh.1
    have hd : 0 < ‖h‖ ^ q := Real.rpow_pos_of_pos hn _
    have hle : ‖h‖ ^ q ≤ A := Real.rpow_le_rpow hn.le hh.2 (by dsimp [q]; positivity)
    change shiftMass f p h ≤ A * (shiftMass f p h / ‖h‖ ^ q)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hd).mpr
      ((mul_le_mul_of_nonneg_left hle (shiftMass_nonneg f p h)).trans_eq (mul_comm _ _))
  calc
    _ ≤ ∫ h in D, A * displacementKernel f p s h :=
      setIntegral_mono_on (integrableOn_shiftMass_of_finite_volume hf hcs hp hfin)
        (hI.integrableOn.const_mul A) hD hpoint
    _ = A * ∫ h in D, displacementKernel f p s h := integral_const_mul _ _
    _ ≤ A * (((1 - s) * ∫ h, displacementKernel f p s h) * (p * Real.log 2)) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hlog).mp
        (fractional_annulus_le_normalized_displacement hf hcs hp hs₁ hR hI)) hA
    _ = _ := by ring

theorem uniform_shiftMass_control {m : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C > (0 : ℝ), ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ f : TestSpace m → ℝ,
      Continuous f → HasCompactSupport f → Integrable (displacementKernel f p s) →
      ∀ (h : TestSpace m) (r : ℝ), 0 < r → ‖h‖ ≤ r →
        shiftMass f p h ≤ C * r ^ (s * p) * ((1 - s) * ∫ v, displacementKernel f p s v) := by
  let μ : Measure (TestSpace m) := volume
  let n : ℝ := (m : ℝ) + 1
  let V := (2 : ℝ) ^ (m + 1) * (((2 : ℝ) ^ (m + 1) - 1) * μ.real (ball 0 1))
  have hV : 0 < V := mul_pos (pow_pos (by norm_num) _) (annularCoefficient_pos μ)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hlog : 0 < p * Real.log 2 := mul_pos hp₀ (Real.log_pos (by norm_num))
  let C := (6 * (2 : ℝ) ^ (p - 1) * (8 : ℝ) ^ (n + p) * (p * Real.log 2)) / V
  have hC : 0 < C := div_pos
    (mul_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (by norm_num) _)) hlog) hV
  refine ⟨C, hC, fun s hs f hf hcs hI h r hr hh => ?_⟩
  let q := n + s * p
  let J := (1 - s) * ∫ v, displacementKernel f p s v
  let U := ((8 * r) ^ q * (p * Real.log 2)) * J
  let g := shiftMass f p
  let ann (R : ℝ) : Set (TestSpace m) := {v | ‖v‖ ∈ Set.Ioc R (2 * R)}
  let D := ann (2 * r)
  let A : Set (TestSpace m) := {v | ‖v‖ ∈ Set.Ioc r (8 * r)}
  let T (v : TestSpace m) := h + v
  have hJ : 0 ≤ J := mul_nonneg (sub_nonneg.mpr hs.2.le)
    (integral_nonneg fun v => div_nonneg (shiftMass_nonneg f p v) (Real.rpow_nonneg (norm_nonneg _) _))
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hq : 0 ≤ q := add_nonneg hn (mul_nonneg hs.1.le hp₀.le)
  have hAnn (R : ℝ) : MeasurableSet (ann R) := measurable_norm measurableSet_Ioc
  have hsub (R : ℝ) (hR : R ≤ 4 * r) : ann R ⊆ closedBall 0 (8 * r) := by
    intro v hv
    rw [mem_closedBall, dist_zero_right]
    exact hv.2.trans (by linarith)
  have hfinBall : μ (closedBall (0 : TestSpace m) (8 * r)) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hfinAnn (R : ℝ) (hR : R ≤ 4 * r) : μ (ann R) ≠ ⊤ := measure_ne_top_of_subset (hsub R hR) hfinBall
  have hfinA : μ A ≠ ⊤ := measure_ne_top_of_subset
    (fun _ hv => by simpa only [mem_closedBall, dist_zero_right] using hv.2) hfinBall
  have hAint : IntegrableOn g A μ := integrableOn_shiftMass_of_finite_volume hf hcs hp hfinA
  have hpointAnn (R : ℝ) (hR : 0 < R) (hR' : R ≤ 4 * r) : (∫ v in ann R, g v ∂μ) ≤ U := by
    refine (shiftMass_integral_annulus_le hf hcs hp hs.1.le hs.2 hR hI).trans ?_
    change (2 * R) ^ q * (p * Real.log 2) * J ≤ (8 * r) ^ q * (p * Real.log 2) * J
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hq) hlog.le) hJ
  have hAeq : A = ann r ∪ ann (2 * r) ∪ ann (4 * r) := by
    ext v
    simp only [A, ann, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hv
      rcases le_or_gt ‖v‖ (2 * r) with h₁ | h₁
      · exact Or.inl (Or.inl ⟨hv.1, h₁⟩)
      · rcases le_or_gt ‖v‖ (4 * r) with h₂ | h₂
        · exact Or.inl (Or.inr ⟨h₁, by linarith⟩)
        · exact Or.inr ⟨h₂, by linarith [hv.2]⟩
    · rintro ((hv | hv) | hv) <;> constructor <;> linarith [hv.1, hv.2]
  have hDsubset : D ⊆ A := by rw [hAeq]; exact subset_union_right.trans subset_union_left
  have hDint : IntegrableOn g D μ := hAint.mono_set hDsubset
  have hd12 : Disjoint (ann r) (ann (2 * r)) :=
    Set.disjoint_left.mpr fun _ hv hw => hw.1.not_ge hv.2
  have hd123 : Disjoint (ann r ∪ ann (2 * r)) (ann (4 * r)) := by
    refine Set.disjoint_left.mpr fun v hv hw => ?_
    rcases (show v ∈ ann r ∨ v ∈ ann (2 * r) from hv) with h₁ | h₂
    · exact hw.1.not_ge (by linarith [h₁.2])
    · exact hw.1.not_ge (by linarith [h₂.2])
  have ha₁ : IntegrableOn g (ann r) μ := integrableOn_shiftMass_of_finite_volume hf hcs hp (hfinAnn r (by linarith))
  have ha₂ : IntegrableOn g (ann (2 * r)) μ := hDint
  have ha₃ : IntegrableOn g (ann (4 * r)) μ := integrableOn_shiftMass_of_finite_volume hf hcs hp (hfinAnn _ le_rfl)
  have hAupper : (∫ v in A, g v ∂μ) ≤ 3 * U := by
    rw [hAeq, setIntegral_union hd123 (hAnn _) (ha₁.union ha₂) ha₃,
      setIntegral_union hd12 (hAnn _) ha₁ ha₂]
    linarith [hpointAnn r hr (by linarith), hpointAnn (2 * r) (by positivity) (by linarith),
      hpointAnn (4 * r) (by positivity) le_rfl]
  have hTsub : D ⊆ T ⁻¹' A := by
    intro v hv
    have ht : ‖v‖ ≤ ‖h + v‖ + ‖h‖ := by
      calc
        _ = ‖(h + v) + (-h)‖ := by congr 1; abel
        _ ≤ _ := by simpa only [norm_neg] using norm_add_le (h + v) (-h)
    change r < ‖h + v‖ ∧ ‖h + v‖ ≤ 8 * r
    exact ⟨by linarith [ht, hh, hv.1], by linarith [norm_add_le h v, hh, hv.2]⟩
  have hTP : MeasurePreserving T μ μ := measurePreserving_add_left μ h
  have hTE : MeasurableEmbedding T := (Homeomorph.addLeft h).measurableEmbedding
  have hshiftInt : IntegrableOn (g ∘ T) (T ⁻¹' A) μ :=
    (hTP.restrict_preimage_emb hTE A).integrable_comp_of_integrable hAint
  have hshift : (∫ v in D, g (T v) ∂μ) ≤ ∫ v in A, g v ∂μ := by
    rw [← hTP.setIntegral_preimage_emb hTE g A]
    exact setIntegral_mono_set hshiftInt (Eventually.of_forall fun v => shiftMass_nonneg f p (T v))
      (Eventually.of_forall hTsub)
  have hshD : IntegrableOn (fun v => g (T v)) D μ := hshiftInt.mono_set hTsub
  have hDsmall : (∫ v in D, g v ∂μ) ≤ ∫ v in A, g v ∂μ :=
    setIntegral_mono_set hAint (Eventually.of_forall (shiftMass_nonneg f p)) (Eventually.of_forall hDsubset)
  have htriangle (v : TestSpace m) : g h ≤ (2 : ℝ) ^ (p - 1) * (g v + g (T v)) :=
    shiftMass_two_displacements hf hcs hp.le h v
  have habs : g h * μ.real D ≤ 6 * (2 : ℝ) ^ (p - 1) * U := by
    calc
      _ = ∫ _ in D, g h ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ v in D, (2 : ℝ) ^ (p - 1) * (g v + g (T v)) ∂μ :=
        setIntegral_mono_on (integrableOn_const (hfinAnn _ (by linarith)))
          ((hDint.add hshD).const_mul _) (hAnn _) (fun v _ => htriangle v)
      _ = (2 : ℝ) ^ (p - 1) * ((∫ v in D, g v ∂μ) + ∫ v in D, g (T v) ∂μ) := by
        rw [integral_const_mul, integral_add hDint hshD]
      _ ≤ _ := by
        calc
          _ ≤ (2 : ℝ) ^ (p - 1) * (3 * U + 3 * U) :=
            mul_le_mul_of_nonneg_left (add_le_add (hDsmall.trans hAupper) (hshift.trans hAupper))
              (Real.rpow_nonneg (by norm_num) _)
          _ = _ := by ring
  have hdim : Module.finrank ℝ (TestSpace m) = m + 1 := by simp [TestSpace]
  have hvolD : μ.real D = r ^ n * V := by
    change μ.real {v : TestSpace m | ‖v‖ ∈ Set.Ioc (2 * r) (2 * (2 * r))} = _
    rw [measureReal_dyadic_annulus μ (by positivity : 0 < 2 * r), hdim, mul_pow]
    have hcast : ((m + 1 : ℕ) : ℝ) = n := by simp [n]
    rw [← Real.rpow_natCast r, hcast]
    dsimp [V]
    ring
  have hDpos : 0 < μ.real D := by rw [hvolD]; exact mul_pos (Real.rpow_pos_of_pos hr _) hV
  have hrpow : r ^ q = r ^ n * r ^ (s * p) := Real.rpow_add hr _ _
  have hcoeff : (8 : ℝ) ^ q ≤ (8 : ℝ) ^ (n + p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [q]; nlinarith [mul_le_mul_of_nonneg_right hs.2.le hp₀.le])
  calc
    g h ≤ (6 * (2 : ℝ) ^ (p - 1) * U) / μ.real D := (le_div_iff₀ hDpos).mpr habs
    _ = (6 * (2 : ℝ) ^ (p - 1) * (8 : ℝ) ^ q * (p * Real.log 2) / V) * r ^ (s * p) * J := by
      rw [hvolD]
      dsimp [U]
      rw [Real.mul_rpow (by norm_num) hr.le, hrpow]
      field_simp [(Real.rpow_pos_of_pos hr n).ne', hV.ne']
    _ ≤ C * r ^ (s * p) * J := by
      apply mul_le_mul_of_nonneg_right _ hJ
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr.le _)
      apply div_le_div_of_nonneg_right _ hV.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoeff (by positivity)) hlog.le

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

noncomputable def probabilitySmoothing {E : Type*} [Sub E] [MeasurableSpace E]
    (ν : Measure E) (f : E → ℝ) (x : E) : ℝ := ∫ h, f (x - h) ∂ν

theorem probability_integral_abs_rpow_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {g : X → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hg : Integrable g ν) (hpow : Integrable (fun x => |g x| ^ p) ν) :
    |∫ x, g x ∂ν| ^ p ≤ ∫ x, |g x| ^ p ∂ν := by
  have hrpow : Continuous (fun x : ℝ => x ^ p) := Real.continuous_rpow_const (zero_le_one.trans hp)
  calc
    _ ≤ (∫ x, |g x| ∂ν) ^ p := Real.rpow_le_rpow (abs_nonneg _)
      (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g) (zero_le_one.trans hp)
    _ ≤ _ := (convexOn_rpow hp).map_integral_le hrpow.continuousOn isClosed_Ici
      (Eventually.of_forall fun x => abs_nonneg (g x)) (by simpa only [Real.norm_eq_abs] using hg.norm) hpow

theorem probabilitySmoothing_error_integrable_and_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p)
    (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] :
    Integrable (fun x => |probabilitySmoothing ν f x - f x| ^ p) ∧
    (∫ x, |probabilitySmoothing ν f x - f x| ^ p) ≤ ∫ h, shiftMass f p (-h) ∂ν := by
  let μ : Measure (TestSpace m) := volume
  let G (x h : TestSpace m) := f (x - h) - f x
  let K (z : TestSpace m × TestSpace m) := |G z.1 z.2| ^ p
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hK0 (z : TestSpace m × TestSpace m) : 0 ≤ K z := Real.rpow_nonneg (abs_nonneg _) _
  have hmf : Measurable (fun z : TestSpace m × TestSpace m => f (z.1 - z.2)) :=
    hf.measurable.comp (measurable_fst.sub measurable_snd)
  have hKmeas : Measurable K := (continuous_abs.measurable.comp
    (hmf.sub (hf.measurable.comp measurable_fst))).pow measurable_const
  obtain ⟨B, _, hB⟩ := shiftMass_bound hf hcs hp
  have hFI := integrable_abs_rpow_of_hasCompactSupport (μ := μ) hf hcs hp₀
  have hI : Integrable K (μ.prod ν) := by
    refine (integrable_prod_iff' hKmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun h => by
        simpa only [K, G, sub_eq_add_neg] using (translated_power_integral_bound μ hf hp₀.le hFI (-h)).1
    · have hnorm (x h : TestSpace m) : ‖K (x, h)‖ = K (x, h) := Real.norm_of_nonneg (hK0 (x, h))
      simp_rw [hnorm]
      have hshiftI : Integrable (fun h => shiftMass f p (-h)) ν :=
        (integrable_const B).mono' ((shiftMass_measurable hf p).comp measurable_neg).aestronglyMeasurable
          (Eventually.of_forall fun h => by rw [Real.norm_of_nonneg (shiftMass_nonneg f p (-h))]; exact hB (-h))
      simpa only [K, G, shiftMass, sub_eq_add_neg, μ] using hshiftI
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hf
  have hpoint (x : TestSpace m) : |probabilitySmoothing ν f x - f x| ^ p ≤ ∫ h, K (x, h) ∂ν := by
    have hfxm : Measurable (fun h => f (x - h)) := hf.measurable.comp (measurable_const.sub measurable_id)
    have hfx : Integrable (fun h => f (x - h)) ν :=
      (integrable_const M).mono' hfxm.aestronglyMeasurable
        (Eventually.of_forall fun h => hM (x - h))
    have hG : Integrable (G x) ν := hfx.sub (integrable_const (f x))
    have hpow : Integrable (fun h => K (x, h)) ν := by
      refine (integrable_const ((M + M) ^ p)).mono' ?_ (Eventually.of_forall fun h => ?_)
      · have hpair : Measurable (fun h : TestSpace m => (x, h)) := measurable_const.prodMk measurable_id
        exact (hKmeas.comp hpair).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (hK0 (x, h))]
        exact Real.rpow_le_rpow (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs] using hM (x - h))
            (by simpa only [Real.norm_eq_abs] using hM x))) hp₀.le
    have hdiff : (∫ h, G x h ∂ν) = probabilitySmoothing ν f x - f x := by
      rw [show G x = (fun h => f (x - h) - f x) from rfl, integral_sub hfx (integrable_const _)]
      simp only [probabilitySmoothing, integral_const, probReal_univ, one_smul]
    rw [← hdiff]
    exact probability_integral_abs_rpow_le hp.le hG hpow
  have hmean : Measurable (probabilitySmoothing ν f) := hmf.stronglyMeasurable.integral_prod_right'.measurable
  have herrMeas : Measurable (fun x => |probabilitySmoothing ν f x - f x| ^ p) :=
    (continuous_abs.measurable.comp (hmean.sub hf.measurable)).pow measurable_const
  have herrI : Integrable (fun x => |probabilitySmoothing ν f x - f x| ^ p) μ :=
    hI.integral_prod_left.mono' herrMeas.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpoint x)
  refine ⟨herrI, ?_⟩
  calc
    _ ≤ ∫ x, ∫ h, K (x, h) ∂ν ∂μ := integral_mono herrI hI.integral_prod_left hpoint
    _ = ∫ h, ∫ x, K (x, h) ∂μ ∂ν := integral_integral_swap hI
    _ = _ := by simp only [K, G, shiftMass, μ, sub_eq_add_neg]

theorem integral_probabilitySmoothing_error_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p)
    (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] :
    (∫ x, |probabilitySmoothing ν f x - f x| ^ p) ≤ ∫ h, shiftMass f p (-h) ∂ν :=
  (probabilitySmoothing_error_integrable_and_le hf hcs hp ν).2

theorem uniform_probabilitySmoothing_error {m : ℕ} {p : ℝ} (hp : 1 < p) :
    ∃ C > (0 : ℝ), ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ f : TestSpace m → ℝ,
      Continuous f → HasCompactSupport f → Integrable (displacementKernel f p s) →
      ∀ (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν], ∀ r > 0,
        (∀ᵐ h ∂ν, ‖h‖ ≤ r) →
        (∫ x, |probabilitySmoothing ν f x - f x| ^ p) ≤
          C * r ^ (s * p) * ((1 - s) * ∫ v, displacementKernel f p s v) := by
  obtain ⟨C, hC, hcontrol⟩ := uniform_shiftMass_control (m := m) hp
  refine ⟨C, hC, fun s hs f hf hcs hI ν inst r hr hsupp => ?_⟩
  let bound := C * r ^ (s * p) * ((1 - s) * ∫ v, displacementKernel f p s v)
  obtain ⟨B, _, hB⟩ := shiftMass_bound hf hcs hp
  have hshiftI : Integrable (fun h => shiftMass f p (-h)) ν := (integrable_const B).mono'
    ((shiftMass_measurable hf p).comp measurable_neg).aestronglyMeasurable (Eventually.of_forall fun h => by
      rw [Real.norm_of_nonneg (shiftMass_nonneg f p (-h))]
      exact hB (-h))
  calc
    _ ≤ ∫ h, shiftMass f p (-h) ∂ν := integral_probabilitySmoothing_error_le hf hcs hp ν
    _ ≤ ∫ _ : TestSpace m, bound ∂ν := integral_mono_ae hshiftI (integrable_const _)
      (hsupp.mono fun h hh => hcontrol s hs f hf hcs hI (-h) r hr (by simpa only [norm_neg] using hh))
    _ = _ := by simp only [integral_const, probReal_univ, one_smul, bound]

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace SobolevSharp

theorem totallyBounded_range_of_uniform_near {X : Type*} [PseudoMetricSpace X] {u : ℕ → X}
    (hApprox : ∀ ε > (0 : ℝ), ∃ v : ℕ → X, TotallyBounded (range v) ∧ ∀ j, dist (u j) (v j) < ε) :
    TotallyBounded (range u) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨v, hv, hdist⟩ := hApprox (ε / 2) (half_pos hε)
  obtain ⟨T, hT, hcover⟩ := Metric.totallyBounded_iff.mp hv (ε / 2) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  rintro _ ⟨j, rfl⟩
  obtain ⟨y, hyT, hyv⟩ := mem_iUnion₂.mp (hcover (mem_range_self j))
  refine mem_iUnion₂.mpr ⟨y, hyT, ?_⟩
  exact (dist_triangle (u j) (v j) y).trans_lt (by linarith [hdist j, mem_ball.mp hyv])

theorem exists_subseq_tendsto_all_coordinates {X : ℕ → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, CompleteSpace (X i)] (u : ℕ → ∀ i, X i)
    (hT : ∀ i, TotallyBounded (range fun j => u j i)) :
    ∃ (v : ∀ i, X i) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ i, Tendsto (fun j => u (σ j) i) atTop (𝓝 (v i)) := by
  let K (i : ℕ) := closure (range fun j => u j i)
  have hK (i : ℕ) : IsCompact (K i) := (hT i).closure.isCompact_of_isClosed isClosed_closure
  have hprod : IsCompact (Set.pi univ K) := isCompact_univ_pi hK
  obtain ⟨v, _, σ, hσ, hu⟩ := hprod.tendsto_subseq (fun j i _ => subset_closure (mem_range_self j))
  exact ⟨v, σ, hσ, fun i => (continuous_apply i).continuousAt.tendsto.comp hu⟩

theorem setIntegral_abs_le_measure_add_power {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    {f : E → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) {q : ℝ} (hq : 1 ≤ q)
    {A : Set E} (hA : MeasurableSet A) (hAfinite : (volume : Measure E) A ≠ ⊤) :
    (∫ x in A, |f x|) ≤ volume.real A + ∫ x, |f x| ^ q := by
  have hi := integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure E)) hf hcs (zero_lt_one.trans_le hq)
  have hiabs : Integrable (fun x => |f x|) (volume : Measure E) := by
    simpa only [Real.rpow_one] using
      integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure E)) hf hcs zero_lt_one
  have hi₁ : IntegrableOn (fun _ : E => (1 : ℝ)) A := integrableOn_const hAfinite
  have hpt (x : E) : |f x| ≤ 1 + |f x| ^ q := by
    by_cases h : |f x| ≤ 1
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · have h' : (1 : ℝ) ≤ |f x| := le_of_not_ge h
      have hpow : |f x| ≤ |f x| ^ q := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h' hq
      exact hpow.trans (le_add_of_nonneg_left zero_le_one)
  calc
    _ ≤ ∫ x in A, 1 + |f x| ^ q := setIntegral_mono_on hiabs.integrableOn (hi₁.add hi.integrableOn) hA
      (fun x _ => hpt x)
    _ = volume.real A + ∫ x in A, |f x| ^ q := by
      rw [integral_add hi₁ hi.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ _ := add_le_add (le_refl _) (setIntegral_le_integral hi
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _))

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal

namespace SobolevSharp

noncomputable def normedBumpMeasure {m : ℕ} (φ : ContDiffBump (0 : TestSpace m)) : Measure (TestSpace m) :=
  volume.withDensity fun x => ENNReal.ofReal (φ.normed volume x)

theorem isProbabilityMeasure_normedBumpMeasure {m : ℕ} (φ : ContDiffBump (0 : TestSpace m)) :
    IsProbabilityMeasure (normedBumpMeasure φ) := by
  refine ⟨?_⟩
  unfold normedBumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume))
      (Eventually.of_forall (φ.nonneg_normed (μ := volume))),
    φ.integral_normed, ENNReal.ofReal_one]

theorem ae_norm_le_normedBumpMeasure {m : ℕ} (φ : ContDiffBump (0 : TestSpace m)) :
    ∀ᵐ h ∂normedBumpMeasure φ, ‖h‖ ≤ φ.rOut := by
  let D : Set (TestSpace m) := {h | ¬ ‖h‖ ≤ φ.rOut}
  have hD : MeasurableSet D := (measurableSet_le measurable_norm measurable_const).compl
  apply ae_iff.mpr
  change normedBumpMeasure φ D = 0
  rw [normedBumpMeasure, withDensity_apply _ hD]
  refine (setLIntegral_eq_zero_iff hD (φ.continuous_normed (μ := volume)).measurable.ennreal_ofReal).mpr ?_
  refine Eventually.of_forall fun h hh => ?_
  have hz : φ.normed volume h = 0 := by
    by_contra hn
    have hball : h ∈ ball (0 : TestSpace m) φ.rOut := φ.support_normed_eq (μ := volume) ▸ mem_support.mpr hn
    exact hh (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hball))
  rw [hz, ENNReal.ofReal_zero]

theorem probabilitySmoothing_normedBumpMeasure {m : ℕ} (φ : ContDiffBump (0 : TestSpace m))
    (f : TestSpace m → ℝ) (x : TestSpace m) :
    probabilitySmoothing (normedBumpMeasure φ) f x = ∫ y, φ.normed volume (x - y) * f y := by
  let b (h : TestSpace m) := Real.toNNReal (φ.normed volume h)
  have hb : Measurable b := by
    exact (φ.continuous_normed (μ := volume)).measurable.real_toNNReal
  change (∫ h, f (x - h) ∂(volume : Measure (TestSpace m)).withDensity (fun h => b h)) = _
  rw [integral_withDensity_eq_integral_smul hb]
  simp only [b, NNReal.smul_def, Real.coe_toNNReal _ (φ.nonneg_normed (μ := volume) _), smul_eq_mul]
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]

theorem exists_normedBump_bound_lipschitz {m : ℕ} (φ : ContDiffBump (0 : TestSpace m)) :
    ∃ B ≥ 0, ∃ L : ℝ≥0, (∀ y, |φ.normed volume y| ≤ B) ∧ LipschitzWith L (φ.normed volume) := by
  let b := φ.normed (volume : Measure (TestSpace m))
  have hc : ContDiff ℝ ∞ b := φ.contDiff_normed
  have hcs : HasCompactSupport b := φ.hasCompactSupport_normed
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hc.continuous
  have hB0 : 0 ≤ B := (norm_nonneg (b 0)).trans (hB 0)
  have hcd := hc.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous hcd
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ b 0)).trans (hD 0)
  refine ⟨B, hB0, D.toNNReal, fun y => by simpa only [Real.norm_eq_abs] using hB y, ?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hc.differentiable (by simp))
  intro y
  exact_mod_cast (show ‖fderiv ℝ b y‖ ≤ (D.toNNReal : ℝ) by rw [Real.coe_toNNReal _ hD0]; exact hD y)

theorem integral_kernel_local_bounds {m : ℕ} {φ f : TestSpace m → ℝ}
    (hf : Integrable f) {L : ℝ≥0} (hlip : LipschitzWith L φ) {B R r : ℝ}
    (hB : ∀ z, |φ z| ≤ B) (hφ : ∀ z, r < ‖z‖ → φ z = 0) :
    let M := ∫ y in closedBall (0 : TestSpace m) (R + r), |f y|
    (∀ x ∈ closedBall (0 : TestSpace m) R, |∫ y, φ (x - y) * f y| ≤ B * M) ∧
    (∀ x ∈ closedBall (0 : TestSpace m) R, ∀ z ∈ closedBall (0 : TestSpace m) R,
      |(∫ y, φ (x - y) * f y) - ∫ y, φ (z - y) * f y| ≤ ((L : ℝ) * ‖x - z‖) * M) := by
  intro M
  let K := closedBall (0 : TestSpace m) (R + r)
  let g (x y : TestSpace m) := φ (x - y) * f y
  have hi (x : TestSpace m) : Integrable (g x) := by
    have hm : Measurable (fun y => φ (x - y)) := hlip.continuous.measurable.comp (measurable_const.sub measurable_id)
    refine (hf.abs.const_mul B).mono' (hm.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [g, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
  have hvanish (x : TestSpace m) (hx : x ∈ closedBall (0 : TestSpace m) R)
      (y : TestSpace m) (hy : y ∉ K) : g x y = 0 := by
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hy' : R + r < ‖y‖ := lt_of_not_ge (by simpa only [K, mem_closedBall, dist_zero_right] using hy)
    have hle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
    simp only [g, hφ _ (by linarith), zero_mul]
  have hrestrict (x : TestSpace m) (hx : x ∈ closedBall (0 : TestSpace m) R) :
      (∫ y, g x y) = ∫ y in K, g x y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (hvanish x hx)).symm
  constructor
  · intro x hx
    change |∫ y, g x y| ≤ B * M
    rw [hrestrict x hx]
    calc
      _ ≤ ∫ y in K, |g x y| := by simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := (volume : Measure (TestSpace m)).restrict K) (g x)
      _ ≤ ∫ y in K, B * |f y| := integral_mono (hi x).abs.integrableOn (hf.abs.const_mul _).integrableOn
        (fun y => by simp only [g, abs_mul]; exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _))
      _ = _ := integral_const_mul _ _
  · intro x hx z hz
    let c : ℝ := (L : ℝ) * ‖x - z‖
    have hdiff : IntegrableOn (fun y => |g x y - g z y|) K := ((hi x).sub (hi z)).abs.integrableOn
    have hmul : IntegrableOn (fun y => c * |f y|) K := (hf.abs.const_mul c).integrableOn
    have hle : (∫ y in K, |g x y - g z y|) ≤ ∫ y in K, c * |f y| := by
      refine integral_mono hdiff hmul ?_
      intro y
      have hdist := hlip.dist_le_mul (x - y) (z - y)
      rw [Real.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right] at hdist
      simp only [g, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
    have hnorm : |(∫ y in K, g x y - g z y)| ≤ ∫ y in K, |g x y - g z y| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (μ := (volume : Measure (TestSpace m)).restrict K) (fun y : TestSpace m => g x y - g z y))
    change |(∫ y, g x y) - ∫ y, g z y| ≤ c * M
    rw [hrestrict x hx, hrestrict z hz, ← integral_sub (hi x).integrableOn (hi z).integrableOn]
    exact hnorm.trans (hle.trans_eq (integral_const_mul c _))

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction NNReal

namespace SobolevSharp

theorem totallyBounded_smoothing_on_ball {m : ℕ} (u : ℕ → TestSpace m → ℝ) (q : ℕ → ℝ)
    (hu : ∀ j, Continuous (u j)) (hsupp : ∀ j, HasCompactSupport (u j))
    (hq : ∀ j, 1 ≤ q j) (hnorm : ∀ j, (∫ x, |u j x| ^ q j) ≤ 1)
    (φ : ContDiffBump (0 : TestSpace m)) (R : ℝ) :
    ∃ w : ℕ → (closedBall (0 : TestSpace m) R →ᵇ ℝ),
      (∀ j x, w j x = probabilitySmoothing (normedBumpMeasure φ) (u j) x) ∧ TotallyBounded (range w) := by
  let K := closedBall (0 : TestSpace m) R
  let S := closedBall (0 : TestSpace m) (R + φ.rOut)
  let ν := normedBumpMeasure φ
  let M := (volume : Measure (TestSpace m)).real S + 1
  let b := φ.normed (volume : Measure (TestSpace m))
  let v (j : ℕ) (x : K) := probabilitySmoothing ν (u j) x.val
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨B, hB, L, hb, hLip⟩ := exists_normedBump_bound_lipschitz φ
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg zero_le_one
  have hL : 0 ≤ (L : ℝ) * M := mul_nonneg L.coe_nonneg hM
  have hMbound (j : ℕ) : (∫ y in S, |u j y|) ≤ M :=
    (setIntegral_abs_le_measure_add_power (hu j) (hsupp j) (hq j)
      isClosed_closedBall.measurableSet (isCompact_closedBall _ _).measure_lt_top.ne).trans
      (add_le_add (le_refl _) (hnorm j))
  have hzero (y : TestSpace m) (hy : φ.rOut < ‖y‖) : b y = 0 := by
    by_contra hn
    have hball : y ∈ ball (0 : TestSpace m) φ.rOut :=
      φ.support_normed_eq (μ := volume) ▸ mem_support.mpr hn
    exact hy.not_ge (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hball))
  have hI (j : ℕ) : Integrable (u j) := (hu j).integrable_of_hasCompactSupport (hsupp j)
  have hlocal (j : ℕ) := integral_kernel_local_bounds (hI j) hLip hb hzero (R := R)
  have hbv (j : ℕ) (x : K) : |v j x| ≤ B * M := by
    rw [show v j x = ∫ y, b (x - y) * u j y from probabilitySmoothing_normedBumpMeasure φ (u j) x]
    exact ((hlocal j).1 x x.property).trans (mul_le_mul_of_nonneg_left (hMbound j) hB)
  have hdv (j : ℕ) (x y : K) : dist (v j x) (v j y) ≤ ((L : ℝ) * M) * dist x y := by
    rw [Real.dist_eq,
      show v j x = ∫ z, b (x - z) * u j z from probabilitySmoothing_normedBumpMeasure φ (u j) x,
      show v j y = ∫ z, b (y - z) * u j z from probabilitySmoothing_normedBumpMeasure φ (u j) y]
    refine ((hlocal j).2 x x.property y y.property).trans ?_
    change ((L : ℝ) * ‖(x : TestSpace m) - y‖) * (∫ z in S, |u j z|) ≤
      ((L : ℝ) * M) * ‖(x : TestSpace m) - y‖
    calc
      _ ≤ ((L : ℝ) * ‖(x : TestSpace m) - y‖) * M :=
        mul_le_mul_of_nonneg_left (hMbound j) (mul_nonneg L.coe_nonneg (norm_nonneg _))
      _ = _ := by ring
  have hlipV (j : ℕ) : LipschitzWith (((L : ℝ) * M).toNNReal) (v j) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.coe_toNNReal _ hL]
      exact hdv j x y
  let w (j : ℕ) : K →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨v j, (hlipV j).continuous⟩ (2 * B * M)
    (fun x y => by
      change |v j x - v j y| ≤ 2 * B * M
      exact (abs_sub _ _).trans (by linarith [hbv j x, hbv j y]))
  have hw (j : ℕ) (x : K) : w j x = v j x := rfl
  refine ⟨w, hw, ?_⟩
  have heq : Equicontinuous ((↑) : range w → K → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    let d := ε / ((L : ℝ) * M + 1)
    have hd : 0 < d := div_pos hε (by linarith)
    refine ⟨d, hd, fun x y hxy a => ?_⟩
    obtain ⟨j, hj⟩ := a.property
    rw [← hj, hw, hw]
    refine (hdv j x y).trans_lt ?_
    have han : ((L : ℝ) * M + 1) * dist x y < ε := by
      have h := (lt_div_iff₀ (show 0 < (L : ℝ) * M + 1 by linarith)).mp hxy
      simpa only [mul_comm] using h
    exact (mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) * M ≤ (L : ℝ) * M + 1) dist_nonneg).trans_lt han
  have hcompact := BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) (B * M))
    (isCompact_closedBall _ _) (range w)
    (fun a x ha => by
      obtain ⟨j, rfl⟩ := ha
      simpa only [hw, mem_closedBall, Real.dist_eq, sub_zero] using hbv j x) heq
  exact hcompact.totallyBounded.subset subset_closure

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped NNReal

theorem toReal_eLpNorm_eq_rpow_integral {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {f : E → F} {q : ℝ≥0} (hq : 0 < q)
    (hi : Integrable (fun x => ‖f x‖ ^ (q : ℝ)) μ) :
    (eLpNorm f q μ).toReal = (∫ x, ‖f x‖ ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) := by
  have hnonneg : ∀ x, 0 ≤ ‖f x‖ ^ (q : ℝ) := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (q : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ (q : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm (f x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) q.coe_nonneg]
  rw [eLpNorm_nnreal_eq_lintegral hq.ne', hlin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped BoundedContinuousFunction ENNReal NNReal Topology

noncomputable def localBallMeasure (m : ℕ) (R : ℝ) :
    Measure (closedBall (0 : TestSpace m) R) :=
  (volume : Measure (TestSpace m)).comap Subtype.val

instance isFiniteMeasure_localBallMeasure (m : ℕ) (R : ℝ) :
    IsFiniteMeasure (localBallMeasure m R) where
  measure_univ_lt_top := by
    rw [localBallMeasure, (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).comap_apply,
      Set.image_univ, Subtype.range_coe]
    exact (isCompact_closedBall _ _).measure_lt_top

noncomputable def localBallLp {m : ℕ} (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (R : ℝ)
    {f : TestSpace m → ℝ} (hf : Continuous f) : Lp ℝ (p : ℝ≥0∞) (localBallMeasure m R) := by
  letI : CompactSpace (closedBall (0 : TestSpace m) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ContinuousMap.toLp p (localBallMeasure m R) ℝ ⟨_, hf.comp continuous_subtype_val⟩

theorem coeFn_localBallLp {m : ℕ} (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (R : ℝ)
    {f : TestSpace m → ℝ} (hf : Continuous f) :
    (localBallLp p R hf : closedBall (0 : TestSpace m) R → ℝ) =ᵐ[localBallMeasure m R]
      fun x => f x := by
  let : CompactSpace (closedBall (0 : TestSpace m) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ContinuousMap.coeFn_toLp (μ := localBallMeasure m R) (𝕜 := ℝ)
    (p := (p : ℝ≥0∞)) ⟨_, hf.comp continuous_subtype_val⟩

theorem dist_localBallLp_smoothing {m : ℕ} (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 0 < p) (R : ℝ) {f : TestSpace m → ℝ} (hf : Continuous f)
    (w : closedBall (0 : TestSpace m) R →ᵇ ℝ) {g : TestSpace m → ℝ}
    (hw : ∀ x, w x = g x) :
    dist (localBallLp p R hf) (BoundedContinuousFunction.toLp p (localBallMeasure m R) ℝ w) =
      (∫ x in closedBall (0 : TestSpace m) R, |g x - f x| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
  let K := closedBall (0 : TestSpace m) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let μ := localBallMeasure m R
  let G := BoundedContinuousFunction.toLp p μ ℝ w
  let F := localBallLp p R hf
  have hfg : (⇑G - ⇑F) =ᵐ[μ] fun x : K => w x - f x :=
    (BoundedContinuousFunction.coeFn_toLp p μ ℝ w).sub (coeFn_localBallLp p R hf)
  have hc : Continuous (fun x : K => |w x - f x| ^ (p : ℝ)) :=
    (Real.continuous_rpow_const p.coe_nonneg).comp
      (w.continuous.sub (hf.comp continuous_subtype_val)).abs
  rw [dist_comm, Lp.dist_def, eLpNorm_congr_ae hfg, toReal_eLpNorm_eq_rpow_integral hp]
  · simp only [Real.norm_eq_abs]
    congr 1
    simpa only [hw, μ, localBallMeasure] using (integral_subtype_comap (μ := (volume : Measure (TestSpace m)))
      isClosed_closedBall.measurableSet (fun x => |g x - f x| ^ (p : ℝ)))
  · have hcompact : HasCompactSupport (fun x : K => |w x - f x| ^ (p : ℝ)) :=
      isClosed_closure.isCompact
    simpa only [Real.norm_eq_abs] using hc.integrable_of_hasCompactSupport hcompact

theorem totallyBounded_localBallLp {m : ℕ} (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < (p : ℝ)) (u : ℕ → TestSpace m → ℝ) (s q : ℕ → ℝ)
    (hu : ∀ j, Continuous (u j)) (hsupp : ∀ j, HasCompactSupport (u j))
    (hq : ∀ j, 1 ≤ q j) (hnorm : ∀ j, (∫ x, |u j x| ^ q j) ≤ 1)
    {s₀ M : ℝ} (hs₀ : 0 < s₀) (hM : 0 ≤ M)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hsmin : ∀ j, s₀ ≤ s j)
    (hI : ∀ j, Integrable (displacementKernel (u j) p (s j)))
    (hE : ∀ j, (1 - s j) * (∫ v, displacementKernel (u j) p (s j) v) ≤ M)
    (R : ℝ) : TotallyBounded (range fun j => localBallLp p R (hu j)) := by
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans hp
  obtain ⟨C, hC, hCbound⟩ := uniform_probabilitySmoothing_error (m := m) hp
  refine totallyBounded_range_of_uniform_near fun ε hε => ?_
  let A (r : ℝ) := (C * M * r ^ (s₀ * (p : ℝ))) ^ (1 / (p : ℝ))
  have hlim : Tendsto A (𝓝 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0) := tendsto_id
    have hpow := hid.rpow_const_nhds_zero (mul_pos hs₀ hp₀)
    have hmul : Tendsto (fun r : ℝ => C * M * r ^ (s₀ * (p : ℝ))) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    exact hmul.rpow_const_nhds_zero (one_div_pos.mpr hp₀)
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), A r < ε := hlim (Iio_mem_nhds hε)
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.eventually_nhds_iff.mp hsmall
  let r := min 1 (δ / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hδ)
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hrsmall : A r < ε := hδsmall (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hr] using hrδ)
  let φ : ContDiffBump (0 : TestSpace m) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨w, hw, hTw⟩ := totallyBounded_smoothing_on_ball u q hu hsupp hq hnorm φ R
  let T := BoundedContinuousFunction.toLp (E := ℝ) p (localBallMeasure m R) ℝ
  refine ⟨⇑T ∘ w, ?_, fun j => ?_⟩
  · simpa only [← range_comp] using hTw.image T.uniformContinuous
  · let ν := normedBumpMeasure φ
    let : IsProbabilityMeasure ν := isProbabilityMeasure_normedBumpMeasure φ
    have hpowI := (probabilitySmoothing_error_integrable_and_le (hu j) (hsupp j) hp ν).1
    change dist (localBallLp p R (hu j))
      (BoundedContinuousFunction.toLp p (localBallMeasure m R) ℝ (w j)) < ε
    rw [dist_localBallLp_smoothing p (NNReal.coe_pos.mp hp₀) R (hu j) (w j) (hw j)]
    refine (Real.rpow_le_rpow
      (integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) ?_
      (one_div_pos.mpr hp₀).le).trans_lt hrsmall
    calc
      _ ≤ ∫ x, |probabilitySmoothing ν (u j) x - u j x| ^ (p : ℝ) :=
        setIntegral_le_integral hpowI (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      _ ≤ C * r ^ (s j * (p : ℝ)) * ((1 - s j) * ∫ v, displacementKernel (u j) p (s j) v) :=
        hCbound (s j) (hs j) (u j) (hu j) (hsupp j) (hI j) ν r hr (ae_norm_le_normedBumpMeasure φ)
      _ ≤ C * r ^ (s j * (p : ℝ)) * M :=
        mul_le_mul_of_nonneg_left (hE j) (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))
      _ ≤ C * r ^ (s₀ * (p : ℝ)) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (mul_le_mul_of_nonneg_right (hsmin j) hp₀.le))
            hC.le) hM
      _ = C * M * r ^ (s₀ * (p : ℝ)) := by ring

/-- A single subsequence converges strongly on every closed ball of integer radius. -/
theorem exists_subseq_tendsto_localBallLp {m : ℕ} (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < (p : ℝ)) (u : ℕ → TestSpace m → ℝ) (s q : ℕ → ℝ)
    (hu : ∀ j, Continuous (u j)) (hsupp : ∀ j, HasCompactSupport (u j))
    (hq : ∀ j, 1 ≤ q j) (hnorm : ∀ j, (∫ x, |u j x| ^ q j) ≤ 1)
    {s₀ M : ℝ} (hs₀ : 0 < s₀) (hM : 0 ≤ M)
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hsmin : ∀ j, s₀ ≤ s j)
    (hI : ∀ j, Integrable (displacementKernel (u j) p (s j)))
    (hE : ∀ j, (1 - s j) * (∫ v, displacementKernel (u j) p (s j) v) ≤ M) :
    ∃ (v : ∀ i : ℕ, Lp ℝ (p : ℝ≥0∞) (localBallMeasure m i)) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ i : ℕ, Tendsto (fun j => localBallLp p i (hu (σ j))) atTop (𝓝 (v i)) :=
  exists_subseq_tendsto_all_coordinates (fun j i => localBallLp p i (hu j))
    (fun i => totallyBounded_localBallLp p hp u s q hu hsupp hq hnorm hs₀ hM hs hsmin hI hE i)

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ENNReal NNReal Topology

theorem exists_subseq_tendsto_ae_all_coordinates {X : ℕ → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) (f : ∀ i, ℕ → X i → ℝ)
    (g : ∀ i, X i → ℝ) (h : ∀ i, TendstoInMeasure (μ i) (f i) atTop (g i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i, ∀ᵐ x ∂μ i, Tendsto (fun n => f i (σ n) x) atTop (𝓝 (g i x)) := by
  let r (n : ℕ) := (2 : ℝ≥0∞)⁻¹ ^ n
  let S (i n j : ℕ) := {x : X i | r n ≤ edist (f i j x) (g i x)}
  have hr (n : ℕ) : 0 < r n := ENNReal.pow_pos (by simp) _
  have hsmall (n i : ℕ) : ∀ᶠ j in atTop, μ i (S i n j) ≤ r n :=
    ((h i (r n) (hr n)).eventually (gt_mem_nhds (hr n))).mono fun _ hj => hj.le
  obtain ⟨σ, hσ, hdiag⟩ := extraction_forall_of_eventually (P := fun n j =>
      ∀ i ∈ Finset.range (n + 1), μ i (S i n j) ≤ r n)
    (fun n => (Filter.eventually_all_finset _).mpr fun i _ => hsmall n i)
  refine ⟨σ, hσ, fun i => ?_⟩
  let A (n : ℕ) := if i ≤ n then S i n (σ n) else ∅
  have hA (n : ℕ) : μ i (A n) ≤ r n := by
    by_cases hn : i ≤ n
    · simpa only [A, if_pos hn] using hdiag n i (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    · simp [A, hn]
  have hsum : (∑' n, μ i (A n)) ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hA)
    simpa only [r, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      ENNReal.ofNat_ne_top (n := 2)
  have hrzero : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  filter_upwards [ae_eventually_notMem hsum] with x hx
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hx, eventually_ge_atTop i, hrzero.eventually (gt_mem_nhds hε)] with n hn hi hlt
  have hdist : edist (f i (σ n) x) (g i x) < r n := by
    simpa only [A, if_pos hi, S, Set.mem_ofPred_eq, not_le] using hn
  exact hdist.trans hlt

theorem exists_tendsto_ae_of_localBall_tendsto {m : ℕ} {u : ℕ → TestSpace m → ℝ}
    {v : ∀ i : ℕ, closedBall (0 : TestSpace m) i → ℝ}
    (h : ∀ i : ℕ, ∀ᵐ (x : closedBall (0 : TestSpace m) i) ∂localBallMeasure m i,
      Tendsto (fun j => u j x) atTop (𝓝 (v i x))) :
    ∃ f : TestSpace m → ℝ, (∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (f x))) ∧
      ∀ i : ℕ, (fun x : closedBall (0 : TestSpace m) i => f x) =ᵐ[localBallMeasure m i] v i := by
  let f (x : TestSpace m) := limUnder atTop (fun j => u j x)
  have hlocal (i : ℕ) : ∀ᵐ (x : closedBall (0 : TestSpace m) i) ∂localBallMeasure m i,
      Tendsto (fun j => u j x) atTop (𝓝 (f x)) :=
    (h i).mono fun x hx => by
      change Tendsto (fun j => u j x) atTop (𝓝 (limUnder atTop (fun j => u j x)))
      rw [hx.limUnder_eq]
      exact hx
  have hglobal : ∀ᵐ x : TestSpace m, Tendsto (fun j => u j x) atTop (𝓝 (f x)) := by
    have hball (i : ℕ) : ∀ᵐ x ∂volume.restrict (closedBall (0 : TestSpace m) i),
        Tendsto (fun j => u j x) atTop (𝓝 (f x)) :=
      (ae_restrict_iff_subtype isClosed_closedBall.measurableSet).mpr (hlocal i)
    have ha := ae_restrict_iUnion_eq (μ := (volume : Measure (TestSpace m)))
      (fun i : ℕ => closedBall (0 : TestSpace m) i)
    rw [iUnion_closedBall_nat, Measure.restrict_univ] at ha
    rw [ha]
    exact eventually_iSup.mpr hball
  refine ⟨f, hglobal, fun i => ?_⟩
  exact (h i).mono fun _ hx => hx.limUnder_eq

/-- Refine one simultaneous local Lp limit to an almost-everywhere limit on
the whole space, preserving each local Lp limit. -/
theorem exists_subseq_ae_of_tendsto_localBallLp {m : ℕ} (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, Continuous (u j))
    (v : ∀ i : ℕ, Lp ℝ (p : ℝ≥0∞) (localBallMeasure m i))
    (hv : ∀ i : ℕ, Tendsto (fun j => localBallLp p i (hu j)) atTop (𝓝 (v i))) :
    ∃ (f : TestSpace m → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      AEStronglyMeasurable f volume ∧
      (∀ᵐ x, Tendsto (fun j => u (σ j) x) atTop (𝓝 (f x))) ∧
      ∀ i : ℕ, ((fun x : closedBall (0 : TestSpace m) i => f x) =ᵐ[localBallMeasure m i] v i) ∧
        Tendsto (fun j => localBallLp p i (hu (σ j))) atTop (𝓝 (v i)) := by
  have hmeasure (i : ℕ) : TendstoInMeasure (localBallMeasure m i)
      (fun j (x : closedBall (0 : TestSpace m) i) => u j x) atTop (v i) :=
    (tendstoInMeasure_of_tendsto_Lp (hv i)).congr (fun j => coeFn_localBallLp p i (hu j))
      (EventuallyEq.rfl)
  obtain ⟨σ, hσ, hpoint⟩ := exists_subseq_tendsto_ae_all_coordinates (fun i => localBallMeasure m i)
    (fun _ j x => u j x) (fun i => ⇑(v i)) hmeasure
  obtain ⟨f, hf, hlocal⟩ := exists_tendsto_ae_of_localBall_tendsto hpoint
  refine ⟨f, σ, hσ, ?_, hf, fun i => ⟨hlocal i, (hv i).comp hσ.tendsto_atTop⟩⟩
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun j => (hu (σ j)).aestronglyMeasurable) hf

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped ENNReal Topology

theorem lintegral_abs_rpow_le_liminf {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {f : X → ℝ} {q : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : Tendsto q atTop (𝓝 r)) (hu : ∀ j, AEMeasurable (u j) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (f x))) :
    (∫⁻ x, ENNReal.ofReal (|f x| ^ r) ∂μ) ≤
      liminf (fun j => ∫⁻ x, ENNReal.ofReal (|u j x| ^ q j) ∂μ) atTop := by
  have hpt : ∀ᵐ x ∂μ, Tendsto (fun j => ENNReal.ofReal (|u j x| ^ q j)) atTop
      (𝓝 (ENNReal.ofReal (|f x| ^ r))) := h.mono fun _ hx =>
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.abs.rpow hq (Or.inr hr))
  calc
    _ = ∫⁻ x, liminf (fun j => ENNReal.ofReal (|u j x| ^ q j)) atTop ∂μ :=
      lintegral_congr_ae (hpt.mono fun _ hx => hx.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le' fun j =>
      ((continuous_abs.measurable.comp_aemeasurable (hu j)).pow aemeasurable_const).ennreal_ofReal

theorem integrable_abs_rpow_of_ae_critical_normalization {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : ℕ → X → ℝ} {f : X → ℝ} {q : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hq : Tendsto q atTop (𝓝 r)) (hu : ∀ j, AEMeasurable (u j) μ)
    (hf : AEMeasurable f μ) (h : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (f x)))
    (hI : ∀ j, Integrable (fun x => |u j x| ^ q j) μ)
    (hnorm : ∀ j, (∫ x, |u j x| ^ q j ∂μ) ≤ 1) :
    Integrable (fun x => |f x| ^ r) μ ∧ (∫ x, |f x| ^ r ∂μ) ≤ 1 := by
  have hnn {g : X → ℝ} {t : ℝ} : 0 ≤ᵐ[μ] fun x => |g x| ^ t :=
    Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hnorm' (j : ℕ) : (∫⁻ x, ENNReal.ofReal (|u j x| ^ q j) ∂μ) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hI j) hnn, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hnorm j)
  have hmass : (∫⁻ x, ENNReal.ofReal (|f x| ^ r) ∂μ) ≤ 1 := by
    refine (lintegral_abs_rpow_le_liminf hr hq hu h).trans ?_
    exact (liminf_le_liminf (Eventually.of_forall hnorm')).trans_eq (liminf_const _)
  have hfI : Integrable (fun x => |f x| ^ r) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (((continuous_abs.measurable.comp_aemeasurable hf).pow aemeasurable_const).aestronglyMeasurable) hnn).mp
      (ne_top_of_le_ne_top ENNReal.one_ne_top hmass)
  refine ⟨hfI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfI hnn, ← ENNReal.ofReal_one] at hmass
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hmass

end SobolevSharp
open Filter Function MeasureTheory Set

namespace SobolevSharp

theorem measurable_probabilitySmoothing {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] :
    Measurable (probabilitySmoothing ν f) :=
  (hf.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem integral_abs_rpow_probabilitySmoothing_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) {B p : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (hp : 1 ≤ p)
    (hfI : Integrable (fun x => |f x| ^ p)) (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] :
    (∫ x, |probabilitySmoothing ν f x| ^ p) ≤ ∫ x, |f x| ^ p := by
  let μ : Measure (TestSpace m) := volume
  let P (x : TestSpace m) := |f x| ^ p
  let k (z : TestSpace m × TestSpace m) := P (z.1 - z.2)
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hP (x : TestSpace m) : 0 ≤ P x := Real.rpow_nonneg (abs_nonneg _) _
  have hk (z : TestSpace m × TestSpace m) : 0 ≤ k z := hP (z.1 - z.2)
  have hpmeas : Measurable P := (continuous_abs.measurable.comp hf.measurable).pow measurable_const
  have hkm : Measurable k := hpmeas.comp (measurable_fst.sub measurable_snd)
  have hkI : Integrable k (μ.prod ν) := by
    refine (integrable_prod_iff' hkm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun h => ?_, ?_⟩
    · exact hfI.comp_sub_right h
    · have hnorm (x h : TestSpace m) : ‖k (x, h)‖ = k (x, h) := Real.norm_of_nonneg (hk (x, h))
      simp_rw [hnorm]
      have htranslate (h : TestSpace m) : (∫ x, k (x, h) ∂μ) = ∫ x, P x ∂μ :=
        integral_sub_right_eq_self (μ := μ) P h
      simp_rw [htranslate]
      exact integrable_const _
  have hbound (x : TestSpace m) : |probabilitySmoothing ν f x| ^ p ≤ ∫ h, k (x, h) ∂ν := by
    have hmeas : Measurable (fun h => f (x - h)) := hf.measurable.comp (measurable_const.sub measurable_id)
    have h1 : Integrable (fun h => f (x - h)) ν :=
      (integrable_const B).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun h => hB (x - h))
    have h2 : Integrable (fun h => k (x, h)) ν := by
      refine (integrable_const (B ^ p)).mono'
        ((continuous_abs.measurable.comp hmeas).pow measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun h => ?_)
      rw [Real.norm_of_nonneg (hk _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hB (x - h)) hp₀
    exact probability_integral_abs_rpow_le hp h1 h2
  let Q (x : TestSpace m) := |probabilitySmoothing ν f x| ^ p
  have hQm : Measurable Q :=
    (continuous_abs.measurable.comp (measurable_probabilitySmoothing hf ν)).pow measurable_const
  have hQI : Integrable Q μ := by
    refine hkI.integral_prod_left.mono' hQm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [show ‖Q x‖ = Q x from Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hbound x
  calc
    _ ≤ ∫ x, ∫ h, k (x, h) ∂ν ∂μ := integral_mono hQI hkI.integral_prod_left hbound
    _ = ∫ h, ∫ x, k (x, h) ∂μ ∂ν := integral_integral_swap hkI
    _ = _ := by
      simp_rw [show ∀ h, (∫ x, k (x, h) ∂μ) = ∫ x, P x ∂μ from
        fun h => integral_sub_right_eq_self (μ := μ) P h]
      simp only [integral_const, probReal_univ, one_smul, P, μ]

theorem shiftMass_probabilitySmoothing_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 1 < p)
    (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] (v : TestSpace m) :
    shiftMass (probabilitySmoothing ν f) p v ≤ shiftMass f p v := by
  obtain ⟨B, hB⟩ := hcs.exists_bound_of_continuous hf
  let d (x : TestSpace m) := f (x + v) - f x
  have hd : Continuous d := (hf.comp (continuous_id.add continuous_const)).sub hf
  have hBd (x : TestSpace m) : ‖d x‖ ≤ B + B :=
    (norm_sub_le _ _).trans (add_le_add (hB (x + v)) (hB x))
  have hdI : Integrable (fun x => |d x| ^ p) :=
    (translated_power_integral_bound volume hf (zero_le_one.trans hp.le)
      (integrable_abs_rpow_of_hasCompactSupport hf hcs (zero_lt_one.trans hp)) v).1
  have hi (x : TestSpace m) : Integrable (fun h => f (x - h)) ν :=
    (integrable_const B).mono'
      (hf.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun h => hB (x - h))
  have hcomm (x : TestSpace m) :
      probabilitySmoothing ν f (x + v) - probabilitySmoothing ν f x = probabilitySmoothing ν d x := by
    unfold probabilitySmoothing
    rw [← integral_sub (hi (x + v)) (hi x)]
    simp only [d, add_sub_right_comm]
  simpa only [shiftMass, hcomm, d] using integral_abs_rpow_probabilitySmoothing_le hd hBd hp.le hdI ν

theorem displacement_energy_probabilitySmoothing_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p s : ℝ} (hp : 1 < p)
    (hI : Integrable (displacementKernel f p s))
    (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] :
    Integrable (displacementKernel (probabilitySmoothing ν f) p s) ∧
      (∫ v, displacementKernel (probabilitySmoothing ν f) p s v) ≤
        ∫ v, displacementKernel f p s v := by
  let u := probabilitySmoothing ν f
  have hm : Measurable (shiftMass u p) := by
    have hu := measurable_probabilitySmoothing hf ν
    have hd : Measurable (fun z : TestSpace m × TestSpace m => |u (z.2 + z.1) - u z.2| ^ p) :=
      (continuous_abs.measurable.comp
        ((hu.comp (measurable_snd.add measurable_fst)).sub (hu.comp measurable_snd))).pow measurable_const
    exact hd.stronglyMeasurable.integral_prod_right'.measurable
  have hk : Measurable (displacementKernel u p s) := hm.div (measurable_norm.pow measurable_const)
  have hle (v : TestSpace m) : displacementKernel u p s v ≤ displacementKernel f p s v :=
    div_le_div_of_nonneg_right (shiftMass_probabilitySmoothing_le hf hcs hp ν v)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hkI : Integrable (displacementKernel u p s) := by
    refine hI.mono' hk.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    have hv : 0 ≤ displacementKernel u p s v :=
      div_nonneg (shiftMass_nonneg u p v) (Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_of_nonneg hv]
    exact hle v
  exact ⟨hkI, integral_mono hkI hI hle⟩

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ENNReal NNReal Topology

theorem integral_norm_le_measure_mul_eLpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} {p : ℝ≥0} (hp : 1 ≤ (p : ℝ≥0∞))
    (hg : MemLp g (p : ℝ≥0∞) μ) :
    (∫ x, ‖g x‖ ∂μ) ≤
      (μ univ ^ (1 - 1 / (p : ℝ))).toReal * (eLpNorm g p μ).toReal := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast ENNReal.one_le_coe_iff.mp hp
  have hexp : 0 ≤ 1 - 1 / (p : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans_le hp')).mpr (by simpa using hp'))
  have hfinite : μ univ ^ (1 - 1 / (p : ℝ)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ _)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg.aestronglyMeasurable
  rw [ENNReal.toReal_one, one_div_one, ENNReal.coe_toReal] at h
  rw [integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable, ← eLpNorm_one_eq_lintegral_enorm]
  calc
    _ ≤ (eLpNorm g p μ * μ univ ^ (1 - 1 / (p : ℝ))).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hg.eLpNorm_ne_top hfinite) h
    _ = _ := by rw [ENNReal.toReal_mul, mul_comm]

theorem tendsto_integralOn_abs_sub_of_tendsto_localBallLp {m : ℕ} (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (R : ℝ) {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, Continuous (u j))
    {f : TestSpace m → ℝ} {F : Lp ℝ (p : ℝ≥0∞) (localBallMeasure m R)}
    (hf : ⇑F =ᵐ[localBallMeasure m R] fun x => f x)
    (h : Tendsto (fun j => localBallLp p R (hu j)) atTop (𝓝 F)) :
    (∀ j, IntegrableOn (fun x => u j x - f x) (closedBall (0 : TestSpace m) R)) ∧
      Tendsto (fun j => ∫ x in closedBall (0 : TestSpace m) R, |u j x - f x|) atTop (𝓝 0) := by
  let K := closedBall (0 : TestSpace m) R
  let μ := localBallMeasure m R
  let U (j : ℕ) := localBallLp p R (hu j)
  let g (j : ℕ) (x : K) := u j x - f x
  let C := (μ univ ^ (1 - 1 / (p : ℝ))).toReal
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hG (j : ℕ) : (⇑(U j) - ⇑F) =ᵐ[μ] g j :=
    (coeFn_localBallLp p R (hu j)).sub hf
  have hmem (j : ℕ) : MemLp (g j) (p : ℝ≥0∞) μ :=
    MemLp.ae_eq ((Lp.coeFn_sub (U j) F).trans (hG j)) (Lp.memLp (U j - F))
  refine ⟨fun j => ?_, ?_⟩
  · apply (integrableOn_iff_comap_subtypeVal isClosed_closedBall.measurableSet).mpr
    exact memLp_one_iff_integrable.mp ((hmem j).mono_exponent hp)
  · have hlim : Tendsto (fun j => C * dist (U j) F) atTop (𝓝 0) := by
      have hdist : Tendsto (fun j => dist (U j) F) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp h
      simpa only [mul_zero] using tendsto_const_nhds.mul hdist
    refine squeeze_zero (fun j => integral_nonneg (fun _ => abs_nonneg _)) (fun j => ?_) hlim
    rw [← integral_subtype_comap isClosed_closedBall.measurableSet
      (fun x => |u j x - f x|), Lp.dist_def, eLpNorm_congr_ae (hG j)]
    simpa only [Real.norm_eq_abs, C, g, μ, localBallMeasure] using
      integral_norm_le_measure_mul_eLpNorm hp (hmem j)

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ContDiff Convolution NNReal Topology

theorem contDiff_probabilitySmoothing_normedBumpMeasure {m : ℕ}
    (φ : ContDiffBump (0 : TestSpace m)) {f : TestSpace m → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (probabilitySmoothing (normedBumpMeasure φ) f) := by
  let b := φ.normed (volume : Measure (TestSpace m))
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h : ContDiff ℝ ∞ (f ⋆[L, volume] b) :=
    φ.hasCompactSupport_normed.contDiff_convolution_right L hf φ.contDiff_normed
  convert h using 1
  ext x
  rw [probabilitySmoothing_normedBumpMeasure, convolution_def]
  simp only [L, b, ContinuousLinearMap.mul_apply', mul_comm]

theorem probabilitySmoothing_sub_eq_indicator {m : ℕ} (φ : ContDiffBump (0 : TestSpace m))
    {u f : TestSpace m → ℝ} {R : ℝ} {x : TestSpace m} (hx : x ∈ closedBall (0 : TestSpace m) R)
    (hu : IntegrableOn u (closedBall (0 : TestSpace m) (R + φ.rOut)))
    (hf : IntegrableOn f (closedBall (0 : TestSpace m) (R + φ.rOut))) :
    let K := closedBall (0 : TestSpace m) (R + φ.rOut)
    probabilitySmoothing (normedBumpMeasure φ) u x - probabilitySmoothing (normedBumpMeasure φ) f x =
      probabilitySmoothing (normedBumpMeasure φ) (K.indicator (u - f)) x := by
  intro K
  let b := φ.normed (volume : Measure (TestSpace m))
  let T (g : TestSpace m → ℝ) (y : TestSpace m) := b (x - y) * g y
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  obtain ⟨B, _, _, hB, _⟩ := exists_normedBump_bound_lipschitz φ
  have hI {g : TestSpace m → ℝ} (hg : IntegrableOn g K) : IntegrableOn (T g) K := by
    change Integrable g (volume.restrict K) at hg
    have hb : Continuous (fun y => b (x - y)) := φ.continuous_normed.comp (continuous_const.sub continuous_id)
    refine (hg.abs.const_mul B).mono' (hb.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    simp only [T, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
  have hzero (y : TestSpace m) (hy : y ∉ K) : b (x - y) = 0 := by
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hy' : R + φ.rOut < ‖y‖ := lt_of_not_ge (by simpa only [K, mem_closedBall, dist_zero_right] using hy)
    have hle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
    have hout : x - y ∉ ball (0 : TestSpace m) φ.rOut := by
      simp only [mem_ball, dist_zero_right, not_lt]
      linarith
    by_contra hb
    exact hout (φ.support_normed_eq (μ := volume) ▸ mem_support.mpr hb)
  have hrestrict (g : TestSpace m → ℝ) : (∫ y, T g y) = ∫ y in K, T g y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by simp only [T, hzero y hy, zero_mul])).symm
  simp only [probabilitySmoothing_normedBumpMeasure]
  change (∫ y, T u y) - (∫ y, T f y) = ∫ y, T (K.indicator (u - f)) y
  rw [hrestrict u, hrestrict f, hrestrict (K.indicator (u - f)), ← integral_sub (hI hu) (hI hf)]
  refine setIntegral_congr_fun hK fun y hy => ?_
  simp only [T, indicator_of_mem hy, Pi.sub_apply, mul_sub]

theorem tendsto_probabilitySmoothing_differenceQuotient {m : ℕ}
    (φ : ContDiffBump (0 : TestSpace m)) {u : ℕ → TestSpace m → ℝ} {f : TestSpace m → ℝ}
    (hu : ∀ j, LocallyIntegrable (u j) volume) (hf : LocallyIntegrable f volume)
    (h : ∀ R : ℝ, Tendsto (fun j => ∫ y in closedBall (0 : TestSpace m) R, |u j y - f y|)
      atTop (𝓝 0))
    (x v : TestSpace m) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun j => (probabilitySmoothing (normedBumpMeasure φ) (u j) (x + r j • v) -
      probabilitySmoothing (normedBumpMeasure φ) (u j) x) / r j) atTop
      (𝓝 (fderiv ℝ (probabilitySmoothing (normedBumpMeasure φ) f) x v)) := by
  let ν := normedBumpMeasure φ
  let Q (g : TestSpace m → ℝ) (t : ℝ) :=
    (probabilitySmoothing ν g (x + t • v) - probabilitySmoothing ν g x) / t
  have hdiff := (contDiff_probabilitySmoothing_normedBumpMeasure φ hf).differentiable (by simp) x
  have hQ : Tendsto (fun j => Q f (r j)) atTop (𝓝 (fderiv ℝ (probabilitySmoothing ν f) x v)) := by
    change Tendsto (Q f ∘ r) atTop _
    simpa only [Q, ν, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hdiff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp hr
  let R := ‖x‖ + ‖v‖
  let K := closedBall (0 : TestSpace m) (R + φ.rOut)
  let b := φ.normed (volume : Measure (TestSpace m))
  obtain ⟨B, _, L, hB, hL⟩ := exists_normedBump_bound_lipschitz φ
  have hzero (y : TestSpace m) (hy : φ.rOut < ‖y‖) : b y = 0 := by
    by_contra hb
    have hball : y ∈ ball (0 : TestSpace m) φ.rOut :=
      φ.support_normed_eq (μ := volume) ▸ mem_support.mpr hb
    exact hy.not_ge (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hball))
  have hlim : Tendsto (fun j => ((L : ℝ) * ‖v‖) * ∫ y in K, |u j y - f y|) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (h (R + φ.rOut))
  have herr : Tendsto (fun j => Q (u j) (r j) - Q f (r j)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    have hrpos : ∀ᶠ j in atTop, 0 < r j := (tendsto_nhdsWithin_iff.mp hr).2
    have hrsmall : ∀ᶠ j in atTop, r j < 1 :=
      (hr.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hrpos, hrsmall] with j hj hj'
    have hx : x ∈ closedBall (0 : TestSpace m) R := by
      simpa only [mem_closedBall, dist_zero_right, R] using le_add_of_nonneg_right (norm_nonneg v)
    have hx' : x + r j • v ∈ closedBall (0 : TestSpace m) R := by
      rw [mem_closedBall, dist_zero_right]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hj]
      have hv : r j * ‖v‖ ≤ ‖v‖ := by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hj'.le (norm_nonneg v))
      exact add_le_add (le_refl ‖x‖) hv
    have huI : IntegrableOn (u j) K := (hu j).integrableOn_isCompact (isCompact_closedBall _ _)
    have hfI : IntegrableOn f K := hf.integrableOn_isCompact (isCompact_closedBall _ _)
    let d := K.indicator (u j - f)
    have hdI : Integrable d :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr (huI.sub hfI)
    have hd (z : TestSpace m) (hz : z ∈ closedBall (0 : TestSpace m) R) :
        probabilitySmoothing ν (u j) z - probabilitySmoothing ν f z =
          ∫ y, b (z - y) * d y := by
      rw [probabilitySmoothing_sub_eq_indicator φ hz huI hfI, probabilitySmoothing_normedBumpMeasure]
    have hbnd := (integral_kernel_local_bounds hdI hL hB hzero (R := R)).2 _ hx' _ hx
    have hnorm : ‖x + r j • v - x‖ = r j * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hj]
    have hint : (∫ y in K, |d y|) = ∫ y in K, |u j y - f y| :=
      setIntegral_congr_fun isClosed_closedBall.measurableSet fun y hy => by
        simp only [d, indicator_of_mem hy, Pi.sub_apply]
    have hquot :
        Q (u j) (r j) - Q f (r j) =
          ((∫ y, b (x + r j • v - y) * d y) - ∫ y, b (x - y) * d y) / r j := by
      change (probabilitySmoothing ν (u j) (x + r j • v) - probabilitySmoothing ν (u j) x) / r j -
          (probabilitySmoothing ν f (x + r j • v) - probabilitySmoothing ν f x) / r j = _
      rw [← sub_div]
      congr 1
      rw [← hd _ hx', ← hd _ hx]
      ring
    rw [hquot, Real.norm_eq_abs, abs_div, abs_of_pos hj]
    apply (div_le_iff₀ hj).mpr
    rw [hnorm, hint] at hbnd
    exact hbnd.trans_eq (by ring)
  simpa only [sub_add_cancel, zero_add] using herr.add hQ

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped Topology

theorem radial_power_change {a : ℝ} (ha : 0 < a) (A : ℝ → ℝ) :
    (∫ t in Ioo (0 : ℝ) 1, A (t ^ a⁻¹)) =
      a * ∫ r in Ioo (0 : ℝ) 1, r ^ (a - 1) * A r := by
  let S := Ioo (0 : ℝ) 1
  have hrpow (b : ℝ) (hb : 0 < b) (x : ℝ) (hx : x ∈ S) : x ^ b ∈ S :=
    ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 hb⟩
  have hcancel (x : ℝ) (hx : 0 ≤ x) : (x ^ a) ^ a⁻¹ = x := by
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ ha.ne', Real.rpow_one]
  have himage : (fun r : ℝ => r ^ a) '' S = S := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact hrpow a ha r hr
    · intro t ht
      refine ⟨t ^ a⁻¹, hrpow a⁻¹ (inv_pos.mpr ha) t ht, ?_⟩
      change (t ^ a⁻¹) ^ a = t
      rw [← Real.rpow_mul ht.1.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have hD (r : ℝ) (hr : r ∈ S) : HasDerivWithinAt (fun x : ℝ => x ^ a)
      (a * r ^ (a - 1)) S r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.1.ne')).hasDerivWithinAt
  have hmono : MonotoneOn (fun r : ℝ => r ^ a) S :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow hx.1.le hxy ha.le
  have hchange :=
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo hD hmono
      (fun t => A (t ^ a⁻¹))
  rw [himage] at hchange
  rw [← integral_const_mul]
  refine hchange.trans (setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_)
  rw [smul_eq_mul, hcancel r hr.1.le]
  ring

theorem tendsto_rpow_inv_nhdsGT_zero {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] (0 : ℝ))) :
    Tendsto (fun j => t ^ (a j)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(tendsto_rpow_atTop_of_base_lt_one t (by linarith [ht.1]) ht.2).comp
    (tendsto_inv_nhdsGT_zero.comp ha), ?_⟩
  exact Eventually.of_forall fun j => Real.rpow_pos_of_pos ht.1 _

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ContDiff ENNReal

theorem radial_displacement_eq_profile {m : ℕ} (f : TestSpace m → ℝ) (p s : ℝ)
    {r : ℝ} (hr : 0 < r) :
    r ^ m * (∫ w : UnitDirections m,
      displacementKernel f p s (r • (w : TestSpace m)) ∂directionSurface m) =
      r ^ (p * (1 - s) - 1) * averagedTestProfile f p r := by
  let d : ℝ := (m : ℝ) + 1 + s * p
  have hray (w : UnitDirections m) :
      displacementKernel f p s (r • (w : TestSpace m)) =
        r ^ (p - d) * rayTestProfile f p (w : TestSpace m) r := by
    have hw : ‖(w : TestSpace m)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    rw [displacementKernel, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos hr,
      rayTestProfile_eq_shiftMass_div f p _ hr, Real.rpow_sub hr]
    change shiftMass f p (r • (w : TestSpace m)) / r ^ d =
      (r ^ p / r ^ d) * (shiftMass f p (r • (w : TestSpace m)) / r ^ p)
    field_simp [(Real.rpow_pos_of_pos hr p).ne', (Real.rpow_pos_of_pos hr d).ne']
  simp only [hray, integral_const_mul, averagedTestProfile, ← mul_assoc]
  rw [← Real.rpow_natCast, ← Real.rpow_add hr,
    show (m : ℝ) + (p - d) = p * (1 - s) - 1 by dsimp [d]; ring]

theorem integral_rescaled_unitProfile_le {m : ℕ} (f : TestSpace m → ℝ)
    {p s : ℝ} (hp : 0 < p) (hs : s < 1) (hI : Integrable (displacementKernel f p s)) :
    (∫ t in Ioo (0 : ℝ) 1, averagedTestProfile f p (t ^ (p * (1 - s))⁻¹)) ≤
      p * ((1 - s) * ∫ h, displacementKernel f p s h) := by
  let a := p * (1 - s)
  let G := displacementKernel f p s
  let K (r : ℝ) := r ^ (a - 1) * averagedTestProfile f p r
  have ha : 0 < a := mul_pos hp (sub_pos.mpr hs)
  have hdim : Module.finrank ℝ (TestSpace m) - 1 = m := by simp [TestSpace]
  have hKI : IntegrableOn K (Ioi 0) := by
    have h := integrable_radius_first (volume : Measure (TestSpace m)) hI
    rw [hdim] at h
    exact h.congr_fun (fun _ hr => radial_displacement_eq_profile f p s hr) measurableSet_Ioi
  have hK0 (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : 0 ≤ K r :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (integral_nonneg fun _ =>
      integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hfull : (∫ h, G h) = ∫ r in Ioi (0 : ℝ), K r := by
    rw [integral_radius_first (volume : Measure (TestSpace m)) hI, hdim]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hr => radial_displacement_eq_profile f p s hr
  rw [← mul_assoc]
  change (∫ t in Ioo (0 : ℝ) 1, averagedTestProfile f p (t ^ a⁻¹)) ≤ a * ∫ h, G h
  rw [radial_power_change ha, hfull]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hKI
    (ae_restrict_of_forall_mem measurableSet_Ioi hK0) (Eventually.of_forall fun _ hr => hr.1)) ha.le

theorem positive_radial_difference_power_integrable {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Continuous f) (hcs : HasCompactSupport f) {p : ℝ} (hp : 0 < p)
    (w : TestSpace m) {r : ℝ} (hr : 0 < r) :
    Integrable (fun x => |(f (x + r • w) - f x) / r| ^ p) := by
  have hI := (translated_power_integral_bound volume hf hp.le
    (integrable_abs_rpow_of_hasCompactSupport hf hcs hp) (r • w)).1
  simpa only [abs_div, abs_of_pos hr, Real.div_rpow (abs_nonneg _) hr.le] using hI.div_const (r ^ p)

theorem lintegral_rescaled_unitProfile_eq {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f) {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ w : UnitDirections m, ∫⁻ x,
      ENNReal.ofReal (|(f (x + t ^ a⁻¹ • (w : TestSpace m)) - f x) / t ^ a⁻¹| ^ p)
        ∂volume ∂directionSurface m) =
      ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, averagedTestProfile f p (t ^ a⁻¹)) := by
  let σ := directionSurface m
  let μ := (volume : Measure ℝ).restrict (Ioo 0 1)
  let A (t : ℝ) := averagedTestProfile f p (t ^ a⁻¹)
  have : IsFiniteMeasure σ := by
    change IsFiniteMeasure (volume : Measure (TestSpace m)).toSphere
    infer_instance
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  have hp0 := zero_lt_one.trans hp
  obtain ⟨B, _, _, _, hB⟩ := spatial_test_profile_estimates hf hcs hp
  have hR (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < t ^ a⁻¹ ∧ t ^ a⁻¹ ≤ 1 :=
    ⟨Real.rpow_pos_of_pos ht.1 _, (Real.rpow_lt_one ht.1.le ht.2 (inv_pos.mpr ha)).le⟩
  have hRay0 (w : UnitDirections m) (r : ℝ) : 0 ≤ rayTestProfile f p (w : TestSpace m) r :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hRay (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      Integrable (fun w : UnitDirections m => rayTestProfile f p (w : TestSpace m) r) σ := by
    have hmeas : Measurable (fun w : UnitDirections m => rayTestProfile f p (w : TestSpace m) r) := by
      simp_rw [rayTestProfile_eq_shiftMass_div f p _ hr]
      exact ((shiftMass_measurable hf.continuous p).comp
        ((continuous_const : Continuous (fun _ : UnitDirections m => r)).smul
          continuous_subtype_val).measurable).div measurable_const
    refine (integrable_const B).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (hRay0 w r)]
    exact (hB _ _ (mem_sphere_zero_iff_norm.mp w.property).le hr hr').1
  have hA0 (t : ℝ) : 0 ≤ A t := integral_nonneg fun _ => hRay0 _ _
  have hAI : Integrable A μ := by
    have hAm : Measurable A := (measurable_averagedTestProfile hf.continuous p).comp
      (measurable_id.pow measurable_const)
    refine (integrable_const (B * σ.real univ)).mono' hAm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with t ht
    obtain ⟨ht0, ht1⟩ := hR t ht
    change ‖∫ w : UnitDirections m, rayTestProfile f p (w : TestSpace m) (t ^ a⁻¹) ∂σ‖ ≤ _
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hRay0 w _)]
      exact (hB _ _ (mem_sphere_zero_iff_norm.mp w.property).le ht0 ht1).1)
  rw [ofReal_integral_eq_lintegral_ofReal hAI (Eventually.of_forall hA0)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with t ht
  obtain ⟨ht0, ht1⟩ := hR t ht
  change _ = ENNReal.ofReal (∫ w : UnitDirections m, rayTestProfile f p (w : TestSpace m) (t ^ a⁻¹) ∂σ)
  rw [ofReal_integral_eq_lintegral_ofReal (hRay _ ht0 ht1) (Eventually.of_forall fun w => hRay0 w _)]
  apply lintegral_congr
  intro w
  exact (ofReal_integral_eq_lintegral_ofReal
    (positive_radial_difference_power_integrable hf.continuous hcs hp0 (w : TestSpace m) ht0)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)).symm

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ContDiff Convolution ENNReal Topology

theorem hasCompactSupport_probabilitySmoothing_normedBumpMeasure {m : ℕ}
    (φ : ContDiffBump (0 : TestSpace m)) {f : TestSpace m → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (probabilitySmoothing (normedBumpMeasure φ) f) := by
  let b := φ.normed (volume : Measure (TestSpace m))
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h : HasCompactSupport (f ⋆[L, volume] b) := hf.convolution L φ.hasCompactSupport_normed
  convert h using 1
  ext x
  rw [probabilitySmoothing_normedBumpMeasure, convolution_def]
  simp only [L, b, ContinuousLinearMap.mul_apply', mul_comm]

theorem lintegral_directional_gradient_eq {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) {p : ℝ} (hp : 0 < p) :
    (∫⁻ w : UnitDirections m, ∫⁻ x, ENNReal.ofReal (|fderiv ℝ f x (w : TestSpace m)| ^ p)
        ∂volume ∂directionSurface m) =
      ENNReal.ofReal (directionalGammaFactor m p) *
        ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ p) := by
  let σ := directionSurface m
  let D (x : TestSpace m) := fderiv ℝ f x
  have hD : Continuous D := hf.continuous_fderiv (by simp)
  have : IsFiniteMeasure σ := by
    change IsFiniteMeasure (volume : Measure (TestSpace m)).toSphere
    infer_instance
  have hDapply : Continuous (fun z : UnitDirections m × TestSpace m => D z.2 (z.1 : TestSpace m)) :=
    (hD.comp continuous_snd).clm_apply (continuous_subtype_val.comp continuous_fst)
  have hU : Measurable (fun z : UnitDirections m × TestSpace m =>
      ENNReal.ofReal (|D z.2 (z.1 : TestSpace m)| ^ p)) :=
    (hDapply.abs.rpow_const (fun _ => Or.inr hp.le)).measurable.ennreal_ofReal
  have hDm : Measurable (fun x => ENNReal.ofReal (‖D x‖ ^ p)) :=
    (hD.norm.rpow_const (fun _ => Or.inr hp.le)).measurable.ennreal_ofReal
  rw [lintegral_lintegral_swap hU.aemeasurable, ← lintegral_const_mul _ hDm]
  apply lintegral_congr
  intro x
  have hI : Integrable (fun w : UnitDirections m => |D x (w : TestSpace m)| ^ p) σ := by
    have hcont : Continuous (fun w : UnitDirections m => |D x (w : TestSpace m)| ^ p) :=
      (((D x).continuous.comp continuous_subtype_val).abs).rpow_const (fun _ => Or.inr hp.le)
    refine (integrable_const (‖D x‖ ^ p)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)
    have hw : ‖(w : TestSpace m)‖ = 1 := mem_sphere_zero_iff_norm.mp w.property
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (by
      simpa only [Real.norm_eq_abs, hw, mul_one] using (D x).le_opNorm (w : TestSpace m)) hp.le
  have hmom : (∫ w : UnitDirections m, |D x (w : TestSpace m)| ^ p ∂σ) =
      ‖D x‖ ^ p * directionalGammaFactor m p := angular_directional_moment m hp (D x)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _), hmom,
    ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]

/-- A fixed normalized mollifier of the local limit has its classical
gradient energy bounded by the uniform upper bound for the fractional
energies along the sequence. -/
theorem mollified_gradient_energy_bound {m : ℕ} (φ : ContDiffBump (0 : TestSpace m))
    {u : ℕ → TestSpace m → ℝ} {f : TestSpace m → ℝ} (hf : LocallyIntegrable f volume)
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hcs : ∀ j, HasCompactSupport (u j))
    (h : ∀ R : ℝ, Tendsto (fun j => ∫ y in closedBall (0 : TestSpace m) R, |u j y - f y|)
      atTop (𝓝 0)) {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) {s : ℕ → ℝ}
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hsone : Tendsto s atTop (𝓝 1))
    (hE : ∀ j, (1 - s j) * (∫ y, displacementKernel (u j) p (s j) y) ≤ M) :
    let v := probabilitySmoothing (normedBumpMeasure φ) f
    Integrable (fun x => ‖fderiv ℝ v x‖ ^ p) ∧
      (directionalGammaFactor m p / p) * (∫ x, ‖fderiv ℝ v x‖ ^ p) ≤ M := by
  intro v
  let ν := normedBumpMeasure φ
  let σ := directionSurface m
  let τ := (volume : Measure ℝ).restrict (Ioo 0 1)
  let μ : Measure (TestSpace m) := volume
  let V (j : ℕ) := probabilitySmoothing ν (u j)
  let a (j : ℕ) := p * (1 - s j)
  let X := ℝ × (UnitDirections m × TestSpace m)
  let η : Measure X := τ.prod (σ.prod μ)
  let r (j : ℕ) (t : ℝ) := t ^ (a j)⁻¹
  let U (j : ℕ) (z : X) :=
    (V j (z.2.2 + r j z.1 • (z.2.1 : TestSpace m)) - V j z.2.2) / r j z.1
  let W (z : X) := fderiv ℝ v z.2.2 (z.2.1 : TestSpace m)
  have hp0 := zero_lt_one.trans hp
  have ha (j : ℕ) : 0 < a j := mul_pos hp0 (sub_pos.mpr (hs j).2)
  have hazero : Tendsto a atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hsub : Tendsto (fun j => 1 - s j) atTop (𝓝 (1 - 1 : ℝ)) := tendsto_const_nhds.sub hsone
    have hmul : Tendsto a atTop (𝓝 (p * (1 - 1))) := tendsto_const_nhds.mul hsub
    exact ⟨by simpa only [sub_self, mul_zero] using hmul, Eventually.of_forall ha⟩
  have huLoc (j : ℕ) : LocallyIntegrable (u j) volume :=
    ((hu j).continuous.integrable_of_hasCompactSupport (hcs j)).locallyIntegrable
  have hV (j : ℕ) : ContDiff ℝ ∞ (V j) := contDiff_probabilitySmoothing_normedBumpMeasure φ (huLoc j)
  have hVC (j : ℕ) : HasCompactSupport (V j) := hasCompactSupport_probabilitySmoothing_normedBumpMeasure φ (hcs j)
  have hv : ContDiff ℝ ∞ v := contDiff_probabilitySmoothing_normedBumpMeasure φ hf
  have hIm (j : ℕ) : Measurable (U j) := by
    have hx : Measurable (fun z : X => z.2.2) := measurable_snd.comp measurable_snd
    have hw : Measurable (fun z : X => (z.2.1 : TestSpace m)) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
    have hr : Measurable (fun z : X => r j z.1) := measurable_fst.pow measurable_const
    exact (((hV j).continuous.measurable.comp (hx.add (hr.smul hw))).sub
      ((hV j).continuous.measurable.comp hx)).div hr
  have hWm : Measurable W :=
    ((((hv.continuous_fderiv (by simp)).comp (continuous_snd.comp continuous_snd)).clm_apply
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).measurable
  have hpoint : ∀ᵐ z ∂η, Tendsto (fun j => U j z) atTop (𝓝 (W z)) := by
    have ht : ∀ᵐ z : X ∂η, z.1 ∈ Ioo (0 : ℝ) 1 :=
      (Measure.quasiMeasurePreserving_fst (μ := τ) (ν := σ.prod μ)).ae
        (ae_restrict_mem measurableSet_Ioo)
    exact ht.mono fun z hz => tendsto_probabilitySmoothing_differenceQuotient φ huLoc hf h
      z.2.2 (z.2.1 : TestSpace m) (tendsto_rpow_inv_nhdsGT_zero hz hazero)
  have hFatou := lintegral_abs_rpow_le_liminf (μ := η) hp0 tendsto_const_nhds
    (fun j => (hIm j).aemeasurable) hpoint
  have hσ : IsFiniteMeasure σ := by
    change IsFiniteMeasure (volume : Measure (TestSpace m)).toSphere
    infer_instance
  have hpre (j : ℕ) :
      (∫⁻ z, ENNReal.ofReal (|U j z| ^ p) ∂η) ≤ ENNReal.ofReal (p * M) := by
    have hgj : Measurable (fun z => ENNReal.ofReal (|U j z| ^ p)) :=
      ((continuous_abs.measurable.comp (hIm j)).pow measurable_const).ennreal_ofReal
    rw [lintegral_prod _ hgj.aemeasurable]
    have hinner (t : ℝ) :
        (∫⁻ z, ENNReal.ofReal (|U j (t, z)| ^ p) ∂σ.prod μ) =
          ∫⁻ w, ∫⁻ x, ENNReal.ofReal (|U j (t, w, x)| ^ p) ∂μ ∂σ :=
      lintegral_prod _ (hgj.comp measurable_prodMk_left).aemeasurable
    simp_rw [hinner]
    change (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ w : UnitDirections m, ∫⁻ x,
      ENNReal.ofReal (|(V j (x + t ^ (a j)⁻¹ • (w : TestSpace m)) - V j x) / t ^ (a j)⁻¹| ^ p)
        ∂volume ∂directionSurface m) ≤ _
    rw [lintegral_rescaled_unitProfile_eq (hV j) (hVC j) hp (ha j)]
    let : IsProbabilityMeasure ν := isProbabilityMeasure_normedBumpMeasure φ
    have hI := integrable_displacement_kernel (hu j) (hcs j) hp (hs j).1 (hs j).2
    obtain ⟨hjI, hjE⟩ := displacement_energy_probabilitySmoothing_le
      (hu j).continuous (hcs j) hp hI ν
    refine ENNReal.ofReal_le_ofReal ((integral_rescaled_unitProfile_le (V j) hp0 (hs j).2 hjI).trans ?_)
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hjE (sub_nonneg.mpr (hs j).2.le)).trans (hE j)) hp0.le
  have hpost : (∫⁻ z, ENNReal.ofReal (|W z| ^ p) ∂η) ≤ ENNReal.ofReal (p * M) :=
    hFatou.trans ((liminf_le_liminf (Eventually.of_forall hpre)).trans_eq (liminf_const _))
  have hgj : Measurable (fun z => ENNReal.ofReal (|W z| ^ p)) :=
    ((continuous_abs.measurable.comp hWm).pow measurable_const).ennreal_ofReal
  rw [lintegral_prod _ hgj.aemeasurable] at hpost
  have hinner (t : ℝ) :
      (∫⁻ z, ENNReal.ofReal (|W (t, z)| ^ p) ∂σ.prod μ) =
        ∫⁻ w, ∫⁻ x, ENNReal.ofReal (|fderiv ℝ v x (w : TestSpace m)| ^ p) ∂μ ∂σ :=
    lintegral_prod _ (hgj.comp measurable_prodMk_left).aemeasurable
  simp_rw [hinner, lintegral_const] at hpost
  have hτ : τ univ = 1 := by simp [τ, Real.volume_Ioo]
  rw [hτ, mul_one, lintegral_directional_gradient_eq hv hp0] at hpost
  have hγ : 0 < directionalGammaFactor m p := by
    unfold directionalGammaFactor
    refine div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos ?_)
    positivity
  have hfin : (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ v x‖ ^ p)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ).ne'] at hpost
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hpost)
  have hnonneg : ∀ x : TestSpace m, 0 ≤ ‖fderiv ℝ v x‖ ^ p := fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hgrad : Integrable (fun x => ‖fderiv ℝ v x‖ ^ p) :=
    (lintegral_ofReal_ne_top_iff_integrable (((hv.continuous_fderiv (by simp)).norm.rpow_const
      (fun _ => Or.inr hp0.le)).aestronglyMeasurable) (Eventually.of_forall hnonneg)).mp hfin
  refine ⟨hgrad, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgrad (Eventually.of_forall hnonneg),
    ← ENNReal.ofReal_mul hγ.le] at hpost
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp0.le hM)).mp hpost
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hp0).mpr (by simpa only [mul_comm M p] using hreal)

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ContDiff ENNReal NNReal Topology

theorem locallyIntegrable_tendsto_setIntegral_of_localBallLp {m : ℕ} (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, Continuous (u j))
    (hcs : HasCompactSupport (u 0)) {f : TestSpace m → ℝ}
    (F : ∀ i : ℕ, Lp ℝ (p : ℝ≥0∞) (localBallMeasure m i))
    (hf : ∀ i : ℕ, ⇑(F i) =ᵐ[localBallMeasure m i] fun x => f x)
    (h : ∀ i : ℕ, Tendsto (fun j => localBallLp p i (hu j)) atTop (𝓝 (F i))) :
    LocallyIntegrable f volume ∧
      ∀ R : ℝ, Tendsto (fun j => ∫ y in closedBall (0 : TestSpace m) R, |u j y - f y|)
        atTop (𝓝 0) := by
  have hL1 (i : ℕ) := tendsto_integralOn_abs_sub_of_tendsto_localBallLp p i hu (hf i) (h i)
  have hIf (i : ℕ) : IntegrableOn f (closedBall (0 : TestSpace m) i) := by
    have hIu : IntegrableOn (u 0) (closedBall (0 : TestSpace m) i) :=
      ((hu 0).integrable_of_hasCompactSupport hcs).integrableOn
    have hcancel : (u 0 - fun x => u 0 x - f x) = f := by
      funext x
      exact sub_sub_cancel (u 0 x) (f x)
    rw [← hcancel]
    exact hIu.sub ((hL1 i).1 0)
  refine ⟨locallyIntegrable_iff.mpr (fun K hK => ?_), fun R => ?_⟩
  · obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : TestSpace m)).mp hK.isBounded
    obtain ⟨i, hi⟩ := exists_nat_ge R
    exact (hIf i).mono_set (hR.trans (closedBall_subset_closedBall hi))
  · obtain ⟨i, hi⟩ := exists_nat_ge R
    refine squeeze_zero (fun j => integral_nonneg (fun _ => abs_nonneg _)) (fun j => ?_) (hL1 i).2
    exact setIntegral_mono_set ((hL1 i).1 j).abs
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hz => closedBall_subset_closedBall hi hz)

end SobolevSharp

open Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ContDiff

theorem expNegInvGlue_rpow {p : ℝ} (hp : 0 < p) (x : ℝ) :
    expNegInvGlue x ^ p = expNegInvGlue (x / p) := by
  by_cases hx : 0 < x
  · rw [expNegInvGlue, if_neg hx.not_ge, expNegInvGlue, if_neg (div_pos hx hp).not_ge,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    rw [inv_div]
    ring
  · have hx' : x ≤ 0 := le_of_not_gt hx
    rw [expNegInvGlue.zero_of_nonpos hx', expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx' hp.le),
      Real.zero_rpow hp.ne']

noncomputable def smoothPowerTransition (p t : ℝ) : ℝ :=
  expNegInvGlue (p * t) / (expNegInvGlue t + expNegInvGlue (1 - t)) ^ p⁻¹

theorem smoothPowerTransition_contDiff (p : ℝ) : ContDiff ℝ ∞ (smoothPowerTransition p) := by
  have hD : ContDiff ℝ ∞ (fun t => expNegInvGlue t + expNegInvGlue (1 - t)) :=
    expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  exact (expNegInvGlue.contDiff.comp (contDiff_const.mul contDiff_id)).div
    (hD.rpow_const_of_ne (fun t => (Real.smoothTransition.pos_denom t).ne'))
    (fun t => (Real.rpow_pos_of_pos (Real.smoothTransition.pos_denom t) _).ne')

theorem smoothPowerTransition_nonneg (p t : ℝ) : 0 ≤ smoothPowerTransition p t :=
  div_nonneg (expNegInvGlue.nonneg _) (Real.rpow_nonneg (Real.smoothTransition.pos_denom t).le _)

theorem smoothPowerTransition_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    smoothPowerTransition p t ^ p = Real.smoothTransition t := by
  unfold smoothPowerTransition Real.smoothTransition
  rw [Real.div_rpow (expNegInvGlue.nonneg _) (Real.rpow_nonneg (Real.smoothTransition.pos_denom t).le _),
    expNegInvGlue_rpow hp, ← Real.rpow_mul (Real.smoothTransition.pos_denom t).le,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]
  rw [mul_comm p t, mul_div_cancel_right₀ _ hp.ne']

theorem smoothPowerTransition_partition {p : ℝ} (hp : 0 < p) (t : ℝ) :
    smoothPowerTransition p t ^ p + smoothPowerTransition p (1 - t) ^ p = 1 := by
  rw [smoothPowerTransition_rpow hp, smoothPowerTransition_rpow hp]
  unfold Real.smoothTransition
  rw [sub_sub_cancel, add_comm (expNegInvGlue (1 - t)) (expNegInvGlue t), ← add_div,
    div_self (Real.smoothTransition.pos_denom t).ne']

theorem smoothPowerTransition_zero_of_nonpos {p t : ℝ} (hp : 0 < p) (ht : t ≤ 0) :
    smoothPowerTransition p t = 0 := by
  rw [smoothPowerTransition,
    expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le ht), zero_div]

theorem smoothPowerTransition_one_of_one_le {p t : ℝ} (hp : 0 < p) (ht : 1 ≤ t) :
    smoothPowerTransition p t = 1 := by
  apply (Real.rpow_left_inj (smoothPowerTransition_nonneg _ _) zero_le_one hp.ne').mp
  rw [smoothPowerTransition_rpow hp, Real.smoothTransition.one_of_one_le ht, Real.one_rpow]

theorem exists_smooth_power_partition_on_annulus {m : ℕ} {p a b : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hab : a < b) (o : TestSpace m) :
    ∃ χ ψ : TestSpace m → ℝ,
      ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧ HasCompactSupport χ ∧ HasCompactSupport (ψ - 1) ∧
      (∀ x, 0 ≤ χ x ∧ 0 ≤ ψ x ∧ χ x ^ p + ψ x ^ p = 1) ∧
      (∀ x ∈ closedBall o a, χ x = 1 ∧ ψ x = 0) ∧
      (∀ x ∉ ball o b, χ x = 0 ∧ ψ x = 1) := by
  let t (x : TestSpace m) := (b ^ 2 - ‖x - o‖ ^ 2) / (b ^ 2 - a ^ 2)
  let χ (x : TestSpace m) := smoothPowerTransition p (t x)
  let ψ (x : TestSpace m) := smoothPowerTransition p (1 - t x)
  have hb : 0 < b := ha.trans_lt hab
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have ho : ContDiff ℝ ∞ (fun x : TestSpace m => x - o) := contDiff_id.sub contDiff_const
  have ht : ContDiff ℝ ∞ t := (contDiff_const.sub (ho.norm_sq (𝕜 := ℝ))).div_const _
  have hχ : ContDiff ℝ ∞ χ := (smoothPowerTransition_contDiff p).comp ht
  have hψ : ContDiff ℝ ∞ ψ := (smoothPowerTransition_contDiff p).comp (contDiff_const.sub ht)
  have hinner (x : TestSpace m) (hx : x ∈ closedBall o a) : χ x = 1 ∧ ψ x = 0 := by
    have hxa : ‖x - o‖ ≤ a := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have hn : ‖x - o‖ ^ 2 ≤ a ^ 2 := by nlinarith [norm_nonneg (x - o)]
    have hxt : 1 ≤ t x := (le_div_iff₀ hden).mpr (by linarith)
    exact ⟨smoothPowerTransition_one_of_one_le hp hxt,
      smoothPowerTransition_zero_of_nonpos hp (sub_nonpos.mpr hxt)⟩
  have houter (x : TestSpace m) (hx : x ∉ ball o b) : χ x = 0 ∧ ψ x = 1 := by
    have hxb : b ≤ ‖x - o‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hx
    have hn : b ^ 2 ≤ ‖x - o‖ ^ 2 := by nlinarith
    have hxt : t x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hden.le
    exact ⟨smoothPowerTransition_zero_of_nonpos hp hxt,
      smoothPowerTransition_one_of_one_le hp (by linarith)⟩
  have hχC : HasCompactSupport χ := exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall o b, isCompact_closedBall _ _, fun x hx => (houter x (fun h => hx (ball_subset_closedBall h))).1⟩
  have hψC : HasCompactSupport (ψ - 1) := exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall o b, isCompact_closedBall _ _, fun x hx => by
      simp only [Pi.sub_apply, Pi.one_apply, (houter x (fun h => hx (ball_subset_closedBall h))).2, sub_self]⟩
  exact ⟨χ, ψ, hχ, hψ, hχC, hψC, fun x =>
    ⟨smoothPowerTransition_nonneg _ _, smoothPowerTransition_nonneg _ _,
      smoothPowerTransition_partition hp (t x)⟩, hinner, houter⟩

end SobolevSharp

open Set

namespace SobolevSharp

theorem abs_add_rpow_le_weighted {p θ : ℝ} (hp : 1 ≤ p) (hθ : θ ∈ Ioo (0 : ℝ) 1) (a b : ℝ) :
    |a + b| ^ p ≤ (1 - θ) ^ (1 - p) * |a| ^ p + θ ^ (1 - p) * |b| ^ p := by
  have hθ' : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hconv := (convexOn_rpow hp).2
    (show |a| / (1 - θ) ∈ Ici (0 : ℝ) from div_nonneg (abs_nonneg _) hθ'.le)
    (show |b| / θ ∈ Ici (0 : ℝ) from div_nonneg (abs_nonneg _) hθ.1.le)
    hθ'.le hθ.1.le (show 1 - θ + θ = 1 by ring)
  simp only [smul_eq_mul, mul_div_cancel₀ _ hθ'.ne', mul_div_cancel₀ _ hθ.1.ne'] at hconv
  have hterm (c x : ℝ) (hc : 0 < c) : c * (|x| / c) ^ p = c ^ (1 - p) * |x| ^ p := by
    rw [Real.div_rpow (abs_nonneg _) hc.le, Real.rpow_sub hc, Real.rpow_one]
    ring
  calc
    |a + b| ^ p ≤ (|a| + |b|) ^ p :=
      Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (zero_le_one.trans hp)
    _ ≤ _ := hconv.trans_eq (by rw [hterm _ _ hθ', hterm _ _ hθ.1])

theorem localized_pair_rpow_le {p θ u v c₁ c₂ d₁ d₂ : ℝ} (hp : 1 ≤ p)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hpartition : c₁ ^ p + c₂ ^ p = 1) :
    |c₁ * u - d₁ * v| ^ p + |c₂ * u - d₂ * v| ^ p ≤
      (1 - θ) ^ (1 - p) * |u - v| ^ p +
        θ ^ (1 - p) * |v| ^ p * (|c₁ - d₁| ^ p + |c₂ - d₂| ^ p) := by
  have hpiece (c d : ℝ) (hc : 0 ≤ c) :
      |c * u - d * v| ^ p ≤ (1 - θ) ^ (1 - p) * (c ^ p * |u - v| ^ p) +
        θ ^ (1 - p) * (|c - d| ^ p * |v| ^ p) := by
    rw [show c * u - d * v = c * (u - v) + (c - d) * v by ring]
    simpa only [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _),
      Real.mul_rpow (abs_nonneg (c - d)) (abs_nonneg v)] using
      abs_add_rpow_le_weighted hp hθ (c * (u - v)) ((c - d) * v)
  refine (add_le_add (hpiece c₁ d₁ hc₁) (hpiece c₂ d₂ hc₂)).trans_eq ?_
  calc
    _ = (1 - θ) ^ (1 - p) * (c₁ ^ p + c₂ ^ p) * |u - v| ^ p +
        θ ^ (1 - p) * |v| ^ p * (|c₁ - d₁| ^ p + |c₂ - d₂| ^ p) := by ring
    _ = _ := by rw [hpartition, mul_one]

end SobolevSharp
open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped ContDiff

noncomputable def cutoffErrorDensity {m : ℕ} (f χ : TestSpace m → ℝ) (p s : ℝ)
    (z : TestSpace m × TestSpace m) : ℝ :=
  |f z.1| ^ p * orderedDisplacementKernel χ p s z

theorem integrable_cutoffErrorDensity {m : ℕ} {f χ : TestSpace m → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hχ : ContDiff ℝ ∞ χ)
    {c p s : ℝ} (hχc : HasCompactSupport (χ - fun _ => c))
    (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    Integrable (cutoffErrorDensity f χ p s) ((volume : Measure (TestSpace m)).prod volume) := by
  have hsub : ContDiff ℝ ∞ (χ - fun _ => c) := hχ.sub contDiff_const
  have hI : Integrable (orderedDisplacementKernel χ p s)
      ((volume : Measure (TestSpace m)).prod volume) := by
    have heq : orderedDisplacementKernel χ p s = orderedDisplacementKernel (χ - fun _ => c) p s := by
      funext z
      simp only [orderedDisplacementKernel, Pi.sub_apply, sub_sub_sub_cancel_right]
    rw [heq]
    exact integrable_ordered_displacement_kernel hsub hχc hp hs.1 hs.2
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf
  have hmeas : Measurable (fun z : TestSpace m × TestSpace m => |f z.1| ^ p) :=
    (continuous_abs.measurable.comp (hf.measurable.comp measurable_fst)).pow measurable_const
  refine hI.bdd_mul hmeas.aestronglyMeasurable (c := B ^ p) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hB z.1) (zero_le_one.trans hp.le)

theorem integral_cutoffErrorDensity {m : ℕ} {f χ : TestSpace m → ℝ} {p s : ℝ}
    (hI : Integrable (cutoffErrorDensity f χ p s) ((volume : Measure (TestSpace m)).prod volume)) :
    (∫ z, cutoffErrorDensity f χ p s z ∂(volume : Measure (TestSpace m)).prod volume) =
      ∫ x, |f x| ^ p * (∫ h, orderedDisplacementKernel χ p s (x, h)) := by
  rw [integral_prod _ hI]
  simp only [cutoffErrorDensity, integral_const_mul]

theorem normalized_displacement_energy_localization {m : ℕ} {f χ ψ : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (hχc : HasCompactSupport χ)
    (hψc : HasCompactSupport (ψ - 1))
    {p s θ : ℝ} (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hpartition : ∀ x, 0 ≤ χ x ∧ 0 ≤ ψ x ∧ χ x ^ p + ψ x ^ p = 1) :
    (1 - s) * ((∫ h, displacementKernel (χ * f) p s h) + ∫ h, displacementKernel (ψ * f) p s h) ≤
      (1 - θ) ^ (1 - p) * ((1 - s) * ∫ h, displacementKernel f p s h) +
        θ ^ (1 - p) * ((1 - s) * ∫ x, |f x| ^ p *
          ((∫ h, orderedDisplacementKernel χ p s (x, h)) + ∫ h, orderedDisplacementKernel ψ p s (x, h))) := by
  let μ := (volume : Measure (TestSpace m)).prod (volume : Measure (TestSpace m))
  let A := (1 - θ) ^ (1 - p)
  let B := θ ^ (1 - p)
  let eχ := cutoffErrorDensity f χ p s
  let eψ := cutoffErrorDensity f ψ p s
  let aχ := orderedDisplacementKernel (χ * f) p s
  let aψ := orderedDisplacementKernel (ψ * f) p s
  let g := orderedDisplacementKernel f p s
  have hχ0 : HasCompactSupport (χ - fun _ => (0 : ℝ)) := by
    change HasCompactSupport (χ - (0 : TestSpace m → ℝ))
    simpa only [sub_zero] using hχc
  have heχ : Integrable eχ μ := integrable_cutoffErrorDensity hf.continuous hfc hχ hχ0 hp hs
  have heψ : Integrable eψ μ := integrable_cutoffErrorDensity hf.continuous hfc hψ hψc hp hs
  have haχ : Integrable aχ μ :=
    integrable_ordered_displacement_kernel (hχ.mul hf) hfc.mul_left hp hs.1 hs.2
  have haψ : Integrable aψ μ :=
    integrable_ordered_displacement_kernel (hψ.mul hf) hfc.mul_left hp hs.1 hs.2
  have hG : Integrable g μ := integrable_ordered_displacement_kernel hf hfc hp hs.1 hs.2
  have hloc (z : TestSpace m × TestSpace m) :
      aχ z + aψ z ≤ A * g z + B * (eχ z + eψ z) := by
    have hz := hpartition (z.1 + z.2)
    have hj := localized_pair_rpow_le hp.le hθ hz.1 hz.2.1 hz.2.2
      (u := f (z.1 + z.2)) (v := f z.1) (d₁ := χ z.1) (d₂ := ψ z.1)
    let d := ‖z.2‖ ^ ((m : ℝ) + 1 + s * p)
    have hdiv := div_le_div_of_nonneg_right hj (Real.rpow_nonneg (norm_nonneg z.2)
      ((m : ℝ) + 1 + s * p))
    change (|χ (z.1 + z.2) * f (z.1 + z.2) - χ z.1 * f z.1| ^ p / d +
      |ψ (z.1 + z.2) * f (z.1 + z.2) - ψ z.1 * f z.1| ^ p / d) ≤ _
    simpa only [g, eχ, eψ, cutoffErrorDensity, orderedDisplacementKernel, A, B,
      add_div, mul_add, mul_div_assoc, mul_assoc] using hdiv
  have hsum : (∫ z, aχ z ∂μ) + ∫ z, aψ z ∂μ ≤
      A * (∫ z, g z ∂μ) + B * ((∫ z, eχ z ∂μ) + ∫ z, eψ z ∂μ) := by
    have hB : Integrable (fun z => B * (eχ z + eψ z)) μ := (heχ.add heψ).const_mul B
    rw [← integral_add haχ haψ, ← integral_add heχ heψ, ← integral_const_mul,
      ← integral_const_mul, ← integral_add (hG.const_mul A) hB]
    exact integral_mono (haχ.add haψ) ((hG.const_mul A).add hB) hloc
  have heq : (∫ z, eχ z ∂μ) + ∫ z, eψ z ∂μ =
      ∫ x, |f x| ^ p *
        ((∫ h, orderedDisplacementKernel χ p s (x, h)) + ∫ h, orderedDisplacementKernel ψ p s (x, h)) := by
    have hIχ : Integrable (fun x => |f x| ^ p * ∫ h, orderedDisplacementKernel χ p s (x, h)) := by
      simpa only [eχ, cutoffErrorDensity, integral_const_mul] using heχ.integral_prod_left
    have hIψ : Integrable (fun x => |f x| ^ p * ∫ h, orderedDisplacementKernel ψ p s (x, h)) := by
      simpa only [eψ, cutoffErrorDensity, integral_const_mul] using heψ.integral_prod_left
    rw [integral_cutoffErrorDensity heχ, integral_cutoffErrorDensity heψ,
      ← integral_add hIχ hIψ]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by simp only [mul_add]
  rw [heq, ← integral_displacement_eq_prod haχ, ← integral_displacement_eq_prod haψ,
    ← integral_displacement_eq_prod hG] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs.2.le)).trans_eq ?_
  simp only [A, B]
  ring

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

noncomputable def cutoffRadialEnvelope (d A B δ r : ℝ) : ℝ :=
  (if r ≤ δ then A else B) * r ^ (if r ≤ δ then d else 0)

theorem integrable_cutoff_radial_envelope {m : ℕ} {p s δ A B : ℝ}
    (hp : 0 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    let d := (m : ℝ) + 1 + s * p
    let F (h : TestSpace m) := cutoffRadialEnvelope p A B δ ‖h‖ / ‖h‖ ^ d
    Integrable F ∧
      (∫ h, F h) = (directionSurface m).real univ *
        (A * (δ ^ (p * (1 - s)) / (p * (1 - s))) + B * (δ ^ (-(s * p)) / (s * p))) := by
  intro d F
  let a := p * (1 - s)
  let b := s * p
  let K (r : ℝ) := cutoffRadialEnvelope p A B δ r / r ^ d
  let H (r : ℝ) := if r ≤ δ then A * r ^ (a - 1) else B * r ^ (-1 - b)
  have ha : 0 < a := mul_pos hp (sub_pos.mpr hs.2)
  have hb : 0 < b := mul_pos hs.1 hp
  have hsplit : Set.Ioc (0 : ℝ) δ ∪ Set.Ioi δ = Set.Ioi 0 := by
    ext r
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (hr | hr)
      · exact hr.1
      · exact hδ.trans hr
    · intro hr
      by_cases h : r ≤ δ
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hN : IntegrableOn (fun r : ℝ => A * r ^ (a - 1)) (Ioc 0 δ) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
      (by linarith : -1 < a - 1)).1.const_mul A
  have hT : IntegrableOn (fun r : ℝ => B * r ^ (-1 - b)) (Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - b < -1) hδ).const_mul B
  have hHN : IntegrableOn H (Ioc 0 δ) :=
    hN.congr_fun (fun r hr => by simp only [H, if_pos hr.2]) measurableSet_Ioc
  have hHT : IntegrableOn H (Ioi δ) :=
    hT.congr_fun (fun r hr => by simp only [H, if_neg (not_le_of_gt (Set.mem_Ioi.mp hr))]) measurableSet_Ioi
  have hHI : IntegrableOn H (Ioi 0) := by
    rw [← hsplit]
    exact hHN.union hHT
  have hdim : Module.finrank ℝ (TestSpace m) - 1 = m := by simp [TestSpace]
  have hRadial (r : ℝ) (hr : 0 < r) : H r = r ^ m • K r := by
    rw [smul_eq_mul, ← Real.rpow_natCast]
    by_cases hsmall : r ≤ δ
    · simp only [H, K, cutoffRadialEnvelope, if_pos hsmall]
      calc
        A * r ^ (a - 1) = A * (r ^ (m : ℝ) * r ^ p / r ^ d) := by
          rw [← Real.rpow_add hr, ← Real.rpow_sub hr]
          congr 2
          dsimp [a, d]
          ring
        _ = _ := by ring
    · simp only [H, K, cutoffRadialEnvelope, if_neg hsmall, Real.rpow_zero, mul_one]
      calc
        B * r ^ (-1 - b) = B * (r ^ (m : ℝ) / r ^ d) := by
          rw [← Real.rpow_sub hr]
          congr 2
          dsimp [b, d]
          ring
        _ = _ := by ring
  refine ⟨?_, ?_⟩
  · change Integrable (fun h : TestSpace m => K ‖h‖)
    apply (integrable_fun_norm_addHaar (volume : Measure (TestSpace m)) (f := K)).mpr
    rw [hdim]
    exact hHI.congr_fun (fun r hr => hRadial r (Set.mem_Ioi.mp hr)) measurableSet_Ioi
  · change (∫ h : TestSpace m, K ‖h‖) = _
    rw [integral_fun_norm_addHaar (volume : Measure (TestSpace m)), ← smul_assoc, nsmul_eq_mul,
      ← (volume : Measure (TestSpace m)).toSphere_real_apply_univ, hdim, smul_eq_mul]
    congr 1
    calc
      (∫ r in Ioi (0 : ℝ), r ^ m • K r) = ∫ r in Ioi (0 : ℝ), H r :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr => (hRadial r hr).symm
      _ = (∫ r in Ioc (0 : ℝ) δ, H r) + ∫ r in Ioi δ, H r := by
        rw [← hsplit, setIntegral_union]
        · exact disjoint_left.mpr fun r hr ht => (not_lt_of_ge hr.2) ht
        · exact measurableSet_Ioi
        · exact hHN
        · exact hHT
      _ = _ := by
        have hn : (∫ r in Ioc (0 : ℝ) δ, H r) = ∫ r in Ioc (0 : ℝ) δ, A * r ^ (a - 1) :=
          setIntegral_congr_fun measurableSet_Ioc (fun r hr => by simp only [H, if_pos hr.2])
        have hfar : (∫ r in Ioi δ, H r) = ∫ r in Ioi δ, B * r ^ (-1 - b) :=
          setIntegral_congr_fun measurableSet_Ioi
            (fun r hr => by simp only [H, if_neg (not_le_of_gt (Set.mem_Ioi.mp hr))])
        rw [hn, hfar,
          integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hδ.le,
          radial_power_integral ha, integral_Ioi_rpow_of_lt (by linarith : -1 - b < -1) hδ,
          show -1 - b + 1 = -b by ring, div_neg]
        ring

theorem ordered_cutoff_integral_le_radial_envelope {m : ℕ} {χ : TestSpace m → ℝ}
    (hχ : Continuous χ) (x : TestSpace m) {p s δ A B : ℝ}
    (hp : 0 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hnear : ∀ h : TestSpace m, ‖h‖ ≤ δ → |χ (x + h) - χ x| ^ p ≤ A * ‖h‖ ^ p)
    (hfar : ∀ h : TestSpace m, δ < ‖h‖ → |χ (x + h) - χ x| ^ p ≤ B) :
    Integrable (fun h => orderedDisplacementKernel χ p s (x, h)) ∧
      (∫ h, orderedDisplacementKernel χ p s (x, h)) ≤ (directionSurface m).real univ *
        (A * (δ ^ (p * (1 - s)) / (p * (1 - s))) + B * (δ ^ (-(s * p)) / (s * p))) := by
  let d := (m : ℝ) + 1 + s * p
  let F (h : TestSpace m) := cutoffRadialEnvelope p A B δ ‖h‖ / ‖h‖ ^ d
  let g (h : TestSpace m) := orderedDisplacementKernel χ p s (x, h)
  obtain ⟨hI, heq⟩ := integrable_cutoff_radial_envelope (m := m) (A := A) (B := B) hp hs hδ
  have hg (h : TestSpace m) : g h ≤ F h := by
    change |χ (x + h) - χ x| ^ p / ‖h‖ ^ d ≤ _
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hsmall : ‖h‖ ≤ δ
    · simpa only [cutoffRadialEnvelope, if_pos hsmall] using hnear h hsmall
    · simpa only [cutoffRadialEnvelope, if_neg hsmall, Real.rpow_zero, mul_one] using hfar h (lt_of_not_ge hsmall)
  have hgI : Integrable g := by
    have hm : Measurable g := (measurable_orderedDisplacementKernel hχ p s).comp measurable_prodMk_left
    refine hI.mono' hm.aestronglyMeasurable (Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ g h from orderedDisplacementKernel_nonneg _ _ _ _)]
    exact hg h
  exact ⟨hgI, (integral_mono hgI hI hg).trans_eq heq⟩

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped Topology

theorem exists_dyadic_mass_scale {X : Type*} (mass : X → ℝ → ℝ) {R b : ℝ} (hR : 0 < R)
    (hlarge : ∃ x, b < mass x R)
    (hsmall : ∃ k : ℕ, ∀ x, mass x (R * ((1 : ℝ) / 2) ^ k) ≤ b) :
    ∃ r > (0 : ℝ), (∀ x, mass x r ≤ b) ∧ ∃ x, b < mass x (2 * r) := by
  classical
  let r (k : ℕ) := R * ((1 : ℝ) / 2) ^ k
  have hr (k : ℕ) : 0 < r k := mul_pos hR (pow_pos (by norm_num) _)
  let P (k : ℕ) := ∀ x, mass x (r k) ≤ b
  have hP : ∃ k, P k := hsmall
  have hfind : P (Nat.find hP) := Nat.find_spec hP
  have hpos : 0 < Nat.find hP := by
    by_contra! h
    have hzero : Nat.find hP = 0 := Nat.eq_zero_of_le_zero h
    obtain ⟨x, hx⟩ := hlarge
    rw [hzero] at hfind
    exact hx.not_ge (by simpa only [P, r, pow_zero, mul_one] using hfind x)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hprev : ¬ P k := Nat.find_min hP (by rw [hk]; omega)
  have hbig : ∃ x, b < mass x (r k) := by
    simpa only [P, not_forall, not_le] using hprev
  have htwice : 2 * r (Nat.find hP) = r k := by
    rw [hk]
    simp only [r, pow_succ]
    ring
  exact ⟨r (Nat.find hP), hr _, hfind, by simpa only [htwice] using hbig⟩

theorem exists_half_mass_scale {m : ℕ} {g : TestSpace m → ℝ} (hg : Continuous g)
    (hgc : HasCompactSupport g) (hunit : (∫ x, g x) = 1) :
    ∃ r > (0 : ℝ), (∀ x, (∫ y in ball x r, g y) ≤ 1 / 2) ∧
      ∃ x, 1 / 2 < ∫ y in ball x (2 * r), g y := by
  let μ : Measure (TestSpace m) := volume
  let mass (x : TestSpace m) (r : ℝ) := ∫ y in ball x r, g y ∂μ
  obtain ⟨R₀, hR₀⟩ := (isBounded_iff_subset_ball (0 : TestSpace m)).mp hgc.isBounded
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hlarge : ∃ x, (1 : ℝ) / 2 < mass x R := by
    have hpart : mass 0 R = 1 := by
      rw [show mass 0 R = ∫ y in ball (0 : TestSpace m) R, g y from rfl, ← hunit]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      by_contra hf
      exact hy (ball_subset_ball (le_max_right _ _) (hR₀ (subset_closure (mem_support.mpr hf))))
    exact ⟨0, by rw [hpart]; norm_num⟩
  have hI : Integrable g := hg.integrable_of_hasCompactSupport hgc
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  let K := B * μ.real (ball (0 : TestSpace m) 1)
  have hbound (r : ℝ) (hr : 0 < r) (x : TestSpace m) : mass x r ≤ K * r ^ (m + 1) := by
    have hfinite : μ (ball x r) ≠ ⊤ := ne_top_of_le_ne_top
      ((isCompact_closedBall x r).measure_lt_top.ne) (measure_mono ball_subset_closedBall)
    have hconst : IntegrableOn (fun _ : TestSpace m => B) (ball x r) μ := integrableOn_const hfinite
    calc
      _ ≤ ∫ y in ball x r, B ∂μ :=
        integral_mono hI.integrableOn hconst fun y => (le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using hB y)
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, μ.addHaar_ball_of_pos x hr,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
        simp only [TestSpace, finrank_euclideanSpace, Fintype.card_fin, K, measureReal_def]
        ring
  have hsmall : ∃ k : ℕ, ∀ x, mass x (R * ((1 : ℝ) / 2) ^ k) ≤ 1 / 2 := by
    have hpow : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hr : Tendsto (fun k : ℕ => R * ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow
    have hK : Tendsto (fun k : ℕ => K * (R * ((1 : ℝ) / 2) ^ k) ^ (m + 1)) atTop (𝓝 0) := by
      simpa only [zero_pow (Nat.succ_ne_zero m), mul_zero] using tendsto_const_nhds.mul (hr.pow (m + 1))
    obtain ⟨k, hk⟩ := (hK.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    exact ⟨k, fun x => (hbound _ (mul_pos hR (pow_pos (by norm_num) _)) x).trans hk.le⟩
  exact exists_dyadic_mass_scale mass hR hlarge hsmall

end SobolevSharp
open Filter Function MeasureTheory Set

namespace SobolevSharp

theorem integrable_weighted_abs_rpow_of_critical_mass {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u w : X → ℝ} {p q B : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hB : 0 ≤ B)
    (hu : AEMeasurable u μ) (hqI : Integrable (fun x => |u x| ^ q) μ)
    (hqM : (∫ x, |u x| ^ q ∂μ) ≤ 1) (hw : Integrable w μ)
    (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hwB : ∀ᵐ x ∂μ, w x ≤ B) :
    Integrable (fun x => w x * |u x| ^ p) μ ∧
      (∫ x, w x * |u x| ^ p ∂μ) ≤ (∫ x, w x ∂μ) + B := by
  have hpoint (x : X) : |u x| ^ p ≤ 1 + |u x| ^ q := by
    by_cases h : |u x| ≤ 1
    · have hpow : |u x| ^ p ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) h hp
      exact hpow.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hpq).trans
        (le_add_of_nonneg_left zero_le_one)
  have hdom : Integrable (fun x => w x + B * |u x| ^ q) μ := hw.add (hqI.const_mul B)
  have hle : ∀ᵐ x ∂μ, w x * |u x| ^ p ≤ w x + B * |u x| ^ q := by
    filter_upwards [hw0, hwB] with x hx0 hxB
    calc
      _ ≤ w x * (1 + |u x| ^ q) := mul_le_mul_of_nonneg_left (hpoint x) hx0
      _ = w x + w x * |u x| ^ q := by rw [mul_add, mul_one]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hxB (Real.rpow_nonneg (abs_nonneg _) _))
  have hI : Integrable (fun x => w x * |u x| ^ p) μ := by
    have hm : AEMeasurable (fun x => |u x| ^ p) μ :=
      (continuous_abs.measurable.comp_aemeasurable hu).pow aemeasurable_const
    refine hdom.mono' (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    filter_upwards [hw0, hle] with x hx0 hx
    rw [Real.norm_of_nonneg (mul_nonneg hx0 (Real.rpow_nonneg (abs_nonneg _) _))]
    exact hx
  refine ⟨hI, (integral_mono_ae hI hdom hle).trans ?_⟩
  rw [integral_add hw (hqI.const_mul B), integral_const_mul]
  exact add_le_add (le_refl _) (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hqM hB)

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ContDiff

noncomputable def criticalAffineDilation {m : ℕ} (p s R : ℝ) (z : TestSpace m)
    (f : TestSpace m → ℝ) (x : TestSpace m) : ℝ :=
  R ^ (((m : ℝ) + 1) / p - s) * f (z + R • x)

theorem integral_affine_change {m : ℕ} (F : TestSpace m → ℝ) (z : TestSpace m)
    {R : ℝ} (hR : 0 < R) :
    (∫ x, F (z + R • x)) = R ^ (-((m : ℝ) + 1)) * ∫ x, F x := by
  have hdim : Module.finrank ℝ (TestSpace m) = m + 1 := by simp [TestSpace]
  calc
    _ = (R ^ (m + 1))⁻¹ * ∫ y, F (z + y) := by
      simpa only [hdim, smul_eq_mul] using
        Measure.integral_comp_smul_of_nonneg (volume : Measure (TestSpace m)) (fun y => F (z + y)) R
          (hR := hR.le)
    _ = _ := by
      rw [integral_add_left_eq_self, Real.rpow_neg hR.le, Real.rpow_add hR, Real.rpow_one,
        Real.rpow_natCast, pow_succ]

theorem contDiff_criticalAffineDilation {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (p s R : ℝ) (z : TestSpace m) :
    ContDiff ℝ ∞ (criticalAffineDilation p s R z f) :=
  contDiff_const.mul (hf.comp (contDiff_const.add (contDiff_const_smul R)))

theorem hasCompactSupport_criticalAffineDilation {m : ℕ} {f : TestSpace m → ℝ}
    (hf : HasCompactSupport f) (p s : ℝ) {R : ℝ} (hR : 0 < R) (z : TestSpace m) :
    HasCompactSupport (criticalAffineDilation p s R z f) := by
  let e : TestSpace m ≃ₜ TestSpace m := (Homeomorph.smul (Units.mk0 R hR.ne')).trans (Homeomorph.addLeft z)
  have he : HasCompactSupport (fun x => f (z + R • x)) := hf.comp_homeomorph e
  change HasCompactSupport ((fun _ : TestSpace m => R ^ (((m : ℝ) + 1) / p - s)) * _)
  exact he.mul_left

theorem criticalAffineDilation_mass_ball {m : ℕ} (f : TestSpace m → ℝ) (z x : TestSpace m)
    {p s q R : ℝ} (hR : 0 < R) (hcrit : (((m : ℝ) + 1) / p - s) * q = (m : ℝ) + 1)
    (t : ℝ) :
    (∫ y in ball x t, |criticalAffineDilation p s R z f y| ^ q) =
      ∫ y in ball (z + R • x) (R * t), |f y| ^ q := by
  let N := (m : ℝ) + 1
  let B := ball (z + R • x) (R * t)
  let F : TestSpace m → ℝ := B.indicator (fun y => |f y| ^ q)
  have hmem (y : TestSpace m) : z + R • y ∈ B ↔ y ∈ ball x t := by
    simp only [B, mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hR]
    exact mul_lt_mul_iff_right₀ hR
  have hpoint (y : TestSpace m) :
      (ball x t).indicator (fun y => |criticalAffineDilation p s R z f y| ^ q) y =
        R ^ N * F (z + R • y) := by
    by_cases hy : y ∈ ball x t
    · rw [indicator_of_mem hy]
      simp only [F, indicator_of_mem ((hmem y).mpr hy), criticalAffineDilation, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hR _), Real.mul_rpow (Real.rpow_nonneg hR.le _) (abs_nonneg _),
        ← Real.rpow_mul hR.le, hcrit, N]
    · simp only [F, indicator_of_notMem hy, indicator_of_notMem (fun hz => hy ((hmem y).mp hz)), mul_zero]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_affine_change F z hR, ← mul_assoc, ← Real.rpow_add hR]
  simp only [N, add_neg_cancel, Real.rpow_zero, one_mul, F, B]

theorem criticalAffineDilation_mass {m : ℕ} (f : TestSpace m → ℝ) (z : TestSpace m)
    {p s q R : ℝ} (hR : 0 < R) (hcrit : (((m : ℝ) + 1) / p - s) * q = (m : ℝ) + 1) :
    (∫ y, |criticalAffineDilation p s R z f y| ^ q) = ∫ y, |f y| ^ q := by
  have hpoint (y : TestSpace m) :
      |criticalAffineDilation p s R z f y| ^ q = R ^ ((m : ℝ) + 1) * |f (z + R • y)| ^ q := by
    rw [criticalAffineDilation, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _),
      Real.mul_rpow (Real.rpow_nonneg hR.le _) (abs_nonneg _), ← Real.rpow_mul hR.le, hcrit]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_affine_change (fun y => |f y| ^ q) z hR,
    ← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]

theorem shiftMass_criticalAffineDilation {m : ℕ} (f : TestSpace m → ℝ) (z : TestSpace m)
    {p s R : ℝ} (hR : 0 < R) (h : TestSpace m) :
    shiftMass (criticalAffineDilation p s R z f) p h =
      R ^ ((((m : ℝ) + 1) / p - s) * p - ((m : ℝ) + 1)) * shiftMass f p (R • h) := by
  let k := ((m : ℝ) + 1) / p - s
  let F (y : TestSpace m) := |f (y + R • h) - f y| ^ p
  have hpoint (x : TestSpace m) :
      |criticalAffineDilation p s R z f (x + h) - criticalAffineDilation p s R z f x| ^ p =
        R ^ (k * p) * F (z + R • x) := by
    rw [criticalAffineDilation, criticalAffineDilation, smul_add, ← add_assoc, ← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hR _),
      Real.mul_rpow (Real.rpow_nonneg hR.le _) (abs_nonneg _), ← Real.rpow_mul hR.le]
  change (∫ x, |criticalAffineDilation p s R z f (x + h) - criticalAffineDilation p s R z f x| ^ p) = _
  simp_rw [hpoint]
  rw [integral_const_mul, integral_affine_change F z hR, ← mul_assoc, ← Real.rpow_add hR]
  rfl

theorem integral_displacement_criticalAffineDilation {m : ℕ} (f : TestSpace m → ℝ) (z : TestSpace m)
    {p s R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    (∫ h, displacementKernel (criticalAffineDilation p s R z f) p s h) =
      ∫ h, displacementKernel f p s h := by
  let d := (m : ℝ) + 1 + s * p
  let k := ((m : ℝ) + 1) / p - s
  let a := k * p - ((m : ℝ) + 1)
  let G := displacementKernel f p s
  have hpoint (h : TestSpace m) :
      displacementKernel (criticalAffineDilation p s R z f) p s h =
        R ^ (a + d) * G (R • h) := by
    unfold G displacementKernel
    rw [shiftMass_criticalAffineDilation f z hR, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_add hR]
    have hRd : 0 < R ^ d := Real.rpow_pos_of_pos hR _
    change (R ^ a * shiftMass f p (R • h) / ‖h‖ ^ d) =
      R ^ a * R ^ d * (shiftMass f p (R • h) / (R ^ d * ‖h‖ ^ d))
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    calc
      _ = R ^ a * (shiftMass f p (R • h) * (‖h‖ ^ d)⁻¹) * (R ^ d * (R ^ d)⁻¹) := by
        rw [mul_inv_cancel₀ hRd.ne', mul_one, mul_assoc]
      _ = _ := by ring
  simp_rw [hpoint]
  rw [integral_const_mul]
  have hG : (∫ h, G (R • h)) = R ^ (-((m : ℝ) + 1)) * ∫ h, G h := by
    simpa only [zero_add] using integral_affine_change G (0 : TestSpace m) hR
  rw [hG, ← mul_assoc, ← Real.rpow_add hR]
  have hz : a + d + (-((m : ℝ) + 1)) = 0 := by
    dsimp [a, d, k]
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
    ring
  rw [hz, Real.rpow_zero, one_mul]

/-- Normalize a smooth critical test without changing either its mass or
its energy. Every unit ball has mass at most one half, and the ball of
radius two at the origin has mass greater than one half. -/
theorem exists_critical_test_half_mass_normalization {m : ℕ} {p s : ℝ}
    (hp : 1 < p) (hpn : p < (m : ℝ) + 1) (hs : s ∈ Ioo (0 : ℝ) 1) {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (hunit : let n := (m : ℝ) + 1; let q := n * p / (n - s * p); (∫ x, |f x| ^ q) = 1) :
    let n := (m : ℝ) + 1
    let q := n * p / (n - s * p)
    ∃ g : TestSpace m → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x, |g x| ^ q) = 1 ∧
      (∫ h, displacementKernel g p s h) = (∫ h, displacementKernel f p s h) ∧
      (∀ x, (∫ y in ball x 1, |g y| ^ q) ≤ 1 / 2) ∧
      (1 / 2 < ∫ y in ball (0 : TestSpace m) 2, |g y| ^ q) := by
  intro n q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := hp0.trans hpn
  have hden : 0 < n - s * p := sub_pos.mpr
    ((mul_lt_mul_of_pos_right (show s < 1 from hs.2) hp0).trans_le (by simpa only [one_mul] using hpn.le))
  have hq : 0 < q := div_pos (mul_pos hn hp0) hden
  have hcrit : (n / p - s) * q = n := by
    calc
      _ = ((n / p - s) * p) * (n / (n - s * p)) := by dsimp only [q]; ring
      _ = (n - s * p) * (n / (n - s * p)) := by rw [sub_mul, div_mul_cancel₀ _ hp0.ne']
      _ = n := mul_div_cancel₀ _ hden.ne'
  let w (x : TestSpace m) := |f x| ^ q
  have hw : Continuous w := hf.continuous.abs.rpow_const (fun _ => Or.inr hq.le)
  have hwcs : HasCompactSupport w := by
    simpa only [Real.norm_eq_abs] using hcs.norm.rpow_const hq.ne'
  obtain ⟨R, hR, hsmall, z, hz⟩ := exists_half_mass_scale hw hwcs hunit
  let g := criticalAffineDilation p s R z f
  refine ⟨g, contDiff_criticalAffineDilation hf p s R z,
    hasCompactSupport_criticalAffineDilation hcs p s hR z, ?_,
    integral_displacement_criticalAffineDilation f z hp0 hR, ?_, ?_⟩
  · exact (criticalAffineDilation_mass f z hR hcrit).trans hunit
  · intro x
    rw [show (∫ y in ball x 1, |g y| ^ q) =
      ∫ y in ball (z + R • x) (R * 1), |f y| ^ q from criticalAffineDilation_mass_ball f z x hR hcrit 1,
      mul_one]
    exact hsmall _
  · rw [show (∫ y in ball (0 : TestSpace m) 2, |g y| ^ q) =
      ∫ y in ball (z + R • (0 : TestSpace m)) (R * 2), |f y| ^ q from
      criticalAffineDilation_mass_ball f z 0 hR hcrit 2, smul_zero, add_zero, mul_comm R 2]
    exact hz

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped NNReal Topology

theorem normalized_ordered_cutoff_integral_le_with_remainder {m : ℕ} {χ : TestSpace m → ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    {p s s₀ : ℝ} (hp : 0 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀) (hss₀ : s₀ ≤ s)
    (x : TestSpace m) :
    (1 - s) * (∫ h, orderedDisplacementKernel χ p s (x, h)) ≤
      (directionSurface m).real univ *
        ((L : ℝ) ^ p / p + (1 - s) * ((2 * B) ^ p / (s₀ * p))) := by
  have hnear (h : TestSpace m) : |χ (x + h) - χ x| ^ p ≤ (L : ℝ) ^ p * ‖h‖ ^ p := by
    have h := hLip.dist_le_mul (x + h) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h
    rw [← Real.mul_rpow L.coe_nonneg (norm_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) h hp.le
  have hfar (h : TestSpace m) : |χ (x + h) - χ x| ^ p ≤ (2 * B) ^ p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    exact (abs_sub _ _).trans (by linarith [hB (x + h), hB x])
  have h := (ordered_cutoff_integral_le_radial_envelope hLip.continuous x hp hs zero_lt_one
    (fun h _ => hnear h) (fun h _ => hfar h)).2
  rw [Real.one_rpow, Real.one_rpow] at h
  have hs' : 0 < 1 - s := sub_pos.mpr hs.2
  have hmain : (1 - s) * ((L : ℝ) ^ p * (1 / (p * (1 - s)))) = (L : ℝ) ^ p / p := by
    field_simp [hp.ne', hs'.ne']
  have htail : (1 - s) * ((2 * B) ^ p * (1 / (s * p))) ≤
      (1 - s) * ((2 * B) ^ p / (s₀ * p)) := by
    have hn : 0 ≤ (2 * B) ^ p := Real.rpow_nonneg (by linarith [abs_nonneg (χ x), hB x]) _
    rw [← mul_div_assoc, mul_one]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hn (mul_pos hs₀ hp) (mul_le_mul_of_nonneg_right hss₀ hp.le)) hs'.le
  refine (mul_le_mul_of_nonneg_left h hs'.le).trans ?_
  rw [mul_left_comm, mul_add, hmain]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) htail) ENNReal.toReal_nonneg

theorem normalized_ordered_cutoff_integral_le {m : ℕ} {χ : TestSpace m → ℝ}
    {L : ℝ≥0} (hLip : LipschitzWith L χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    {p s s₀ : ℝ} (hp : 0 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀) (hss₀ : s₀ ≤ s)
    (x : TestSpace m) :
    (1 - s) * (∫ h, orderedDisplacementKernel χ p s (x, h)) ≤
      (directionSurface m).real univ * ((L : ℝ) ^ p / p + (2 * B) ^ p / (s₀ * p)) := by
  have hB0 : 0 ≤ 2 * B := by linarith [abs_nonneg (χ x), hB x]
  have htail : 0 ≤ (2 * B) ^ p / (s₀ * p) :=
    div_nonneg (Real.rpow_nonneg hB0 _) (mul_nonneg hs₀.le hp.le)
  refine (normalized_ordered_cutoff_integral_le_with_remainder hLip hB hp hs hs₀ hss₀ x).trans ?_
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply add_le_add_right
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self 1 hs.1.le) htail

theorem tendsto_normalized_cutoff_integral_of_locally_constant {m : ℕ} {χ : TestSpace m → ℝ}
    (hχ : Continuous χ) {B : ℝ} (hB : ∀ x, |χ x| ≤ B)
    (x : TestSpace m) {δ p : ℝ} (hδ : 0 < δ) (hp : 0 < p)
    (hflat : ∀ h : TestSpace m, ‖h‖ ≤ δ → χ (x + h) = χ x)
    {s : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hlim : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun j => (1 - s j) * ∫ h, orderedDisplacementKernel χ p (s j) (x, h)) atTop (𝓝 0) := by
  let A (t : ℝ) := (directionSurface m).real univ * ((2 * B) ^ p *
    (δ ^ (-(t * p)) / (t * p)))
  have hA : ContinuousAt A 1 := by
    have hpow : Continuous (fun t : ℝ => δ ^ (-(t * p))) :=
      (Real.continuous_const_rpow hδ.ne').comp ((continuous_id.mul continuous_const).neg)
    have hden : Continuous (fun t : ℝ => t * p) := continuous_id.mul continuous_const
    have hdiv : ContinuousAt (fun t : ℝ => δ ^ (-(t * p)) / (t * p)) 1 :=
      hpow.continuousAt.div hden.continuousAt (by simpa only [one_mul] using hp.ne')
    exact continuousAt_const.mul (continuousAt_const.mul hdiv)
  have hb : Tendsto (fun j => (1 - s j) * A (s j)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun j => 1 - s j) atTop (𝓝 ((1 : ℝ) - 1)) := tendsto_const_nhds.sub hlim
    simpa only [Function.comp_apply, sub_self, zero_mul] using hsub.mul (hA.tendsto.comp hlim)
  refine squeeze_zero (fun j => mul_nonneg (sub_nonneg.mpr (hs j).2.le)
    (integral_nonneg fun h => orderedDisplacementKernel_nonneg χ p (s j) (x, h))) (fun j => ?_) hb
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hs j).2.le)
  have hnear (h : TestSpace m) (hh : ‖h‖ ≤ δ) : |χ (x + h) - χ x| ^ p ≤ 0 * ‖h‖ ^ p := by
    rw [hflat h hh, sub_self, abs_zero, Real.zero_rpow hp.ne', zero_mul]
  have hfar (h : TestSpace m) (_ : δ < ‖h‖) : |χ (x + h) - χ x| ^ p ≤ (2 * B) ^ p := by
    apply Real.rpow_le_rpow (abs_nonneg _) _ hp.le
    exact (abs_sub _ _).trans (by linarith [hB (x + h), hB x])
  simpa only [zero_mul, zero_add, A] using
    (ordered_cutoff_integral_le_radial_envelope hχ x hp (hs j) hδ hnear hfar).2

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ENNReal Topology

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

private noncomputable def onePointTestSpaceHomeomorph (m : ℕ) :
    OnePoint (TestSpace m) ≃ₜ sphere (0 : TestSpace (m + 1)) 1 :=
  onePointEquivSphereOfFinrankEq (by simp [TestSpace])

local instance (m : ℕ) : TopologicalSpace.MetrizableSpace (OnePoint (TestSpace m)) :=
  (onePointTestSpaceHomeomorph m).isEmbedding.metrizableSpace

local instance (m : ℕ) : SecondCountableTopology (OnePoint (TestSpace m)) :=
  (onePointTestSpaceHomeomorph m).secondCountableTopology

noncomputable def criticalMassProbability {m : ℕ} (g : TestSpace m → ℝ)
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hunit : (∫ x, g x) = 1) :
    ProbabilityMeasure (OnePoint (TestSpace m)) := by
  let μ : Measure (TestSpace m) := volume.withDensity fun x => ENNReal.ofReal (g x)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    change (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0), hunit, ENNReal.ofReal_one]
  exact ProbabilityMeasure.map (⟨μ, hμ⟩ : ProbabilityMeasure (TestSpace m))
    OnePoint.continuous_coe.measurable.aemeasurable

theorem criticalMassProbability_image_eq {m : ℕ} (g : TestSpace m → ℝ)
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hunit : (∫ x, g x) = 1)
    {A : Set (TestSpace m)} (hA : MeasurableSet A) :
    (criticalMassProbability g hg hg0 hunit : Measure (OnePoint (TestSpace m)))
      (((↑) : TestSpace m → OnePoint (TestSpace m)) '' A) =
        ENNReal.ofReal (∫ x in A, g x) := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  change Measure.map i ((volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x)))
      (i '' A) = _
  rw [Measure.map_apply hi.measurable (hi.measurableSet_image.mpr hA),
    Set.preimage_image_eq _ hi.injective]
  change (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x)) A = _
  rw [withDensity_apply _ hA, ofReal_integral_eq_lintegral_ofReal hg.integrableOn
    (Eventually.of_forall hg0)]

theorem exists_subseq_concentration_probability {m : ℕ}
    (μ : ℕ → ProbabilityMeasure (OnePoint (TestSpace m))) :
    ∃ (ν : ProbabilityMeasure (OnePoint (TestSpace m))) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (μ ∘ σ) atTop (𝓝 ν) := by
  obtain ⟨ν, σ, hσ, hν⟩ := CompactSpace.tendsto_subseq μ
  exact ⟨ν, σ, hσ, hν⟩

theorem concentration_atom_le_half {m : ℕ}
    {μ : ℕ → ProbabilityMeasure (OnePoint (TestSpace m))}
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))} (h : Tendsto μ atTop (𝓝 ν))
    (hsmall : ∀ j (x : TestSpace m),
      (μ j : Measure (OnePoint (TestSpace m))) (((↑) : TestSpace m → OnePoint (TestSpace m)) '' ball x 1) ≤ 1 / 2)
    (hlarge : ∀ j, (1 : ℝ≥0∞) / 2 ≤
      (μ j : Measure (OnePoint (TestSpace m))) (((↑) : TestSpace m → OnePoint (TestSpace m)) '' closedBall 0 2)) :
    (∀ x : TestSpace m, (ν : Measure (OnePoint (TestSpace m))) {(x : OnePoint (TestSpace m))} ≤ 1 / 2) ∧
      (ν : Measure (OnePoint (TestSpace m))) {OnePoint.infty} ≤ 1 / 2 := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let C := i '' closedBall (0 : TestSpace m) 2
  refine ⟨fun x => ?_, ?_⟩
  · have hO : IsOpen (i '' ball x 1) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hsub : {(x : OnePoint (TestSpace m))} ⊆ i '' ball x 1 :=
      singleton_subset_iff.mpr ⟨x, mem_ball_self zero_lt_one, rfl⟩
    exact (measure_mono hsub).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hO).trans
      ((liminf_le_liminf (Eventually.of_forall fun j => hsmall j x)).trans_eq (liminf_const _)))
  · have hC : IsClosed C := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
    have hCmass : (1 : ℝ≥0∞) / 2 ≤ (ν : Measure (OnePoint (TestSpace m))) C :=
      ((limsup_const _).symm.le.trans (limsup_le_limsup (Eventually.of_forall hlarge))).trans
        (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hC)
    have hdis : Disjoint {OnePoint.infty} C := Set.disjoint_left.mpr fun x hx hxC => by
      obtain ⟨y, _, rfl⟩ := hxC
      exact OnePoint.coe_ne_infty y (Set.mem_singleton_iff.mp hx)
    apply ENNReal.le_of_add_le_add_right (by simp : (1 : ℝ≥0∞) / 2 ≠ ⊤)
    rw [ENNReal.add_halves]
    calc
      _ ≤ (ν : Measure (OnePoint (TestSpace m))) {OnePoint.infty} +
          (ν : Measure (OnePoint (TestSpace m))) C := add_le_add (le_refl _) hCmass
      _ = (ν : Measure (OnePoint (TestSpace m))) ({OnePoint.infty} ∪ C) :=
        (measure_union hdis hC.measurableSet).symm
      _ ≤ (ν : Measure (OnePoint (TestSpace m))) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ

end SobolevSharp

open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped ENNReal Topology

theorem measure_null_on_nonatoms_of_superlinear_bound {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure ν] [ν.OuterRegular] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {γ : ℝ} (hγ : 1 < γ) (hbound : ∀ A : Set X, MeasurableSet A → μ A ≤ C * ν A ^ γ) :
    μ {x | ν {x} = 0} = 0 := by
  classical
  let S : Set X := {x | ν {x} = 0}
  by_cases hS : S.Nonempty
  · have hg : 0 < γ - 1 := sub_pos.mpr hγ
    have hsmall (ε : ℝ≥0∞) (hε : 0 < ε) : μ S ≤ C * ε ^ (γ - 1) * ν univ := by
      have hU (x : S) : ∃ U : Set X, x.val ∈ U ∧ IsOpen U ∧ ν U < ε := by
        have hx : ν {x.val} = 0 := x.property
        obtain ⟨U, hsub, hUo, hUε⟩ :=
          ({x.val} : Set X).exists_isOpen_lt_of_lt (μ := ν) ε (by simpa only [hx] using hε)
        exact ⟨U, hsub (mem_singleton _), hUo, hUε⟩
      choose U hUx hUo hUε using hU
      obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
      let x₀ : S := ⟨hS.some, hS.some_mem⟩
      obtain ⟨f, hf⟩ := (hTc.insert x₀).exists_eq_range ⟨x₀, mem_insert _ _⟩
      let V (n : ℕ) := U (f n)
      let W := disjointed V
      have hSsub : S ⊆ ⋃ n, W n := by
        rw [show (⋃ n, W n) = ⋃ n, V n from iUnion_disjointed]
        intro x hx
        have hxU : x ∈ ⋃ i, U i := mem_iUnion.mpr ⟨⟨x, hx⟩, hUx ⟨x, hx⟩⟩
        rw [← hT] at hxU
        obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
        obtain ⟨hiT, hxUi⟩ := mem_iUnion.mp hi
        have hirange : i ∈ range f := by
          rw [← hf]
          exact mem_insert_of_mem _ hiT
        obtain ⟨j, rfl⟩ := hirange
        exact mem_iUnion.mpr ⟨j, hxUi⟩
      have hWm (n : ℕ) : MeasurableSet (W n) := MeasurableSet.disjointed (fun j => (hUo (f j)).measurableSet) n
      have hWd : Pairwise (Disjoint on W) := disjoint_disjointed _
      have hb (n : ℕ) : μ (W n) ≤ (C * ε ^ (γ - 1)) * ν (W n) := by
        have hWε : ν (W n) ≤ ε :=
          (measure_mono (disjointed_subset V n)).trans (hUε (f n)).le
        have hx : ν (W n) ^ γ = ν (W n) ^ (γ - 1) * ν (W n) := by
          calc
            _ = ν (W n) ^ (γ - 1 + 1) := by rw [sub_add_cancel]
            _ = _ := by rw [ENNReal.rpow_add_of_nonneg _ _ hg.le zero_le_one, ENNReal.rpow_one]
        refine (hbound _ (hWm n)).trans ?_
        rw [hx, ← mul_assoc]
        exact mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hWε hg.le) C) _
      calc
        _ ≤ μ (⋃ n, W n) := measure_mono hSsub
        _ = ∑' n, μ (W n) := measure_iUnion hWd hWm
        _ ≤ ∑' n, (C * ε ^ (γ - 1)) * ν (W n) := ENNReal.tsum_le_tsum hb
        _ = (C * ε ^ (γ - 1)) * ν (⋃ n, W n) := by rw [ENNReal.tsum_mul_left, measure_iUnion hWd hWm]
        _ ≤ _ := mul_le_mul_right (measure_mono (subset_univ _)) _
    let ε (n : ℕ) := ((2 : ℝ≥0∞)⁻¹) ^ n
    have hε (n : ℕ) : 0 < ε n := ENNReal.pow_pos (by simp) n
    have hεlim : Tendsto ε atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have hpow : Tendsto (fun n => ε n ^ (γ - 1)) atTop (𝓝 0) := by
      change Tendsto ((fun x : ℝ≥0∞ => x ^ (γ - 1)) ∘ ε) atTop (𝓝 0)
      simpa only [ENNReal.zero_rpow_of_pos hg] using
        (ENNReal.continuous_rpow_const (y := γ - 1)).continuousAt.tendsto.comp hεlim
    have hlim : Tendsto (fun n => C * ε n ^ (γ - 1) * ν univ) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hpow (a := C) (Or.inr hC))
          (b := ν univ) (Or.inr (measure_ne_top ν univ))
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (Eventually.of_forall fun n => hsmall _ (hε n)))
  · change μ S = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hS, measure_empty]

end SobolevSharp

open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped Topology

theorem abs_sub_abs_rpow_add_le_uniform {P ε : ℝ} (hP : 1 ≤ P) (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ q ∈ Icc (1 : ℝ) P, ∀ a b : ℝ,
      abs (|a + b| ^ q - |a| ^ q) ≤ ε * |a| ^ q + B * |b| ^ q := by
  let A (t : ℝ) := (1 - t) ^ (1 - P)
  have hA : Tendsto A (𝓝 0) (𝓝 1) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
    have hsub : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 1) := by
      have h : Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 (1 - 0 : ℝ)) := tendsto_const_nhds.sub hid
      simpa only [sub_zero] using h
    simpa only [Real.one_rpow] using hsub.rpow_const (p := 1 - P) (Or.inl one_ne_zero)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), A t < 1 + ε :=
    hA.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, htSmall⟩ := Metric.eventually_nhds_iff.mp hsmall
  let θ := min (1 / 2 : ℝ) (δ / 2)
  have hθ0 : 0 < θ := lt_min (by norm_num) (half_pos hδ)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθδ : θ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hAε : A θ - 1 ≤ ε := by
    have ht := htSmall (show dist θ 0 < δ by simpa only [Real.dist_eq, sub_zero, abs_of_pos hθ0] using hθδ)
    linarith
  have hbase0 : 0 < 1 - θ := sub_pos.mpr hθ1
  have hbase1 : 1 - θ ≤ 1 := sub_le_self _ hθ0.le
  have hA1 : 1 ≤ A θ := by
    simpa only [A, Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 (sub_nonpos.mpr hP)
  let B := θ ^ (1 - P)
  have hB : 0 ≤ B := Real.rpow_nonneg hθ0.le _
  refine ⟨B, hB, fun q hq a b => ?_⟩
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨hθ0, hθ1⟩
  have hcoefA : (1 - θ) ^ (1 - q) ≤ A θ :=
    Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 (sub_le_sub_left hq.2 _)
  have hcoefB : θ ^ (1 - q) ≤ B :=
    Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1.le (sub_le_sub_left hq.2 _)
  have hn (z : ℝ) : 0 ≤ |z| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  have hpow (x y : ℝ) : |x + y| ^ q ≤ A θ * |x| ^ q + B * |y| ^ q :=
    (abs_add_rpow_le_weighted hq.1 hθ x y).trans
      (add_le_add (mul_le_mul_of_nonneg_right hcoefA (hn x)) (mul_le_mul_of_nonneg_right hcoefB (hn y)))
  have hplus := hpow a b
  have hminus : |a| ^ q ≤ A θ * |a + b| ^ q + B * |b| ^ q := by
    simpa only [add_neg_cancel_right, abs_neg] using hpow (a + b) (-b)
  have hdiff : |a| ^ q - |a + b| ^ q ≤ (A θ - 1) * |a| ^ q + B * |b| ^ q := by
    have hA0 : 0 < A θ := zero_lt_one.trans_le hA1
    have hR : 0 ≤ (A θ - 1) * |a| ^ q + B * |b| ^ q :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hA1) (hn a)) (mul_nonneg hB (hn b))
    have hdiv : |a| ^ q - |a + b| ^ q ≤ ((A θ - 1) * |a| ^ q + B * |b| ^ q) / A θ :=
      (le_div_iff₀ hA0).mpr (by linarith)
    exact hdiv.trans (div_le_self hR hA1)
  have hεmul := mul_le_mul_of_nonneg_right hAε (hn a)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_integral_variable_power_defect {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {a : ℕ → X → ℝ} {b : X → ℝ} {q : ℕ → ℝ} {P M : ℝ}
    (hP : 1 ≤ P) (hM : 0 ≤ M) (hq : ∀ j, q j ∈ Icc (1 : ℝ) P)
    (hqLim : Tendsto q atTop (𝓝 P)) (haM : ∀ j, AEMeasurable (a j) μ) (hbM : AEMeasurable b μ)
    (ha : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 0))
    (haI : ∀ j, Integrable (fun x => |a j x| ^ q j) μ) (hbI : Integrable (fun x => |b x| ^ P) μ)
    (hMass : ∀ j, (∫ x, |a j x| ^ q j ∂μ) ≤ M) :
    Tendsto (fun j => ∫ x, abs (|a j x + b x| ^ q j - |a j x| ^ q j - |b x| ^ q j) ∂μ) atTop (𝓝 0) := by
  let D (j : ℕ) (x : X) := abs (|a j x + b x| ^ q j - |a j x| ^ q j - |b x| ^ q j)
  let A (j : ℕ) (x : X) := |a j x| ^ q j
  let H (x : X) := 1 + |b x| ^ P
  have hrpow {f : X → ℝ} (hf : AEMeasurable f μ) (r : ℝ) :
      AEMeasurable (fun x => |f x| ^ r) μ :=
    (continuous_abs.measurable.comp_aemeasurable hf).pow aemeasurable_const
  have hDm (j : ℕ) : AEMeasurable (D j) μ :=
    continuous_abs.measurable.comp_aemeasurable
      (((hrpow ((haM j).add hbM) (q j)).sub (hrpow (haM j) (q j))).sub (hrpow hbM (q j)))
  have hH (x : X) : 0 ≤ H x := add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)
  have hHI : Integrable H μ := (integrable_const 1).add hbI
  have hupper (j : ℕ) (x : X) : |b x| ^ q j ≤ H x := by
    by_cases h : |b x| ≤ 1
    · have hq0 : 0 ≤ q j := zero_le_one.trans (hq j).1
      have h' : |b x| ^ q j ≤ 1 := by
        simpa only [Real.one_rpow] using (Real.rpow_le_rpow (abs_nonneg _) h hq0)
      exact h'.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (hq j).2).trans
        (le_add_of_nonneg_left zero_le_one)
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun j => D j x) atTop (𝓝 0) ∧ Tendsto (fun j => A j x) atTop (𝓝 0) := by
    filter_upwards [ha] with x hx
    have hP0 := zero_lt_one.trans_le hP
    have hA : Tendsto (fun j => A j x) atTop (𝓝 0) := by
      simpa only [A, abs_zero, Real.zero_rpow hP0.ne'] using hx.abs.rpow hqLim (Or.inr hP0)
    have hsum : Tendsto (fun j => |a j x + b x| ^ q j) atTop (𝓝 (|b x| ^ P)) := by
      have hlin : Tendsto (fun j => a j x + b x) atTop (𝓝 (0 + b x)) := hx.add tendsto_const_nhds
      simpa only [zero_add] using hlin.abs.rpow hqLim (Or.inr hP0)
    have hb : Tendsto (fun j => |b x| ^ q j) atTop (𝓝 (|b x| ^ P)) :=
      tendsto_const_nhds.rpow hqLim (Or.inr hP0)
    exact ⟨by simpa only [D, sub_zero, sub_self, abs_zero] using ((hsum.sub hA).sub hb).abs, hA⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := (δ / 2) / (M + 1)
  have hε : 0 < ε := div_pos (half_pos hδ) (by linarith)
  have hεM : ε * M ≤ δ / 2 := by
    have h := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := M) zero_le_one) hε.le
    exact h.trans_eq (div_mul_cancel₀ _ (by linarith))
  obtain ⟨B, hB, hscalar⟩ := abs_sub_abs_rpow_add_le_uniform hP hε
  have hdom (j : ℕ) (x : X) : D j x ≤ ε * A j x + (B + 1) * H x := by
    calc
      _ ≤ abs (|a j x + b x| ^ q j - |a j x| ^ q j) + |b x| ^ q j := by
        simpa only [D, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using abs_sub _ (|b x| ^ q j)
      _ ≤ ε * A j x + (B + 1) * |b x| ^ q j := by
        dsimp only [A]
        linarith [hscalar (q j) (hq j) (a j x) (b x)]
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hupper j x) (by linarith))
  have hDI (j : ℕ) : Integrable (D j) μ :=
    (((haI j).const_mul ε).add (hHI.const_mul (B + 1))).mono' (hDm j).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ D j x from abs_nonneg _)]
        exact hdom j x)
  let E (j : ℕ) (x : X) := max 0 (D j x - ε * A j x)
  have hE0 (j : ℕ) (x : X) : 0 ≤ E j x := le_max_left _ _
  have hEm (j : ℕ) : AEMeasurable (E j) μ :=
    aemeasurable_const.max ((hDm j).sub (aemeasurable_const.mul (hrpow (haM j) (q j))))
  have hEI (j : ℕ) (x : X) : ‖E j x‖ ≤ (B + 1) * H x := by
    rw [Real.norm_of_nonneg (hE0 j x)]
    exact max_le (mul_nonneg (by linarith) (hH x)) (by linarith [hdom j x])
  have hElim : Tendsto (fun j => ∫ x, E j x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => (B + 1) * H x) (fun j => (hEm j).aestronglyMeasurable) (hHI.const_mul _)
      (fun j => Eventually.of_forall (hEI j)) (f := fun _ => 0) (hpoint.mono fun x hx => by
        have hprod : Tendsto (fun j => ε * A j x) atTop (𝓝 0) := by
          simpa only [mul_zero] using tendsto_const_nhds.mul hx.2
        have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
        simpa only [E, sub_zero, max_self] using hzero.max (hx.1.sub hprod))
  have hEsmall := hElim.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [hEsmall] with j hj
  have hEjI := (hHI.const_mul (B + 1)).mono' (hEm j).aestronglyMeasurable (Eventually.of_forall (hEI j))
  have hDj0 : 0 ≤ ∫ x, D j x ∂μ := integral_nonneg fun _ => abs_nonneg _
  have hDle : (∫ x, D j x ∂μ) ≤ ε * M + ∫ x, E j x ∂μ := by
    calc
      _ ≤ ∫ x, ε * A j x + E j x ∂μ :=
        integral_mono (hDI j) (((haI j).const_mul ε).add hEjI) fun x => by
          linarith [show D j x - ε * A j x ≤ E j x from le_max_right _ _]
      _ ≤ _ := by
        rw [integral_add ((haI j).const_mul ε) hEjI, integral_const_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hMass j) hε.le) (le_refl _)
  change dist (∫ x, D j x ∂μ) 0 < δ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hDj0]
  linarith

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped ENNReal Topology

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem criticalMassLimit_ge_on_compact {m : ℕ} {u : ℕ → TestSpace m → ℝ} {f : TestSpace m → ℝ}
    {q : ℕ → ℝ} {P : ℝ} (hP : 0 < P) (hq : Tendsto q atTop (𝓝 P))
    (hu : ∀ j, AEMeasurable (u j) volume)
    (hpoint : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (f x)))
    (hI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hunit : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hweak : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (hI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)) atTop (𝓝 ν))
    {K : Set (TestSpace m)} (hK : IsCompact K) :
    (∫⁻ x in K, ENNReal.ofReal (|f x| ^ P)) ≤
      (ν : Measure (OnePoint (TestSpace m))) (((↑) : TestSpace m → OnePoint (TestSpace m)) '' K) := by
  let e : OnePoint (TestSpace m) ≃ₜ sphere (0 : TestSpace (m + 1)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [TestSpace])
  have : TopologicalSpace.MetrizableSpace (OnePoint (TestSpace m)) := e.isEmbedding.metrizableSpace
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let μ : Measure (TestSpace m) := volume
  let M (j : ℕ) := criticalMassProbability (fun x => |u j x| ^ q j) (hI j)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)
  have hclosed : IsClosed (i '' K) := (hK.image OnePoint.continuous_coe).isClosed
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hmass (j : ℕ) : (∫⁻ x in K, ENNReal.ofReal (|u j x| ^ q j)) =
      (M j : Measure (OnePoint (TestSpace m))) (i '' K) := by
    rw [criticalMassProbability_image_eq _ _ _ _ hKmeas,
      ofReal_integral_eq_lintegral_ofReal (hI j).integrableOn
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ liminf (fun j => ∫⁻ x in K, ENNReal.ofReal (|u j x| ^ q j)) atTop :=
      lintegral_abs_rpow_le_liminf (μ := μ.restrict K) hP hq
        (fun j => (hu j).mono_measure Measure.restrict_le_self)
        ((ae_mono Measure.restrict_le_self) hpoint)
    _ = liminf (fun j => (M j : Measure (OnePoint (TestSpace m))) (i '' K)) atTop := by simp_rw [hmass]
    _ ≤ limsup (fun j => (M j : Measure (OnePoint (TestSpace m))) (i '' K)) atTop := liminf_le_limsup
    _ ≤ _ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak hclosed

theorem criticalMassLimit_ge_density {m : ℕ} {u : ℕ → TestSpace m → ℝ} {f : TestSpace m → ℝ}
    {q : ℕ → ℝ} {P : ℝ} (hP : 0 < P) (hq : Tendsto q atTop (𝓝 P))
    (hu : ∀ j, AEMeasurable (u j) volume)
    (hpoint : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (f x)))
    (hI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hunit : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (hfI : Integrable (fun x => |f x| ^ P))
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hweak : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (hI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)) atTop (𝓝 ν)) :
    (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (|f x| ^ P)) ≤
      (ν : Measure (OnePoint (TestSpace m))).comap ((↑) : TestSpace m → OnePoint (TestSpace m)) := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let ρ := (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (|f x| ^ P))
  let η := (ν : Measure (OnePoint (TestSpace m))).comap i
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have : IsFiniteMeasure ρ := ⟨by
    change (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (|f x| ^ P)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_lt_top⟩
  change ρ ≤ η
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top ρ A)]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  refine le_trans ?_ (measure_mono hKA)
  change ρ K ≤ (ν : Measure (OnePoint (TestSpace m))).comap i K
  rw [show ρ K = ∫⁻ x in K, ENNReal.ofReal (|f x| ^ P) from withDensity_apply _ hK.isClosed.measurableSet,
    hi.comap_apply]
  exact criticalMassLimit_ge_on_compact hP hq hu hpoint hI hunit hweak hK

end SobolevSharp
open Filter Function MeasureTheory Set

namespace SobolevSharp

open scoped ENNReal

theorem countable_positive_singleton_mass {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] : {x : X | 0 < μ {x}}.Countable := by
  let c (n : ℕ) := (2 : ℝ≥0∞)⁻¹ ^ n
  let S (n : ℕ) := {x : X | c n ≤ μ {x}}
  have hc (n : ℕ) : 0 < c n := ENNReal.pow_pos (by simp) n
  have hfinite (n : ℕ) : (S n).Finite := by
    by_contra! h
    let f : ℕ ↪ S n := h.natEmbedding (S n)
    let V (j : ℕ) : Set X := {(f j).val}
    have hdis : Pairwise (Disjoint on V) := by
      intro i j hij
      apply Set.disjoint_singleton.mpr
      intro heq
      exact hij (f.injective (Subtype.ext heq))
    have hsum : (∑' j : ℕ, c n) ≤ μ (⋃ j, V j) := by
      rw [measure_iUnion hdis (fun _ => measurableSet_singleton _)]
      exact ENNReal.tsum_le_tsum fun j => (f j).property
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (hc n).ne'] at hsum
    exact measure_ne_top μ _ (top_le_iff.mp hsum)
  have hS : {x : X | 0 < μ {x}} = ⋃ n, S n := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt hx.ne'
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩
      exact (hc n).trans_le hn
  rw [hS]
  exact countable_iUnion fun n => (hfinite n).countable

end SobolevSharp
open Filter Function MeasureTheory Set

namespace SobolevSharp

theorem integrable_abs_rpow_probabilitySmoothing_le {m : ℕ} {f : TestSpace m → ℝ}
    (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) (hI : Integrable (fun x => |f x| ^ p))
    (ν : Measure (TestSpace m)) [IsProbabilityMeasure ν] :
    Integrable (fun x => |probabilitySmoothing ν f x| ^ p) ∧
      (∫ x, |probabilitySmoothing ν f x| ^ p) ≤ ∫ x, |f x| ^ p := by
  let μ : Measure (TestSpace m) := volume
  let F (z : TestSpace m × TestSpace m) := f (z.1 - z.2)
  let K (z : TestSpace m × TestSpace m) := |F z| ^ p
  let Sm (x : TestSpace m) := |probabilitySmoothing ν f x| ^ p
  have hFm : Measurable F := hf.comp (measurable_fst.sub measurable_snd)
  have hKm : Measurable K := (continuous_abs.measurable.comp hFm).pow measurable_const
  have hK0 (z : TestSpace m × TestSpace m) : 0 ≤ K z := Real.rpow_nonneg (abs_nonneg _) _
  have htranslate (h : TestSpace m) : (∫ x, K (x, h) ∂μ) = ∫ x, |f x| ^ p ∂μ :=
    integral_sub_right_eq_self (μ := μ) (fun x => |f x| ^ p) h
  have hKI : Integrable K (μ.prod ν) := by
    refine (integrable_prod_iff' hKm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun h => ?_, ?_⟩
    · exact hI.comp_sub_right h
    · have hnorm (x h : TestSpace m) : ‖K (x, h)‖ = K (x, h) := Real.norm_of_nonneg (hK0 (x, h))
      simp_rw [hnorm, htranslate]
      exact integrable_const _
  have hbound : ∀ᵐ x ∂μ, Sm x ≤ ∫ h, K (x, h) ∂ν := by
    filter_upwards [hKI.prod_right_ae] with x hx
    have hFx : Integrable (fun h => F (x, h)) ν := by
      refine ((integrable_const (1 : ℝ)).add hx).mono'
        (hFm.comp measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun h => ?_)
      rw [Real.norm_eq_abs]
      by_cases hsmall : |F (x, h)| ≤ 1
      · exact hsmall.trans (le_add_of_nonneg_right (hK0 _))
      · have hb : 1 ≤ |F (x, h)| := le_of_not_ge hsmall
        have hle : |F (x, h)| ≤ K (x, h) := by
          simpa only [Real.rpow_one, K] using Real.rpow_le_rpow_of_exponent_le hb hp
        exact hle.trans (le_add_of_nonneg_left zero_le_one)
    exact probability_integral_abs_rpow_le hp hFx hx
  have hSm : Measurable Sm := (continuous_abs.measurable.comp
    hFm.stronglyMeasurable.integral_prod_right'.measurable).pow measurable_const
  have hSI : Integrable Sm μ := by
    refine hKI.integral_prod_left.mono' hSm.aestronglyMeasurable (hbound.mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ Sm x from Real.rpow_nonneg (abs_nonneg _) _)]
    exact hx
  refine ⟨hSI, ?_⟩
  calc
    _ ≤ ∫ x, ∫ h, K (x, h) ∂ν ∂μ := integral_mono_ae hSI hKI.integral_prod_left hbound
    _ = ∫ h, ∫ x, K (x, h) ∂μ ∂ν := integral_integral_swap hKI
    _ = _ := by simp only [htranslate, integral_const, probReal_univ, one_smul, μ]

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

theorem ordered_cutoff_integral_tail_bound {m : ℕ} {χ : TestSpace m → ℝ}
    (hχ : Continuous χ) {c R B : ℝ} (hR : 0 < R)
    (hout : ∀ y : TestSpace m, R < ‖y‖ → χ y = c) (hB : ∀ y, |χ y - c| ≤ B)
    {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s)
    (x : TestSpace m) (hx : 2 * R ≤ ‖x‖) :
    (∫ h, orderedDisplacementKernel χ p s (x, h)) ≤
      (volume : Measure (TestSpace m)).real (closedBall 0 R) *
        (B ^ p / (‖x‖ / 2) ^ ((m : ℝ) + 1 + s * p)) := by
  let d := (m : ℝ) + 1 + s * p
  let K := closedBall (0 : TestSpace m) R
  let G (y : TestSpace m) := |χ y - c| ^ p / ‖y - x‖ ^ d
  let M := B ^ p / (‖x‖ / 2) ^ d
  have hx0 : 0 < ‖x‖ / 2 := by linarith
  have hχx : χ x = c := hout x (by linarith)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hG0 (y : TestSpace m) : 0 ≤ G y :=
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hGm : Measurable G := ((continuous_abs.measurable.comp
    (hχ.measurable.sub measurable_const)).pow measurable_const).div
      ((measurable_id.sub measurable_const).norm.pow measurable_const)
  have hz (y : TestSpace m) (hy : y ∉ K) : G y = 0 := by
    have hy' : R < ‖y‖ := lt_of_not_ge (by simpa only [K, mem_closedBall, dist_zero_right] using hy)
    change |χ y - c| ^ p / ‖y - x‖ ^ d = 0
    rw [hout y hy', sub_self, abs_zero, Real.zero_rpow hp.ne', zero_div]
  have hGbound (y : TestSpace m) (hy : y ∈ K) : G y ≤ M := by
    have hR' : ‖y‖ ≤ R := by simpa only [K, mem_closedBall, dist_zero_right] using hy
    have hdist : ‖x‖ / 2 ≤ ‖y - x‖ := by
      have htri := norm_add_le (x - y) y
      rw [sub_add_cancel, norm_sub_rev x y] at htri
      linarith
    have hden : 0 < (‖x‖ / 2) ^ d := Real.rpow_pos_of_pos hx0 d
    have hNum : |χ y - c| ^ p ≤ B ^ p := Real.rpow_le_rpow (abs_nonneg _) (hB y) hp.le
    exact (div_le_div_of_nonneg_right hNum (Real.rpow_nonneg (norm_nonneg _) _)).trans
      (div_le_div_of_nonneg_left (Real.rpow_nonneg ((abs_nonneg _).trans (hB y)) _) hden
        (Real.rpow_le_rpow hx0.le hdist hd))
  have hI : IntegrableOn G K := by
    have hfinite : (volume : Measure (TestSpace m)) K ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
    have hconst : IntegrableOn (fun _ : TestSpace m => M) K := integrableOn_const hfinite
    refine hconst.mono' hGm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with y hy
    rw [Real.norm_of_nonneg (hG0 y)]
    exact hGbound y hy
  have hconst : IntegrableOn (fun _ : TestSpace m => M) K :=
    integrableOn_const (isCompact_closedBall _ _).measure_ne_top
  have htrans (h : TestSpace m) : orderedDisplacementKernel χ p s (x, h) = G (x + h) := by
    simp only [orderedDisplacementKernel, G, hχx, add_sub_cancel_left, d]
  simp_rw [htrans]
  rw [integral_add_left_eq_self, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact (setIntegral_mono_on hI hconst isClosed_closedBall.measurableSet hGbound).trans_eq
    (by rw [setIntegral_const, smul_eq_mul])

end SobolevSharp

open Filter MeasureTheory

namespace SobolevSharp

open scoped ENNReal NNReal

theorem tendsto_integral_abs_sub_of_tendsto_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hf0 : ∀ j, ∀ᵐ x ∂μ, 0 ≤ f j x) (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x)))
    (hmass : Tendsto (fun j => ∫ x, f j x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun j => ∫ x, |f j x - g x| ∂μ) atTop (𝓝 0) := by
  let overlap (j : ℕ) (x : X) := min (f j x) (g x)
  have hoverlap_meas (j : ℕ) : AEStronglyMeasurable (overlap j) μ :=
    ((hf j).aemeasurable.min hg.aemeasurable).aestronglyMeasurable
  have hoverlap_le (j : ℕ) : ∀ᵐ x ∂μ, ‖overlap j x‖ ≤ g x := by
    filter_upwards [hf0 j, hg0] with x hx hx'
    exact (Real.norm_of_nonneg (le_min hx hx')).le.trans (min_le_right _ _)
  have hoverlap_int (j : ℕ) : Integrable (overlap j) μ :=
    hg.mono' (hoverlap_meas j) (hoverlap_le j)
  have hoverlap_lim : ∀ᵐ x ∂μ, Tendsto (fun j => overlap j x) atTop (𝓝 (g x)) := by
    filter_upwards [hae] with x hx
    simpa only [overlap, min_self] using hx.min
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)))
  have hlim := tendsto_integral_of_dominated_convergence g hoverlap_meas hg
    hoverlap_le hoverlap_lim
  have heq (j : ℕ) :
      (∫ x, |f j x - g x| ∂μ) =
        (∫ x, f j x ∂μ) + (∫ x, g x ∂μ) - 2 * ∫ x, overlap j x ∂μ := by
    calc
      _ = ∫ x, (f j x + g x - 2 * overlap j x) ∂μ := by
        apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [overlap]
        rcases le_total (f j x) (g x) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
          ring
      _ = _ := by
        change (∫ x, (f j + g) x - 2 * overlap j x ∂μ) = _
        rw [integral_sub ((hf j).add hg) ((hoverlap_int j).const_mul 2)]
        simp only [Pi.add_apply, integral_add (hf j) hg, integral_const_mul]
  simp_rw [heq]
  let M := ∫ x, g x ∂μ
  have h := (hmass.add (tendsto_const_nhds (x := M))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hlim)
  have hM : M + M - 2 * M = 0 := by ring
  change Tendsto _ atTop (𝓝 (M + M - 2 * M)) at h
  rwa [hM] at h

theorem tendsto_integral_abs_rpow_sub_of_tendsto_Lp
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (p : ℝ≥0) (hp : 0 < p) [Fact (1 ≤ (p : ℝ≥0∞))]
    {u : ℕ → X → ℝ} {v : X → ℝ} {F : ℕ → Lp ℝ (p : ℝ≥0∞) μ}
    {G : Lp ℝ (p : ℝ≥0∞) μ} (hF : ∀ j, ⇑(F j) =ᵐ[μ] u j)
    (hG : ⇑G =ᵐ[μ] v) (hLp : Tendsto F atTop (𝓝 G))
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    Tendsto (fun j => ∫ x, |(|u j x| ^ (p : ℝ) - |v x| ^ (p : ℝ))| ∂μ) atTop (𝓝 0) := by
  have hIp (W : Lp ℝ (p : ℝ≥0∞) μ) :
      Integrable (fun x => |W x| ^ (p : ℝ)) μ := by
    simpa only [ENNReal.coe_toReal, Real.norm_eq_abs] using
      (Lp.memLp W).integrable_norm_rpow (by exact_mod_cast hp.ne') ENNReal.coe_ne_top
  have hmass (W : Lp ℝ (p : ℝ≥0∞) μ) :
      (∫ x, |W x| ^ (p : ℝ) ∂μ) = ‖W‖ ^ (p : ℝ) := by
    rw [Lp.norm_def, toReal_eLpNorm_eq_rpow_integral hp
      (by simpa only [Real.norm_eq_abs] using hIp W), ← Real.rpow_mul]
    · rw [one_div_mul_cancel (by exact_mod_cast hp.ne'), Real.rpow_one]
      simp only [Real.norm_eq_abs]
    · exact integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have heqF (j : ℕ) : ∀ᵐ x ∂μ, |F j x| ^ (p : ℝ) = |u j x| ^ (p : ℝ) :=
    (hF j).mono fun x hx => by rw [hx]
  have heqG : ∀ᵐ x ∂μ, |G x| ^ (p : ℝ) = |v x| ^ (p : ℝ) :=
    hG.mono fun x hx => by rw [hx]
  refine tendsto_integral_abs_sub_of_tendsto_integral
    (fun j => (hIp (F j)).congr (heqF j)) ((hIp G).congr heqG)
    (fun j => Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) ?_ ?_
  · exact hae.mono fun x hx => hx.abs.rpow_const (Or.inr p.coe_nonneg)
  · have hEqUf (j : ℕ) :
        (∫ x, |u j x| ^ (p : ℝ) ∂μ) = ‖F j‖ ^ (p : ℝ) :=
      (integral_congr_ae (heqF j)).symm.trans (hmass (F j))
    have hEqV : (∫ x, |v x| ^ (p : ℝ) ∂μ) = ‖G‖ ^ (p : ℝ) :=
      (integral_congr_ae heqG).symm.trans (hmass G)
    simp_rw [hEqUf, hEqV]
    exact hLp.norm.rpow_const (Or.inr p.coe_nonneg)

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

theorem integrable_cutoff_tail_weight {m : ℕ} {p s₀ R : ℝ} (hp : 0 < p)
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hR : 1 ≤ R) :
    Integrable (fun x : TestSpace m =>
      if R < ‖x‖ then 1 / ‖x‖ ^ ((m : ℝ) + 1 + s₀ * p) else 0) := by
  have hbase := (integrable_cutoff_radial_envelope (m := m) (A := 0) (B := 1)
    hp hs₀ zero_lt_one).1
  let w (x : TestSpace m) := (if R < ‖x‖ then 1 else 0) / ‖x‖ ^ ((m : ℝ) + 1 + s₀ * p)
  have hwm : Measurable w := by
    change Measurable (fun x : TestSpace m =>
      (if R < ‖x‖ then (1 : ℝ) else 0) / ‖x‖ ^ ((m : ℝ) + 1 + s₀ * p))
    exact (measurable_const.piecewise (measurableSet_lt measurable_const measurable_norm)
      measurable_const).div (measurable_norm.pow measurable_const)
  have hwi : Integrable w := by
    apply hbase.mono' hwm.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    by_cases h : R < ‖x‖
    · have h₁ : ¬ ‖x‖ ≤ 1 := not_le_of_gt (hR.trans_lt h)
      simp only [w, h, if_true, cutoffRadialEnvelope, h₁, if_false, Real.rpow_zero, mul_one]
      exact (Real.norm_of_nonneg (by positivity)).le
    · rw [show w x = 0 by simp [w, h], norm_zero]
      unfold cutoffRadialEnvelope
      apply div_nonneg _ (Real.rpow_nonneg (norm_nonneg _) _)
      apply mul_nonneg
      · split <;> norm_num
      · exact Real.rpow_nonneg (norm_nonneg _) _
  convert hwi using 1
  funext x
  by_cases h : R < ‖x‖ <;> simp [w, h]

theorem ordered_cutoff_integral_tail_bound_uniform {m : ℕ} {χ : TestSpace m → ℝ}
    (hχ : Continuous χ) {c R B : ℝ} (hR : 0 < R)
    (hout : ∀ y : TestSpace m, R < ‖y‖ → χ y = c) (hB : ∀ y, |χ y - c| ≤ B)
    {p s s₀ : ℝ} (hp : 0 < p) (hs₀ : 0 < s₀) (hss₀ : s₀ ≤ s) (hs : s ≤ 1)
    (x : TestSpace m) (hx : 2 * R ≤ ‖x‖) (hx₁ : 1 ≤ ‖x‖) :
    (∫ h, orderedDisplacementKernel χ p s (x, h)) ≤
      ((volume : Measure (TestSpace m)).real (closedBall 0 R) *
        B ^ p * 2 ^ ((m : ℝ) + 1 + p)) / ‖x‖ ^ ((m : ℝ) + 1 + s₀ * p) := by
  have hb : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have h0 : 0 < ‖x‖ := zero_lt_one.trans_le hx₁
  have hspos : 0 ≤ s := hs₀.le.trans hss₀
  have hupper := ordered_cutoff_integral_tail_bound hχ hR hout hB hp hspos x hx
  rw [Real.div_rpow h0.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div,
    ← mul_div_assoc, ← mul_assoc] at hupper
  refine hupper.trans ?_
  have hnum : (2 : ℝ) ^ ((m : ℝ) + 1 + s * p) ≤ 2 ^ ((m : ℝ) + 1 + p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [mul_le_mul_of_nonneg_right hs hp.le])
  have hden : ‖x‖ ^ ((m : ℝ) + 1 + s₀ * p) ≤ ‖x‖ ^ ((m : ℝ) + 1 + s * p) :=
    Real.rpow_le_rpow_of_exponent_le hx₁
      (by linarith [mul_le_mul_of_nonneg_right hss₀ hp.le])
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity))
    (Real.rpow_nonneg h0.le _)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos h0 _) hden)

end SobolevSharp
open Filter Function MeasureTheory

namespace SobolevSharp

theorem tendsto_weighted_power_tail_of_tendsto_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u w : ℕ → X → ℝ} {W : X → ℝ} {q a : ℕ → ℝ} {p B : ℝ}
    (hp : 0 ≤ p) (hpq : ∀ j, p ≤ q j) (hB : 0 ≤ B)
    (hu : ∀ j, AEMeasurable (u j) μ)
    (hqI : ∀ j, Integrable (fun x => |u j x| ^ q j) μ)
    (hqM : ∀ j, (∫ x, |u j x| ^ q j ∂μ) ≤ 1)
    (hW : Integrable W μ) (hW0 : ∀ᵐ x ∂μ, 0 ≤ W x)
    (hWB : ∀ᵐ x ∂μ, W x ≤ B)
    (hw : ∀ j, AEMeasurable (w j) μ) (hwW : ∀ j, ∀ᵐ x ∂μ, |w j x| ≤ W x)
    (ha : Tendsto a atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => w j x * |u j x| ^ p) μ) ∧
      Tendsto (fun j => a j * ∫ x, w j x * |u j x| ^ p ∂μ) atTop (𝓝 0) := by
  have hbase (j : ℕ) :=
    integrable_weighted_abs_rpow_of_critical_mass hp (hpq j) hB (hu j)
      (hqI j) (hqM j) hW hW0 hWB
  have hnorm_le (j : ℕ) :
      ∀ᵐ x ∂μ, ‖w j x * |u j x| ^ p‖ ≤ W x * |u j x| ^ p := by
    filter_upwards [hwW j] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) _)
  have hbound (j : ℕ) :
      ‖∫ x, w j x * |u j x| ^ p ∂μ‖ ≤ (∫ x, W x ∂μ) + B :=
    (norm_integral_le_of_norm_le (hbase j).1 (hnorm_le j)).trans (hbase j).2
  refine ⟨fun j => (hbase j).1.mono' ?_ (hnorm_le j), ?_⟩
  · exact ((hw j).mul ((continuous_abs.measurable.comp_aemeasurable (hu j)).pow
      aemeasurable_const)).aestronglyMeasurable
  let M := (∫ x, W x ∂μ) + B
  have hmajor : Tendsto (fun j => ‖a j‖ * M) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using ha.norm.mul (tendsto_const_nhds (x := M))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hmajor
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hbound j) (norm_nonneg _)

end SobolevSharp

open Filter Function MeasureTheory Set
open scoped Topology

namespace SobolevSharp

theorem eventually_integral_weighted_density_le_transition
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Set X} (hS : MeasurableSet S) {w f : ℕ → X → ℝ} {g : X → ℝ}
    {C Mlim : ℝ} {M : ℕ → ℝ} (hw : ∀ j, AEStronglyMeasurable (w j) μ)
    (hwC : ∀ j, ∀ᵐ x ∂μ, |w j x| ≤ C)
    (hwM : ∀ j, ∀ᵐ x ∂μ, |w j x| ≤ M j) (hM : Tendsto M atTop (𝓝 Mlim))
    (hw0 : ∀ᵐ x ∂μ.restrict Sᶜ, Tendsto (fun j => w j x) atTop (𝓝 0))
    (hf : ∀ j, Integrable (f j) μ) (hg : Integrable g μ)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hfg : Tendsto (fun j => ∫ x, |f j x - g x| ∂μ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (∫ x, w j x * f j x ∂μ) ≤ Mlim * (∫ x in S, g x ∂μ) + ε := by
  have hnorm_le (j : ℕ) (u : X → ℝ) :
      ∀ᵐ x ∂μ, ‖w j x * u x‖ ≤ C * |u x| :=
    (hwC j).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hI (j : ℕ) (u : X → ℝ) (hu : Integrable u μ) :
      Integrable (fun x => w j x * u x) μ :=
    (hu.abs.const_mul C).mono' ((hw j).mul hu.aestronglyMeasurable) (hnorm_le j u)
  have hout : Tendsto (fun j => ∫ x in Sᶜ, w j x * g x ∂μ) atTop (𝓝 0) := by
    simpa only [zero_mul, integral_zero] using
      tendsto_integral_of_dominated_convergence (μ := μ.restrict Sᶜ)
        (F := fun j x => w j x * g x) (f := fun x => (0 : ℝ) * g x) (fun x => C * |g x|)
        (fun j => ((hw j).mul hg.aestronglyMeasurable).mono_ac (Measure.restrict_le_self.absolutelyContinuous))
        (hg.abs.const_mul C).integrableOn (fun j => ae_restrict_le (hnorm_le j g))
        (hw0.mono fun x hx => hx.mul (tendsto_const_nhds (x := g x)))
  have hin (j : ℕ) : (∫ x in S, w j x * g x ∂μ) ≤ M j * (∫ x in S, g x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hI j g hg).integrableOn (hg.const_mul (M j)).integrableOn
    apply ae_restrict_le
    filter_upwards [hg0, hwM j] with x hx hwx
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hwx) hx
  have hdiff (j : ℕ) :
      (∫ x, w j x * (f j x - g x) ∂μ) ≤ C * (∫ x, |f j x - g x| ∂μ) := by
    rw [← integral_const_mul]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (((hf j).sub hg).abs.const_mul C) (hnorm_le j (f j - g))
  have hsplit (j : ℕ) :
      (∫ x, w j x * f j x ∂μ) =
        (∫ x, w j x * (f j x - g x) ∂μ) +
          ((∫ x in S, w j x * g x ∂μ) + ∫ x in Sᶜ, w j x * g x ∂μ) := by
    rw [integral_add_compl hS (hI j g hg),
      ← integral_add (f := fun x => w j x * (f j x - g x))
        (hI j (f j - g) ((hf j).sub hg)) (hI j g hg)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  let mass := ∫ x in S, g x ∂μ
  have hsum : Tendsto (fun j => C * (∫ x, |f j x - g x| ∂μ) +
      (M j * mass + ∫ x in Sᶜ, w j x * g x ∂μ)) atTop (𝓝 (Mlim * mass)) := by
    simpa only [mul_zero, add_zero, zero_add] using
      ((tendsto_const_nhds (x := C)).mul hfg).add
        ((hM.mul (tendsto_const_nhds (x := mass))).add hout)
  filter_upwards [hsum.eventually_lt_const (lt_add_of_pos_right _ hε)] with j hj
  rw [hsplit]
  exact (add_le_add (hdiff j) (add_le_add_left (hin j) _)).trans hj.le

theorem eventually_integral_weighted_density_le_transition_of_tail
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D S : Set X} (hD : MeasurableSet D) (hS : MeasurableSet S) (hSD : S ⊆ D)
    {w f : ℕ → X → ℝ} {g : X → ℝ} {C Mlim : ℝ} {M : ℕ → ℝ}
    (hw : ∀ j, AEStronglyMeasurable (w j) (μ.restrict D))
    (hwC : ∀ j, ∀ᵐ x ∂μ.restrict D, |w j x| ≤ C)
    (hwM : ∀ j, ∀ᵐ x ∂μ.restrict D, |w j x| ≤ M j) (hM : Tendsto M atTop (𝓝 Mlim))
    (hw0 : ∀ᵐ x ∂(μ.restrict D).restrict Sᶜ, Tendsto (fun j => w j x) atTop (𝓝 0))
    (hf : ∀ j, IntegrableOn (f j) D μ) (hg : IntegrableOn g D μ)
    (hg0 : ∀ᵐ x ∂μ.restrict D, 0 ≤ g x)
    (hfg : Tendsto (fun j => ∫ x in D, |f j x - g x| ∂μ) atTop (𝓝 0))
    (hprod : ∀ j, Integrable (fun x => w j x * f j x) μ)
    (htail : Tendsto (fun j => ∫ x in Dᶜ, w j x * f j x ∂μ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, (∫ x, w j x * f j x ∂μ) ≤ Mlim * (∫ x in S, g x ∂μ) + ε := by
  have hnear := eventually_integral_weighted_density_le_transition
    hS hw hwC hwM hM hw0 hf hg hg0 hfg (half_pos hε)
  have hfar := htail.eventually_lt_const (half_pos hε)
  simp only [Measure.restrict_restrict_of_subset hSD] at hnear
  filter_upwards [hnear, hfar] with j hj hj'
  rw [← integral_add_compl hD (hprod j)]
  linarith

end SobolevSharp

open Filter Function Metric Set
open scoped Topology

namespace SobolevSharp

theorem eventually_uniform_abs_sub_rpow_of_tendsto
    {q : ℝ} (hq : 0 < q) {qj : ℕ → ℝ} (h : Tendsto qj atTop (𝓝 q))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ r ∈ Icc (0 : ℝ) 1, |r ^ qj j - r ^ q| < ε := by
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (q / 2) (2 * q)
  let f (z : ℝ × ℝ) := z.1 ^ z.2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hf : ContinuousOn f K := by
    intro z hz
    exact (Real.continuousAt_rpow z (Or.inr ((half_pos hq).trans_le hz.2.1))).continuousWithinAt
  obtain ⟨δ, hδ, hbound⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf) ε hε
  have hqI : ∀ᶠ j in atTop, qj j ∈ Icc (q / 2) (2 * q) :=
    h.eventually (Icc_mem_nhds (by linarith) (by linarith))
  have hnear := Metric.tendsto_nhds.mp h δ hδ
  filter_upwards [hqI, hnear] with j hj hj' r hr
  have hx : (r, qj j) ∈ K := ⟨hr, hj⟩
  have hy : (r, q) ∈ K := ⟨hr, by constructor <;> linarith⟩
  have hdist : dist (r, qj j) (r, q) < δ := by simpa only [dist_prod_same_left] using hj'
  simpa only [f, Real.dist_eq] using hbound (r, qj j) hx (r, q) hy hdist

end SobolevSharp
open Filter Function MeasureTheory Metric Set

namespace SobolevSharp

open scoped NNReal Topology

theorem tendsto_normalized_cutoff_tail {m : ℕ} {χ : TestSpace m → ℝ}
    (hχ : Continuous χ) {c R B D : ℝ} (hR : 0 < R)
    (hout : ∀ x : TestSpace m, R < ‖x‖ → χ x = c) (hB : ∀ x, |χ x - c| ≤ B)
    (hD : 2 * R ≤ D) (hD₁ : 1 ≤ D)
    {p s₀ : ℝ} (hp : 0 < p) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    {s q : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hslim : Tendsto s atTop (𝓝 1)) (hpq : ∀ j, p ≤ q j)
    {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, AEMeasurable (u j) volume)
    (hqI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hqM : ∀ j, (∫ x, |u j x| ^ q j) ≤ 1) :
    (∀ j, IntegrableOn (fun x => (∫ h, orderedDisplacementKernel χ p (s j) (x, h)) *
      |u j x| ^ p) (closedBall (0 : TestSpace m) D)ᶜ) ∧
      Tendsto (fun j => ∫ x in (closedBall (0 : TestSpace m) D)ᶜ,
        ((1 - s j) * ∫ h, orderedDisplacementKernel χ p (s j) (x, h)) * |u j x| ^ p)
        atTop (𝓝 0) := by
  let T := (closedBall (0 : TestSpace m) D)ᶜ
  let μ : Measure (TestSpace m) := volume.restrict T
  let d := (m : ℝ) + 1 + s₀ * p
  let K := (volume : Measure (TestSpace m)).real (closedBall 0 R) *
    B ^ p * 2 ^ ((m : ℝ) + 1 + p)
  let W (x : TestSpace m) := K * (if D < ‖x‖ then 1 / ‖x‖ ^ d else 0)
  let w (j : ℕ) (x : TestSpace m) := ∫ h, orderedDisplacementKernel χ p (s j) (x, h)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hd : 0 ≤ d := by
    dsimp [d]
    exact add_nonneg (by positivity) (mul_nonneg hs₀.1.le hp.le)
  have hWI : Integrable W μ :=
    ((integrable_cutoff_tail_weight (m := m) hp hs₀ hD₁).const_mul K).integrableOn
  have hW0 : ∀ᵐ x ∂μ, 0 ≤ W x := Eventually.of_forall fun x => by
    dsimp [W]
    split <;> positivity
  have hWB : ∀ᵐ x ∂μ, W x ≤ K := Eventually.of_forall fun x => by
    by_cases hx : D < ‖x‖
    · rw [show W x = K * (1 / ‖x‖ ^ d) by simp only [W, if_pos hx]]
      simpa only [one_div_one, mul_one] using mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le zero_lt_one (Real.one_le_rpow (hD₁.trans hx.le) hd)) hK0
    · simpa only [W, if_neg hx, mul_zero] using hK0
  have hw (j : ℕ) : Measurable (w j) :=
    (measurable_orderedDisplacementKernel hχ p (s j)).stronglyMeasurable.integral_prod_right'.measurable
  have hwW (j : ℕ) : ∀ᵐ x ∂μ, |w j x| ≤ W x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (TestSpace m)))
      (s := T) isClosed_closedBall.measurableSet.compl] with x hx
    have hDx : D < ‖x‖ := lt_of_not_ge
      (by simpa only [T, mem_compl_iff, mem_closedBall, dist_zero_right] using hx)
    rw [abs_of_nonneg (integral_nonneg fun h => orderedDisplacementKernel_nonneg χ p (s j) (x, h))]
    simpa only [W, if_pos hDx, mul_one_div, w, K, d] using
      ordered_cutoff_integral_tail_bound_uniform hχ hR hout hB hp hs₀.1 (hss₀ j)
        (hs j).2.le x (hD.trans hDx.le) (hD₁.trans hDx.le)
  have hqMr (j : ℕ) : (∫ x, |u j x| ^ q j ∂μ) ≤ 1 :=
    (setIntegral_le_integral (hqI j) (Eventually.of_forall fun x =>
      Real.rpow_nonneg (abs_nonneg _) _)).trans (hqM j)
  have ha : Tendsto (fun j => 1 - s j) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hslim
  obtain ⟨hI, hlim⟩ := tendsto_weighted_power_tail_of_tendsto_zero hp.le hpq hK0
    (fun j => (hu j).mono_ac Measure.restrict_le_self.absolutelyContinuous)
    (fun j => (hqI j).integrableOn) hqMr hWI hW0 hWB
    (fun j => (hw j).aemeasurable) hwW ha
  refine ⟨hI, ?_⟩
  have heq (j : ℕ) :
      (∫ x, ((1 - s j) * w j x) * |u j x| ^ p ∂μ) =
        (1 - s j) * ∫ x, w j x * |u j x| ^ p ∂μ := by
    simp only [mul_assoc, integral_const_mul]
  change Tendsto (fun j => ∫ x, ((1 - s j) * w j x) * |u j x| ^ p ∂μ) atTop (𝓝 0)
  simpa only [heq] using hlim

theorem eventually_normalized_cutoff_error_le_transition
    {m : ℕ} {χ : TestSpace m → ℝ} {L : ℝ≥0} (hLip : LipschitzWith L χ)
    {c R B B₁ D : ℝ} (hR : 0 < R)
    (hout : ∀ x : TestSpace m, R < ‖x‖ → χ x = c)
    (hB : ∀ x, |χ x| ≤ B) (hB₁ : ∀ x, |χ x - c| ≤ B₁)
    (hD : 2 * R ≤ D) (hD₁ : 1 ≤ D)
    {S : Set (TestSpace m)} (hS : MeasurableSet S) (hSD : S ⊆ closedBall 0 D)
    (hflat : ∀ x ∉ S, ∃ δ > 0, ∀ h : TestSpace m, ‖h‖ ≤ δ → χ (x + h) = χ x)
    {p s₀ : ℝ} (hp : 0 < p) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    {s q : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hslim : Tendsto s atTop (𝓝 1)) (hpq : ∀ j, p ≤ q j)
    {u : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    (hu : ∀ j, AEMeasurable (u j) volume)
    (hqI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hqM : ∀ j, (∫ x, |u j x| ^ q j) ≤ 1)
    (huI : ∀ j, IntegrableOn (fun x => |u j x| ^ p) (closedBall 0 D))
    (hvI : IntegrableOn (fun x => |v x| ^ p) (closedBall 0 D))
    (hlocal : Tendsto (fun j => ∫ x in closedBall 0 D,
      |(|u j x| ^ p - |v x| ^ p)|) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (1 - s j) * (∫ x, |u j x| ^ p * (∫ h, orderedDisplacementKernel χ p (s j) (x, h))) ≤
        ((directionSurface m).real univ * ((L : ℝ) ^ p / p)) *
          (∫ x in S, |v x| ^ p) + ε := by
  let A := closedBall (0 : TestSpace m) D
  let μ : Measure (TestSpace m) := volume
  let C := (directionSurface m).real univ * ((L : ℝ) ^ p / p + (2 * B) ^ p / (s₀ * p))
  let M (j : ℕ) := (directionSurface m).real univ *
    ((L : ℝ) ^ p / p + (1 - s j) * ((2 * B) ^ p / (s₀ * p)))
  let w (j : ℕ) (x : TestSpace m) :=
    (1 - s j) * ∫ h, orderedDisplacementKernel χ p (s j) (x, h)
  let f (j : ℕ) (x : TestSpace m) := |u j x| ^ p
  let g (x : TestSpace m) := |v x| ^ p
  have hA : MeasurableSet A := isClosed_closedBall.measurableSet
  have hw (j : ℕ) : Measurable (w j) := by
    have hm := measurable_orderedDisplacementKernel hLip.continuous p (s j)
    exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable
  have hw_nonneg (j : ℕ) (x : TestSpace m) : 0 ≤ w j x :=
    mul_nonneg (sub_nonneg.mpr (hs j).2.le)
      (integral_nonneg fun h => orderedDisplacementKernel_nonneg χ p (s j) (x, h))
  have hwC (j : ℕ) (x : TestSpace m) : |w j x| ≤ C := by
    rw [abs_of_nonneg (hw_nonneg j x)]
    exact normalized_ordered_cutoff_integral_le hLip hB hp (hs j) hs₀.1 (hss₀ j) x
  have hwM (j : ℕ) (x : TestSpace m) : |w j x| ≤ M j := by
    rw [abs_of_nonneg (hw_nonneg j x)]
    exact normalized_ordered_cutoff_integral_le_with_remainder hLip hB hp (hs j) hs₀.1 (hss₀ j) x
  have hM : Tendsto M atTop (𝓝 ((directionSurface m).real univ * ((L : ℝ) ^ p / p))) := by
    have hzero : Tendsto (fun j => 1 - s j) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hslim
    simpa only [M, zero_mul, add_zero] using
      (tendsto_const_nhds (x := (directionSurface m).real univ)).mul
        ((tendsto_const_nhds (x := (L : ℝ) ^ p / p)).add
          (hzero.mul (tendsto_const_nhds (x := (2 * B) ^ p / (s₀ * p)))))
  have hw0 : ∀ᵐ x ∂(μ.restrict A).restrict Sᶜ, Tendsto (fun j => w j x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := μ.restrict A) hS.compl] with x hx
    obtain ⟨δ, hδ, hδflat⟩ := hflat x hx
    exact tendsto_normalized_cutoff_integral_of_locally_constant hLip.continuous hB
      x hδ hp hδflat hs hslim
  obtain ⟨hfarI, hfar⟩ := tendsto_normalized_cutoff_tail hLip.continuous hR hout hB₁
    hD hD₁ hp hs₀ hs hss₀ hslim hpq hu hqI hqM
  have hnearI (j : ℕ) : IntegrableOn (fun x => w j x * f j x) A μ := by
    have hbase : Integrable (fun x => C * f j x) (μ.restrict A) := (huI j).const_mul C
    refine hbase.mono' ((hw j).aestronglyMeasurable.mul (huI j).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul_of_nonneg_right (hwC j x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hprod (j : ℕ) : Integrable (fun x => w j x * f j x) μ := by
    have hfar' : IntegrableOn (fun x => w j x * f j x) Aᶜ μ := by
      simpa only [w, f, mul_assoc, A, μ, IntegrableOn] using (hfarI j).const_mul (1 - s j)
    simpa only [union_compl_self, integrableOn_univ] using (hnearI j).union hfar'
  have hestimate := eventually_integral_weighted_density_le_transition_of_tail
    hA hS hSD (fun j => (hw j).aestronglyMeasurable)
    (fun j => Eventually.of_forall (hwC j)) (fun j => Eventually.of_forall (hwM j)) hM hw0 huI hvI
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hlocal hprod hfar hε
  filter_upwards [hestimate] with j hj
  have heq : (1 - s j) *
      (∫ x, |u j x| ^ p * (∫ h, orderedDisplacementKernel χ p (s j) (x, h))) =
        ∫ x, w j x * f j x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [w, f]; ring)
  rw [heq]
  exact hj

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace SobolevSharp

theorem tendsto_integral_varying_power_of_probability_tendsto
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ atTop (𝓝 ν)) {w : X → ℝ} (hw : Continuous w)
    (hwI : ∀ x, w x ∈ Icc (0 : ℝ) 1)
    {q : ℝ} (hq : 0 < q) {qj : ℕ → ℝ} (hqj : ∀ j, 0 < qj j)
    (hqjlim : Tendsto qj atTop (𝓝 q)) :
    Tendsto (fun j => ∫ x, w x ^ qj j ∂(μ j : Measure X)) atTop
      (𝓝 (∫ x, w x ^ q ∂(ν : Measure X))) := by
  let F (a : ℝ) (ha : 0 ≤ a) : X →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => w x ^ a, (Real.continuous_rpow_const ha).comp hw⟩
  have hfixed : Tendsto (fun j => ∫ x, w x ^ q ∂(μ j : Measure X)) atTop
      (𝓝 (∫ x, w x ^ q ∂(ν : Measure X))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) (F q hq.le)
  have hdiff : Tendsto (fun j => ∫ x, (w x ^ qj j - w x ^ q) ∂(μ j : Measure X))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_uniform_abs_sub_rpow_of_tendsto hq hqjlim (half_pos hε)]
      with j hj
    have hbound :
        ‖∫ x, (w x ^ qj j - w x ^ q) ∂(μ j : Measure X)‖ ≤ ε / 2 := by
      refine (norm_integral_le_of_norm_le (integrable_const (ε / 2)) ?_).trans_eq ?_
      · exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact (hj (w x) (hwI x)).le
      · simp only [integral_const, probReal_univ, one_smul]
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    exact hbound.trans_lt (half_lt_self hε)
  have heq (j : ℕ) :
      (∫ x, w x ^ qj j ∂(μ j : Measure X)) =
        (∫ x, (w x ^ qj j - w x ^ q) ∂(μ j : Measure X)) +
          ∫ x, w x ^ q ∂(μ j : Measure X) := by
    have hI : Integrable (fun x => w x ^ qj j) (μ j : Measure X) :=
      (F (qj j) (hqj j).le).integrable _
    have hJ : Integrable (fun x => w x ^ q) (μ j : Measure X) := (F q hq.le).integrable _
    rw [integral_sub hI hJ, sub_add_cancel]
  simp_rw [heq]
  simpa only [zero_add] using hdiff.add hfixed

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem continuous_const_extension_onePoint
    {X : Type*} [TopologicalSpace X] {w : X → ℝ} (hw : Continuous w)
    {c : ℝ} {K : Set X} (hK : IsCompact K) (hK' : IsClosed K)
    (hout : ∀ x ∉ K, w x = c) : Continuous (fun z : OnePoint X => z.elim c w) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_, hw⟩
  have hmem : ∀ᶠ x in coclosedCompact X, x ∈ Kᶜ := hK.compl_mem_coclosedCompact_of_isClosed hK'
  have hflat : ∀ᶠ x in coclosedCompact X, w x = c := hmem.mono fun x hx => hout x hx
  exact tendsto_const_nhds.congr' (hflat.mono fun _ hx => hx.symm)

theorem criticalMassProbability_integral_eq {m : ℕ} (g : TestSpace m → ℝ)
    (hg : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hunit : (∫ x, g x) = 1)
    {w : OnePoint (TestSpace m) → ℝ} (hw : Measurable w) :
    (∫ z, w z ∂(criticalMassProbability g hg hg0 hunit : Measure (OnePoint (TestSpace m)))) =
      ∫ x, g x * w (x : OnePoint (TestSpace m)) := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let ρ : Measure (TestSpace m) := volume.withDensity fun x => ENNReal.ofReal (g x)
  change (∫ z, w z ∂Measure.map i ρ) = _
  rw [integral_map OnePoint.continuous_coe.measurable.aemeasurable hw.aestronglyMeasurable]
  rw [show ρ = volume.withDensity (fun x => ENNReal.ofReal (g x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul₀
      (hg.aemeasurable.ennreal_ofReal) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (hg0 x), smul_eq_mul])

theorem tendsto_critical_cutoff_mass {m : ℕ} {u : ℕ → TestSpace m → ℝ}
    {qj : ℕ → ℝ} {q : ℝ} (hq : 0 < q) (hqj : ∀ j, 0 < qj j)
    (hqjlim : Tendsto qj atTop (𝓝 q))
    (hI : ∀ j, Integrable (fun x => |u j x| ^ qj j))
    (hunit : ∀ j, (∫ x, |u j x| ^ qj j) = 1)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ qj j)
      (hI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)) atTop (𝓝 ν))
    {w : OnePoint (TestSpace m) → ℝ} (hw : Continuous w)
    (hwI : ∀ z, w z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun j => ∫ x : TestSpace m, |w (x : OnePoint (TestSpace m)) * u j x| ^ qj j)
      atTop (𝓝 (∫ z, w z ^ q ∂(ν : Measure (OnePoint (TestSpace m))))) := by
  have h := tendsto_integral_varying_power_of_probability_tendsto hν hw hwI hq hqj hqjlim
  have heq (j : ℕ) :
      (∫ z, w z ^ qj j ∂(criticalMassProbability (fun x => |u j x| ^ qj j)
        (hI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j) :
          Measure (OnePoint (TestSpace m)))) =
        ∫ x : TestSpace m, |w (x : OnePoint (TestSpace m)) * u j x| ^ qj j := by
    rw [criticalMassProbability_integral_eq (hw := hw.measurable.pow measurable_const)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [abs_mul, abs_of_nonneg (hwI (x : OnePoint (TestSpace m))).1,
      Real.mul_rpow (hwI (x : OnePoint (TestSpace m))).1 (abs_nonneg _), mul_comm]
  simpa only [heq] using h

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped Topology

namespace SobolevSharp

theorem tendsto_integral_power_cutoff_to_measure {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {w : ℕ → X → ℝ} (hw : ∀ j, AEMeasurable (w j) μ)
    (hwI : ∀ j, ∀ᵐ x ∂μ, w j x ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => w j x) atTop (𝓝 (S.indicator (fun _ => 1) x)))
    {q : ℝ} (hq : 0 < q) :
    Tendsto (fun j => ∫ x, w j x ^ q ∂μ) atTop (𝓝 (μ.real S)) := by
  have hl (x : X) : (S.indicator (fun _ => (1 : ℝ)) x) ^ q = S.indicator (fun _ => 1) x := by
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, Real.zero_rpow hq.ne']
  have hpow : ∀ᵐ x ∂μ, Tendsto (fun j => w j x ^ q) atTop (𝓝 (S.indicator (fun _ => 1) x)) :=
    hlim.mono fun x hx => by simpa only [hl] using hx.rpow_const (Or.inr hq.le)
  have hbound (j : ℕ) : ∀ᵐ x ∂μ, ‖w j x ^ q‖ ≤ (1 : ℝ) :=
    (hwI j).mono fun x hx => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1 _), ← Real.one_rpow q]
      exact Real.rpow_le_rpow hx.1 hx.2 hq.le
  have hmass : (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ) = μ.real S := integral_indicator_one hS
  rw [← hmass]
  exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun j => ((hw j).pow aemeasurable_const).aestronglyMeasurable)
    (integrable_const _) hbound hpow

theorem one_lt_sum_split_mass_rpow {a r : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hr : r < 1) :
    1 < a ^ r + (1 - a) ^ r := by
  have h₁ : a < a ^ r := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ha.1 ha.2 hr
  have h₂ : 1 - a < (1 - a) ^ r := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt
      (sub_pos.mpr ha.2) (sub_lt_self _ ha.1) hr
  linarith

end SobolevSharp

open Filter Function MeasureTheory Metric Set
open scoped NNReal ContDiff Topology

namespace SobolevSharp

theorem exists_quantitative_smooth_power_partition {m : ℕ} {p : ℝ} (hp : 0 < p) :
    ∃ Lχ Lψ : ℝ≥0, ∀ (o : TestSpace m) (r : ℝ), 0 < r →
      ∃ χ ψ : TestSpace m → ℝ,
        ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ψ ∧
        HasCompactSupport χ ∧ HasCompactSupport (ψ - 1) ∧
        LipschitzWith (Lχ * ‖r⁻¹‖₊) χ ∧ LipschitzWith (Lψ * ‖r⁻¹‖₊) ψ ∧
        (∀ x, 0 ≤ χ x ∧ 0 ≤ ψ x ∧ χ x ^ p + ψ x ^ p = 1) ∧
        (∀ x ∈ closedBall o r, χ x = 1 ∧ ψ x = 0) ∧
        (∀ x ∉ ball o (2 * r), χ x = 0 ∧ ψ x = 1) := by
  obtain ⟨χ₀, ψ₀, hχ₀, hψ₀, hχc, hψc, hpart, hinner, houter⟩ :=
    exists_smooth_power_partition_on_annulus hp (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 2) (0 : TestSpace m)
  obtain ⟨Lχ, hLχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ₀ (by simp)
  obtain ⟨Lψ, hLψ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψc
    (hψ₀.sub contDiff_const) (by simp)
  have hLψ' : LipschitzWith Lψ ψ₀ := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa only [Real.dist_eq, Pi.sub_apply, Pi.one_apply, sub_sub_sub_cancel_right] using
      hLψ.dist_le_mul x y
  refine ⟨Lχ, Lψ, fun o r hr => ?_⟩
  let T (x : TestSpace m) := r⁻¹ • (x - o)
  let χ := χ₀ ∘ T
  let ψ := ψ₀ ∘ T
  have hT : ContDiff ℝ ∞ T := by
    have htrans : ContDiff ℝ ∞ (fun x : TestSpace m => x - o) := contDiff_id.sub contDiff_const
    exact ContDiff.const_smul (r⁻¹ : ℝ) htrans
  have hTL : LipschitzWith ‖r⁻¹‖₊ T := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm]
    change ‖r⁻¹ • (x - o) - r⁻¹ • (y - o)‖ ≤ ‖r⁻¹‖ * dist x y
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, dist_eq_norm]
  have hnorm (x : TestSpace m) : ‖T x‖ = ‖x - o‖ / r := by
    change ‖r⁻¹ • (x - o)‖ = ‖x - o‖ / r
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), div_eq_mul_inv, mul_comm]
  have hnear (x : TestSpace m) (hx : x ∈ closedBall o r) : χ x = 1 ∧ ψ x = 0 := by
    have hdist : ‖x - o‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    apply hinner
    rw [mem_closedBall, dist_zero_right, hnorm, div_le_iff₀ hr, one_mul]
    exact hdist
  have hfar (x : TestSpace m) (hx : x ∉ ball o (2 * r)) : χ x = 0 ∧ ψ x = 1 := by
    have hdist : 2 * r ≤ ‖x - o‖ :=
      by simpa only [mem_ball, dist_eq_norm, not_lt] using hx
    apply houter
    rw [mem_ball, dist_zero_right, hnorm, not_lt, le_div_iff₀ hr]
    exact hdist
  have hχc' : HasCompactSupport χ := exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall o (2 * r), isCompact_closedBall _ _, fun x hx =>
      (hfar x (fun h => hx (ball_subset_closedBall h))).1⟩
  have hψc' : HasCompactSupport (ψ - 1) := exists_compact_iff_hasCompactSupport.mp
    ⟨closedBall o (2 * r), isCompact_closedBall _ _, fun x hx => by
      simp only [Pi.sub_apply, Pi.one_apply, (hfar x (fun h => hx (ball_subset_closedBall h))).2, sub_self]⟩
  exact ⟨χ, ψ, hχ₀.comp hT, hψ₀.comp hT, hχc', hψc', hLχ.comp hTL, hLψ'.comp hTL,
    fun x => hpart (T x), hnear, hfar⟩

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace SobolevSharp

theorem integral_abs_rpow_le_holder {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {v : X → ℝ} (hv : AEMeasurable v μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hI : Integrable (fun x => |v x| ^ q) μ) :
    (∫ x, |v x| ^ p ∂μ) ≤
      (∫ x, |v x| ^ q ∂μ) ^ (p / q) * (μ.real univ) ^ (1 - p / q) := by
  let a := q / p
  let b := (1 - p / q)⁻¹
  let f (x : X) := |v x| ^ p
  have ha : 1 < a := (lt_div_iff₀ hp).mpr (by simpa only [one_mul] using hpq)
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha' : 1 / a = p / q := by dsimp [a]; rw [one_div_div]
  have hb' : 1 / b = 1 - p / q := by simp only [b, one_div, inv_inv]
  have hab : a.HolderConjugate b := Real.holderConjugate_iff.mpr
    ⟨ha, by rw [← one_div a, ← one_div b, ha', hb']; ring⟩
  have hf0 : ∀ᵐ x ∂μ, 0 ≤ f x :=
    Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hfp (x : X) : f x ^ a = |v x| ^ q := by
    change (|v x| ^ p) ^ a = _
    rw [← Real.rpow_mul (abs_nonneg _), show p * a = q by dsimp [a]; field_simp]
  have hfm : AEStronglyMeasurable f μ :=
    ((continuous_abs.measurable.comp_aemeasurable hv).pow aemeasurable_const).aestronglyMeasurable
  have hfa : MemLp f (ENNReal.ofReal a) μ := by
    apply (integrable_norm_rpow_iff hfm (by simp [ha0])
      ENNReal.ofReal_ne_top).mp
    refine hI.congr (hf0.mono fun x hx => ?_)
    simp only [ENNReal.toReal_ofReal (zero_le_one.trans ha.le), Real.norm_of_nonneg hx, hfp]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hab hf0
    (Eventually.of_forall fun _ => zero_le_one) hfa
    (memLp_const (μ := μ) (p := ENNReal.ofReal b) (1 : ℝ))
  simpa only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, ha', hb', hfp, f] using h

theorem annulus_power_integral_le_critical {m : ℕ} {v : TestSpace m → ℝ}
    (hv : AEMeasurable v volume) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hcrit : (↑(m + 1) : ℝ) * (1 - p / q) = p)
    (hI : Integrable (fun x => |v x| ^ q)) (o : TestSpace m) {r : ℝ} (hr : 0 < r) :
    (∫ x in closedBall o (2 * r) \ ball o r, |v x| ^ p) ≤
      r ^ p * (((volume : Measure (TestSpace m)).real (closedBall 0 2)) ^ (1 - p / q) *
        (∫ x in closedBall o (2 * r) \ ball o r, |v x| ^ q) ^ (p / q)) := by
  let μ : Measure (TestSpace m) := volume
  let A := closedBall o (2 * r) \ ball o r
  let V := μ.real (closedBall 0 2)
  let e := 1 - p / q
  have hAvec : A ⊆ closedBall o (2 * r) := sdiff_subset
  have hBallFinite : μ (closedBall o (2 * r)) ≠ ⊤ := (isCompact_closedBall _ _).measure_ne_top
  have : IsFiniteMeasure (μ.restrict A) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top hBallFinite (measure_mono hAvec))
  have he : 0 ≤ e := sub_nonneg.mpr (div_le_one_of_le₀ hpq.le (hp.trans hpq).le)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hVol : μ.real (closedBall o (2 * r)) = r ^ (m + 1) * V := by
    change (μ (closedBall o (2 * r))).toReal = _
    rw [mul_comm (2 : ℝ), μ.addHaar_closedBall_mul_of_pos o hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    simp only [TestSpace, finrank_euclideanSpace, Fintype.card_fin, V, measureReal_def]
  have hVolPow : (μ.real A) ^ e ≤ r ^ p * V ^ e := by
    calc
      _ ≤ (μ.real (closedBall o (2 * r))) ^ e :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg (measureReal_mono hAvec hBallFinite) he
      _ = _ := by
        rw [hVol, Real.mul_rpow (pow_nonneg hr.le _) hV, ← Real.rpow_natCast,
          ← Real.rpow_mul hr.le, show (↑(m + 1) : ℝ) * e = p from hcrit]
  have h := integral_abs_rpow_le_holder
    (μ := μ.restrict A) (hv.mono_ac Measure.restrict_le_self.absolutelyContinuous)
    hp hpq (hI.integrableOn : IntegrableOn _ A μ)
  have hμA : (μ.restrict A).real univ = μ.real A := by simp [measureReal_def]
  rw [hμA] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hVolPow (by positivity)).trans_eq ?_)
  ring

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace SobolevSharp

theorem tendsto_setIntegral_of_eventually_not_mem {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℝ} (hg : Integrable g μ) {A : ℕ → Set X}
    (hA : ∀ j, MeasurableSet (A j))
    (havoid : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ A j) :
    Tendsto (fun j => ∫ x in A j, g x ∂μ) atTop (𝓝 0) := by
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => (A j).indicator g x) atTop (𝓝 0) :=
    havoid.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun j hj => by
      simp only [indicator_of_notMem hj])
  have hb (j : ℕ) : ∀ᵐ x ∂μ, ‖(A j).indicator g x‖ ≤ ‖g x‖ :=
    Eventually.of_forall fun x => by
      by_cases hx : x ∈ A j
      · simp only [indicator_of_mem hx, le_refl]
      · simp only [indicator_of_notMem hx, norm_zero, norm_nonneg]
  simpa only [integral_indicator (hA _), integral_zero] using
    tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
      (fun j => hg.aestronglyMeasurable.indicator (hA j)) hg.norm hb hlim

theorem tendsto_setIntegral_transition_annulus {m : ℕ} {g : TestSpace m → ℝ}
    (hg : Integrable g) (o : TestSpace m) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hlim : Tendsto r atTop (𝓝 0) ∨ Tendsto r atTop atTop) :
    Tendsto (fun j => ∫ x in closedBall o (2 * r j) \ ball o (r j), g x) atTop (𝓝 0) := by
  refine tendsto_setIntegral_of_eventually_not_mem hg
    (fun j => isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet)
    (Eventually.of_forall fun x => ?_)
  rcases hlim with hsmall | hlarge
  · by_cases hx : x = o
    · subst x
      exact Eventually.of_forall fun j hj => hj.2 (mem_ball_self (hr j))
    · have hdist : 0 < dist x o := dist_pos.mpr hx
      have hlt : ∀ᶠ j in atTop, r j < dist x o / 2 := hsmall.eventually_lt_const (half_pos hdist)
      filter_upwards [hlt] with j hj hmem
      have hm := mem_closedBall.mp hmem.1
      linarith
  · filter_upwards [(tendsto_atTop.1 hlarge) (dist x o + 1)] with j hj hmem
    exact hmem.2 (mem_ball.mpr (by linarith))

end SobolevSharp
open Filter Function Set
open scoped Topology

namespace SobolevSharp

theorem split_mass_eq_zero_of_near_minimal_localization
    {a r p S : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hr : r < 1) (hS : 0 < S)
    {a₁ a₂ rj best energy error : ℕ → ℝ}
    (ha₁ : Tendsto a₁ atTop (𝓝 a)) (ha₂ : Tendsto a₂ atTop (𝓝 (1 - a)))
    (hrj : Tendsto rj atTop (𝓝 r)) (hbest : Tendsto best atTop (𝓝 S))
    (henergy : Tendsto energy atTop (𝓝 S)) (herror : Tendsto error atTop (𝓝 0))
    (hlocal : ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ j in atTop,
      best j * (a₁ j ^ rj j + a₂ j ^ rj j) ≤
        (1 - θ) ^ (1 - p) * energy j + θ ^ (1 - p) * (error j + ε)) :
    a = 0 := by
  by_contra hne
  have ha0 : 0 < a := ha.1.lt_of_ne (Ne.symm hne)
  have hb0 : 0 < 1 - a := sub_pos.mpr ha.2
  let θ (n : ℕ) := 1 / ((n : ℝ) + 2)
  have hθ (n : ℕ) : θ n ∈ Ioo (0 : ℝ) 1 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hden : 0 < (n : ℝ) + 2 := by positivity
    exact ⟨one_div_pos.mpr hden, (div_lt_iff₀ hden).mpr (by linarith)⟩
  have hθlim : Tendsto θ atTop (𝓝 0) := by
    simpa only [θ, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      ((tendsto_add_atTop_iff_nat 1).2
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  let A (t : ℝ) := (1 - t) ^ (1 - p)
  let B (t : ℝ) := t ^ (1 - p)
  let M := S * (a ^ r + (1 - a) ^ r)
  have hM : Tendsto (fun j => best j * (a₁ j ^ rj j + a₂ j ^ rj j)) atTop (𝓝 M) :=
    hbest.mul ((ha₁.rpow hrj (Or.inl ha0.ne')).add (ha₂.rpow hrj (Or.inl hb0.ne')))
  have hlim (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
      M ≤ A t * S + B t * ε := by
    apply le_of_tendsto_of_tendsto hM _ (hlocal t ht ε hε)
    simpa only [zero_add] using ((tendsto_const_nhds (x := A t)).mul henergy).add
      ((tendsto_const_nhds (x := B t)).mul (herror.add (tendsto_const_nhds (x := ε))))
  have hlim' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : M ≤ A t * S := by
    have hεlim : Tendsto (fun n => A t * S + B t * θ n) atTop (𝓝 (A t * S)) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := A t * S)).add ((tendsto_const_nhds (x := B t)).mul hθlim)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hεlim fun n => hlim t ht (θ n) (hθ n).1
  have hAlim : Tendsto (fun n => A (θ n) * S) atTop (𝓝 S) := by
    have hbase := (tendsto_const_nhds (x := (1 : ℝ))).sub hθlim
    simpa only [A, sub_zero, Real.one_rpow, one_mul] using
      (hbase.rpow_const (Or.inl (by norm_num))).mul (tendsto_const_nhds (x := S))
  have hle : M ≤ S :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hAlim fun n => hlim' (θ n) (hθ n)
  have hcontra := mul_lt_mul_of_pos_left (one_lt_sum_split_mass_rpow ⟨ha0, ha.2⟩ hr) hS
  exact not_lt_of_ge hle (by simpa only [M, mul_one] using hcontra)

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace SobolevSharp

theorem tendsto_critical_annulus_cutoff_error_bound {m : ℕ} {v : TestSpace m → ℝ}
    (hv : AEMeasurable v volume) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hcrit : (↑(m + 1) : ℝ) * (1 - p / q) = p)
    (hI : Integrable (fun x => |v x| ^ q)) (o : TestSpace m) (L : ℝ≥0)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hlim : Tendsto r atTop (𝓝 0) ∨ Tendsto r atTop atTop) :
    Tendsto (fun j => ((directionSurface m).real univ * ((↑(L * ‖(r j)⁻¹‖₊) : ℝ) ^ p / p)) *
      (∫ x in closedBall o (2 * r j) \ ball o (r j), |v x| ^ p)) atTop (𝓝 0) := by
  let A (j : ℕ) := closedBall o (2 * r j) \ ball o (r j)
  let G (j : ℕ) := ∫ x in A j, |v x| ^ q
  let V := (volume : Measure (TestSpace m)).real (closedBall 0 2)
  let C := (directionSurface m).real univ * ((L : ℝ) ^ p / p) * V ^ (1 - p / q)
  have hG : Tendsto G atTop (𝓝 0) := tendsto_setIntegral_transition_annulus hI o hr hlim
  have hq : 0 < q := hp.trans hpq
  have hGpow := hG.rpow_const (Or.inr (div_nonneg hp.le hq.le))
  rw [Real.zero_rpow (div_pos hp hq).ne'] at hGpow
  have hmajor : Tendsto (fun j => C * G j ^ (p / q)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hGpow
  refine squeeze_zero (fun j => mul_nonneg (by positivity)
    (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _)) (fun j => ?_) hmajor
  refine (mul_le_mul_of_nonneg_left
    (annulus_power_integral_le_critical hv hp hpq hcrit hI o (hr j)) (by positivity)).trans_eq ?_
  have hrinv := inv_nonneg.mpr (hr j).le
  have hcancel : ((L : ℝ) * (r j)⁻¹) ^ p * (r j) ^ p = (L : ℝ) ^ p := by
    rw [← Real.mul_rpow (mul_nonneg L.coe_nonneg hrinv) (hr j).le,
      mul_assoc, inv_mul_cancel₀ (hr j).ne', mul_one]
  simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hrinv, G, C, V, A]
  calc
    _ = ((directionSurface m).real univ / p * V ^ (1 - p / q) *
        (∫ x in A j, |v x| ^ q) ^ (p / q)) *
          (((L : ℝ) * (r j)⁻¹) ^ p * (r j) ^ p) := by dsimp only [A]; ring
    _ = _ := by rw [hcancel]; dsimp only [A]; ring

theorem locally_constant_off_transition_annulus {m : ℕ} {χ ψ : TestSpace m → ℝ}
    {o : TestSpace m} {r : ℝ}
    (hinner : ∀ x ∈ closedBall o r, χ x = 1 ∧ ψ x = 0)
    (houter : ∀ x ∉ ball o (2 * r), χ x = 0 ∧ ψ x = 1)
    (x : TestSpace m) (hx : x ∉ closedBall o (2 * r) \ ball o r) :
    ∃ δ > 0, ∀ h : TestSpace m, ‖h‖ ≤ δ → χ (x + h) = χ x ∧ ψ (x + h) = ψ x := by
  have hstep (h : TestSpace m) : dist (x + h) x = ‖h‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  by_cases hx' : x ∈ ball o r
  · have hdist := mem_ball.mp hx'
    refine ⟨r - dist x o, sub_pos.mpr hdist, fun h hh => ?_⟩
    have hinside : x + h ∈ closedBall o r := by
      apply mem_closedBall.mpr
      have htri := dist_triangle (x + h) x o
      rw [hstep] at htri
      linarith
    rw [(hinner (x + h) hinside).1, (hinner (x + h) hinside).2,
      (hinner x (ball_subset_closedBall hx')).1, (hinner x (ball_subset_closedBall hx')).2]
    exact ⟨rfl, rfl⟩
  · have hdist : 2 * r < dist x o := lt_of_not_ge (fun h => hx ⟨mem_closedBall.mpr h, hx'⟩)
    refine ⟨dist x o - 2 * r, sub_pos.mpr hdist, fun h hh => ?_⟩
    have houtside : x + h ∉ ball o (2 * r) := by
      intro hm
      have hmem := mem_ball.mp hm
      have htri := dist_triangle x (x + h) o
      rw [dist_comm x (x + h), hstep] at htri
      linarith
    have houtx : x ∉ ball o (2 * r) := fun h => (not_lt_of_ge hdist.le) (mem_ball.mp h)
    rw [(houter (x + h) houtside).1, (houter (x + h) houtside).2, (houter x houtx).1, (houter x houtx).2]
    exact ⟨rfl, rfl⟩

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace SobolevSharp

theorem power_partition_mem_unit_interval {a b p : ℝ} (hp : 0 < p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a ^ p + b ^ p = 1) :
    a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 := by
  have hbound {x y : ℝ} (hy : 0 ≤ y) (hxy : x ^ p + y ^ p = 1) : x ≤ 1 := by
    by_contra! h
    have hpow := Real.rpow_lt_rpow zero_le_one h hp
    rw [Real.one_rpow] at hpow
    linarith [Real.rpow_nonneg hy p]
  exact ⟨⟨ha, hbound hb hs⟩, ⟨hb, hbound ha (by rw [add_comm]; exact hs)⟩⟩

theorem eventually_shrinking_power_cutoffs_eq_indicators {m : ℕ}
    (o : TestSpace m) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hlim : Tendsto r atTop (𝓝 0)) {χ ψ : ℕ → TestSpace m → ℝ}
    (hinner : ∀ j x, x ∈ closedBall o (r j) → χ j x = 1 ∧ ψ j x = 0)
    (houter : ∀ j x, x ∉ ball o (2 * r j) → χ j x = 0 ∧ ψ j x = 1)
    (z : OnePoint (TestSpace m)) :
    ∀ᶠ j in atTop,
      z.elim 0 (χ j) = ({(o : OnePoint (TestSpace m))} : Set _).indicator 1 z ∧
      z.elim 1 (ψ j) = ({(o : OnePoint (TestSpace m))}ᶜ : Set _).indicator 1 z := by
  induction z using OnePoint.rec with
  | infty => exact Eventually.of_forall fun j => by simp
  | coe x =>
    by_cases h : x = o
    · subst x
      refine Eventually.of_forall fun j => ?_
      have hnear := hinner j o (mem_closedBall_self (hr j).le)
      simp [hnear.1, hnear.2]
    · have hδ : 0 < dist x o / 2 := half_pos (dist_pos.mpr h)
      filter_upwards [hlim.eventually_lt_const hδ] with j hj
      have hfar := houter j x (fun hx => by
        have hdist := mem_ball.mp hx
        linarith)
      simp [hfar.1, hfar.2, h]

theorem eventually_expanding_power_cutoffs_eq_indicators {m : ℕ}
    (o : TestSpace m) {r : ℕ → ℝ} (hlim : Tendsto r atTop atTop)
    {χ ψ : ℕ → TestSpace m → ℝ}
    (hinner : ∀ j x, x ∈ closedBall o (r j) → χ j x = 1 ∧ ψ j x = 0)
    (z : OnePoint (TestSpace m)) :
    ∀ᶠ j in atTop,
      z.elim 0 (χ j) = ({(OnePoint.infty : OnePoint (TestSpace m))}ᶜ : Set _).indicator 1 z ∧
      z.elim 1 (ψ j) = ({(OnePoint.infty : OnePoint (TestSpace m))} : Set _).indicator 1 z := by
  induction z using OnePoint.rec with
  | infty => exact Eventually.of_forall fun j => by simp
  | coe x =>
    filter_upwards [(tendsto_atTop.1 hlim) (dist x o)] with j hj
    have hnear := hinner j x (mem_closedBall.mpr hj)
    simp [hnear.1, hnear.2]

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace SobolevSharp

theorem local_power_density_convergence_of_tendsto_localBallLp {m : ℕ} (p : ℝ≥0)
    (hp : 0 < p) [Fact (1 ≤ (p : ℝ≥0∞))] (R : ℝ)
    {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, Continuous (u j)) {v : TestSpace m → ℝ}
    {F : Lp ℝ (p : ℝ≥0∞) (localBallMeasure m R)}
    (hv : ⇑F =ᵐ[localBallMeasure m R] fun x => v x)
    (hLp : Tendsto (fun j => localBallLp p R (hu j)) atTop (𝓝 F))
    (hae : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x))) :
    (∀ j, IntegrableOn (fun x => |u j x| ^ (p : ℝ)) (closedBall 0 R)) ∧
      IntegrableOn (fun x => |v x| ^ (p : ℝ)) (closedBall 0 R) ∧
      Tendsto (fun j => ∫ x in closedBall 0 R,
        |(|u j x| ^ (p : ℝ) - |v x| ^ (p : ℝ))|) atTop (𝓝 0) := by
  let K := closedBall (0 : TestSpace m) R
  let μ := localBallMeasure m R
  let U (j : ℕ) := localBallLp p R (hu j)
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  have hU (j : ℕ) : ⇑(U j) =ᵐ[μ] fun (x : K) => u j x := coeFn_localBallLp p R (hu j)
  have haeK : ∀ᵐ x : K ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x)) :=
    (ae_restrict_iff_subtype hK).mp (ae_restrict_le hae)
  have hIp (W : Lp ℝ (p : ℝ≥0∞) μ) :
      Integrable (fun x => |W x| ^ (p : ℝ)) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.coe_toReal] using
      (Lp.memLp W).integrable_norm_rpow (by exact_mod_cast hp.ne') ENNReal.coe_ne_top
  refine ⟨fun j => ?_, ?_, ?_⟩
  · apply (integrableOn_iff_comap_subtypeVal hK).mpr
    exact (hIp (U j)).congr ((hU j).mono fun _ hx => congrArg (fun z : ℝ => |z| ^ (p : ℝ)) hx)
  · apply (integrableOn_iff_comap_subtypeVal hK).mpr
    exact (hIp F).congr (hv.mono fun _ hx => congrArg (fun z : ℝ => |z| ^ (p : ℝ)) hx)
  · have hlim := tendsto_integral_abs_rpow_sub_of_tendsto_Lp p hp hU hv hLp haeK
    have heq (j : ℕ) :
        (∫ x : K, |(|u j x| ^ (p : ℝ) - |v x| ^ (p : ℝ))| ∂μ) =
          ∫ x in K, |(|u j x| ^ (p : ℝ) - |v x| ^ (p : ℝ))| :=
      integral_subtype_comap (μ := (volume : Measure (TestSpace m))) hK
        (fun x : TestSpace m => |(|u j x| ^ (p : ℝ) - |v x| ^ (p : ℝ))|)
    exact hlim.congr' (Eventually.of_forall heq)

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped NNReal ContDiff Topology

namespace SobolevSharp

theorem eventually_normalized_power_partition_error_le_annulus
    {m : ℕ} {χ ψ : TestSpace m → ℝ} {Lχ Lψ : ℝ≥0}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχc : HasCompactSupport χ) (hψc : HasCompactSupport (ψ - 1))
    (hLχ : LipschitzWith Lχ χ) (hLψ : LipschitzWith Lψ ψ)
    {o : TestSpace m} {r : ℝ} (hr : 0 < r)
    {p s₀ : ℝ} (hp : 1 < p) (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    (hpart : ∀ x, 0 ≤ χ x ∧ 0 ≤ ψ x ∧ χ x ^ p + ψ x ^ p = 1)
    (hinner : ∀ x ∈ closedBall o r, χ x = 1 ∧ ψ x = 0)
    (houter : ∀ x ∉ ball o (2 * r), χ x = 0 ∧ ψ x = 1)
    {s q : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hslim : Tendsto s atTop (𝓝 1)) (hpq : ∀ j, p ≤ q j)
    {u : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    (hu : ∀ j, Continuous (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (hqI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hqM : ∀ j, (∫ x, |u j x| ^ q j) ≤ 1)
    (huI : ∀ (D j : ℕ), IntegrableOn (fun x => |u j x| ^ p) (closedBall 0 D))
    (hvI : ∀ D : ℕ, IntegrableOn (fun x => |v x| ^ p) (closedBall 0 D))
    (hlocal : ∀ D : ℕ, Tendsto (fun j => ∫ x in closedBall 0 D,
      |(|u j x| ^ p - |v x| ^ p)|) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop,
      (1 - s j) * (∫ x, |u j x| ^ p *
        ((∫ h, orderedDisplacementKernel χ p (s j) (x, h)) +
          ∫ h, orderedDisplacementKernel ψ p (s j) (x, h))) ≤
        ((directionSurface m).real univ * ((Lχ : ℝ) ^ p / p) +
          (directionSurface m).real univ * ((Lψ : ℝ) ^ p / p)) *
          (∫ x in closedBall o (2 * r) \ ball o r, |v x| ^ p) + ε := by
  let R := ‖o‖ + 2 * r
  have hR : 0 < R := by dsimp [R]; positivity
  let S := closedBall o (2 * r) \ ball o r
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  obtain ⟨D : ℕ, hD⟩ := exists_nat_ge (max (2 * R) 1)
  have hD₂ : 2 * R ≤ (D : ℝ) := (le_max_left _ _).trans hD
  have hD₁ : 1 ≤ (D : ℝ) := (le_max_right _ _).trans hD
  have hnorm (x : TestSpace m) : ‖x‖ ≤ ‖x - o‖ + ‖o‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - o) o
  have hSD : S ⊆ closedBall 0 D := by
    intro x hx
    have hx' : ‖x - o‖ ≤ 2 * r := by simpa only [mem_closedBall, dist_eq_norm] using hx.1
    rw [mem_closedBall, dist_zero_right]
    dsimp [R] at hD₂
    linarith [hnorm x, norm_nonneg o]
  have hfar (x : TestSpace m) (hx : R < ‖x‖) : χ x = 0 ∧ ψ x = 1 := by
    apply houter
    intro hm
    have hm' : ‖x - o‖ < 2 * r := by simpa only [mem_ball, dist_eq_norm] using hm
    dsimp [R] at hx
    linarith [hnorm x]
  have hunit (x : TestSpace m) : χ x ∈ Icc (0 : ℝ) 1 ∧ ψ x ∈ Icc (0 : ℝ) 1 :=
    power_partition_mem_unit_interval (zero_lt_one.trans hp) (hpart x).1
      (hpart x).2.1 (hpart x).2.2
  have hχB (x : TestSpace m) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hunit x).1.1]
    exact (hunit x).1.2
  have hψB (x : TestSpace m) : |ψ x| ≤ 1 := by
    rw [abs_of_nonneg (hunit x).2.1]
    exact (hunit x).2.2
  have hψB₁ (x : TestSpace m) : |ψ x - 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hunit x).2.1], by linarith [(hunit x).2.2]⟩
  have hflat := locally_constant_off_transition_annulus hinner houter
  have hχflat (x : TestSpace m) (hx : x ∉ S) :
      ∃ δ > 0, ∀ h : TestSpace m, ‖h‖ ≤ δ → χ (x + h) = χ x := by
    obtain ⟨δ, hδ, hδflat⟩ := hflat x hx
    exact ⟨δ, hδ, fun h hh => (hδflat h hh).1⟩
  have hψflat (x : TestSpace m) (hx : x ∉ S) :
      ∃ δ > 0, ∀ h : TestSpace m, ‖h‖ ≤ δ → ψ (x + h) = ψ x := by
    obtain ⟨δ, hδ, hδflat⟩ := hflat x hx
    exact ⟨δ, hδ, fun h hh => (hδflat h hh).2⟩
  have hχerr := eventually_normalized_cutoff_error_le_transition hLχ hR
    (fun x hx => (hfar x hx).1) hχB (fun x => by simpa only [sub_zero] using hχB x)
    hD₂ hD₁ hS hSD hχflat (zero_lt_one.trans hp) hs₀ hs hss₀ hslim hpq
    (fun j => (hu j).aemeasurable) hqI hqM (huI D) (hvI D) (hlocal D) (half_pos hε)
  have hψerr := eventually_normalized_cutoff_error_le_transition hLψ hR
    (fun x hx => (hfar x hx).2) hψB hψB₁ hD₂ hD₁ hS hSD hψflat
    (zero_lt_one.trans hp) hs₀ hs hss₀ hslim hpq (fun j => (hu j).aemeasurable)
    hqI hqM (huI D) (hvI D) (hlocal D) (half_pos hε)
  filter_upwards [hχerr, hψerr] with j hjχ hjψ
  have hχI : Integrable (fun x => |u j x| ^ p * ∫ h, orderedDisplacementKernel χ p (s j) (x, h)) := by
    have hχc₀ : HasCompactSupport (χ - fun _ => (0 : ℝ)) := by
      change HasCompactSupport (χ - (0 : TestSpace m → ℝ))
      simpa only [sub_zero] using hχc
    simpa only [cutoffErrorDensity, integral_const_mul] using
      (integrable_cutoffErrorDensity (hu j) (huc j) hχ hχc₀ hp (hs j)).integral_prod_left
  have hψI : Integrable (fun x => |u j x| ^ p * ∫ h, orderedDisplacementKernel ψ p (s j) (x, h)) := by
    simpa only [cutoffErrorDensity, integral_const_mul] using
      (integrable_cutoffErrorDensity (hu j) (huc j) hψ hψc hp (hs j)).integral_prod_left
  have heq : (∫ x, |u j x| ^ p *
        ((∫ h, orderedDisplacementKernel χ p (s j) (x, h)) +
          ∫ h, orderedDisplacementKernel ψ p (s j) (x, h))) =
      (∫ x, |u j x| ^ p * ∫ h, orderedDisplacementKernel χ p (s j) (x, h)) +
        ∫ x, |u j x| ^ p * ∫ h, orderedDisplacementKernel ψ p (s j) (x, h) := by
    simp_rw [mul_add]
    exact integral_add hχI hψI
  rw [heq, mul_add, add_mul]
  linarith

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

noncomputable def normalizedDisplacementEnergy {m : ℕ} (p s : ℝ) (u : TestSpace m → ℝ) : ℝ :=
  (1 - s) * ∫ h, displacementKernel u p s h

noncomputable def cutoffDisplacementError {m : ℕ} (p s : ℝ)
    (u χ ψ : TestSpace m → ℝ) : ℝ :=
  (1 - s) * ∫ x, |u x| ^ p *
    ((∫ h, orderedDisplacementKernel χ p s (x, h)) + ∫ h, orderedDisplacementKernel ψ p s (x, h))

theorem best_mul_cutoff_masses_le_localized_energy {m : ℕ} {u χ ψ : TestSpace m → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχc : HasCompactSupport χ) (hψc : HasCompactSupport (ψ - 1))
    {p s q best θ : ℝ} (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hpart : ∀ x, 0 ≤ χ x ∧ 0 ≤ ψ x ∧ χ x ^ p + ψ x ^ p = 1)
    (hbest : ∀ f : TestSpace m → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      best * (∫ x, |f x| ^ q) ^ (p / q) ≤ normalizedDisplacementEnergy p s f) :
    best * ((∫ x, |χ x * u x| ^ q) ^ (p / q) + (∫ x, |ψ x * u x| ^ q) ^ (p / q)) ≤
      (1 - θ) ^ (1 - p) * normalizedDisplacementEnergy p s u +
        θ ^ (1 - p) * cutoffDisplacementError p s u χ ψ := by
  have hχbest := hbest (χ * u) (hχ.mul hu) huc.mul_left
  have hψbest := hbest (ψ * u) (hψ.mul hu) huc.mul_left
  rw [mul_add]
  refine (add_le_add hχbest hψbest).trans ?_
  simpa only [normalizedDisplacementEnergy, cutoffDisplacementError, mul_add] using
    normalized_displacement_energy_localization hu huc hχ hψ hχc hψc hp hs hθ hpart

end SobolevSharp
open Filter Function Set
open scoped Topology

namespace SobolevSharp

theorem split_mass_eq_zero_of_iterated_localization
    {a r p S : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (hS : 0 < S)
    {mass₁ mass₂ : ℕ → ℕ → ℝ} {limit₁ limit₂ error : ℕ → ℝ}
    {rj best energy : ℕ → ℝ}
    (hm₁ : ∀ k, Tendsto (mass₁ k) atTop (𝓝 (limit₁ k)))
    (hm₂ : ∀ k, Tendsto (mass₂ k) atTop (𝓝 (limit₂ k)))
    (ha₁ : Tendsto limit₁ atTop (𝓝 a)) (ha₂ : Tendsto limit₂ atTop (𝓝 (1 - a)))
    (hrj : Tendsto rj atTop (𝓝 r)) (hbest : Tendsto best atTop (𝓝 S))
    (henergy : Tendsto energy atTop (𝓝 S)) (herror : Tendsto error atTop (𝓝 0))
    (hlocal : ∀ k θ, θ ∈ Ioo (0 : ℝ) 1 → ∀ ε > 0, ∀ᶠ j in atTop,
      best j * (mass₁ k j ^ rj j + mass₂ k j ^ rj j) ≤
        (1 - θ) ^ (1 - p) * energy j + θ ^ (1 - p) * (error k + ε)) :
    a = 0 := by
  have hfixed (k : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
      S * (limit₁ k ^ r + limit₂ k ^ r) ≤
        (1 - θ) ^ (1 - p) * S + θ ^ (1 - p) * (error k + ε) := by
    have hmass₁ := (hm₁ k).rpow hrj (Or.inr hr.1)
    have hmass₂ := (hm₂ k).rpow hrj (Or.inr hr.1)
    have hright : Tendsto (fun j => (1 - θ) ^ (1 - p) * energy j +
        θ ^ (1 - p) * (error k + ε)) atTop
        (𝓝 ((1 - θ) ^ (1 - p) * S + θ ^ (1 - p) * (error k + ε))) :=
      ((tendsto_const_nhds (x := (1 - θ) ^ (1 - p))).mul henergy).add tendsto_const_nhds
    exact le_of_tendsto_of_tendsto (hbest.mul (hmass₁.add hmass₂)) hright
      (hlocal k θ hθ ε hε)
  exact split_mass_eq_zero_of_near_minimal_localization ha hr.2 hS ha₁ ha₂
    (tendsto_const_nhds (x := r)) (tendsto_const_nhds (x := S)) (tendsto_const_nhds (x := S))
    herror (fun θ hθ ε hε => Eventually.of_forall fun k => hfixed k θ hθ ε hε)

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem critical_probability_mass_eq_zero_or_one_of_cutoffs
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (hv : AEMeasurable v volume)
    {p Q s₀ : ℝ} (hp : 1 < p) (hpQ : p < Q)
    (hcrit : (↑(m + 1) : ℝ) * (1 - p / Q) = p)
    (hvQ : Integrable (fun x => |v x| ^ Q))
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {s q best : ℕ → ℝ}
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hslim : Tendsto s atTop (𝓝 1)) (hpq : ∀ j, p ≤ q j) (hqlim : Tendsto q atTop (𝓝 Q))
    (hqI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hunit : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (huI : ∀ (D j : ℕ), IntegrableOn (fun x => |u j x| ^ p) (closedBall 0 D))
    (hvI : ∀ D : ℕ, IntegrableOn (fun x => |v x| ^ p) (closedBall 0 D))
    (hlocal : ∀ D : ℕ, Tendsto (fun j => ∫ x in closedBall 0 D,
      |(|u j x| ^ p - |v x| ^ p)|) atTop (𝓝 0))
    {S : ℝ} (hS : 0 < S) (hbestlim : Tendsto best atTop (𝓝 S))
    (henergy : Tendsto (fun j => normalizedDisplacementEnergy p (s j) (u j)) atTop (𝓝 S))
    (hbest : ∀ j (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      best j * (∫ x, |f x| ^ q j) ^ (p / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (hqI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)) atTop (𝓝 ν))
    (o : TestSpace m) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hrlim : Tendsto r atTop (𝓝 0) ∨ Tendsto r atTop atTop)
    {T : Set (OnePoint (TestSpace m))} (hT : MeasurableSet T)
    {χ ψ : ℕ → TestSpace m → ℝ} {Lχ Lψ : ℝ≥0}
    (hχ : ∀ k, ContDiff ℝ ∞ (χ k)) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (hχc : ∀ k, HasCompactSupport (χ k)) (hψc : ∀ k, HasCompactSupport (ψ k - 1))
    (hLχ : ∀ k, LipschitzWith (Lχ * ‖(r k)⁻¹‖₊) (χ k))
    (hLψ : ∀ k, LipschitzWith (Lψ * ‖(r k)⁻¹‖₊) (ψ k))
    (hpart : ∀ k x, 0 ≤ χ k x ∧ 0 ≤ ψ k x ∧ χ k x ^ p + ψ k x ^ p = 1)
    (hinner : ∀ k x, x ∈ closedBall o (r k) → χ k x = 1 ∧ ψ k x = 0)
    (houter : ∀ k x, x ∉ ball o (2 * r k) → χ k x = 0 ∧ ψ k x = 1)
    (hind : ∀ z : OnePoint (TestSpace m), ∀ᶠ k in atTop,
      z.elim 0 (χ k) = T.indicator 1 z ∧ z.elim 1 (ψ k) = Tᶜ.indicator 1 z) :
    (ν : Measure (OnePoint (TestSpace m))).real T = 0 ∨
      (ν : Measure (OnePoint (TestSpace m))).real T = 1 := by
  let μ : Measure (OnePoint (TestSpace m)) := ν
  let wχ (k : ℕ) (z : OnePoint (TestSpace m)) := z.elim 0 (χ k)
  let wψ (k : ℕ) (z : OnePoint (TestSpace m)) := z.elim 1 (ψ k)
  let Mχ (k j : ℕ) := ∫ x : TestSpace m, |χ k x * u j x| ^ q j
  let Mψ (k j : ℕ) := ∫ x : TestSpace m, |ψ k x * u j x| ^ q j
  let aχ (k : ℕ) := ∫ z, wχ k z ^ Q ∂μ
  let aψ (k : ℕ) := ∫ z, wψ k z ^ Q ∂μ
  let K (L : ℝ≥0) (k : ℕ) := (directionSurface m).real univ * ((↑(L * ‖(r k)⁻¹‖₊) : ℝ) ^ p / p)
  let annulus (k : ℕ) := closedBall o (2 * r k) \ ball o (r k)
  let err (k : ℕ) := (K Lχ k + K Lψ k) * ∫ x in annulus k, |v x| ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := hp0.trans hpQ
  have hq (j : ℕ) : 0 < q j := hp0.trans_le (hpq j)
  have hwχ (k : ℕ) : Continuous (wχ k) :=
    continuous_const_extension_onePoint (hχ k).continuous (isCompact_closedBall o (2 * r k))
      isClosed_closedBall (fun x hx => (houter k x (fun hx' => hx (ball_subset_closedBall hx'))).1)
  have hwψ (k : ℕ) : Continuous (wψ k) :=
    continuous_const_extension_onePoint (hψ k).continuous (isCompact_closedBall o (2 * r k))
      isClosed_closedBall (fun x hx => (houter k x (fun hx' => hx (ball_subset_closedBall hx'))).2)
  have hw (k : ℕ) (z : OnePoint (TestSpace m)) :
      wχ k z ∈ Icc (0 : ℝ) 1 ∧ wψ k z ∈ Icc (0 : ℝ) 1 := by
    induction z using OnePoint.rec with
    | infty => simp [wχ, wψ]
    | coe x =>
      exact power_partition_mem_unit_interval hp0 (hpart k x).1
        (hpart k x).2.1 (hpart k x).2.2
  have hmχ (k : ℕ) : Tendsto (Mχ k) atTop (𝓝 (aχ k)) :=
    tendsto_critical_cutoff_mass hQ hq hqlim hqI hunit hν (hwχ k) (fun z => (hw k z).1)
  have hmψ (k : ℕ) : Tendsto (Mψ k) atTop (𝓝 (aψ k)) :=
    tendsto_critical_cutoff_mass hQ hq hqlim hqI hunit hν (hwψ k) (fun z => (hw k z).2)
  have haχ : Tendsto aχ atTop (𝓝 (μ.real T)) :=
    tendsto_integral_power_cutoff_to_measure hT (fun k => (hwχ k).aemeasurable)
      (fun k => Eventually.of_forall fun z => (hw k z).1)
      (Eventually.of_forall fun z => tendsto_const_nhds.congr' ((hind z).mono fun _ hz => hz.1.symm)) hQ
  have haψ : Tendsto aψ atTop (𝓝 (1 - μ.real T)) := by
    rw [← show μ.real Tᶜ = 1 - μ.real T by rw [measureReal_compl hT, probReal_univ]]
    exact tendsto_integral_power_cutoff_to_measure hT.compl (fun k => (hwψ k).aemeasurable)
      (fun k => Eventually.of_forall fun z => (hw k z).2)
      (Eventually.of_forall fun z => tendsto_const_nhds.congr' ((hind z).mono fun _ hz => hz.2.symm)) hQ
  have hqratio : Tendsto (fun j => p / q j) atTop (𝓝 (p / Q)) :=
    tendsto_const_nhds.div hqlim hQ.ne'
  have herr : Tendsto err atTop (𝓝 0) := by
    have h₁ := tendsto_critical_annulus_cutoff_error_bound hv hp0 hpQ hcrit hvQ o Lχ hr hrlim
    have h₂ := tendsto_critical_annulus_cutoff_error_bound hv hp0 hpQ hcrit hvQ o Lψ hr hrlim
    simpa only [err, K, annulus, add_mul, add_zero] using h₁.add h₂
  have hlocalize (k : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, best j * (Mχ k j ^ (p / q j) + Mψ k j ^ (p / q j)) ≤
        (1 - θ) ^ (1 - p) * normalizedDisplacementEnergy p (s j) (u j) +
          θ ^ (1 - p) * (err k + ε) := by
    have hb := eventually_normalized_power_partition_error_le_annulus (hχ k) (hψ k)
      (hχc k) (hψc k) (hLχ k) (hLψ k) (hr k) hp hs₀ (hpart k) (hinner k) (houter k)
      hs hss₀ hslim hpq (fun j => (hu j).continuous) huc hqI (fun j => (hunit j).le) huI hvI hlocal hε
    filter_upwards [hb] with j hj
    refine (best_mul_cutoff_masses_le_localized_energy (hu j) (huc j) (hχ k) (hψ k)
      (hχc k) (hψc k) hp (hs j) hθ (hpart k) (hbest j)).trans ?_
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hθ.1.le _))
  by_cases hone : μ.real T = 1
  · exact Or.inr hone
  · have hle : μ.real T ≤ 1 := (measureReal_mono (subset_univ T)).trans_eq probReal_univ
    have hlt : μ.real T < 1 := hle.lt_of_ne hone
    have hratio : p / Q ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hp0 hQ, (div_lt_one hQ).mpr hpQ⟩
    exact Or.inl (split_mass_eq_zero_of_iterated_localization ⟨ENNReal.toReal_nonneg, hlt⟩
      hratio hS hmχ hmψ haχ haψ hqratio hbestlim henergy herr hlocalize)

end SobolevSharp

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SobolevSharp

theorem measure_eq_of_local_defect_supported_on_atoms
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ρ : Measure X} [IsFiniteMeasure ρ] (hρ : ρ ≤ μ)
    (hμ : ∀ x, μ {x} = 0)
    {U : ℕ → Set X} (hcover : (⋃ j, U j) = univ)
    (ν : ℕ → Measure X) (hν : ∀ j, IsFiniteMeasure (ν j))
    (hdefect : ∀ j, (μ - ρ) (U j ∩ {x | ν j {x} = 0}) = 0) :
    μ = ρ := by
  have : NullSingletonClass μ := ⟨hμ⟩
  have hU (j : ℕ) : (μ - ρ) (U j) = 0 := by
    let T := {x : X | 0 < ν j {x}}
    have : IsFiniteMeasure (ν j) := hν j
    have hT : μ T = 0 := (countable_positive_singleton_mass (ν j)).measure_zero μ
    have hT' : (μ - ρ) T = 0 := by
      exact nonpos_iff_eq_zero.mp ((Measure.sub_le (μ := μ) (ν := ρ) T).trans_eq hT)
    have hsub : U j ⊆ (U j ∩ {x | ν j {x} = 0}) ∪ T := by
      intro x hx
      by_cases hz : ν j {x} = 0
      · exact Or.inl ⟨hx, hz⟩
      · exact Or.inr (pos_iff_ne_zero.mpr hz)
    apply nonpos_iff_eq_zero.mp
    calc
      _ ≤ (μ - ρ) ((U j ∩ {x | ν j {x} = 0}) ∪ T) := measure_mono hsub
      _ ≤ (μ - ρ) (U j ∩ {x | ν j {x} = 0}) + (μ - ρ) T := measure_union_le _ _
      _ = 0 := by rw [hdefect j, hT', add_zero]
  have hzero : (μ - ρ) univ = 0 := by
    rw [← hcover, measure_iUnion_null_iff]
    exact hU
  have heq : μ - ρ = 0 := Measure.measure_univ_eq_zero.mp hzero
  simpa only [heq, zero_add] using (Measure.sub_add_cancel_of_le hρ).symm

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

/-- Dyadic half-mass normalization and near-minimality exclude every
atom of the critical probability, at finite points and at infinity. -/
theorem critical_probability_atomless_of_near_minimal
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (hv : AEMeasurable v volume)
    {p Q s₀ : ℝ} (hp : 1 < p) (hpQ : p < Q)
    (hcrit : (↑(m + 1) : ℝ) * (1 - p / Q) = p)
    (hvQ : Integrable (fun x => |v x| ^ Q))
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {s q best : ℕ → ℝ}
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hslim : Tendsto s atTop (𝓝 1)) (hpq : ∀ j, p ≤ q j) (hqlim : Tendsto q atTop (𝓝 Q))
    (hqI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (hunit : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (huI : ∀ (D j : ℕ), IntegrableOn (fun x => |u j x| ^ p) (closedBall 0 D))
    (hvI : ∀ D : ℕ, IntegrableOn (fun x => |v x| ^ p) (closedBall 0 D))
    (hlocal : ∀ D : ℕ, Tendsto (fun j => ∫ x in closedBall 0 D,
      |(|u j x| ^ p - |v x| ^ p)|) atTop (𝓝 0))
    {S : ℝ} (hS : 0 < S) (hbestlim : Tendsto best atTop (𝓝 S))
    (henergy : Tendsto (fun j => normalizedDisplacementEnergy p (s j) (u j)) atTop (𝓝 S))
    (hbest : ∀ j (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      best j * (∫ x, |f x| ^ q j) ^ (p / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (hqI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)) atTop (𝓝 ν))
    (hhalf : ∀ z, (ν : Measure (OnePoint (TestSpace m))) {z} ≤ 1 / 2) :
    ∀ z, (ν : Measure (OnePoint (TestSpace m))) {z} = 0 := by
  let μ : Measure (OnePoint (TestSpace m)) := ν
  obtain ⟨Lχ, Lψ, hpair⟩ := exists_quantitative_smooth_power_partition (m := m) (zero_lt_one.trans hp)
  have hzeroone (o : TestSpace m) (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
      (hrlim : Tendsto r atTop (𝓝 0) ∨ Tendsto r atTop atTop)
      {T : Set (OnePoint (TestSpace m))} (hT : MeasurableSet T)
      (hind : ∀ χ ψ : ℕ → TestSpace m → ℝ,
        (∀ k x, x ∈ closedBall o (r k) → χ k x = 1 ∧ ψ k x = 0) →
        (∀ k x, x ∉ ball o (2 * r k) → χ k x = 0 ∧ ψ k x = 1) →
        ∀ z, ∀ᶠ k in atTop, z.elim 0 (χ k) = T.indicator 1 z ∧ z.elim 1 (ψ k) = Tᶜ.indicator 1 z) :
      μ.real T = 0 ∨ μ.real T = 1 := by
    choose χ ψ hχ hψ hχc hψc hLχ hLψ hpart hinner houter using fun k => hpair o (r k) (hr k)
    exact critical_probability_mass_eq_zero_or_one_of_cutoffs hu huc hv hp hpQ hcrit hvQ hs₀
      hs hss₀ hslim hpq hqlim hqI hunit huI hvI hlocal hS hbestlim henergy hbest hν o hr hrlim
      hT hχ hψ hχc hψc hLχ hLψ hpart hinner houter (hind χ ψ hinner houter)
  have hhalf' (z : OnePoint (TestSpace m)) : μ.real {z} ≤ (1 : ℝ) / 2 := by
    have h := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) (hhalf z)
    simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using h
  have hshr (o : TestSpace m) : μ.real {(o : OnePoint (TestSpace m))} = 0 := by
    let r (k : ℕ) := 1 / ((k : ℝ) + 1)
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    rcases hzeroone o r hr (Or.inl hlim) (measurableSet_singleton (o : OnePoint (TestSpace m)))
      (fun χ ψ hi ho z => eventually_shrinking_power_cutoffs_eq_indicators o hr hlim hi ho z) with h | h
    · exact h
    · linarith [hhalf' (o : OnePoint (TestSpace m))]
  have hinfty : μ.real ({OnePoint.infty} : Set (OnePoint (TestSpace m))) = 0 := by
    let r (k : ℕ) := (k : ℝ) + 1
    have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hlim : Tendsto r atTop atTop :=
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    let T : Set (OnePoint (TestSpace m)) := {OnePoint.infty}ᶜ
    have hTm : MeasurableSet T := (measurableSet_singleton _).compl
    have hcomp : μ.real T = 1 - μ.real ({OnePoint.infty} : Set (OnePoint (TestSpace m))) := by
      change μ.real ({OnePoint.infty}ᶜ : Set (OnePoint (TestSpace m))) = _
      rw [measureReal_compl (measurableSet_singleton _), probReal_univ]
    rcases hzeroone 0 r hr (Or.inr hlim) hTm (fun χ ψ hi _ z => by
      simpa only [T, compl_compl] using eventually_expanding_power_cutoffs_eq_indicators 0 hlim hi z) with h | h
    · linarith [hhalf' OnePoint.infty]
    · linarith
  intro z
  change μ {z} = 0
  apply (measureReal_eq_zero_iff (μ := μ) (s := {z})).mp
  induction z using OnePoint.rec with
  | infty => exact hinfty
  | coe x => exact hshr x

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem critical_density_integral_eq_one_of_local_defect
    {m : ℕ} {g : TestSpace m → ℝ} (hg : Integrable g) (hg0 : ∀ᵐ x, 0 ≤ g x)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hatoms : ∀ z, (ν : Measure (OnePoint (TestSpace m))) {z} = 0)
    (hdom : (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x)) ≤
      (ν : Measure (OnePoint (TestSpace m))).comap ((↑) : TestSpace m → OnePoint (TestSpace m)))
    {U : ℕ → Set (TestSpace m)} (hcover : (⋃ j, U j) = univ)
    (comparison : ℕ → Measure (TestSpace m)) (hfinite : ∀ j, IsFiniteMeasure (comparison j))
    (hdefect : ∀ j, ((ν : Measure (OnePoint (TestSpace m))).comap
      ((↑) : TestSpace m → OnePoint (TestSpace m)) -
        (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x)))
        (U j ∩ {x | comparison j {x} = 0}) = 0) :
    (∫ x, g x) = 1 := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let η : Measure (OnePoint (TestSpace m)) := ν
  let μ := η.comap i
  let ρ := (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x))
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hρuniv : ρ univ = ENNReal.ofReal (∫ x, g x) := by
    change (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (g x)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg hg0]
  have : IsFiniteMeasure ρ := ⟨by rw [hρuniv]; exact ENNReal.ofReal_lt_top⟩
  have hμ0 (x : TestSpace m) : μ {x} = 0 := by
    change η.comap i {x} = 0
    rw [hi.comap_apply, image_singleton]
    exact hatoms (i x)
  have heq : μ = ρ := measure_eq_of_local_defect_supported_on_atoms hdom hμ0 hcover
    comparison hfinite hdefect
  have htot : μ univ = 1 := by
    have hsplit := measure_add_measure_compl
      (μ := η) (OnePoint.isOpen_range_coe.measurableSet :
        MeasurableSet (range ((↑) : TestSpace m → OnePoint (TestSpace m))))
    rw [OnePoint.compl_range_coe, hatoms OnePoint.infty, add_zero, measure_univ] at hsplit
    change η.comap i univ = 1
    rw [hi.comap_apply, image_univ]
    exact hsplit
  have htot' : ρ univ = 1 := heq ▸ htot
  have h := congrArg ENNReal.toReal (hρuniv.symm.trans htot')
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hg0), ENNReal.toReal_one] using h

end SobolevSharp

open Filter Function MeasureTheory
open scoped ContDiff Convolution Topology

namespace SobolevSharp

theorem exists_ae_smooth_probabilitySmoothing {m : ℕ} {v : TestSpace m → ℝ}
    (hv : LocallyIntegrable v volume) :
    ∃ φ : ℕ → ContDiffBump (0 : TestSpace m),
      (∀ j, (φ j).rOut ≤ 1) ∧
      (∀ j, ContDiff ℝ ∞ (probabilitySmoothing (normedBumpMeasure (φ j)) v)) ∧
      (∀ᵐ x, Tendsto (fun j => probabilitySmoothing (normedBumpMeasure (φ j)) v x) atTop (𝓝 (v x))) := by
  let r (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let φ (j : ℕ) : ContDiffBump (0 : TestSpace m) :=
    { rIn := r j / 2
      rOut := r j
      rIn_pos := half_pos (hr j)
      rIn_lt_rOut := half_lt_self (hr j) }
  have hlim : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ j in atTop, (φ j).rOut ≤ (2 : ℝ) * (φ j).rIn :=
    Eventually.of_forall fun j => by
      change r j ≤ 2 * (r j / 2)
      linarith
  refine ⟨φ, fun j => ?_, fun j => contDiff_probabilitySmoothing_normedBumpMeasure (φ j) hv, ?_⟩
  · change 1 / ((j : ℝ) + 1) ≤ 1
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    exact (div_le_one (by positivity)).mpr (by linarith)
  · have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hlim hratio hv
    simpa only [convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ← probabilitySmoothing_normedBumpMeasure] using hae

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace SobolevSharp

theorem tendsto_integral_abs_rpow_diff_of_ae_contraction
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : ℕ → X → ℝ} {v : X → ℝ}
    {p : ℝ} (hp : 1 ≤ p) (hu : ∀ j, AEMeasurable (u j) μ) (hv : AEMeasurable v μ)
    (huI : ∀ j, Integrable (fun x => |u j x| ^ p) μ)
    (hvI : Integrable (fun x => |v x| ^ p) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hcontract : ∀ j, (∫ x, |u j x| ^ p ∂μ) ≤ ∫ x, |v x| ^ p ∂μ) :
    Tendsto (fun j => ∫ x, |u j x - v x| ^ p ∂μ) atTop (𝓝 0) := by
  let F (j : ℕ) (x : X) := |u j x| ^ p
  let G (x : X) := |v x| ^ p
  let A (j : ℕ) (x : X) := min (F j x) (G x)
  let D (j : ℕ) (x : X) := |u j x - v x| ^ p
  let B (j : ℕ) (x : X) := |F j x - G x|
  let C := (1 / 2 : ℝ) ^ (1 - p)
  let R (j : ℕ) (x : X) := max (D j x - C * B j x) 0
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hF (j : ℕ) (x : X) : 0 ≤ F j x := Real.rpow_nonneg (abs_nonneg _) _
  have hG (x : X) : 0 ≤ G x := Real.rpow_nonneg (abs_nonneg _) _
  have hD (j : ℕ) (x : X) : 0 ≤ D j x := Real.rpow_nonneg (abs_nonneg _) _
  have hdom (j : ℕ) (x : X) : D j x ≤ C * (F j x + G x) := by
    change |u j x - v x| ^ p ≤ C * (F j x + G x)
    rw [sub_eq_add_neg (u j x) (v x)]
    simpa only [F, G, C, abs_neg, (show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num), mul_add] using
      abs_add_rpow_le_weighted hp (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
        (u j x) (-v x)
  have hFm (j : ℕ) : AEMeasurable (F j) μ := (huI j).aemeasurable
  have hGm : AEMeasurable G μ := hvI.aemeasurable
  have hDm (j : ℕ) : AEMeasurable (D j) μ :=
    (continuous_abs.measurable.comp_aemeasurable ((hu j).sub hv)).pow aemeasurable_const
  have hBm (j : ℕ) : AEMeasurable (B j) μ := continuous_abs.measurable.comp_aemeasurable
    ((hFm j).sub hGm)
  have hAm (j : ℕ) : AEMeasurable (A j) μ := (hFm j).min hGm
  have hAle (j : ℕ) (x : X) : ‖A j x‖ ≤ G x :=
    (Real.norm_of_nonneg (le_min (hF j x) (hG x))).le.trans (min_le_right _ _)
  have hpow : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (G x)) :=
    hae.mono fun x hx => hx.abs.rpow_const (Or.inr (zero_le_one.trans hp))
  have hApoint : ∀ᵐ x ∂μ, Tendsto (fun j => A j x) atTop (𝓝 (G x)) :=
    hpow.mono fun x hx => by
      simpa only [A, min_self] using hx.min (tendsto_const_nhds (x := G x))
  have hAint := tendsto_integral_of_dominated_convergence G
    (fun j => (hAm j).aestronglyMeasurable) hvI
    (fun j => Eventually.of_forall (hAle j)) hApoint
  have hmass : Tendsto (fun j => ∫ x, F j x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hAint tendsto_const_nhds
      (fun j => ?_) hcontract
    exact integral_mono ((hvI.mono' (hAm j).aestronglyMeasurable
      (Eventually.of_forall (hAle j)))) (huI j) (fun _ => min_le_left _ _)
  have hBlim : Tendsto (fun j => ∫ x, B j x ∂μ) atTop (𝓝 0) :=
    tendsto_integral_abs_sub_of_tendsto_integral huI hvI
      (fun j => Eventually.of_forall (hF j)) (Eventually.of_forall hG) hpow hmass
  have hDlim : ∀ᵐ x ∂μ, Tendsto (fun j => D j x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hd := hx.sub (tendsto_const_nhds (x := v x))
    simpa only [D, sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans_le hp).ne'] using
      hd.abs.rpow_const (Or.inr (zero_le_one.trans hp))
  have hRlim : ∀ᵐ x ∂μ, Tendsto (fun j => R j x) atTop (𝓝 0) := by
    filter_upwards [hDlim, hpow] with x hd hx
    have hb : Tendsto (fun j => B j x) atTop (𝓝 0) := by
      simpa only [B, sub_self, abs_zero] using (hx.sub (tendsto_const_nhds (x := G x))).abs
    simpa only [R, mul_zero, sub_zero, max_self] using
      (hd.sub ((tendsto_const_nhds (x := C)).mul hb)).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hRbound (j : ℕ) (x : X) : ‖R j x‖ ≤ (2 * C) * G x := by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (mul_nonneg (mul_nonneg zero_le_two hC) (hG x))
    have hdiff : F j x - G x ≤ B j x := le_abs_self _
    have hb := mul_le_mul_of_nonneg_left hdiff hC
    nlinarith [hdom j x]
  have hRI := tendsto_integral_of_dominated_convergence (F := R) (f := fun _ => (0 : ℝ))
    (fun x => (2 * C) * G x)
    (fun j => (((hDm j).sub (aemeasurable_const.mul (hBm j))).max aemeasurable_const).aestronglyMeasurable)
    (hvI.const_mul (2 * C)) (fun j => Eventually.of_forall (hRbound j)) hRlim
  have hmajor : Tendsto (fun j => (∫ x, R j x ∂μ) + C * ∫ x, B j x ∂μ) atTop (𝓝 0) := by
    simpa only [integral_zero, mul_zero, add_zero] using
      hRI.add ((tendsto_const_nhds (x := C)).mul hBlim)
  refine squeeze_zero (fun j => integral_nonneg (hD j)) (fun j => ?_) hmajor
  have hBI : Integrable (B j) μ := ((huI j).sub hvI).abs
  have hRI' : Integrable (R j) μ :=
    (hvI.const_mul (2 * C)).mono'
      (((hDm j).sub (aemeasurable_const.mul (hBm j))).max aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall (hRbound j))
  have hDI : Integrable (D j) μ := ((huI j).add hvI).const_mul C |>.mono'
    (hDm j).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hD j x)]
      exact hdom j x)
  rw [← integral_const_mul, ← integral_add hRI' (hBI.const_mul C)]
  exact integral_mono hDI (hRI'.add (hBI.const_mul C)) (fun x => by
    have hx : D j x - C * B j x ≤ R j x := le_max_left _ _
    linarith)

theorem exists_strong_smooth_probabilitySmoothing {m : ℕ} {v : TestSpace m → ℝ}
    (hv : Measurable v) (hvloc : LocallyIntegrable v volume) :
    ∃ φ : ℕ → ContDiffBump (0 : TestSpace m),
      (∀ j, (φ j).rOut ≤ 1) ∧
      (∀ j, ContDiff ℝ ∞ (probabilitySmoothing (normedBumpMeasure (φ j)) v)) ∧
      (∀ᵐ x, Tendsto (fun j => probabilitySmoothing (normedBumpMeasure (φ j)) v x) atTop (𝓝 (v x))) ∧
      ∀ p : ℝ, 1 ≤ p → Integrable (fun x => |v x| ^ p) →
        Tendsto (fun j => ∫ x, |probabilitySmoothing (normedBumpMeasure (φ j)) v x - v x| ^ p)
          atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hsmooth, hae⟩ := exists_ae_smooth_probabilitySmoothing hvloc
  refine ⟨φ, hφ, hsmooth, hae, fun p hp hI => ?_⟩
  have hcontract (j : ℕ) :
      Integrable (fun x => |probabilitySmoothing (normedBumpMeasure (φ j)) v x| ^ p) ∧
        (∫ x, |probabilitySmoothing (normedBumpMeasure (φ j)) v x| ^ p) ≤ ∫ x, |v x| ^ p := by
    have : IsProbabilityMeasure (normedBumpMeasure (φ j)) := isProbabilityMeasure_normedBumpMeasure (φ j)
    exact integrable_abs_rpow_probabilitySmoothing_le hv hp hI (normedBumpMeasure (φ j))
  exact tendsto_integral_abs_rpow_diff_of_ae_contraction hp
    (fun j => (hsmooth j).continuous.aemeasurable) hv.aemeasurable
    (fun j => (hcontract j).1) hI hae (fun j => (hcontract j).2)

end SobolevSharp

open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

theorem shiftMass_le_rpow_norm_mul_gradient_integral {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) {p : ℝ} (hp : 1 ≤ p)
    (hG : Integrable (fun x => ‖fderiv ℝ f x‖ ^ p)) (h : TestSpace m) :
    shiftMass f p h ≤ ‖h‖ ^ p * ∫ x, ‖fderiv ℝ f x‖ ^ p := by
  let μ : Measure (TestSpace m) := volume
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  let K (z : TestSpace m × ℝ) := ‖fderiv ℝ f (z.1 + z.2 • h)‖ ^ p * ‖h‖ ^ p
  let G (x : TestSpace m) (t : ℝ) := fderiv ℝ f (x + t • h) h
  let P (x : TestSpace m) := ‖fderiv ℝ f x‖ ^ p * ‖h‖ ^ p
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hGcont (x : TestSpace m) : Continuous (G x) :=
    (hdf.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hKcont : Continuous K :=
    ((hdf.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm.rpow_const
      (fun _ => Or.inr hp0)).mul continuous_const
  have hK0 (z : TestSpace m × ℝ) : 0 ≤ K z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have htrans (t : ℝ) : (∫ x, K (x, t) ∂μ) = ∫ x, P x ∂μ :=
    integral_add_right_eq_self (μ := μ) P (t • h)
  have hKI : Integrable K (μ.prod ν) := by
    refine (integrable_prod_iff' hKcont.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · exact (hG.mul_const (‖h‖ ^ p)).comp_add_right (t • h)
    · simp_rw [fun x t => Real.norm_of_nonneg (hK0 (x, t)), htrans]
      exact integrable_const _
  have h₁ (x : TestSpace m) : Integrable (G x) ν :=
    (hGcont x).intervalIntegrable 0 1 |>.1
  have h₂ (x : TestSpace m) : Integrable (fun t => |G x t| ^ p) ν :=
    ((hGcont x).abs.rpow_const (fun _ => Or.inr hp0)).intervalIntegrable 0 1 |>.1
  have hFTC (x : TestSpace m) : (∫ t, G x t ∂ν) = f (x + h) - f x := by
    let F (t : ℝ) := f (x + t • h)
    have hd (t : ℝ) : HasDerivAt F (G x t) t := by
      have hlin : HasDerivAt (fun y : ℝ => x + y • h) h t := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const h).const_add x
      exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hlin
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [F, zero_smul, one_smul, add_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ((hGcont x).intervalIntegrable 0 1)
  have hbound : ∀ᵐ x ∂μ, |f (x + h) - f x| ^ p ≤ ∫ t, K (x, t) ∂ν := by
    filter_upwards [hKI.prod_right_ae] with x hx
    rw [← hFTC x]
    refine (probability_integral_abs_rpow_le hp (h₁ x) (h₂ x)).trans (integral_mono (h₂ x) hx ?_)
    intro t
    change |G x t| ^ p ≤ ‖fderiv ℝ f (x + t • h)‖ ^ p * ‖h‖ ^ p
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← Real.norm_eq_abs]
    exact Real.rpow_le_rpow (norm_nonneg _) ((fderiv ℝ f (x + t • h)).le_opNorm h) hp0
  have hint : Integrable (fun x => |f (x + h) - f x| ^ p) μ := by
    have hm : Continuous (fun x => |f (x + h) - f x| ^ p) :=
      ((hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous).abs.rpow_const
        (fun _ => Or.inr hp0)
    refine hKI.integral_prod_left.mono' hm.aestronglyMeasurable ?_
    exact hbound.mono fun _ hx => by rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ ≤ ∫ x, ∫ t, K (x, t) ∂ν ∂μ := integral_mono_ae hint hKI.integral_prod_left hbound
    _ = ∫ t, ∫ x, K (x, t) ∂μ ∂ν := integral_integral_swap hKI
    _ = _ := by
      simp only [htrans, integral_const, probReal_univ, one_smul, P, mul_comm, integral_const_mul, μ]

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

/-- A smooth compactly supported test has uniformly bounded normalized
fractional energy in terms of its lower-power mass and gradient energy. -/
theorem normalizedDisplacementEnergy_le_gradient_and_mass {m : ℕ} {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {p s s₀ : ℝ} (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hs₀ : 0 < s₀) (hss₀ : s₀ ≤ s)
    (hG : Integrable (fun x => ‖fderiv ℝ f x‖ ^ p)) :
    normalizedDisplacementEnergy p s f ≤ (directionSurface m).real univ *
      ((∫ x, ‖fderiv ℝ f x‖ ^ p) / p +
        ((2 : ℝ) ^ p * (2 * ∫ x, |f x| ^ p)) / (s₀ * p)) := by
  let μ : Measure (TestSpace m) := volume
  let A := ∫ x, ‖fderiv ℝ f x‖ ^ p
  let B := (2 : ℝ) ^ p * (2 * ∫ x, |f x| ^ p)
  let W (h : TestSpace m) := cutoffRadialEnvelope p A B 1 ‖h‖ / ‖h‖ ^ ((m : ℝ) + 1 + s * p)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hI : Integrable (fun x => |f x| ^ p) := integrable_abs_rpow_of_hasCompactSupport hf.continuous hfc hp0
  have hB : 0 ≤ B := by
    change 0 ≤ (2 : ℝ) ^ p * (2 * ∫ x, |f x| ^ p)
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg zero_le_two
      (integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _))
  have hpoint (h : TestSpace m) : displacementKernel f p s h ≤ W h := by
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hnear : ‖h‖ ≤ 1
    · simpa only [cutoffRadialEnvelope, if_pos hnear, A, mul_comm] using
        shiftMass_le_rpow_norm_mul_gradient_integral hf hp.le hG h
    · simpa only [cutoffRadialEnvelope, if_neg hnear, Real.rpow_zero, mul_one, shiftMass, B, μ] using
        (translated_power_integral_bound μ hf.continuous hp0.le hI h).2
  obtain ⟨hWI, hW⟩ := integrable_cutoff_radial_envelope
    (m := m) (A := A) (B := B) hp0 hs zero_lt_one
  change (∫ h, W h) = _ at hW
  rw [Real.one_rpow, Real.one_rpow] at hW
  have hmain : (1 - s) * (A * (1 / (p * (1 - s)))) = A / p := by
    field_simp [hp0.ne', (sub_pos.mpr hs.2).ne']
  have htail : (1 - s) * (B * (1 / (s * p))) ≤ B / (s₀ * p) := by
    calc
      _ = (1 - s) * (B / (s * p)) := by rw [← mul_div_assoc, mul_one]
      _ ≤ 1 * (B / (s * p)) := mul_le_mul_of_nonneg_right (sub_le_self 1 hs.1.le)
        (div_nonneg hB (mul_nonneg hs.1.le hp0.le))
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left hB (mul_pos hs₀ hp0)
          (mul_le_mul_of_nonneg_right hss₀ hp0.le)
  have hb := integral_mono (integrable_displacement_kernel hf hfc hp hs.1 hs.2) hWI hpoint
  unfold normalizedDisplacementEnergy
  refine (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs.2.le)).trans ?_
  rw [hW, mul_left_comm, mul_add, hmain]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) htail) ENNReal.toReal_nonneg

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SobolevSharp

noncomputable def paddedProbabilityMeasure
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (x₀ : X)
    {C : ℝ≥0∞} (hC : 0 < C) (hCfinite : C ≠ ⊤) (hMass : μ univ ≤ C) :
    ProbabilityMeasure X := by
  have hscaled : C⁻¹ * μ univ ≤ 1 := by
    rw [← ENNReal.inv_mul_cancel hC.ne' hCfinite]
    gcongr
  let η := C⁻¹ • μ + (1 - C⁻¹ * μ univ) • Measure.dirac x₀
  refine ⟨η, ⟨?_⟩⟩
  change (C⁻¹ • μ + (1 - C⁻¹ * μ univ) • Measure.dirac x₀) univ = 1
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ x₀), smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  exact tsub_add_cancel_of_le hscaled

theorem integral_paddedProbabilityMeasure_eq
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ : Measure X} {x₀ : X} {C : ℝ≥0∞}
    (hC : 0 < C) (hCfinite : C ≠ ⊤) (hMass : μ univ ≤ C)
    {f : X → ℝ} (hf : Integrable f μ) (hf₀ : f x₀ = 0) :
    (∫ x, f x ∂(paddedProbabilityMeasure μ x₀ hC hCfinite hMass : Measure X)) =
      C⁻¹.toReal * ∫ x, f x ∂μ := by
  let D := 1 - C⁻¹ * μ univ
  have hD : D ≠ ⊤ :=
    (lt_of_le_of_lt (tsub_le_self : D ≤ 1) ENNReal.one_lt_top).ne
  have hI : Integrable f (C⁻¹ • μ) := hf.smul_measure (ENNReal.inv_lt_top.mpr hC).ne
  have hJ : Integrable f (D • Measure.dirac x₀) := (integrable_dirac (by simp)).smul_measure hD
  change (∫ x, f x ∂(C⁻¹ • μ + D • Measure.dirac x₀)) = _
  rw [integral_add_measure hI hJ, integral_smul_measure, integral_smul_measure, integral_dirac,
    hf₀, smul_zero, add_zero, smul_eq_mul]

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace SobolevSharp

noncomputable def normalizedDisplacementEnergyMeasure {m : ℕ}
    (p s : ℝ) (f : TestSpace m → ℝ) : Measure (TestSpace m) :=
  Measure.map (fun z : TestSpace m × TestSpace m => z.1 + z.2)
    (((volume : Measure (TestSpace m)).prod volume).withDensity fun z =>
      ENNReal.ofReal ((1 - s) * orderedDisplacementKernel f p s z))

theorem normalizedDisplacementEnergyMeasure_univ {m : ℕ} {p s : ℝ} (hs : s ≤ 1)
    {f : TestSpace m → ℝ}
    (hI : Integrable (orderedDisplacementKernel f p s) ((volume : Measure (TestSpace m)).prod volume)) :
    normalizedDisplacementEnergyMeasure p s f univ = ENNReal.ofReal (normalizedDisplacementEnergy p s f) := by
  have hnonneg (z : TestSpace m × TestSpace m) : 0 ≤ (1 - s) * orderedDisplacementKernel f p s z :=
    mul_nonneg (sub_nonneg.mpr hs) (orderedDisplacementKernel_nonneg f p s z)
  have hmap : Measurable (fun z : TestSpace m × TestSpace m => z.1 + z.2) :=
    measurable_fst.add measurable_snd
  rw [normalizedDisplacementEnergyMeasure, Measure.map_apply hmap
    MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hI.const_mul (1 - s)) (Eventually.of_forall hnonneg),
    integral_const_mul, ← integral_displacement_eq_prod hI]
  rfl

theorem integral_normalizedDisplacementEnergyMeasure {m : ℕ} {p s : ℝ} (hs : s ≤ 1)
    {f w : TestSpace m → ℝ} (hf : Continuous f) (hw : Measurable w) :
    (∫ x, w x ∂normalizedDisplacementEnergyMeasure p s f) =
      (1 - s) * ∫ z : TestSpace m × TestSpace m, w (z.1 + z.2) * orderedDisplacementKernel f p s z
        ∂(volume : Measure (TestSpace m)).prod volume := by
  let k (z : TestSpace m × TestSpace m) := (1 - s) * orderedDisplacementKernel f p s z
  have hk : Measurable k := measurable_const.mul (measurable_orderedDisplacementKernel hf p s)
  have hmap : Measurable (fun z : TestSpace m × TestSpace m => z.1 + z.2) :=
    measurable_fst.add measurable_snd
  rw [normalizedDisplacementEnergyMeasure,
    integral_map hmap.aemeasurable hw.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (f_meas := hk.ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    have hz : 0 ≤ k z := mul_nonneg (sub_nonneg.mpr hs) (orderedDisplacementKernel_nonneg f p s z)
    simp only [ENNReal.toReal_ofReal hz, smul_eq_mul, k]
    ring)

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

theorem normalized_energy_le_weighted_energy_and_single_cutoff
    {m : ℕ} {f χ : TestSpace m → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {p s θ : ℝ} (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    normalizedDisplacementEnergy p s (χ * f) ≤
      (1 - θ) ^ (1 - p) * ((1 - s) * ∫ z,
        |χ (z.1 + z.2)| ^ p * orderedDisplacementKernel f p s z
          ∂(volume : Measure (TestSpace m)).prod volume) +
      θ ^ (1 - p) * ((1 - s) * ∫ x, |f x| ^ p *
        (∫ h, orderedDisplacementKernel χ p s (x, h))) := by
  let μ := (volume : Measure (TestSpace m)).prod (volume : Measure (TestSpace m))
  let A := (1 - θ) ^ (1 - p)
  let B := θ ^ (1 - p)
  let U := orderedDisplacementKernel (χ * f) p s
  let V (z : TestSpace m × TestSpace m) := |χ (z.1 + z.2)| ^ p * orderedDisplacementKernel f p s z
  let W := cutoffErrorDensity f χ p s
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hUI : Integrable U μ := integrable_ordered_displacement_kernel (hχ.mul hf) hfc.mul_left hp hs.1 hs.2
  have hχ0 : HasCompactSupport (χ - fun _ => (0 : ℝ)) := by
    change HasCompactSupport (χ - (0 : TestSpace m → ℝ))
    simpa only [sub_zero] using hχc
  have hWI : Integrable W μ := integrable_cutoffErrorDensity hf.continuous hfc hχ hχ0 hp hs
  obtain ⟨C, hC⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hVm : Measurable (fun z : TestSpace m × TestSpace m => |χ (z.1 + z.2)| ^ p) :=
    (continuous_abs.measurable.comp (hχ.continuous.measurable.comp
      (measurable_fst.add measurable_snd))).pow measurable_const
  have hVI : Integrable V μ := by
    refine (integrable_ordered_displacement_kernel hf hfc hp hs.1 hs.2).bdd_mul
      hVm.aestronglyMeasurable (c := C ^ p) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hC (z.1 + z.2)) hp0
  have hpoint (z : TestSpace m × TestSpace m) : U z ≤ A * V z + B * W z := by
    let c := χ (z.1 + z.2)
    let d := χ z.1
    let u := f (z.1 + z.2)
    let v := f z.1
    have h := abs_add_rpow_le_weighted hp.le hθ (c * (u - v)) ((c - d) * v)
    rw [show c * (u - v) + (c - d) * v = c * u - d * v by ring] at h
    let D := ‖z.2‖ ^ ((m : ℝ) + 1 + s * p)
    have hD : 0 ≤ D := Real.rpow_nonneg (norm_nonneg _) _
    have h' := div_le_div_of_nonneg_right h hD
    change |c * u - d * v| ^ p / D ≤
      A * (|c| ^ p * (|u - v| ^ p / D)) + B * (|v| ^ p * (|c - d| ^ p / D))
    simpa only [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), add_mul,
      div_eq_mul_inv, mul_comm (|c - d| ^ p) (|v| ^ p), mul_assoc, A, B] using h'
  have hbound := integral_mono hUI ((hVI.const_mul A).add (hWI.const_mul B)) hpoint
  change (∫ z, U z ∂μ) ≤ ∫ z, A * V z + B * W z ∂μ at hbound
  rw [integral_add (hVI.const_mul A) (hWI.const_mul B), integral_const_mul, integral_const_mul,
    ← integral_displacement_eq_prod hUI, integral_cutoffErrorDensity hWI] at hbound
  unfold normalizedDisplacementEnergy
  refine (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hs.2.le)).trans_eq ?_
  dsimp only [A, B, V, μ]
  ring

end SobolevSharp

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace SobolevSharp

theorem exists_smooth_unit_cutoff_of_isCompact_subset_isOpen
    {m : ℕ} {K U : Set (TestSpace m)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : TestSpace m → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ K, χ x = 1) ∧ (∀ x ∉ U, χ x = 0) := by
  by_cases hne : K.Nonempty
  · obtain ⟨f, hfU, hf, hfI⟩ := hU.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    have hfpos (x : K) : 0 < f x := by
      have hx : x.val ∈ support f := hfU.symm ▸ hKU x.property
      exact (hfI ⟨x, rfl⟩).1.lt_of_ne (Ne.symm (mem_support.mp hx))
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuous.continuousOn
    let c := f x₀
    have hc : 0 < c := hfpos ⟨x₀, hx₀⟩
    let H (x : TestSpace m) := smoothPowerTransition 1 (f x / c)
    have hH : ContDiff ℝ ∞ H := (smoothPowerTransition_contDiff 1).comp (hf.div_const c)
    have hHI (x : TestSpace m) : H x ∈ Icc (0 : ℝ) 1 :=
      (power_partition_mem_unit_interval zero_lt_one (smoothPowerTransition_nonneg _ _)
        (smoothPowerTransition_nonneg _ _) (smoothPowerTransition_partition zero_lt_one (f x / c))).1
    have hHK (x : TestSpace m) (hx : x ∈ K) : H x = 1 :=
      smoothPowerTransition_one_of_one_le zero_lt_one ((le_div_iff₀ hc).mpr (by
        rw [one_mul]
        exact hmin hx))
    have hHout (x : TestSpace m) (hx : x ∉ U) : H x = 0 := by
      have hfzero : f x = 0 := notMem_support.mp (hfU.symm ▸ hx)
      exact smoothPowerTransition_zero_of_nonpos zero_lt_one (by simp [hfzero])
    obtain ⟨R, hKR⟩ := (isBounded_iff_subset_closedBall (0 : TestSpace m)).mp hK.isBounded
    let a := max R 1
    have ha : 0 ≤ a := zero_le_one.trans (le_max_right _ _)
    obtain ⟨b, d, hb, _, hbc, _, hpart, hinner, _⟩ :=
      exists_smooth_power_partition_on_annulus zero_lt_one ha (lt_add_one a) (0 : TestSpace m)
    have hBI (x : TestSpace m) : b x ∈ Icc (0 : ℝ) 1 :=
      (power_partition_mem_unit_interval zero_lt_one (hpart x).1 (hpart x).2.1 (hpart x).2.2).1
    refine ⟨H * b, hH.mul hb, hbc.mul_left, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact ⟨mul_nonneg (hHI x).1 (hBI x).1,
        ((mul_le_mul (hHI x).2 (hBI x).2 (hBI x).1 zero_le_one)).trans_eq (one_mul _)⟩
    · rw [Pi.mul_apply, hHK x hx, (hinner x (closedBall_subset_closedBall (le_max_left R 1) (hKR hx))).1, one_mul]
    · rw [Pi.mul_apply, hHout x hx, zero_mul]
  · refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero,
      fun _ => ⟨le_rfl, zero_le_one⟩, ?_, fun _ _ => rfl⟩
    exact fun x hx => (hne ⟨x, hx⟩).elim

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace SobolevSharp

theorem superlinear_measure_bound_of_smooth_cutoff_inequality {m : ℕ}
    (μ ν : Measure (TestSpace m)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegularCompactLTTop] [ν.OuterRegular]
    {c p Q : ℝ} (hc : 0 < c) (hp : 0 < p) (hpQ : p < Q)
    (hb : ∀ χ : TestSpace m → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      c * (∫ x, χ x ^ Q ∂μ) ^ (p / Q) ≤ ∫ x, χ x ^ p ∂ν) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ A : Set (TestSpace m), MeasurableSet A → μ A ≤ C * ν A ^ (Q / p) := by
  have hQ : 0 < Q := hp.trans hpQ
  have ha : 0 ≤ p / Q := div_nonneg hp.le hQ.le
  have hγ : 0 ≤ Q / p := div_nonneg hQ.le hp.le
  let C := ENNReal.ofReal (c⁻¹ ^ (Q / p))
  have hcompact (K : Set (TestSpace m)) (hK : IsCompact K) : μ K ≤ C * ν K ^ (Q / p) := by
    have hK₁ : ENNReal.ofReal (c * (μ.real K) ^ (p / Q)) ≤ ν K := by
      rw [K.measure_eq_iInf_isOpen ν]
      refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
      obtain ⟨χ, hχ, hχc, hχI, hχK, hχU⟩ :=
        exists_smooth_unit_cutoff_of_isCompact_subset_isOpen hK hU hKU
      have hI {ρ : Measure (TestSpace m)} [IsFiniteMeasure ρ] {r : ℝ} (hr : 0 ≤ r) :
          Integrable (fun x => χ x ^ r) ρ := by
        refine (integrable_const (1 : ℝ)).mono'
          ((Real.continuous_rpow_const hr).comp hχ.continuous).aestronglyMeasurable ?_
        exact Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hχI x).1 _), ← Real.one_rpow r]
          exact Real.rpow_le_rpow (hχI x).1 (hχI x).2 hr
      have hl : μ.real K ≤ ∫ x, χ x ^ Q ∂μ := by
        rw [← integral_indicator_one hK.isClosed.measurableSet]
        refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.isClosed.measurableSet)
          (hI hQ.le) ?_
        intro x
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx, Pi.one_apply, hχK x hx, Real.one_rpow, le_rfl]
        · simp only [indicator_of_notMem hx]
          exact Real.rpow_nonneg (hχI x).1 _
      have hr : (∫ x, χ x ^ p ∂ν) ≤ ν.real U := by
        rw [← integral_indicator_one hU.measurableSet]
        refine integral_mono (hI hp.le) ((integrable_const (1 : ℝ)).indicator hU.measurableSet) ?_
        intro x
        by_cases hx : x ∈ U
        · rw [indicator_of_mem hx, Pi.one_apply, ← Real.one_rpow p]
          exact Real.rpow_le_rpow (hχI x).1 (hχI x).2 hp.le
        · simp only [indicator_of_notMem hx, hχU x hx, Real.zero_rpow hp.ne', le_rfl]
      apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν U)).mpr
      have hleft := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hl ha) hc.le
      exact (hleft.trans (hb χ hχ hχc hχI)).trans hr
    have hK₂ : (μ.real K) ^ (p / Q) ≤ ν.real K / c :=
      (le_div_iff₀ hc).mpr (by
        rw [mul_comm]
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν K)).mp hK₁)
    have hK₃ := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hK₂ hγ
    have hνK0 : 0 ≤ ν.real K := ENNReal.toReal_nonneg
    rw [← Real.rpow_mul ENNReal.toReal_nonneg, show p / Q * (Q / p) = 1 by field_simp,
      Real.rpow_one, div_eq_mul_inv,
      Real.mul_rpow hνK0 (inv_nonneg.mpr hc.le)] at hK₃
    have hK₄ := ENNReal.ofReal_le_ofReal hK₃
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hνK0 _),
      ← ENNReal.ofReal_rpow_of_nonneg hνK0 hγ, mul_comm] at hK₄
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ K),
      ENNReal.ofReal_toReal (measure_ne_top ν K), C] using hK₄
  refine ⟨C, ENNReal.ofReal_ne_top, fun A hA => ?_⟩
  rw [hA.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ A)]
  exact iSup_le fun K => iSup_le fun hKA => iSup_le fun hK =>
    (hcompact K hK).trans (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono hKA) hγ) C)

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem integral_zero_extension_eq_integral_comap_onePoint {m : ℕ}
    (ν : Measure (OnePoint (TestSpace m))) {w : TestSpace m → ℝ}
    (hW : Measurable (fun z : OnePoint (TestSpace m) => z.elim 0 w)) :
    (∫ z, z.elim 0 w ∂ν) =
      ∫ x, w x ∂ν.comap ((↑) : TestSpace m → OnePoint (TestSpace m)) := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let W (z : OnePoint (TestSpace m)) := z.elim 0 w
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hzero (z : OnePoint (TestSpace m)) (hz : z ∉ range i) : W z = 0 := by
    rw [OnePoint.notMem_range_coe_iff.mp hz]
    rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← hi.map_comap]
  exact integral_map hi.measurable.aemeasurable hW.aestronglyMeasurable

theorem tendsto_critical_cutoff_mass_finite_part {m : ℕ} {u : ℕ → TestSpace m → ℝ}
    {qj : ℕ → ℝ} {q : ℝ} (hq : 0 < q) (hqj : ∀ j, 0 < qj j)
    (hqjlim : Tendsto qj atTop (𝓝 q))
    (hI : ∀ j, Integrable (fun x => |u j x| ^ qj j))
    (hunit : ∀ j, (∫ x, |u j x| ^ qj j) = 1)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ qj j)
      (hI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hunit j)) atTop (𝓝 ν))
    {w : TestSpace m → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (hwI : ∀ x, w x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun j => ∫ x, |w x * u j x| ^ qj j) atTop
      (𝓝 (∫ x, w x ^ q ∂(ν : Measure (OnePoint (TestSpace m))).comap
        ((↑) : TestSpace m → OnePoint (TestSpace m)))) := by
  obtain ⟨K, hK, hKout⟩ := exists_compact_iff_hasCompactSupport.mpr hwc
  let W (z : OnePoint (TestSpace m)) := z.elim 0 w
  have hW : Continuous W := continuous_const_extension_onePoint hw hK hK.isClosed hKout
  have hWI (z : OnePoint (TestSpace m)) : W z ∈ Icc (0 : ℝ) 1 := by
    induction z using OnePoint.rec with
    | infty => simp [W]
    | coe x => exact hwI x
  have h := tendsto_critical_cutoff_mass hq hqj hqjlim hI hunit hν hW hWI
  have hWpow (z : OnePoint (TestSpace m)) : W z ^ q = z.elim 0 (fun x => w x ^ q) := by
    induction z using OnePoint.rec with
    | infty => simp [W, Real.zero_rpow hq.ne']
    | coe _ => rfl
  have hWm : Measurable (fun z : OnePoint (TestSpace m) => z.elim 0 (fun x => w x ^ q)) := by
    simpa only [← hWpow] using hW.measurable.pow (measurable_const (a := q))
  simp_rw [hWpow, integral_zero_extension_eq_integral_comap_onePoint _ hWm] at h
  exact h

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem exists_subseq_tendsto_compact_test_integrals {m : ℕ}
    (μ : ℕ → Measure (TestSpace m)) {C : ℝ≥0∞}
    (hC : 0 < C) (hCfinite : C ≠ ⊤) (hMass : ∀ j, μ j univ ≤ C) :
    ∃ (η : Measure (TestSpace m)) (σ : ℕ → ℕ), IsFiniteMeasure η ∧ StrictMono σ ∧
      ∀ w : TestSpace m → ℝ, Continuous w → HasCompactSupport w →
        Tendsto (fun j => ∫ x, w x ∂μ (σ j)) atTop (𝓝 (∫ x, w x ∂η)) := by
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  let μ' (j : ℕ) := Measure.map i (μ j)
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  have hMass' (j : ℕ) : μ' j univ ≤ C := by
    change Measure.map i (μ j) univ ≤ C
    rw [Measure.map_apply hi.measurable MeasurableSet.univ, preimage_univ]
    exact hMass j
  let M (j : ℕ) := paddedProbabilityMeasure (μ' j) OnePoint.infty hC hCfinite (hMass' j)
  obtain ⟨P, σ, hσ, hP⟩ := exists_subseq_concentration_probability M
  let ρ := (P : Measure (OnePoint (TestSpace m))).comap i
  let η := C • ρ
  have hρ : IsFiniteMeasure ρ := ⟨by
    change (P : Measure (OnePoint (TestSpace m))).comap i univ < ⊤
    rw [hi.comap_apply]
    exact measure_lt_top _ _⟩
  have hη : IsFiniteMeasure η := ⟨by
    change (C • ρ) univ < ⊤
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hCfinite.lt_top (measure_lt_top _ _)⟩
  refine ⟨η, σ, hη, hσ, fun w hw hwc => ?_⟩
  obtain ⟨K, hK, hKout⟩ := exists_compact_iff_hasCompactSupport.mpr hwc
  let W (z : OnePoint (TestSpace m)) := z.elim 0 w
  have hW : Continuous W := continuous_const_extension_onePoint hw hK hK.isClosed hKout
  let B : OnePoint (TestSpace m) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨W, hW⟩
  have hweak : Tendsto (fun j => ∫ z, W z ∂(M (σ j) : Measure (OnePoint (TestSpace m)))) atTop
      (𝓝 (∫ z, W z ∂(P : Measure (OnePoint (TestSpace m))))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) B
  have hscale : C.toReal * C⁻¹.toReal = 1 := by
    rw [← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hC.ne' hCfinite, ENNReal.toReal_one]
  have heq (j : ℕ) : C.toReal * (∫ z, W z ∂(M j : Measure (OnePoint (TestSpace m)))) =
      ∫ x, w x ∂μ j := by
    have : IsFiniteMeasure (μ' j) := ⟨(hMass' j).trans_lt hCfinite.lt_top⟩
    have hWI : Integrable W (μ' j) := B.integrable _
    change C.toReal * (∫ z, W z ∂(paddedProbabilityMeasure (μ' j) OnePoint.infty hC hCfinite (hMass' j) :
      Measure (OnePoint (TestSpace m)))) = _
    rw [integral_paddedProbabilityMeasure_eq hC hCfinite (hMass' j) hWI rfl, ← mul_assoc, hscale, one_mul]
    exact integral_map hi.measurable.aemeasurable hW.measurable.aestronglyMeasurable
  have hlimit : C.toReal * (∫ z, W z ∂(P : Measure (OnePoint (TestSpace m)))) =
      ∫ x, w x ∂η := by
    have hrestrict : (∫ z, W z ∂(P : Measure (OnePoint (TestSpace m)))) = ∫ x, w x ∂ρ :=
      integral_zero_extension_eq_integral_comap_onePoint _ hW.measurable
    rw [hrestrict]
    exact (integral_smul_measure _ _).symm
  simpa only [heq, hlimit] using (tendsto_const_nhds (x := C.toReal)).mul hweak

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped NNReal ContDiff Topology

namespace SobolevSharp

theorem tendsto_single_cutoff_error_of_tendsto_power_mass_zero
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} {χ : TestSpace m → ℝ}
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {p s₀ : ℝ} (hp : 1 < p) (hs₀ : 0 < s₀)
    {s : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hmass : Tendsto (fun j => ∫ x, |u j x| ^ p) atTop (𝓝 0)) :
    Tendsto (fun j => (1 - s j) * ∫ x, |u j x| ^ p *
      (∫ h, orderedDisplacementKernel χ p (s j) (x, h))) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hχc hχ (by simp)
  obtain ⟨B, hB⟩ := hχc.exists_bound_of_continuous hχ.continuous
  have hB' (x : TestSpace m) : |χ x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x
  let C := (directionSurface m).real univ * ((L : ℝ) ^ p / p + (2 * B) ^ p / (s₀ * p))
  let E (j : ℕ) (x : TestSpace m) := (1 - s j) * (|u j x| ^ p *
    ∫ h, orderedDisplacementKernel χ p (s j) (x, h))
  have hχ0 : HasCompactSupport (χ - fun _ => (0 : ℝ)) := by
    change HasCompactSupport (χ - (0 : TestSpace m → ℝ))
    simpa only [sub_zero] using hχc
  have hEI (j : ℕ) : Integrable (E j) := by
    have hprod := Integrable.integral_prod_left
      (integrable_cutoffErrorDensity (hu j).continuous (huc j) hχ hχ0 hp (hs j))
    simpa only [E, cutoffErrorDensity, integral_const_mul] using
      hprod.const_mul (1 - s j)
  have hE0 (j : ℕ) (x : TestSpace m) : 0 ≤ E j x :=
    mul_nonneg (sub_nonneg.mpr (hs j).2.le) (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun h => orderedDisplacementKernel_nonneg χ p (s j) (x, h)))
  have hbound (j : ℕ) (x : TestSpace m) : E j x ≤ C * |u j x| ^ p := by
    have h := mul_le_mul_of_nonneg_right
      (normalized_ordered_cutoff_integral_le hL hB' hp0 (hs j) hs₀ (hss₀ j) x)
      (Real.rpow_nonneg (abs_nonneg (u j x)) p)
    calc
      E j x = ((1 - s j) * ∫ h, orderedDisplacementKernel χ p (s j) (x, h)) * |u j x| ^ p := by
        dsimp only [E]
        ring
      _ ≤ C * |u j x| ^ p := h
  have hEq (j : ℕ) : (1 - s j) * (∫ x, |u j x| ^ p *
      (∫ h, orderedDisplacementKernel χ p (s j) (x, h))) = ∫ x, E j x := by
    rw [← integral_const_mul]
  simp_rw [hEq]
  refine squeeze_zero (fun j => integral_nonneg (hE0 j)) (fun j => ?_)
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hmass)
  rw [← integral_const_mul]
  exact integral_mono (hEI j)
    ((integrable_abs_rpow_of_hasCompactSupport (hu j).continuous (huc j) hp0).const_mul C) (hbound j)

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace SobolevSharp

/-- Localize smooth residuals, pass to a common weak energy subsequence
and apply the superlinear criterion to their limiting critical mass. -/
theorem residual_critical_measure_supported_on_atoms
    {m : ℕ} (μ : Measure (TestSpace m)) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    {p Q s₀ c A : ℝ} (hp : 1 < p) (hpQ : p < Q) (hc : 0 < c) (hA : 0 < A) (hs₀ : 0 < s₀)
    {s q : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hq : Tendsto q atTop (𝓝 Q))
    (hmass : Tendsto (fun j => ∫ x, |u j x| ^ p) atTop (𝓝 0))
    (henergy : ∀ j, normalizedDisplacementEnergy p (s j) (u j) ≤ A)
    (hcoercive : ∀ (j : ℕ) (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      c * (∫ x, |f x| ^ q j) ^ (p / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    (hweak : ∀ χ : TestSpace m → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun j => ∫ x, |χ x * u j x| ^ q j) atTop (𝓝 (∫ x, χ x ^ Q ∂μ))) :
    ∃ ν : Measure (TestSpace m), IsFiniteMeasure ν ∧ μ {x | ν {x} = 0} = 0 := by
  let E (j : ℕ) := normalizedDisplacementEnergyMeasure p (s j) (u j)
  let B := (1 / 2 : ℝ) ^ (1 - p)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hQ : 0 < Q := zero_lt_one.trans (hp.trans hpQ)
  have hE (j : ℕ) : E j univ ≤ ENNReal.ofReal A := by
    change normalizedDisplacementEnergyMeasure p (s j) (u j) univ ≤ _
    rw [normalizedDisplacementEnergyMeasure_univ (hs j).2.le
      (integrable_ordered_displacement_kernel (hu j) (huc j) hp (hs j).1 (hs j).2)]
    exact ENNReal.ofReal_le_ofReal (henergy j)
  obtain ⟨ν, σ, hν, hσ, hνlim⟩ := exists_subseq_tendsto_compact_test_integrals E
    (ENNReal.ofReal_pos.mpr hA) ENNReal.ofReal_ne_top hE
  let _ : IsFiniteMeasure ν := hν
  have hcutoff (χ : TestSpace m → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
      (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
      (c / B) * (∫ x, χ x ^ Q ∂μ) ^ (p / Q) ≤ ∫ x, χ x ^ p ∂ν := by
    let M (j : ℕ) := ∫ x, |χ x * u j x| ^ q j
    let G (j : ℕ) := (1 - s j) * ∫ x, |u j x| ^ p *
      (∫ h, orderedDisplacementKernel χ p (s j) (x, h))
    let W (x : TestSpace m) := χ x ^ p
    have hW : Continuous W := hχ.continuous.rpow_const (fun _ => Or.inr (zero_le_one.trans hp.le))
    have hWc : HasCompactSupport W := hχc.rpow_const (zero_lt_one.trans hp).ne'
    have hGlim : Tendsto G atTop (𝓝 0) :=
      tendsto_single_cutoff_error_of_tendsto_power_mass_zero hu huc hχ hχc hp hs₀ hs hss₀ hmass
    have hMlim : Tendsto M atTop (𝓝 (∫ x, χ x ^ Q ∂μ)) := hweak χ hχ hχc hχI
    have hexp : Tendsto (fun j => p / q j) atTop (𝓝 (p / Q)) :=
      tendsto_const_nhds.div hq hQ.ne'
    have hleft := (tendsto_const_nhds (x := c)).mul
      ((hMlim.rpow hexp (Or.inr (div_pos (zero_lt_one.trans hp) hQ))).comp hσ.tendsto_atTop)
    have hright : Tendsto (fun j => B * (∫ x, W x ∂E (σ j)) + B * G (σ j)) atTop
        (𝓝 (B * ∫ x, W x ∂ν)) := by
      simpa only [mul_zero, add_zero, Function.comp_apply] using
        ((tendsto_const_nhds (x := B)).mul (hνlim W hW hWc)).add
          ((tendsto_const_nhds (x := B)).mul (hGlim.comp hσ.tendsto_atTop))
    have hfinite (j : ℕ) : c * M j ^ (p / q j) ≤ B * (∫ x, W x ∂E j) + B * G j := by
      have h := (hcoercive j (χ * u j) (hχ.mul (hu j)) (huc j).mul_left).trans
        (normalized_energy_le_weighted_energy_and_single_cutoff (hu j) (huc j) hχ hχc hp
          (hs j) (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1))
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      change c * M j ^ (p / q j) ≤ B * (∫ x, W x ∂normalizedDisplacementEnergyMeasure p (s j) (u j)) +
        B * G j
      rw [integral_normalizedDisplacementEnergyMeasure (hs j).2.le (hu j).continuous hW.measurable]
      simpa only [W, M, B, G, Pi.mul_apply, abs_of_nonneg (hχI _).1] using h
    have hbound := le_of_tendsto_of_tendsto' hleft hright (fun j => hfinite (σ j))
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hB).mpr (by simpa only [mul_comm _ B] using hbound)
  obtain ⟨C, hC, hcompare⟩ := superlinear_measure_bound_of_smooth_cutoff_inequality μ ν
    (div_pos hc hB) (zero_lt_one.trans hp) hpQ hcutoff
  exact ⟨ν, hν, measure_null_on_nonatoms_of_superlinear_bound μ ν hC
    ((one_lt_div (zero_lt_one.trans hp)).mpr hpQ) hcompare⟩

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace SobolevSharp

theorem tendsto_integral_varying_abs_rpow_of_tendsto_power_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u : ℕ → X → ℝ} {q : ℕ → ℝ} {Q : ℝ} (hQ : 1 < Q)
    (hq : ∀ j, q j ∈ Icc (1 : ℝ) Q) (hu : ∀ j, AEMeasurable (u j) μ)
    (hI : ∀ j, Integrable (fun x => |u j x| ^ Q) μ)
    (hlim : Tendsto (fun j => ∫ x, |u j x| ^ Q ∂μ) atTop (𝓝 0)) :
    (∀ j, Integrable (fun x => |u j x| ^ q j) μ) ∧
      Tendsto (fun j => ∫ x, |u j x| ^ q j ∂μ) atTop (𝓝 0) := by
  have hpoint (j : ℕ) (x : X) : |u j x| ^ q j ≤ |u j x| + |u j x| ^ Q := by
    by_cases h : |u j x| ≤ 1
    · have hsmall := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u j x)) h zero_le_one (hq j).1
      rw [Real.rpow_one] at hsmall
      exact hsmall.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (hq j).2).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  have hsmall (j : ℕ) : Integrable (fun x => |u j x|) μ := by
    refine ((integrable_const 1).add (hI j)).mono'
      (continuous_abs.measurable.comp_aemeasurable (hu j)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      by_cases h : |u j x| ≤ 1
      · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
      · have hb := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hQ.le
        rw [Real.rpow_one] at hb
        exact hb.trans (le_add_of_nonneg_left zero_le_one)
  have hvarI (j : ℕ) : Integrable (fun x => |u j x| ^ q j) μ := by
    refine ((hsmall j).add (hI j)).mono'
      ((continuous_abs.measurable.comp_aemeasurable (hu j)).pow aemeasurable_const).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpoint j x
  have hsmalllim : Tendsto (fun j => ∫ x, |u j x| ∂μ) atTop (𝓝 0) := by
    have hQ0 : 0 < Q := zero_lt_one.trans hQ
    have hp := hlim.rpow_const (Or.inr (one_div_nonneg.mpr hQ0.le))
    rw [Real.zero_rpow (one_div_pos.mpr hQ0).ne'] at hp
    have hproduct := hp.mul (tendsto_const_nhds (x := (μ.real univ) ^ (1 - 1 / Q)))
    rw [zero_mul] at hproduct
    refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_) hproduct
    simpa only [Real.rpow_one] using integral_abs_rpow_le_holder (hu j) zero_lt_one hQ (hI j)
  refine ⟨hvarI, squeeze_zero (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    (fun j => ?_) (by simpa only [add_zero] using hsmalllim.add hlim)⟩
  rw [← integral_add (hsmall j) (hI j)]
  exact integral_mono (hvarI j) ((hsmall j).add (hI j)) (hpoint j)

theorem tendsto_integral_variable_power_perturbation_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : ℕ → X → ℝ}
    {q : ℕ → ℝ} {Q M : ℝ} (hQ : 1 ≤ Q) (hM : 0 ≤ M) (hq : ∀ j, q j ∈ Icc (1 : ℝ) Q)
    (ha : ∀ j, AEMeasurable (a j) μ) (hb : ∀ j, AEMeasurable (b j) μ)
    (haI : ∀ j, Integrable (fun x => |a j x| ^ q j) μ)
    (hbI : ∀ j, Integrable (fun x => |b j x| ^ q j) μ)
    (haB : ∀ j, (∫ x, |a j x| ^ q j ∂μ) ≤ M)
    (hbzero : Tendsto (fun j => ∫ x, |b j x| ^ q j ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |(|a j x + b j x| ^ q j - |a j x| ^ q j)| ∂μ) atTop (𝓝 0) := by
  let D (j : ℕ) (x : X) := |(|a j x + b j x| ^ q j - |a j x| ^ q j)|
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C, hC, hbound⟩ := abs_sub_abs_rpow_add_le_uniform hQ hδ
  have hδM : δ * M ≤ ε / 2 := by
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
    nlinarith
  have hm (j : ℕ) : AEMeasurable (D j) μ := by
    have hP {f : X → ℝ} (hf : AEMeasurable f μ) :
        AEMeasurable (fun x => |f x| ^ q j) μ :=
      (continuous_abs.measurable.comp_aemeasurable hf).pow aemeasurable_const
    exact continuous_abs.measurable.comp_aemeasurable ((hP ((ha j).add (hb j))).sub (hP (ha j)))
  have hlim : Tendsto (fun j => C * ∫ x, |b j x| ^ q j ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hbzero
  filter_upwards [hlim.eventually_lt_const (half_pos hε)] with j hj
  have hI : Integrable (fun x => δ * |a j x| ^ q j + C * |b j x| ^ q j) μ :=
    ((haI j).const_mul δ).add ((hbI j).const_mul C)
  have hDI : Integrable (D j) μ := hI.mono' (hm j).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact hbound (q j) (hq j) (a j x) (b j x))
  have hDle := integral_mono hDI hI (fun x => hbound (q j) (hq j) (a j x) (b j x))
  rw [integral_add ((haI j).const_mul δ) ((hbI j).const_mul C),
    integral_const_mul, integral_const_mul] at hDle
  change dist (∫ x, D j x ∂μ) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hlead := mul_le_mul_of_nonneg_left (haB j) hδ.le
  linarith

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped Topology

namespace SobolevSharp

theorem tendsto_integral_variable_power_moving_reference
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {u vj : ℕ → X → ℝ} {v : X → ℝ} {q : ℕ → ℝ} {Q M L : ℝ}
    (hQ : 1 < Q) (hM : 0 ≤ M) (hq : ∀ j, q j ∈ Icc (1 : ℝ) Q)
    (hql : Tendsto q atTop (𝓝 Q)) (hu : ∀ j, AEMeasurable (u j) μ)
    (hvj : ∀ j, AEMeasurable (vj j) μ) (hv : AEMeasurable v μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (huI : ∀ j, Integrable (fun x => |u j x| ^ q j) μ)
    (huB : ∀ j, (∫ x, |u j x| ^ q j ∂μ) ≤ M)
    (huL : Tendsto (fun j => ∫ x, |u j x| ^ q j ∂μ) atTop (𝓝 L))
    (hvI : Integrable (fun x => |v x| ^ Q) μ)
    (hdI : ∀ j, Integrable (fun x => |v x - vj j x| ^ Q) μ)
    (hd0 : Tendsto (fun j => ∫ x, |v x - vj j x| ^ Q ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |u j x - vj j x| ^ q j ∂μ) atTop
      (𝓝 (L - ∫ x, |v x| ^ Q ∂μ)) := by
  let a (j : ℕ) (x : X) := u j x - v x
  let b (j : ℕ) (x : X) := v x - vj j x
  let W (x : X) := 1 + |v x| ^ Q
  have hWI : Integrable W μ := (integrable_const 1).add hvI
  have hvm (j : ℕ) : AEMeasurable (fun x => |v x| ^ q j) μ :=
    (continuous_abs.measurable.comp_aemeasurable hv).pow aemeasurable_const
  have hW (j : ℕ) (x : X) : |v x| ^ q j ≤ W x := by
    by_cases h : |v x| ≤ 1
    · have hq0 : 0 ≤ q j := zero_le_one.trans (hq j).1
      have hb : |v x| ^ q j ≤ 1 := by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) h hq0
      exact hb.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (hq j).2).trans
        (le_add_of_nonneg_left zero_le_one)
  have hvqI (j : ℕ) : Integrable (fun x => |v x| ^ q j) μ :=
    hWI.mono' (hvm j).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hW j x)
  have hvql : Tendsto (fun j => ∫ x, |v x| ^ q j ∂μ) atTop (𝓝 (∫ x, |v x| ^ Q ∂μ)) :=
    tendsto_integral_of_dominated_convergence W (fun j => (hvm j).aestronglyMeasurable) hWI
      (fun j => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hW j x)
      (Eventually.of_forall fun x => tendsto_const_nhds.rpow hql (Or.inr (zero_lt_one.trans hQ)))
  have ha (j : ℕ) : AEMeasurable (a j) μ := (hu j).sub hv
  have hb (j : ℕ) : AEMeasurable (b j) μ := hv.sub (hvj j)
  have ha0 : ∀ᵐ x ∂μ, Tendsto (fun j => a j x) atTop (𝓝 0) := hae.mono fun x hx => by
    simpa only [a, sub_self] using hx.sub (tendsto_const_nhds (x := v x))
  obtain ⟨C, hC, hscalar⟩ := abs_sub_abs_rpow_add_le_uniform hQ.le (show 0 < (1 : ℝ) from zero_lt_one)
  let A (j : ℕ) (x : X) := |a j x| ^ q j
  let B (j : ℕ) (x : X) := |u j x| ^ q j
  have hA (j : ℕ) (x : X) : A j x ≤ 2 * B j x + C * W x := by
    have h := (le_abs_self (A j x - B j x)).trans (by
      simpa only [A, B, a, sub_eq_add_neg, abs_neg, one_mul] using hscalar (q j) (hq j) (u j x) (-v x))
    linarith [mul_le_mul_of_nonneg_left (hW j x) hC]
  have hdom (j : ℕ) : Integrable (fun x => 2 * B j x + C * W x) μ :=
    ((huI j).const_mul 2).add (hWI.const_mul C)
  have hAI (j : ℕ) : Integrable (A j) μ :=
    (hdom j).mono' ((continuous_abs.measurable.comp_aemeasurable (ha j)).pow
      aemeasurable_const).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ A j x from Real.rpow_nonneg (abs_nonneg _) _)]
        exact hA j x)
  let N := 2 * M + C * ∫ x, W x ∂μ
  have hN0 : 0 ≤ N := add_nonneg (mul_nonneg zero_le_two hM)
    (mul_nonneg hC (integral_nonneg fun _ => add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) _)))
  have hN (j : ℕ) : (∫ x, A j x ∂μ) ≤ N := by
    refine (integral_mono (hAI j) (hdom j) (hA j)).trans ?_
    rw [integral_add ((huI j).const_mul 2) (hWI.const_mul C), integral_const_mul, integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (huB j) zero_le_two) (le_refl _)
  obtain ⟨hbI, hb0⟩ := tendsto_integral_varying_abs_rpow_of_tendsto_power_zero hQ hq hb hdI hd0
  have hperturb := tendsto_integral_variable_power_perturbation_zero hQ.le hN0 hq ha hb hAI hbI hN hb0
  have hsplit := tendsto_integral_variable_power_defect hQ.le hN0 hq hql ha hv ha0 hAI hvI hN
  let R (j : ℕ) (x : X) := |u j x - vj j x| ^ q j
  have hsum (j : ℕ) (x : X) : a j x + b j x = u j x - vj j x := by dsimp [a, b]; ring
  have href (j : ℕ) (x : X) : a j x + v x = u j x := sub_add_cancel _ _
  have hRI (j : ℕ) : Integrable (R j) μ := by
    have hbound (x : X) : R j x ≤ 2 * A j x + C * |b j x| ^ q j := by
      have h := hscalar (q j) (hq j) (a j x) (b j x)
      rw [hsum] at h
      dsimp only [R, A]
      linarith [le_abs_self (|u j x - vj j x| ^ q j - |a j x| ^ q j)]
    refine (((hAI j).const_mul 2).add ((hbI j).const_mul C)).mono' ?_ ?_
    · exact ((continuous_abs.measurable.comp_aemeasurable ((hu j).sub (hvj j))).pow
        aemeasurable_const).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (show 0 ≤ R j x from Real.rpow_nonneg (abs_nonneg _) _)]
        exact hbound x
  have hRsplit : Tendsto (fun j => (∫ x, R j x ∂μ) - ∫ x, A j x ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hperturb
    change |(∫ x, R j x ∂μ) - ∫ x, A j x ∂μ| ≤ _
    simp_rw [hsum]
    rw [← integral_sub (hRI j) (hAI j)]
    exact abs_integral_le_integral_abs
  have hAsplit : Tendsto (fun j => (∫ x, B j x ∂μ) - (∫ x, A j x ∂μ) -
      ∫ x, |v x| ^ q j ∂μ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hsplit
    change |(∫ x, B j x ∂μ) - (∫ x, A j x ∂μ) - ∫ x, |v x| ^ q j ∂μ| ≤ _
    simp_rw [href]
    have hBI : Integrable (B j) μ := huI j
    rw [← integral_sub hBI (hAI j)]
    change |(∫ x, (B j - A j) x ∂μ) - ∫ x, |v x| ^ q j ∂μ| ≤ _
    rw [← integral_sub (hBI.sub (hAI j)) (hvqI j)]
    exact abs_integral_le_integral_abs
  have hfinal := ((huL.sub hvql).sub hAsplit).add hRsplit
  rw [sub_zero, add_zero] at hfinal
  convert hfinal using 1
  ext j
  change (∫ x, R j x ∂μ) = ((∫ x, B j x ∂μ) - ∫ x, |v x| ^ q j ∂μ) -
    ((∫ x, B j x ∂μ) - (∫ x, A j x ∂μ) - ∫ x, |v x| ^ q j ∂μ) +
    ((∫ x, R j x ∂μ) - ∫ x, A j x ∂μ)
  ring

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace SobolevSharp

theorem integral_weighted_measure_sub {X : Type*} [MeasurableSpace X]
    {μ ρ : Measure X} [IsFiniteMeasure ρ] (hρ : ρ ≤ μ) {w g : X → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hI : Integrable (fun x => w x * g x) μ) :
    (∫ x, g x ∂(μ - ρ).withDensity (fun x => ENNReal.ofReal (w x))) =
      (∫ x, w x * g x ∂μ) - ∫ x, w x * g x ∂ρ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
  have hsplit := integral_add_measure (hI.mono_measure (Measure.sub_le (μ := μ) (ν := ρ)))
    (hI.mono_measure hρ)
  rw [Measure.sub_add_cancel_of_le hρ] at hsplit
  linarith

theorem weighted_defect_apply_of_eq_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {w : X → ℝ≥0∞} {U T : Set X}
    (hT : MeasurableSet T) (hTU : T ⊆ U) (hw : ∀ x ∈ U, w x = 1) :
    μ.withDensity w T = μ T := by
  have heq : w =ᵐ[μ.restrict T] (1 : X → ℝ≥0∞) :=
    (ae_restrict_iff' hT).mpr (Eventually.of_forall fun x hx => hw x (hTU hx))
  calc
    μ.withDensity w T = ∫⁻ x, w x ∂μ.restrict T := withDensity_apply _ hT
    _ = ∫⁻ x, (1 : X → ℝ≥0∞) x ∂μ.restrict T := lintegral_congr_ae heq
    _ = μ.withDensity 1 T := (withDensity_apply _ hT).symm
    _ = μ T := by rw [withDensity_one]

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped Topology

namespace SobolevSharp

theorem tendsto_integral_variable_power_masked_reference
    {m : ℕ} {u vj : ℕ → TestSpace m → ℝ} {v w : TestSpace m → ℝ}
    {q : ℕ → ℝ} {Q M L : ℝ} (hQ : 1 < Q) (hM : 0 ≤ M) (hq : ∀ j, q j ∈ Icc (1 : ℝ) Q)
    (hql : Tendsto q atTop (𝓝 Q)) (hu : ∀ j, AEMeasurable (u j) volume)
    (hvj : ∀ j, AEMeasurable (vj j) volume) (hv : AEMeasurable v volume)
    (hae : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hw : Measurable w) (hwc : HasCompactSupport w) (hwB : ∀ x, |w x| ≤ 1)
    (huI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (huB : ∀ j, (∫ x, |u j x| ^ q j) ≤ M)
    (huL : Tendsto (fun j => ∫ x, |w x * u j x| ^ q j) atTop (𝓝 L))
    (hvI : Integrable (fun x => |v x| ^ Q))
    (hdI : ∀ j, Integrable (fun x => |v x - vj j x| ^ Q))
    (hd0 : Tendsto (fun j => ∫ x, |v x - vj j x| ^ Q) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |w x * (u j x - vj j x)| ^ q j) atTop
      (𝓝 (L - ∫ x, |w x * v x| ^ Q)) := by
  obtain ⟨K, hK, hKout⟩ := exists_compact_iff_hasCompactSupport.mpr hwc
  let μ : Measure (TestSpace m) := volume
  let part : Measure (TestSpace m) := μ.restrict K
  let _ : IsFiniteMeasure part := ⟨by
    change μ.restrict K univ < ⊤
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hK.measure_lt_top⟩
  have hmask {r : ℝ} (hr : 0 ≤ r) (g : TestSpace m → ℝ) (x : TestSpace m) :
      |w x * g x| ^ r ≤ |g x| ^ r := by
    rw [abs_mul]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hwB x) (abs_nonneg (g x))) hr
  have hmeas {g : TestSpace m → ℝ} (hg : AEMeasurable g μ) (r : ℝ) :
      AEMeasurable (fun x => |w x * g x| ^ r) μ :=
    (continuous_abs.measurable.comp_aemeasurable (hw.aemeasurable.mul hg)).pow aemeasurable_const
  have hI {g : TestSpace m → ℝ} {r : ℝ} (hr : 0 ≤ r) (hg : AEMeasurable g μ)
      (hgI : Integrable (fun x => |g x| ^ r) μ) : Integrable (fun x => |w x * g x| ^ r) μ :=
    hgI.mono' (hmeas hg r).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hmask hr g x)
  have hrestrict {g : TestSpace m → ℝ} {r : ℝ} (hr : 0 < r) :
      (∫ x, |w x * g x| ^ r ∂part) = ∫ x, |w x * g x| ^ r ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hKout x hx, zero_mul, abs_zero, Real.zero_rpow hr.ne']
  have hdlim : Tendsto (fun j => ∫ x, |w x * (v x - vj j x)| ^ Q ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun j => ?_) hd0
    exact integral_mono (hI (zero_le_one.trans hQ.le) (hv.sub (hvj j)) (hdI j)) (hdI j)
      (hmask (zero_le_one.trans hQ.le) _)
  have hq0 (j : ℕ) : 0 < q j := zero_lt_one.trans_le (hq j).1
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hlimit := tendsto_integral_variable_power_moving_reference (μ := part)
    (u := fun j x => w x * u j x) (vj := fun j x => w x * vj j x) (v := fun x => w x * v x)
    hQ hM hq hql (fun j => (hw.aemeasurable.mul (hu j)).mono_measure Measure.restrict_le_self)
    (fun j => (hw.aemeasurable.mul (hvj j)).mono_measure Measure.restrict_le_self)
    ((hw.aemeasurable.mul hv).mono_measure Measure.restrict_le_self)
    ((ae_restrict_of_ae hae).mono fun x hx => tendsto_const_nhds.mul hx)
    (fun j => (hI (hq0 j).le (hu j) (huI j)).integrableOn)
    (fun j => by
      rw [hrestrict (hq0 j)]
      exact (integral_mono (hI (hq0 j).le (hu j) (huI j)) (huI j) (hmask (hq0 j).le _)).trans (huB j))
    (by simpa only [hrestrict (hq0 _)] using huL)
    (hI hQ0.le hv hvI).integrableOn
    (fun j => by
      have hmaskI : IntegrableOn (fun x => |w x * (v x - vj j x)| ^ Q) K μ :=
        (hI hQ0.le (hv.sub (hvj j)) (hdI j)).integrableOn
      change Integrable (fun x => |w x * (v x - vj j x)| ^ Q) part at hmaskI
      simpa only [mul_sub] using hmaskI)
    (by simpa only [← mul_sub, hrestrict hQ0] using hdlim)
  simpa only [← mul_sub, hrestrict (hq0 _), hrestrict hQ0] using hlimit

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem tendsto_critical_residual_mass_weighted_defect
    {m : ℕ} {u vj : ℕ → TestSpace m → ℝ} {v ξ χ : TestSpace m → ℝ}
    {q : ℕ → ℝ} {Q : ℝ} (hQ : 1 < Q) (hq : ∀ j, q j ∈ Icc (1 : ℝ) Q)
    (hql : Tendsto q atTop (𝓝 Q)) (hu : ∀ j, AEMeasurable (u j) volume)
    (hvj : ∀ j, AEMeasurable (vj j) volume) (hv : AEMeasurable v volume)
    (hae : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hξ : Continuous ξ) (hξc : HasCompactSupport ξ) (hξB : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (hχ : Continuous χ) (hχB : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (huI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (huB : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (hvI : Integrable (fun x => |v x| ^ Q))
    (hdI : ∀ j, Integrable (fun x => |v x - vj j x| ^ Q))
    (hd0 : Tendsto (fun j => ∫ x, |v x - vj j x| ^ Q) atTop (𝓝 0))
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (huI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (huB j)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (OnePoint (TestSpace m))).comap ((↑) : TestSpace m → OnePoint (TestSpace m))
    let ρ := (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (|v x| ^ Q))
    let δ := (μ - ρ).withDensity (fun x => ENNReal.ofReal (ξ x ^ Q))
    Tendsto (fun j => ∫ x, |χ x * (ξ x * (u j x - vj j x))| ^ q j) atTop
      (𝓝 (∫ x, χ x ^ Q ∂δ)) := by
  intro μ ρ δ
  let w (x : TestSpace m) := ξ x * χ x
  let i : TestSpace m → OnePoint (TestSpace m) := (↑)
  have hi : MeasurableEmbedding i := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let _ : IsFiniteMeasure μ := ⟨by
    change (ν : Measure (OnePoint (TestSpace m))).comap i univ < ⊤
    rw [hi.comap_apply]
    exact measure_lt_top _ _⟩
  let _ : IsFiniteMeasure ρ := ⟨by
    change (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (|v x| ^ Q)) univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hvI (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_lt_top⟩
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hw : Continuous w := hξ.mul hχ
  have hwc : HasCompactSupport w := hξc.mul_right
  have hwB (x : TestSpace m) : w x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hξB x).1 (hχB x).1, mul_le_one₀ (hξB x).2 (hχB x).1 (hχB x).2⟩
  have hρ : ρ ≤ μ := criticalMassLimit_ge_density hQ0 hql hu hae huI huB hvI hν
  have huL := tendsto_critical_cutoff_mass_finite_part hQ0
    (fun j => zero_lt_one.trans_le (hq j).1) hql huI huB hν hw hwc hwB
  have hlim := tendsto_integral_variable_power_masked_reference hQ zero_le_one hq hql hu hvj hv hae
    hw.measurable hwc (fun x => by simpa only [abs_of_nonneg (hwB x).1] using (hwB x).2)
    huI (fun j => (huB j).le) huL hvI hdI hd0
  have hpow (x : TestSpace m) : ξ x ^ Q * χ x ^ Q = w x ^ Q :=
    (Real.mul_rpow (hξB x).1 (hχB x).1).symm
  have hI : Integrable (fun x => ξ x ^ Q * χ x ^ Q) μ := by
    simp_rw [hpow]
    exact (hw.rpow_const (fun _ => Or.inr hQ0.le)).integrable_of_hasCompactSupport (hwc.rpow_const hQ0.ne')
  have hδeq : (∫ x, χ x ^ Q ∂δ) = (∫ x, w x ^ Q ∂μ) - ∫ x, |w x * v x| ^ Q := by
    change (∫ x, χ x ^ Q ∂(μ - ρ).withDensity (fun x => ENNReal.ofReal (ξ x ^ Q))) = _
    rw [integral_weighted_measure_sub hρ (hξ.measurable.pow measurable_const)
      (fun x => Real.rpow_nonneg (hξB x).1 _) hI]
    simp_rw [hpow]
    change (∫ x, w x ^ Q ∂μ) - (∫ x, w x ^ Q ∂(volume : Measure (TestSpace m)).withDensity
      (fun x => ENNReal.ofReal (|v x| ^ Q))) = _
    have hvm : AEMeasurable (fun x => ENNReal.ofReal (|v x| ^ Q)) volume :=
      ((continuous_abs.measurable.comp_aemeasurable hv).pow aemeasurable_const).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hvm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (|v x| ^ Q)).toReal • w x ^ Q = |w x * v x| ^ Q
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _), smul_eq_mul, abs_mul,
        abs_of_nonneg (hwB x).1, Real.mul_rpow (hwB x).1 (abs_nonneg _), mul_comm]
  rw [hδeq]
  convert hlim using 1
  ext j
  congr 1
  ext x
  rw [← mul_assoc, mul_comm (χ x) (ξ x)]

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

theorem normalizedDisplacementEnergy_sub_le {m : ℕ} {u v : TestSpace m → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    {p s : ℝ} (hp : 1 < p) (hs : s ∈ Ioo (0 : ℝ) 1) :
    normalizedDisplacementEnergy p s (u - v) ≤ (1 / 2 : ℝ) ^ (1 - p) *
      (normalizedDisplacementEnergy p s u + normalizedDisplacementEnergy p s v) := by
  let C := (1 / 2 : ℝ) ^ (1 - p)
  let ν := (volume : Measure (TestSpace m)).prod (volume : Measure (TestSpace m))
  let U := orderedDisplacementKernel u p s
  let V := orderedDisplacementKernel v p s
  let W := orderedDisplacementKernel (u - v) p s
  have hUI : Integrable U ν := integrable_ordered_displacement_kernel hu huc hp hs.1 hs.2
  have hVI : Integrable V ν := integrable_ordered_displacement_kernel hv hvc hp hs.1 hs.2
  have hWI : Integrable W ν := integrable_ordered_displacement_kernel (hu.sub hv) (huc.sub hvc) hp hs.1 hs.2
  have hpoint (z : TestSpace m × TestSpace m) : W z ≤ C * U z + C * V z := by
    let a := u (z.1 + z.2) - u z.1
    let b := v (z.1 + z.2) - v z.1
    let D := ‖z.2‖ ^ ((m : ℝ) + 1 + s * p)
    have hD : 0 ≤ D := Real.rpow_nonneg (norm_nonneg _) _
    have heq : (u - v) (z.1 + z.2) - (u - v) z.1 = a + (-b) := by
      simp only [Pi.sub_apply, a, b]
      ring
    have h := div_le_div_of_nonneg_right
      (abs_add_rpow_le_weighted hp.le (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) a (-b)) hD
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    change |(u - v) (z.1 + z.2) - (u - v) z.1| ^ p / D ≤ C * (|a| ^ p / D) + C * (|b| ^ p / D)
    rw [heq]
    simpa only [abs_neg, C, div_eq_mul_inv, add_mul, mul_assoc] using h
  have hbound := integral_mono hWI ((hUI.const_mul C).add (hVI.const_mul C)) hpoint
  change (∫ z, W z ∂ν) ≤ ∫ z, C * U z + C * V z ∂ν at hbound
  rw [integral_add (hUI.const_mul C) (hVI.const_mul C), integral_const_mul, integral_const_mul,
    ← integral_displacement_eq_prod hWI, ← integral_displacement_eq_prod hUI,
    ← integral_displacement_eq_prod hVI] at hbound
  unfold normalizedDisplacementEnergy
  refine (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hs.2.le)).trans_eq ?_
  ring

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

theorem integral_localized_gradient_rpow_le
    {m : ℕ} {f ξ : TestSpace m → ℝ} (hf : ContDiff ℝ ∞ f) (hξ : ContDiff ℝ ∞ ξ)
    (hξc : HasCompactSupport ξ) (hξB : ∀ x, |ξ x| ≤ 1) {K : Set (TestSpace m)}
    (hK : IsCompact K) (hKξ : tsupport ξ ⊆ K) {p B : ℝ} (hp : 1 < p) (hB : 0 ≤ B)
    (hξG : ∀ x, ‖fderiv ℝ ξ x‖ ≤ B) (hfG : Integrable (fun x => ‖fderiv ℝ f x‖ ^ p)) :
    (∫ x, ‖fderiv ℝ (ξ * f) x‖ ^ p) ≤ (1 / 2 : ℝ) ^ (1 - p) *
      ((∫ x, ‖fderiv ℝ f x‖ ^ p) + B ^ p * ∫ x in K, |f x| ^ p) := by
  let μ : Measure (TestSpace m) := volume
  let C := (1 / 2 : ℝ) ^ (1 - p)
  let U (x : TestSpace m) := ‖fderiv ℝ f x‖ ^ p
  let V (x : TestSpace m) := |f x| ^ p
  let W (x : TestSpace m) := ‖fderiv ℝ (ξ * f) x‖ ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hBp : 0 ≤ B ^ p := Real.rpow_nonneg hB _
  have hWI : Integrable W μ := by
    have hW : Continuous W := ((hξ.mul hf).continuous_fderiv (by simp)).norm.rpow_const
      (fun _ => Or.inr hp0.le)
    have hprod : HasCompactSupport (ξ * f) := hξc.mul_right
    exact hW.integrable_of_hasCompactSupport ((hprod.fderiv ℝ).norm.rpow_const hp0.ne')
  have hVI : IntegrableOn V K μ :=
    (hf.continuous.abs.rpow_const (fun _ => Or.inr hp0.le)).continuousOn.integrableOn_compact hK
  have hpoint (x : TestSpace m) : W x ≤ C * U x + C * B ^ p * K.indicator V x := by
    by_cases hx : x ∈ K
    · let A := ‖fderiv ℝ f x‖
      let F := |f x| * B
      have hA : 0 ≤ A := norm_nonneg _
      have hF : 0 ≤ F := mul_nonneg (abs_nonneg _) hB
      have hnorm : ‖fderiv ℝ (ξ * f) x‖ ≤ A + F := by
        rw [fderiv_mul (hξ.differentiable (by simp) x) (hf.differentiable (by simp) x)]
        exact (norm_add_le _ _).trans (add_le_add
          ((norm_smul_le (ξ x) (fderiv ℝ f x)).trans (by
            simpa only [Real.norm_eq_abs, one_mul] using mul_le_mul_of_nonneg_right (hξB x) hA))
          ((norm_smul_le (f x) (fderiv ℝ ξ x)).trans (by
            simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_left (hξG x) (abs_nonneg (f x)))))
      have hpow := abs_add_rpow_le_weighted hp.le
        (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) A F
      have h := (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le).trans (by
        simpa only [abs_of_nonneg (add_nonneg hA hF)] using hpow)
      simpa only [W, U, V, C, indicator_of_mem hx, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        abs_of_nonneg hA, abs_of_nonneg hF, F, A, Real.mul_rpow (abs_nonneg _) hB,
        mul_assoc, mul_comm (B ^ p) (|f x| ^ p)] using h
    · have hnot : x ∉ tsupport (ξ * f) := fun h => hx (hKξ (tsupport_mul_subset_left h))
      have hzero : fderiv ℝ (ξ * f) x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h => hnot (tsupport_fderiv_subset ℝ h)
      have hW : W x = 0 := by simp only [W, hzero, norm_zero, Real.zero_rpow hp0.ne']
      rw [hW, indicator_of_notMem hx, mul_zero, add_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hbound := integral_mono hWI ((hfG.const_mul C).add
    ((hVI.integrable_indicator hK.isClosed.measurableSet).const_mul (C * B ^ p))) hpoint
  change (∫ x, W x ∂μ) ≤ ∫ x, C * U x + C * B ^ p * K.indicator V x ∂μ at hbound
  rw [integral_add (hfG.const_mul C)
    ((hVI.integrable_indicator hK.isClosed.measurableSet).const_mul (C * B ^ p)),
    integral_const_mul, integral_const_mul, integral_indicator hK.isClosed.measurableSet] at hbound
  refine hbound.trans_eq ?_
  simp only [C, V, mul_add, mul_assoc]

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

theorem critical_density_integral_eq_one_of_smooth_local_residual
    {m : ℕ} {u vj : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    {q s : ℕ → ℝ} {p Q s₀ c : ℝ} (hp : 1 < p) (hpQ : p < Q) (hc : 0 < c)
    (hs₀ : 0 < s₀) (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hq : ∀ j, q j ∈ Icc (1 : ℝ) Q) (hql : Tendsto q atTop (𝓝 Q))
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (hvj : ∀ j, ContDiff ℝ ∞ (vj j))
    (hv : AEMeasurable v volume) (hae : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (huI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (huB : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (hvI : Integrable (fun x => |v x| ^ Q))
    (hdI : ∀ j, Integrable (fun x => |v x - vj j x| ^ Q))
    (hd0 : Tendsto (fun j => ∫ x, |v x - vj j x| ^ Q) atTop (𝓝 0))
    (hcoercive : ∀ (j : ℕ) (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      c * (∫ x, |f x| ^ q j) ^ (p / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (huI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (huB j)) atTop (𝓝 ν))
    (hν0 : ∀ z, (ν : Measure (OnePoint (TestSpace m))) {z} = 0)
    {U : ℕ → Set (TestSpace m)} (hU : ∀ i, MeasurableSet (U i)) (hcover : (⋃ i, U i) = univ)
    (hξ : ∀ i, ∃ ξ : TestSpace m → ℝ, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧
      (∀ x, ξ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ U i, ξ x = 1) ∧
      Tendsto (fun j => ∫ x, |ξ x * (u j x - vj j x)| ^ p) atTop (𝓝 0) ∧
      ∃ M > 0, ∀ j, normalizedDisplacementEnergy p (s j) (ξ * (u j - vj j)) ≤ M) :
    (∫ x, |v x| ^ Q) = 1 := by
  let embed : TestSpace m → OnePoint (TestSpace m) := (↑)
  let μ := (ν : Measure (OnePoint (TestSpace m))).comap embed
  let ρ := (volume : Measure (TestSpace m)).withDensity (fun x => ENNReal.ofReal (|v x| ^ Q))
  have hembed : MeasurableEmbedding embed := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let _ : IsFiniteMeasure μ := ⟨by
    change (ν : Measure (OnePoint (TestSpace m))).comap embed univ < ⊤
    rw [hembed.comap_apply]
    exact measure_lt_top _ _⟩
  have hQ : 1 < Q := hp.trans hpQ
  have hρ : ρ ≤ μ := criticalMassLimit_ge_density (zero_lt_one.trans hQ) hql
    (fun j => (hu j).continuous.aemeasurable) hae huI huB hvI hν
  have hlocal (i : ℕ) : ∃ η : Measure (TestSpace m), IsFiniteMeasure η ∧
      (μ - ρ) (U i ∩ {x | η {x} = 0}) = 0 := by
    obtain ⟨ξ, hξsmooth, hξc, hξB, hξone, hsmall, M, hM, hE⟩ := hξ i
    let δ := (μ - ρ).withDensity (fun x => ENNReal.ofReal (ξ x ^ Q))
    have hδ_le : δ ≤ μ := by
      refine le_trans ?_ (Measure.sub_le (μ := μ) (ν := ρ))
      calc
        δ ≤ (μ - ρ).withDensity 1 := withDensity_mono (Eventually.of_forall fun x => by
          change ENNReal.ofReal (ξ x ^ Q) ≤ 1
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by
            simpa only [Real.one_rpow] using Real.rpow_le_rpow (hξB x).1 (hξB x).2 (zero_lt_one.trans hQ).le))
        _ = μ - ρ := withDensity_one
    let _ : IsFiniteMeasure δ := isFiniteMeasure_of_le μ hδ_le
    obtain ⟨η, hη, hδ⟩ := residual_critical_measure_supported_on_atoms δ
      (u := fun j => ξ * (u j - vj j))
      (fun j => hξsmooth.mul ((hu j).sub (hvj j))) (fun _ => hξc.mul_right)
      hp hpQ hc hM hs₀ hs hss₀ hql hsmall hE hcoercive
      (fun χ hχ _ hχB => tendsto_critical_residual_mass_weighted_defect hQ hq hql
        (fun j => (hu j).continuous.aemeasurable) (fun j => (hvj j).continuous.aemeasurable) hv hae
        hξsmooth.continuous hξc hξB hχ.continuous hχB huI huB hvI hdI hd0 hν)
    let _ : IsFiniteMeasure η := hη
    have hT : MeasurableSet {x | η {x} = 0} := by
      have heq : {x | η {x} = 0} = {x | 0 < η {x}}ᶜ := by
        ext x
        simp [pos_iff_ne_zero]
      rw [heq]
      exact (countable_positive_singleton_mass η).measurableSet.compl
    refine ⟨η, hη, ?_⟩
    have hsame : δ (U i ∩ {x | η {x} = 0}) = (μ - ρ) (U i ∩ {x | η {x} = 0}) :=
      weighted_defect_apply_of_eq_one (μ - ρ) ((hU i).inter hT) inter_subset_left (fun x hx => by
        rw [hξone x hx, Real.one_rpow, ENNReal.ofReal_one])
    exact hsame.symm.trans (measure_mono_null inter_subset_right hδ)
  choose comparison hfinite hdefect using hlocal
  exact critical_density_integral_eq_one_of_local_defect hvI
    (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _) hν0 hρ hcover comparison hfinite hdefect

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace SobolevSharp

theorem tendsto_integralOn_abs_sub_rpow_of_tendsto_localBallLp {m : ℕ} (p : ℝ≥0)
    (hp : 0 < p) [Fact (1 ≤ (p : ℝ≥0∞))] (R : ℝ) {u : ℕ → TestSpace m → ℝ}
    (hu : ∀ j, Continuous (u j)) {v : TestSpace m → ℝ}
    {F : Lp ℝ (p : ℝ≥0∞) (localBallMeasure m R)}
    (hv : ⇑F =ᵐ[localBallMeasure m R] fun x => v x)
    (h : Tendsto (fun j => localBallLp p R (hu j)) atTop (𝓝 F)) :
    (∀ j, IntegrableOn (fun x => |u j x - v x| ^ (p : ℝ)) (closedBall (0 : TestSpace m) R)) ∧
      Tendsto (fun j => ∫ x in closedBall (0 : TestSpace m) R, |u j x - v x| ^ (p : ℝ)) atTop (𝓝 0) := by
  let K := closedBall (0 : TestSpace m) R
  let μ := localBallMeasure m R
  let U (j : ℕ) := localBallLp p R (hu j)
  let g (j : ℕ) (x : K) := u j x - v x
  have hK : MeasurableSet K := isClosed_closedBall.measurableSet
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp
  have hG (j : ℕ) : (⇑(U j) - ⇑F) =ᵐ[μ] g j := (coeFn_localBallLp p R (hu j)).sub hv
  have hmem (j : ℕ) : MemLp (g j) (p : ℝ≥0∞) μ :=
    MemLp.ae_eq ((Lp.coeFn_sub (U j) F).trans (hG j)) (Lp.memLp (U j - F))
  have hI (j : ℕ) : Integrable (fun x => ‖g j x‖ ^ (p : ℝ)) μ := by
    simpa only [ENNReal.coe_toReal] using (hmem j).integrable_norm_rpow
      (by exact_mod_cast hp.ne') ENNReal.coe_ne_top
  refine ⟨fun j => ?_, ?_⟩
  · apply (integrableOn_iff_comap_subtypeVal hK).mpr
    change Integrable (fun x : K => |u j x - v x| ^ (p : ℝ)) μ
    simpa only [g, Real.norm_eq_abs] using hI j
  have hd : Tendsto (fun j => dist (U j) F) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp h
  have hpow := hd.rpow_const (Or.inr hp0.le)
  rw [Real.zero_rpow hp0.ne'] at hpow
  have heq (j : ℕ) : dist (U j) F ^ (p : ℝ) =
      ∫ x in K, |u j x - v x| ^ (p : ℝ) := by
    rw [Lp.dist_def, eLpNorm_congr_ae (hG j), toReal_eLpNorm_eq_rpow_integral hp (hI j),
      ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    simpa only [g, μ, localBallMeasure, K, Real.norm_eq_abs] using
      integral_subtype_comap (μ := (volume : Measure (TestSpace m))) hK
        (fun x : TestSpace m => |u j x - v x| ^ (p : ℝ))
  exact hpow.congr' (Eventually.of_forall heq)

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SobolevSharp

theorem tendsto_integral_masked_residual_rpow_zero
    {m : ℕ} {u vj : ℕ → TestSpace m → ℝ} {v ξ : TestSpace m → ℝ} {K : Set (TestSpace m)}
    {p Q : ℝ} (hp : 1 < p) (hpQ : p < Q) (hK : IsCompact K)
    (hξ : Measurable ξ) (hξB : ∀ x, |ξ x| ≤ 1) (hξ0 : ∀ x ∉ K, ξ x = 0)
    (hu : ∀ j, AEMeasurable (u j) volume) (hvj : ∀ j, AEMeasurable (vj j) volume)
    (hv : AEMeasurable v volume)
    (huI : ∀ j, IntegrableOn (fun x => |u j x - v x| ^ p) K)
    (hu0 : Tendsto (fun j => ∫ x in K, |u j x - v x| ^ p) atTop (𝓝 0))
    (hvI : ∀ j, Integrable (fun x => |v x - vj j x| ^ Q))
    (hv0 : Tendsto (fun j => ∫ x, |v x - vj j x| ^ Q) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, |ξ x * (u j x - vj j x)| ^ p) atTop (𝓝 0) := by
  let μ : Measure (TestSpace m) := volume
  let part := μ.restrict K
  let _ : IsFiniteMeasure part := ⟨by
    change μ.restrict K univ < ⊤
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hK.measure_lt_top⟩
  let A (j : ℕ) (x : TestSpace m) := |u j x - v x| ^ p
  let B (j : ℕ) (x : TestSpace m) := |v x - vj j x| ^ p
  let D (j : ℕ) (x : TestSpace m) := |ξ x * (u j x - vj j x)| ^ p
  let C := (1 / 2 : ℝ) ^ (1 - p)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 1 < Q := hp.trans hpQ
  have hQmass : Tendsto (fun j => ∫ x, |v x - vj j x| ^ Q ∂part) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (fun j => setIntegral_le_integral (hvI j)
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hv0
  obtain ⟨hBI, hB0⟩ := tendsto_integral_varying_abs_rpow_of_tendsto_power_zero (μ := part)
    (q := fun _ => p) hQ (fun _ => ⟨hp.le, hpQ.le⟩)
    (fun j => (hv.sub (hvj j)).mono_measure Measure.restrict_le_self)
    (fun j => (hvI j).integrableOn) hQmass
  have hpoint (j : ℕ) (x : TestSpace m) : D j x ≤ C * A j x + C * B j x := by
    have hb : |ξ x * (u j x - vj j x)| ≤ |u j x - vj j x| := by
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hξB x) (abs_nonneg (u j x - vj j x))
    refine (Real.rpow_le_rpow (abs_nonneg _) hb hp0.le).trans ?_
    have heq : u j x - v x + (v x - vj j x) = u j x - vj j x := by ring
    have h := abs_add_rpow_le_weighted hp.le (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1)
      (u j x - v x) (v x - vj j x)
    rw [heq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact h
  have hh (j : ℕ) : (∫ x, D j x) = ∫ x, D j x ∂part := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp only [D, hξ0 x hx, zero_mul, abs_zero, Real.zero_rpow hp0.ne']
  have hbound (j : ℕ) : (∫ x, D j x ∂part) ≤ C * (∫ x, A j x ∂part) + C * ∫ x, B j x ∂part := by
    have hAI : Integrable (A j) part := huI j
    have hB : Integrable (B j) part := hBI j
    have hDI : Integrable (D j) part := by
      have hDm : AEMeasurable (D j) μ :=
        (continuous_abs.measurable.comp_aemeasurable (hξ.aemeasurable.mul ((hu j).sub (hvj j)))).pow
          aemeasurable_const
      refine ((hAI.const_mul C).add (hB.const_mul C)).mono'
        (hDm.mono_measure Measure.restrict_le_self).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ D j x from Real.rpow_nonneg (abs_nonneg _) _)]
      exact hpoint j x
    have h := integral_mono hDI ((hAI.const_mul C).add (hB.const_mul C)) (hpoint j)
    change (∫ x, D j x ∂part) ≤ ∫ x, C * A j x + C * B j x ∂part at h
    rw [integral_add (hAI.const_mul C) (hB.const_mul C), integral_const_mul, integral_const_mul] at h
    exact h
  change Tendsto (fun j => ∫ x, D j x) atTop (𝓝 0)
  simp_rw [hh]
  refine squeeze_zero (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) hbound ?_
  simpa only [A, B, Pi.sub_apply, part, μ, mul_zero, add_zero] using
    ((tendsto_const_nhds (x := C)).mul hu0).add ((tendsto_const_nhds (x := C)).mul hB0)

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff

namespace SobolevSharp

theorem exists_uniform_normalized_energy_of_cutoff_error
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (u j))
    (huc : ∀ j, HasCompactSupport (u j)) {χ ψ : TestSpace m → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ) (hχc : HasCompactSupport χ)
    (hψc : HasCompactSupport (ψ - 1)) {p M A : ℝ} (hp : 1 < p) {s : ℕ → ℝ}
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hE : ∀ j, normalizedDisplacementEnergy p (s j) (u j) ≤ M)
    (hpart : ∀ x, 0 ≤ χ x ∧ 0 ≤ ψ x ∧ χ x ^ p + ψ x ^ p = 1)
    (herr : ∀ᶠ j in atTop, cutoffDisplacementError p (s j) (u j) χ ψ ≤ A) :
    ∃ B > 0, ∀ j, normalizedDisplacementEnergy p (s j) (χ * u j) ≤ B := by
  let C := (1 / 2 : ℝ) ^ (1 - p)
  let E (j : ℕ) := normalizedDisplacementEnergy p (s j) (χ * u j)
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hevent : ∀ᶠ j in atTop, E j ≤ C * M + C * A := by
    filter_upwards [herr] with j hj
    have hb := normalized_displacement_energy_localization (hu j) (huc j) hχ hψ hχc hψc hp
      (hs j) (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) hpart
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hb
    have hψ0 : 0 ≤ ∫ h, displacementKernel (ψ * u j) p (s j) h := integral_nonneg fun h =>
      div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg h) _)
    have he : E j ≤ (1 - s j) * ((∫ h, displacementKernel (χ * u j) p (s j) h) +
        ∫ h, displacementKernel (ψ * u j) p (s j) h) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hψ0) (sub_nonneg.mpr (hs j).2.le)
    exact (he.trans hb).trans (add_le_add (mul_le_mul_of_nonneg_left (hE j) hC)
      (mul_le_mul_of_nonneg_left hj hC))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  let B := max (C * M + C * A) (∑ j ∈ Finset.range N, |E j|) + 1
  have hsum : 0 ≤ ∑ j ∈ Finset.range N, |E j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, by dsimp only [B]; linarith [le_max_right (C * M + C * A) (∑ j ∈ Finset.range N, |E j|)],
    fun j => ?_⟩
  by_cases hj : N ≤ j
  · exact (hN j hj).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  · have hjN : j ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hj)
    have hsumj : |E j| ≤ ∑ i ∈ Finset.range N, |E i| :=
      Finset.single_le_sum (fun i _ => abs_nonneg (E i)) hjN
    exact (le_abs_self _).trans (hsumj.trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)))

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace SobolevSharp

theorem exists_uniform_normalized_energy_of_localized_smoothing
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} (hu : ∀ j, ContDiff ℝ ∞ (u j))
    {χ : TestSpace m → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχB : ∀ x, |χ x| ≤ 1) {p Q s₀ A M : ℝ} (hp : 1 < p) (hpQ : p < Q) (hs₀ : 0 < s₀)
    {s : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hI : ∀ j, Integrable (fun x => |u j x| ^ Q))
    (hMmass : ∀ j, (∫ x, |u j x| ^ Q) ≤ M)
    (hGI : ∀ j, Integrable (fun x => ‖fderiv ℝ (u j) x‖ ^ p))
    (hG : ∀ j, (∫ x, ‖fderiv ℝ (u j) x‖ ^ p) ≤ A) :
    ∃ B > 0, ∀ j, normalizedDisplacementEnergy p (s j) (χ * u j) ≤ B := by
  let K := tsupport χ
  let μ : Measure (TestSpace m) := volume
  let part := μ.restrict K
  have hK : IsCompact K := hχc
  let _ : IsFiniteMeasure part := ⟨by
    change μ.restrict K univ < ⊤
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hK.measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := hp0.trans hpQ
  have hr : 0 < p / Q := div_pos hp0 hQ
  obtain ⟨D, hD⟩ := (hχc.fderiv ℝ).exists_bound_of_continuous (hχ.continuous_fderiv (by simp))
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  let C := (1 / 2 : ℝ) ^ (1 - p)
  let N := M ^ (p / Q) * (part.real univ) ^ (1 - p / Q)
  have hC : 0 ≤ C := Real.rpow_nonneg (by norm_num) _
  have hN (j : ℕ) : (∫ x in K, |u j x| ^ p) ≤ N := by
    have h := integral_abs_rpow_le_holder (μ := part)
      ((hu j).continuous.aemeasurable : AEMeasurable (u j) part) hp0 hpQ (hI j).integrableOn
    have hpow : (∫ x, |u j x| ^ Q ∂part) ^ (p / Q) ≤ M ^ (p / Q) :=
      Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
        ((setIntegral_le_integral (hI j) (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)).trans
          (hMmass j)) hr.le
    exact h.trans (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  have hχM (j : ℕ) : (∫ x, |(χ * u j) x| ^ p) ≤ N := by
    have heq : (∫ x in K, |(χ * u j) x| ^ p) = ∫ x, |(χ * u j) x| ^ p := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      simp only [Pi.mul_apply, image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero, Real.zero_rpow hp0.ne']
    rw [← heq]
    refine (integral_mono
      (integrable_abs_rpow_of_hasCompactSupport (hχ.mul (hu j)).continuous hχc.mul_right hp0).integrableOn
      (((hu j).continuous.abs.rpow_const (fun _ => Or.inr hp0.le)).continuousOn.integrableOn_compact hK)
      (fun x => ?_)).trans (hN j)
    rw [abs_mul]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχB x) (abs_nonneg (u j x))) hp0.le
  have hχGI (j : ℕ) : Integrable (fun x => ‖fderiv ℝ (χ * u j) x‖ ^ p) := by
    have hGcont := ((hχ.mul (hu j)).continuous_fderiv (by simp)).norm.rpow_const (p := p)
      (fun _ => Or.inr hp0.le)
    have hχu : HasCompactSupport (χ * u j) := hχc.mul_right
    exact hGcont.integrable_of_hasCompactSupport ((hχu.fderiv ℝ).norm.rpow_const hp0.ne')
  have hχG (j : ℕ) : (∫ x, ‖fderiv ℝ (χ * u j) x‖ ^ p) ≤ C * (A + D ^ p * N) :=
    (integral_localized_gradient_rpow_le (hu j) hχ hχc hχB hK (Subset.rfl) hp hD0 hD (hGI j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (hG j) (mul_le_mul_of_nonneg_left (hN j)
        (Real.rpow_nonneg hD0 _))) hC)
  let W := (directionSurface m).real univ *
    (C * (A + D ^ p * N) / p + ((2 : ℝ) ^ p * (2 * N)) / (s₀ * p))
  refine ⟨|W| + 1, by positivity, fun j => ?_⟩
  have hb := normalizedDisplacementEnergy_le_gradient_and_mass (hχ.mul (hu j)) hχc.mul_right hp
    (hs j) hs₀ (hss₀ j) (hχGI j)
  have hE : normalizedDisplacementEnergy p (s j) (χ * u j) ≤ W :=
    hb.trans (mul_le_mul_of_nonneg_left (add_le_add
      (div_le_div_of_nonneg_right (hχG j) hp0.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hχM j) zero_le_two) (Real.rpow_nonneg zero_le_two _))
        (mul_nonneg hs₀.le hp0.le))) ENNReal.toReal_nonneg)
  exact hE.trans ((le_abs_self W).trans (le_add_of_nonneg_right zero_le_one))

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

/-- The locally and weakly convergent normalized minimizing sequence
has its entire critical mass in the pointwise limit. -/
theorem critical_density_integral_eq_one_of_normalized_sequence
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    {q s : ℕ → ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {Q s₀ c M : ℝ}
    (hp : 1 < (p : ℝ)) (hpQ : (p : ℝ) < Q) (hc : 0 < c) (hM : 0 ≤ M)
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1)
    (hss₀ : ∀ j, s₀ ≤ s j) (hsl : Tendsto s atTop (𝓝 1))
    (hpq : ∀ j, (p : ℝ) ≤ q j) (hqQ : ∀ j, q j ≤ Q) (hql : Tendsto q atTop (𝓝 Q))
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (hv : Measurable v) (hvloc : LocallyIntegrable v volume)
    (hae : ∀ᵐ x, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hLp : ∀ n : ℕ, ∃ F : Lp ℝ (p : ℝ≥0∞) (localBallMeasure m n),
      (⇑F =ᵐ[localBallMeasure m n] fun x => v x) ∧
      Tendsto (fun j => localBallLp p n (hu j).continuous) atTop (𝓝 F))
    (hL1 : ∀ R : ℝ, Tendsto (fun j => ∫ x in closedBall (0 : TestSpace m) R, |u j x - v x|)
      atTop (𝓝 0))
    (huI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (huB : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (hvI : Integrable (fun x => |v x| ^ Q))
    (hE : ∀ j, normalizedDisplacementEnergy p (s j) (u j) ≤ M)
    (hcoercive : ∀ (j : ℕ) (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      c * (∫ x, |f x| ^ q j) ^ ((p : ℝ) / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    {ν : ProbabilityMeasure (OnePoint (TestSpace m))}
    (hν : Tendsto (fun j => criticalMassProbability (fun x => |u j x| ^ q j)
      (huI j) (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (huB j)) atTop (𝓝 ν))
    (hν0 : ∀ z, (ν : Measure (OnePoint (TestSpace m))) {z} = 0) :
    (∫ x, |v x| ^ Q) = 1 := by
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hpn0 : 0 < p := by exact_mod_cast hp0
  have hQ : 1 < Q := hp.trans hpQ
  have hq (j : ℕ) : q j ∈ Icc (1 : ℝ) Q := ⟨hp.le.trans (hpq j), hqQ j⟩
  obtain ⟨φ, _, hsmooth, _, hstrong⟩ := exists_strong_smooth_probabilitySmoothing hv hvloc
  let w (j : ℕ) := probabilitySmoothing (normedBumpMeasure (φ j)) v
  have hW (j : ℕ) : Integrable (fun x => |w j x| ^ Q) ∧
      (∫ x, |w j x| ^ Q) ≤ ∫ x, |v x| ^ Q := by
    let _ := isProbabilityMeasure_normedBumpMeasure (φ j)
    exact integrable_abs_rpow_probabilitySmoothing_le hv hQ.le hvI (normedBumpMeasure (φ j))
  have hd0 : Tendsto (fun j => ∫ x, |v x - w j x| ^ Q) atTop (𝓝 0) := by
    simpa only [abs_sub_comm] using hstrong Q hQ.le hvI
  have hdI (j : ℕ) : Integrable (fun x => |v x - w j x| ^ Q) := by
    let D := (1 / 2 : ℝ) ^ (1 - Q)
    refine ((hvI.const_mul D).add (((hW j).1).const_mul D)).mono' ?_ ?_
    · exact (continuous_abs.measurable.comp_aemeasurable (hv.aemeasurable.sub
        (hsmooth j).continuous.aemeasurable)).pow aemeasurable_const |>.aestronglyMeasurable
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have h := abs_add_rpow_le_weighted hQ.le (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) (v x) (-w j x)
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
        simpa only [Pi.add_apply, sub_eq_add_neg, abs_neg, D] using h
  have hγ : 0 < directionalGammaFactor m p / (p : ℝ) := by
    refine div_pos ?_ hp0
    unfold directionalGammaFactor
    refine div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos ?_)
    positivity
  have hG (j : ℕ) : Integrable (fun x => ‖fderiv ℝ (w j) x‖ ^ (p : ℝ)) ∧
      (∫ x, ‖fderiv ℝ (w j) x‖ ^ (p : ℝ)) ≤ M / (directionalGammaFactor m p / (p : ℝ)) := by
    obtain ⟨hI, hb⟩ := mollified_gradient_energy_bound (φ j) hvloc hu huc hL1 hp hM hs hsl hE
    exact ⟨hI, (le_div_iff₀ hγ).mpr (by simpa only [mul_comm] using hb)⟩
  let U (i : ℕ) := closedBall (0 : TestSpace m) i
  have hcover : (⋃ i, U i) = univ := iUnion_closedBall_nat _
  refine critical_density_integral_eq_one_of_smooth_local_residual hp hpQ hc hs₀.1 hs hss₀ hq hql hu
    hsmooth hv.aemeasurable hae huI huB hvI hdI hd0 hcoercive hν hν0 (fun _ => isClosed_closedBall.measurableSet)
    hcover (fun i => ?_)
  obtain ⟨Lχ, Lψ, partitions⟩ := exists_quantitative_smooth_power_partition (m := m) hp0
  let r : ℝ := (i : ℝ) + 1
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨χ, ψ, hχ, hψ, hχc, hψc, hLχ, hLψ, hpart, hinner, houter⟩ := partitions 0 r hr
  have hχB (x : TestSpace m) : χ x ∈ Icc (0 : ℝ) 1 :=
    (power_partition_mem_unit_interval hp0 (hpart x).1 (hpart x).2.1 (hpart x).2.2).1
  have hχabs (x : TestSpace m) : |χ x| ≤ 1 := by
    simpa only [abs_of_nonneg (hχB x).1] using (hχB x).2
  have hχone (x : TestSpace m) (hx : x ∈ U i) : χ x = 1 :=
    (hinner x (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hx)).1
  have hlocal (D : ℕ) :
      (∀ j, IntegrableOn (fun x => |u j x| ^ (p : ℝ)) (closedBall (0 : TestSpace m) D)) ∧
      IntegrableOn (fun x => |v x| ^ (p : ℝ)) (closedBall (0 : TestSpace m) D) ∧
      Tendsto (fun j => ∫ x in closedBall (0 : TestSpace m) D,
        |(|u j x| ^ (p : ℝ) - |v x| ^ (p : ℝ))|) atTop (𝓝 0) := by
    obtain ⟨F, hF, hl⟩ := hLp D
    exact local_power_density_convergence_of_tendsto_localBallLp p hpn0 D
      (fun j => (hu j).continuous) hF hl hae
  have herr := eventually_normalized_power_partition_error_le_annulus hχ hψ hχc hψc hLχ hLψ
    hr hp hs₀ hpart hinner houter hs hss₀ hsl hpq (fun j => (hu j).continuous) huc huI
    (fun j => (huB j).le) (fun D j => (hlocal D).1 j) (fun D => (hlocal D).2.1)
    (fun D => (hlocal D).2.2) (show 0 < (1 : ℝ) from zero_lt_one)
  obtain ⟨A, hA, hAu⟩ := exists_uniform_normalized_energy_of_cutoff_error hu huc hχ hψ hχc hψc
    hp hs hE hpart herr
  obtain ⟨B, hB, hBw⟩ := exists_uniform_normalized_energy_of_localized_smoothing hsmooth hχ hχc hχabs
    hp hpQ hs₀.1 hs hss₀ (fun j => (hW j).1) (fun j => (hW j).2) (fun j => (hG j).1) (fun j => (hG j).2)
  let K := closedBall (0 : TestSpace m) (2 * i + 2 : ℕ)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hχ0 (x : TestSpace m) (hx : x ∉ K) : χ x = 0 := by
    apply (houter x ?_).1
    intro hx'
    apply hx
    have heq : (2 * (r : ℝ)) = ((2 * i + 2 : ℕ) : ℝ) := by push_cast; dsimp [r]; ring
    exact ball_subset_closedBall (heq ▸ hx')
  obtain ⟨F, hF, hl⟩ := hLp (2 * i + 2)
  obtain ⟨hRI, hR0⟩ := tendsto_integralOn_abs_sub_rpow_of_tendsto_localBallLp p hpn0 (2 * i + 2 : ℕ)
    (fun j => (hu j).continuous) hF hl
  refine ⟨χ, hχ, hχc, hχB, hχone,
    tendsto_integral_masked_residual_rpow_zero hp hpQ hK hχ.continuous.measurable hχabs hχ0
      (fun j => (hu j).continuous.aemeasurable) (fun j => (hsmooth j).continuous.aemeasurable)
      hv.aemeasurable hRI hR0 hdI hd0, ?_⟩
  let C := (1 / 2 : ℝ) ^ (1 - (p : ℝ))
  refine ⟨C * (A + B), mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (add_pos hA hB), fun j => ?_⟩
  have hb := normalizedDisplacementEnergy_sub_le (hχ.mul (hu j)) (hχ.mul (hsmooth j))
    (hχc.mul_right) (hχc.mul_right) hp (hs j)
  rw [mul_sub] at ⊢
  exact hb.trans (mul_le_mul_of_nonneg_left (add_le_add (hAu j) (hBw j)) (Real.rpow_nonneg (by norm_num) _))

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped NNReal ContDiff Topology

namespace SobolevSharp

theorem localized_gradient_energy_le_annulus {m : ℕ} {f χ ψ : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχB : ∀ x, |χ x| ≤ 1) {L : ℝ≥0} (hL : LipschitzWith L χ)
    {o : TestSpace m} {r : ℝ}
    (hinner : ∀ x ∈ closedBall o r, χ x = 1 ∧ ψ x = 0)
    (houter : ∀ x ∉ ball o (2 * r), χ x = 0 ∧ ψ x = 1)
    {p θ : ℝ} (hp : 1 < p) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hG : Integrable (fun x => ‖fderiv ℝ f x‖ ^ p)) :
    (∫ x, ‖fderiv ℝ (χ * f) x‖ ^ p) ≤ (1 - θ) ^ (1 - p) * (∫ x, ‖fderiv ℝ f x‖ ^ p) +
      θ ^ (1 - p) * (L : ℝ) ^ p * ∫ x in closedBall o (2 * r) \ ball o r, |f x| ^ p := by
  let S := closedBall o (2 * r) \ ball o r
  let A := (1 - θ) ^ (1 - p)
  let B := θ ^ (1 - p) * (L : ℝ) ^ p
  let G (x : TestSpace m) := ‖fderiv ℝ f x‖ ^ p
  let H (x : TestSpace m) := |f x| ^ p
  let J (x : TestSpace m) := ‖fderiv ℝ (χ * f) x‖ ^ p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hK : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have hH : IntegrableOn H S :=
    (hf.continuous.abs.rpow_const (fun _ => Or.inr hp0.le)).continuousOn.integrableOn_compact hK
  have hJ : Integrable J := by
    have hprod : HasCompactSupport (χ * f) := hχc.mul_right
    exact (((hχ.mul hf).continuous_fderiv (by simp)).norm.rpow_const (fun _ => Or.inr hp0.le))
      |>.integrable_of_hasCompactSupport ((hprod.fderiv ℝ).norm.rpow_const hp0.ne')
  have hzero (x : TestSpace m) (hx : x ∉ S) : fderiv ℝ χ x = 0 := by
    obtain ⟨d, hd, heq⟩ := locally_constant_off_transition_annulus hinner houter x hx
    have hloc : χ =ᶠ[𝓝 x] fun _ => χ x := by
      filter_upwards [Metric.closedBall_mem_nhds x hd] with y hy
      have hy' : ‖y - x‖ ≤ d := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
      rw [← show x + (y - x) = y by abel]
      exact (heq (y - x) hy').1
    rw [hloc.fderiv_eq, fderiv_const_apply]
  have hpoint (x : TestSpace m) : J x ≤ A * G x + B * S.indicator H x := by
    have hprod : fderiv ℝ (χ * f) x = χ x • fderiv ℝ f x + f x • fderiv ℝ χ x :=
      fderiv_mul (hχ.differentiable (by simp) x) (hf.differentiable (by simp) x)
    let X := ‖fderiv ℝ f x‖
    let Y := |f x| * ‖fderiv ℝ χ x‖
    have hX : 0 ≤ X := norm_nonneg _
    have hY : 0 ≤ Y := mul_nonneg (abs_nonneg _) (norm_nonneg _)
    have hnorm : ‖fderiv ℝ (χ * f) x‖ ≤ X + Y := by
      rw [hprod]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_smul_le (χ x) (fderiv ℝ f x)).trans (by
          simpa only [Real.norm_eq_abs, one_mul] using mul_le_mul_of_nonneg_right (hχB x) hX)
      · simpa only [Y, Real.norm_eq_abs] using norm_smul_le (f x) (fderiv ℝ χ x)
    have hbound := (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le).trans (by
      simpa only [abs_of_nonneg (add_nonneg hX hY)] using abs_add_rpow_le_weighted hp.le hθ X Y)
    refine hbound.trans (add_le_add (by rw [abs_of_nonneg hX]) ?_)
    rw [abs_of_nonneg hY]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hn := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hL
      have hY' := Real.rpow_le_rpow hY (mul_le_mul_of_nonneg_left hn (abs_nonneg (f x))) hp0.le
      refine (mul_le_mul_of_nonneg_left hY' (Real.rpow_nonneg hθ.1.le _)).trans_eq ?_
      rw [Real.mul_rpow (abs_nonneg _) L.coe_nonneg]
      dsimp only [B, H]
      ring
    · rw [indicator_of_notMem hx, mul_zero]
      simp only [Y, hzero x hx, norm_zero, mul_zero, Real.zero_rpow hp0.ne', le_refl]
  have hBI := (hH.integrable_indicator hS).const_mul B
  have hAI := hG.const_mul A
  have h := integral_mono hJ (hAI.add hBI) hpoint
  change (∫ x, J x) ≤ ∫ x, A * G x + B * S.indicator H x at h
  rw [integral_add hAI hBI, integral_const_mul, integral_const_mul, integral_indicator hS] at h
  exact h

theorem tendsto_scaled_annular_gradient_error_zero {m : ℕ} {f : TestSpace m → ℝ}
    (hf : AEMeasurable f volume) {p Q : ℝ} (hp : 0 < p) (hpQ : p < Q)
    (hcrit : (↑(m + 1) : ℝ) * (1 - p / Q) = p) (hI : Integrable (fun x => |f x| ^ Q))
    (o : TestSpace m) (L : ℝ≥0) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (hlim : Tendsto r atTop atTop) :
    Tendsto (fun j => ((↑(L * ‖(r j)⁻¹‖₊) : ℝ) ^ p) *
      (∫ x in closedBall o (2 * r j) \ ball o (r j), |f x| ^ p)) atTop (𝓝 0) := by
  let V := (volume : Measure (TestSpace m)).real (closedBall 0 2)
  let c := (L : ℝ) ^ p * V ^ (1 - p / Q)
  have hrp : 0 < p / Q := div_pos hp (hp.trans hpQ)
  have hmass := (tendsto_setIntegral_transition_annulus hI o hr (Or.inr hlim)).rpow_const (Or.inr hrp.le)
  rw [Real.zero_rpow hrp.ne'] at hmass
  have hmajor := (tendsto_const_nhds (x := c)).mul hmass
  rw [mul_zero] at hmajor
  refine squeeze_zero (fun j => mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)) (fun j => ?_) hmajor
  refine (mul_le_mul_of_nonneg_left (annulus_power_integral_le_critical hf hp hpQ hcrit hI o (hr j))
    (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
  have hpos : 0 ≤ (r j)⁻¹ := inv_nonneg.mpr (hr j).le
  have hcancel : ((L : ℝ) * (r j)⁻¹) ^ p * (r j) ^ p = (L : ℝ) ^ p := by
    rw [← Real.mul_rpow (mul_nonneg L.coe_nonneg hpos) (hr j).le, mul_assoc,
      inv_mul_cancel₀ (hr j).ne', mul_one]
  simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hpos, c, V, ← mul_assoc, hcancel]

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped NNReal ContDiff Topology

namespace SobolevSharp

/-- The sharp gradient inequality on compact tests extends to smooth
functions with finite critical mass and finite gradient energy. -/
theorem sharp_gradient_bound_of_smooth_critical_integrability
    {m : ℕ} {f : TestSpace m → ℝ} (hf : ContDiff ℝ ∞ f) {p Q c : ℝ}
    (hp : 1 < p) (hpQ : p < Q) (hcrit : (↑(m + 1) : ℝ) * (1 - p / Q) = p)
    (hI : Integrable (fun x => |f x| ^ Q)) (hG : Integrable (fun x => ‖fderiv ℝ f x‖ ^ p))
    (hsharp : ∀ g : TestSpace m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      c * (∫ x, |g x| ^ Q) ^ (p / Q) ≤ ∫ x, ‖fderiv ℝ g x‖ ^ p) :
    c * (∫ x, |f x| ^ Q) ^ (p / Q) ≤ ∫ x, ‖fderiv ℝ f x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 0 < Q := hp0.trans hpQ
  let r (j : ℕ) := (j : ℝ) + 1
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hrl : Tendsto r atTop atTop := by
    change Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop
    exact tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Lχ, Lψ, partitions⟩ := exists_quantitative_smooth_power_partition (m := m) hp0
  choose χ ψ hχ hψ hχc hψc hLχ hLψ hpart hinner houter using
    fun j => partitions (0 : TestSpace m) (r j) (hr j)
  have hχB (j : ℕ) (x : TestSpace m) : |χ j x| ≤ 1 := by
    obtain ⟨h, _⟩ := power_partition_mem_unit_interval hp0 (hpart j x).1
      (hpart j x).2.1 (hpart j x).2.2
    rw [abs_of_nonneg h.1]
    exact h.2
  let F (j : ℕ) (x : TestSpace m) := |χ j x * f x| ^ Q
  have hF (j : ℕ) : AEStronglyMeasurable (F j) volume :=
    (((hχ j).continuous.mul hf.continuous).abs.rpow_const (fun _ => Or.inr hQ.le)).aestronglyMeasurable
  have hdom (j : ℕ) (x : TestSpace m) : ‖F j x‖ ≤ |f x| ^ Q := by
    rw [Real.norm_of_nonneg (show 0 ≤ F j x from Real.rpow_nonneg (abs_nonneg _) _)]
    dsimp only [F]
    rw [abs_mul]
    exact Real.rpow_le_rpow (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχB j x) (abs_nonneg (f x))) hQ.le
  have hpoint : ∀ᵐ x, Tendsto (fun j => F j x) atTop (𝓝 (|f x| ^ Q)) := by
    refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [hrl.eventually_ge_atTop ‖x‖] with j hj
    have hx : x ∈ closedBall (0 : TestSpace m) (r j) := by simpa only [mem_closedBall, dist_zero_right] using hj
    simp only [F, (hinner j x hx).1, one_mul]
  have hMass := tendsto_integral_of_dominated_convergence (fun x => |f x| ^ Q)
    hF hI (fun j => Eventually.of_forall (hdom j)) hpoint
  have hrpow : 0 < p / Q := div_pos hp0 hQ
  have hleft := (tendsto_const_nhds (x := c)).mul (hMass.rpow_const (Or.inr hrpow.le))
  let E := ∫ x, ‖fderiv ℝ f x‖ ^ p
  have herror := tendsto_scaled_annular_gradient_error_zero hf.continuous.aemeasurable hp0 hpQ
    hcrit hI 0 Lχ hr hrl
  have hθbound (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
      c * (∫ x, |f x| ^ Q) ^ (p / Q) ≤ (1 - θ) ^ (1 - p) * E := by
    let A := (1 - θ) ^ (1 - p)
    let B := θ ^ (1 - p)
    have hright := (tendsto_const_nhds (x := A * E)).add ((tendsto_const_nhds (x := B)).mul herror)
    rw [mul_zero, add_zero] at hright
    refine le_of_tendsto_of_tendsto' hleft hright (fun j => ?_)
    have h := (hsharp (χ j * f) ((hχ j).mul hf) (hχc j).mul_right).trans
      (localized_gradient_energy_le_annulus hf (hχ j) (hχc j) (hχB j) (hLχ j)
        (hinner j) (houter j) hp hθ hG)
    simpa only [F, A, B, E, Pi.mul_apply, mul_assoc] using h
  have hlim0 : Tendsto (fun θ : ℝ => (1 - θ) ^ (1 - p) * E)
      (𝓝[>] (0 : ℝ)) (𝓝 E) := by
    have hsub : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hd : Tendsto (fun θ : ℝ => θ) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hd
    simpa only [Real.one_rpow, one_mul] using (hsub.rpow_const (p := 1 - p) (Or.inl one_ne_zero)).mul
      (tendsto_const_nhds (x := E))
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with θ hθ0 hθ1
  exact hθbound θ ⟨hθ0, hθ1⟩

end SobolevSharp
open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace SobolevSharp

theorem sharp_gradient_lower_bound_of_full_critical_mass
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} {v : TestSpace m → ℝ}
    {p Q c M : ℝ} (hp : 1 < p) (hpQ : p < Q) (hM : 0 ≤ M)
    (hcrit : (↑(m + 1) : ℝ) * (1 - p / Q) = p)
    {s : ℕ → ℝ} (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hsl : Tendsto s atTop (𝓝 1))
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (hv : Measurable v) (hvloc : LocallyIntegrable v volume)
    (hL1 : ∀ R : ℝ, Tendsto (fun j => ∫ x in Metric.closedBall (0 : TestSpace m) R, |u j x - v x|)
      atTop (𝓝 0))
    (hvI : Integrable (fun x => |v x| ^ Q)) (hvM : (∫ x, |v x| ^ Q) = 1)
    (hE : ∀ j, normalizedDisplacementEnergy p (s j) (u j) ≤ M)
    (hsharp : ∀ f : TestSpace m → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      c * (∫ x, |f x| ^ Q) ^ (p / Q) ≤ ∫ x, ‖fderiv ℝ f x‖ ^ p) :
    (directionalGammaFactor m p / p) * c ≤ M := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hQ : 1 < Q := hp.trans hpQ
  have hκ : 0 < directionalGammaFactor m p / p := by
    refine div_pos ?_ hp0
    unfold directionalGammaFactor
    refine div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos ?_)
    positivity
  obtain ⟨φ, _, hsmooth, hae⟩ := exists_ae_smooth_probabilitySmoothing hvloc
  let w (j : ℕ) := probabilitySmoothing (normedBumpMeasure (φ j)) v
  let F (j : ℕ) (x : TestSpace m) := |w j x| ^ Q
  let G (x : TestSpace m) := |v x| ^ Q
  let A (j : ℕ) (x : TestSpace m) := min (F j x) (G x)
  have hcontract (j : ℕ) : Integrable (F j) ∧ (∫ x, F j x) ≤ ∫ x, G x := by
    let _ := isProbabilityMeasure_normedBumpMeasure (φ j)
    exact integrable_abs_rpow_probabilitySmoothing_le hv hQ.le hvI (normedBumpMeasure (φ j))
  have hAm (j : ℕ) : AEMeasurable (A j) volume := ((hcontract j).1.aemeasurable).min hvI.aemeasurable
  have hAle (j : ℕ) (x : TestSpace m) : ‖A j x‖ ≤ G x :=
    (Real.norm_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))).le.trans (min_le_right _ _)
  have hApoint : ∀ᵐ x, Tendsto (fun j => A j x) atTop (𝓝 (G x)) := hae.mono fun x hx => by
    have hpow : Tendsto (fun j => F j x) atTop (𝓝 (G x)) :=
      hx.abs.rpow_const (Or.inr (zero_le_one.trans hQ.le))
    simpa only [A, min_self] using hpow.min (tendsto_const_nhds (x := G x))
  have hAint := tendsto_integral_of_dominated_convergence G (fun j => (hAm j).aestronglyMeasurable)
    hvI (fun j => Eventually.of_forall (hAle j)) hApoint
  have hmass : Tendsto (fun j => ∫ x, F j x) atTop (𝓝 (∫ x, G x)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hAint tendsto_const_nhds (fun j => ?_)
      (fun j => (hcontract j).2)
    exact integral_mono (hvI.mono' (hAm j).aestronglyMeasurable (Eventually.of_forall (hAle j)))
      (hcontract j).1 (fun _ => min_le_left _ _)
  have hfinite (j : ℕ) : (directionalGammaFactor m p / p) * (c * (∫ x, F j x) ^ (p / Q)) ≤ M := by
    obtain ⟨hI, hb⟩ := mollified_gradient_energy_bound (φ j) hvloc hu huc hL1 hp hM hs hsl hE
    have hc := sharp_gradient_bound_of_smooth_critical_integrability (hsmooth j) hp hpQ hcrit
      (hcontract j).1 hI hsharp
    exact (mul_le_mul_of_nonneg_left hc hκ.le).trans hb
  change Tendsto _ _ (𝓝 (∫ x, |v x| ^ Q)) at hmass
  rw [hvM] at hmass
  have hleft := (tendsto_const_nhds (x := directionalGammaFactor m p / p)).mul
    ((tendsto_const_nhds (x := c)).mul (hmass.rpow_const (p := p / Q) (Or.inl one_ne_zero)))
  rw [Real.one_rpow, mul_one] at hleft
  exact le_of_tendsto_of_tendsto' hleft tendsto_const_nhds hfinite

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology

namespace SobolevSharp

local instance (m : ℕ) : MeasurableSpace (OnePoint (TestSpace m)) := borel _
local instance (m : ℕ) : BorelSpace (OnePoint (TestSpace m)) := ⟨rfl⟩

/-- A convergent sequence of normalized near-minimizers has limiting
energy at least the classical sharp energy times the BBM factor. -/
theorem sharp_lower_bound_of_near_minimal_sequence
    {m : ℕ} {u : ℕ → TestSpace m → ℝ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    {Q s₀ c C S : ℝ} (hp : 1 < (p : ℝ)) (hpQ : (p : ℝ) < Q) (hc : 0 < c) (hS : 0 < S)
    (hcrit : (↑(m + 1) : ℝ) * (1 - (p : ℝ) / Q) = p)
    (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) {s q best : ℕ → ℝ}
    (hs : ∀ j, s j ∈ Ioo (0 : ℝ) 1) (hss₀ : ∀ j, s₀ ≤ s j)
    (hsl : Tendsto s atTop (𝓝 1)) (hpq : ∀ j, (p : ℝ) ≤ q j) (hqQ : ∀ j, q j ≤ Q)
    (hql : Tendsto q atTop (𝓝 Q))
    (hu : ∀ j, ContDiff ℝ ∞ (u j)) (huc : ∀ j, HasCompactSupport (u j))
    (huI : ∀ j, Integrable (fun x => |u j x| ^ q j))
    (huB : ∀ j, (∫ x, |u j x| ^ q j) = 1)
    (hsmall : ∀ j (x : TestSpace m), (∫ y in ball x 1, |u j y| ^ q j) ≤ 1 / 2)
    (hlarge : ∀ j, (1 : ℝ) / 2 ≤ ∫ x in closedBall 0 2, |u j x| ^ q j)
    (hbestlim : Tendsto best atTop (𝓝 S))
    (henergy : Tendsto (fun j => normalizedDisplacementEnergy p (s j) (u j)) atTop (𝓝 S))
    (hbest : ∀ j (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      best j * (∫ x, |f x| ^ q j) ^ ((p : ℝ) / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    (hcoercive : ∀ j (f : TestSpace m → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      c * (∫ x, |f x| ^ q j) ^ ((p : ℝ) / q j) ≤ normalizedDisplacementEnergy p (s j) f)
    (hsharp : ∀ f : TestSpace m → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      C * (∫ x, |f x| ^ Q) ^ ((p : ℝ) / Q) ≤ ∫ x, ‖fderiv ℝ f x‖ ^ (p : ℝ)) :
    (directionalGammaFactor m p / (p : ℝ)) * C ≤ S := by
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hpn0 : 0 < p := by exact_mod_cast hp0
  have hQ : 0 < Q := hp0.trans hpQ
  have hq1 (j : ℕ) : 1 ≤ q j := hp.le.trans (hpq j)
  let W (j : ℕ) := normalizedDisplacementEnergy p (s j) (u j)
  let P (j : ℕ) := criticalMassProbability (fun x => |u j x| ^ q j) (huI j)
    (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (huB j)
  let e : TestSpace m → OnePoint (TestSpace m) := (↑)
  have hP (j : ℕ) {K : Set (TestSpace m)} (hK : MeasurableSet K) :
      (P j : Measure (OnePoint (TestSpace m))) (e '' K) = ENNReal.ofReal (∫ x in K, |u j x| ^ q j) := by
    rw [criticalMassProbability_image_eq _ _ _ _ hK,
      ofReal_integral_eq_lintegral_ofReal (huI j).integrableOn
        (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]
  obtain ⟨ν, σ, hσ, hν⟩ := exists_subseq_concentration_probability P
  have hhalfReal : ENNReal.ofReal ((1 : ℝ) / 2) = (1 : ℝ≥0∞) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hhalf := concentration_atom_le_half hν
    (fun j x => by
      change (P (σ j) : Measure (OnePoint (TestSpace m))) (e '' ball x 1) ≤ 1 / 2
      rw [hP (σ j) isOpen_ball.measurableSet]
      exact (ENNReal.ofReal_le_ofReal (hsmall (σ j) x)).trans_eq hhalfReal)
    (fun j => by
      change (1 : ℝ≥0∞) / 2 ≤ (P (σ j) : Measure (OnePoint (TestSpace m))) (e '' closedBall 0 2)
      rw [hP (σ j) isClosed_closedBall.measurableSet]
      exact hhalfReal.symm.trans_le (ENNReal.ofReal_le_ofReal (hlarge (σ j))))
  have hνhalf (z : OnePoint (TestSpace m)) : (ν : Measure (OnePoint (TestSpace m))) {z} ≤ 1 / 2 := by
    induction z using OnePoint.rec with
    | infty => exact hhalf.2
    | coe x => exact hhalf.1 x
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hM : 0 ≤ S + ε := add_nonneg hS.le hε.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (henergy.eventually_lt_const (lt_add_of_pos_right S hε))
  let τ (j : ℕ) := σ (j + N)
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop := by
    exact tendsto_add_atTop_nat N
  have hτ : Tendsto τ atTop atTop := hσ.tendsto_atTop.comp hshift
  have hW (j : ℕ) : W (τ j) ≤ S + ε := by
    have hj : N ≤ j + N := Nat.le_add_left N j
    have hσj : j + N ≤ σ (j + N) := hσ.id_le _
    exact (hN _ (hj.trans hσj)).le
  obtain ⟨l, ρ, hρ, hl⟩ := exists_subseq_tendsto_localBallLp p hp
    (fun j => u (τ j)) (fun j => s (τ j)) (fun j => q (τ j))
    (fun j => (hu (τ j)).continuous) (fun j => huc (τ j)) (fun j => hq1 (τ j))
    (fun j => (huB (τ j)).le) hs₀.1 hM (fun j => hs (τ j)) (fun j => hss₀ (τ j))
    (fun j => integrable_displacement_kernel (hu (τ j)) (huc (τ j)) hp (hs (τ j)).1 (hs (τ j)).2) hW
  obtain ⟨v₀, β, hβ, hvm, ha, hlp⟩ := exists_subseq_ae_of_tendsto_localBallLp p
    (fun j => (hu (τ (ρ j))).continuous) l hl
  let v := hvm.mk v₀
  let a (j : ℕ) := τ (ρ (β j))
  have haTop : Tendsto a atTop atTop := hτ.comp (hρ.tendsto_atTop.comp hβ.tendsto_atTop)
  have hv : Measurable v := hvm.measurable_mk
  have hveq : v₀ =ᵐ[volume] v := hvm.ae_eq_mk
  have hae : ∀ᵐ x, Tendsto (fun j => u (a j) x) atTop (𝓝 (v x)) := by
    filter_upwards [ha, hveq] with x hx he
    simpa only [a, ← he] using hx
  have hLpEq (i : ℕ) : ⇑(l i) =ᵐ[localBallMeasure m i] fun x => v x := by
    have hveqi := (ae_restrict_iff_subtype isClosed_closedBall.measurableSet).mp
      (ae_restrict_of_ae hveq : ∀ᵐ x ∂(volume : Measure (TestSpace m)).restrict (closedBall 0 i), v₀ x = v x)
    exact (hlp i).1.symm.trans hveqi
  have hLpLim (i : ℕ) : Tendsto (fun j => localBallLp p i (hu (a j)).continuous) atTop (𝓝 (l i)) :=
    (hlp i).2
  obtain ⟨hvloc, hL1⟩ := locallyIntegrable_tendsto_setIntegral_of_localBallLp p
    (fun j => (hu (a j)).continuous) (huc (a 0)) l hLpEq hLpLim
  have hql' : Tendsto (fun j => q (a j)) atTop (𝓝 Q) := hql.comp haTop
  have hvI := (integrable_abs_rpow_of_ae_critical_normalization hQ hql'
    (fun j => (hu (a j)).continuous.aemeasurable) hv.aemeasurable hae (fun j => huI (a j))
    (fun j => (huB (a j)).le)).1
  have hν' : Tendsto (fun j => P (a j)) atTop (𝓝 ν) :=
    hν.comp (hshift.comp (hρ.tendsto_atTop.comp hβ.tendsto_atTop))
  have hloc (i : ℕ) := local_power_density_convergence_of_tendsto_localBallLp p hpn0 i
    (fun j => (hu (a j)).continuous) (hLpEq i) (hLpLim i) hae
  have hatomless := critical_probability_atomless_of_near_minimal (fun j => hu (a j))
    (fun j => huc (a j)) hv.aemeasurable hp hpQ hcrit hvI hs₀ (fun j => hs (a j))
    (fun j => hss₀ (a j)) (hsl.comp haTop) (fun j => hpq (a j)) hql'
    (fun j => huI (a j)) (fun j => huB (a j)) (fun i j => (hloc i).1 j) (fun i => (hloc i).2.1)
    (fun i => (hloc i).2.2) hS (hbestlim.comp haTop) (henergy.comp haTop)
    (fun j => hbest (a j)) hν' hνhalf
  have hmass := critical_density_integral_eq_one_of_normalized_sequence hp hpQ hc hM hs₀
    (fun j => hs (a j)) (fun j => hss₀ (a j)) (hsl.comp haTop) (fun j => hpq (a j))
    (fun j => hqQ (a j)) hql' (fun j => hu (a j)) (fun j => huc (a j)) hv hvloc hae
    (fun i => ⟨l i, hLpEq i, hLpLim i⟩) hL1 (fun j => huI (a j)) (fun j => huB (a j)) hvI
    (fun j => hW (ρ (β j))) (fun j => hcoercive (a j)) hν' hatomless
  exact sharp_gradient_lower_bound_of_full_critical_mass hp hpQ hM hcrit
    (fun j => hs (a j)) (hsl.comp haTop) (fun j => hu (a j)) (fun j => huc (a j))
    hv hvloc hL1 hvI hmass (fun j => hW (ρ (β j))) hsharp

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ContDiff

namespace SobolevSharp

theorem exists_normalized_half_mass_test_of_positive_power {m : ℕ} {p s : ℝ}
    (hp : 1 < p) (hpn : p < (m : ℝ) + 1) (hs : s ∈ Ioo (0 : ℝ) 1) {f : TestSpace m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hmass : 0 < ∫ x, |f x| ^ (((m : ℝ) + 1) * p / ((m : ℝ) + 1 - s * p))) :
    let n := (m : ℝ) + 1
    let q := n * p / (n - s * p)
    ∃ g : TestSpace m → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x, |g x| ^ q) = 1 ∧
      normalizedDisplacementEnergy p s g =
        normalizedDisplacementEnergy p s f / (∫ x, |f x| ^ q) ^ (p / q) ∧
      (∀ x, (∫ y in ball x 1, |g y| ^ q) ≤ 1 / 2) ∧
      (1 / 2 ≤ ∫ y in closedBall (0 : TestSpace m) 2, |g y| ^ q) := by
  intro n q
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := hp0.trans hpn
  have hsp : s * p ≤ p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2.le hp0.le
  have hq : 0 < q := div_pos (mul_pos hn hp0) (sub_pos.mpr (hsp.trans_lt hpn))
  let M := ∫ x, |f x| ^ q
  have hM : 0 < M := hmass
  let a := (M ^ (1 / q))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.rpow_pos_of_pos hM _)
  let w (x : TestSpace m) := a * f x
  have hw : ContDiff ℝ ∞ w := contDiff_const.mul hf
  have hwc : HasCompactSupport w := hfc.mul_left
  have haq : a ^ q = M⁻¹ := by
    dsimp only [a]
    rw [Real.inv_rpow (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hap : a ^ p = (M ^ (p / q))⁻¹ := by
    dsimp only [a]
    rw [Real.inv_rpow (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le]
    congr 2
    ring
  have hwM : (∫ x, |w x| ^ q) = 1 := by
    simp_rw [w, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _), integral_const_mul]
    change a ^ q * M = 1
    rw [haq, inv_mul_cancel₀ hM.ne']
  have hdisp (h : TestSpace m) : displacementKernel w p s h = a ^ p * displacementKernel f p s h := by
    have heq (x : TestSpace m) : w (x + h) - w x = a * (f (x + h) - f x) := by dsimp [w]; ring
    simp only [displacementKernel, shiftMass, heq, abs_mul, abs_of_pos ha, Real.mul_rpow ha.le (abs_nonneg _),
      integral_const_mul, mul_div_assoc]
  have hwE : normalizedDisplacementEnergy p s w = normalizedDisplacementEnergy p s f / M ^ (p / q) := by
    simp_rw [normalizedDisplacementEnergy, hdisp, integral_const_mul, hap, div_eq_mul_inv]
    ring
  obtain ⟨g, hg, hgc, hgM, hgE, hgsmall, hglarge⟩ :=
    exists_critical_test_half_mass_normalization hp hpn hs hw hwc hwM
  refine ⟨g, hg, hgc, hgM, ?_, hgsmall, ?_⟩
  · unfold normalizedDisplacementEnergy at hwE ⊢
    rw [hgE]
    exact hwE
  · have hgI := integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure (TestSpace m)))
      hg.continuous hgc hq
    exact hglarge.le.trans (setIntegral_mono_set hgI.integrableOn
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall fun _ hx => ball_subset_closedBall hx))

end SobolevSharp
open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff Topology

namespace SobolevSharp

/-- The compactness and concentration estimates give an eventual sharp
lower bound for the infimum of normalized displacement energy quotients. -/
theorem eventually_normalized_displacement_inf_gt {m : ℕ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < (p : ℝ)) (hpn : (p : ℝ) < (m : ℝ) + 1)
    {C c : ℝ} (hc : c < (directionalGammaFactor m p / (p : ℝ)) * C)
    (hsharp : ∀ f : TestSpace m → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      C * (∫ x, |f x| ^ (((m : ℝ) + 1) * p / ((m : ℝ) + 1 - p))) ^
        ((p : ℝ) / (((m : ℝ) + 1) * p / ((m : ℝ) + 1 - p))) ≤ ∫ x, ‖fderiv ℝ f x‖ ^ (p : ℝ)) :
    let n := (m : ℝ) + 1
    let q (s : ℝ) := n * p / (n - s * p)
    ∀ᶠ s in 𝓝[<] (1 : ℝ), c < sInf {a : ℝ | ∃ f : TestSpace m → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s) ∧
      a = normalizedDisplacementEnergy p s f / (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s)} := by
  intro n q
  let P (s : ℝ) (f : TestSpace m → ℝ) := (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧
    0 < (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s)
  let ratio (s : ℝ) (f : TestSpace m → ℝ) :=
    normalizedDisplacementEnergy p s f / (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s)
  let R (s : ℝ) := {a : ℝ | ∃ f, P s f ∧ a = ratio s f}
  let best (s : ℝ) := sInf (R s)
  let Q := q 1
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have hn : 0 < n := hp0.trans hpn
  have hden (s : ℝ) (hs : s ≤ 1) : 0 < n - s * p := by
    have hb : s * p ≤ (p : ℝ) := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hp0.le
    exact sub_pos.mpr (hb.trans_lt hpn)
  have hq (s : ℝ) (hs : s ≤ 1) : 0 < q s := div_pos (mul_pos hn hp0) (hden s hs)
  have hqP (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : (p : ℝ) ≤ q s := by
    apply (le_div_iff₀ (hden s hs.2.le)).mpr
    nlinarith [mul_nonneg hs.1.le (sq_nonneg (p : ℝ))]
  have hqQ (s : ℝ) (hs : s ≤ 1) : q s ≤ Q := by
    exact div_le_div_of_nonneg_left (mul_nonneg hn.le hp0.le) (hden 1 le_rfl)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hs hp0.le) n)
  have hpQ : (p : ℝ) < Q := by
    apply (lt_div_iff₀ (hden 1 le_rfl)).mpr
    rw [one_mul]
    nlinarith [mul_pos hp0 hp0]
  have hQcrit : (↑(m + 1) : ℝ) * (1 - (p : ℝ) / Q) = p := by
    rw [Nat.cast_succ]
    change n * (1 - (p : ℝ) / Q) = p
    dsimp only [Q, q]
    rw [one_mul]
    field_simp [hn.ne', hp0.ne', (hden 1 le_rfl).ne']
    <;> ring
  have hQc : ContinuousAt q 1 := continuousAt_const.div
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) (hden 1 le_rfl).ne'
  obtain ⟨δ, hδ, hδb⟩ := uniform_fractional_coercivity (m := m) hp hpn
  have hδE (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (f : TestSpace m → ℝ)
      (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      δ * (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s) ≤ normalizedDisplacementEnergy p s f := by
    have h := hδb s hs f hf hfc
    have hI := integrable_ordered_displacement_kernel hf hfc hp hs.1 hs.2
    change δ * (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s) ≤
      (1 - s) * ∫ x, ∫ y, |f x - f y| ^ (p : ℝ) / ‖x - y‖ ^ ((m : ℝ) + 1 + s * p) at h
    rw [ordered_pair_integral_eq_displacement hI] at h
    exact h
  have hRn (s : ℝ) (hs : s ≤ 1) : (R s).Nonempty := by
    let b : ContDiffBump (0 : TestSpace m) := ⟨1, 2, by norm_num, by norm_num⟩
    have hb := integrable_abs_rpow_of_hasCompactSupport (μ := (volume : Measure (TestSpace m)))
      b.continuous b.hasCompactSupport (hq s hs)
    have hbpos : 0 < ∫ x : TestSpace m, |b x| ^ q s := by
      refine integral_pos_of_integrable_nonneg_nonzero
        (b.continuous.abs.rpow_const (fun _ => Or.inr (hq s hs).le)) hb
        (fun x => Real.rpow_nonneg (abs_nonneg _) _) (x := 0) ?_
      rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), abs_one, Real.one_rpow]
      exact one_ne_zero
    exact ⟨ratio s b, b, ⟨⟨b.contDiff, b.hasCompactSupport⟩, Real.rpow_pos_of_pos hbpos _⟩, rfl⟩
  have hδR (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ∀ r ∈ R s, δ ≤ r := by
    rintro r ⟨f, ⟨⟨hf, hfc⟩, hfN⟩, rfl⟩
    exact (le_div_iff₀ hfN).mpr (hδE s hs f hf hfc)
  have hδL (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : δ ≤ best s :=
    le_csInf (hRn s hs.2.le) (hδR s hs)
  have hbest (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (f : TestSpace m → ℝ)
      (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      best s * (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s) ≤ normalizedDisplacementEnergy p s f := by
    let N := (∫ x, |f x| ^ q s) ^ ((p : ℝ) / q s)
    have hN0 : 0 ≤ N := Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
    rcases hN0.eq_or_lt with hN | hN
    · have hE := hδE s hs f hf hfc
      change δ * N ≤ _ at hE
      change best s * N ≤ _
      rw [← hN, mul_zero] at hE ⊢
      exact hE
    · exact (le_div_iff₀ hN).mp (csInf_le ⟨δ, hδR s hs⟩ ⟨f, ⟨⟨hf, hfc⟩, hN⟩, rfl⟩)
  suffices h : ∀ᶠ s in 𝓝[<] (1 : ℝ), c < best s by
    simpa only [best, R, P, ratio, and_assoc] using h
  by_contra hbad
  let B := {s : ℝ | s ∈ Ioo (1 / 2 : ℝ) 1 ∧ best s ≤ c}
  have hclose : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (1 / 2 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with s h1 h0
    exact ⟨h0, h1⟩
  have hB : ∃ᶠ s in 𝓝[<] (1 : ℝ), s ∈ B :=
    ((not_eventually.mp hbad).and_eventually hclose).mono fun _ hs => ⟨hs.2, le_of_not_gt hs.1⟩
  let L := 𝓝[<] (1 : ℝ) ⊓ 𝓟 B
  let _ : L.NeBot := frequently_mem_iff_neBot.mp hB
  obtain ⟨w, hw⟩ := exists_seq_tendsto L
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_principal.mp (hw.mono_right inf_le_right))
  let t (j : ℕ) := w (j + N)
  have hsft : Tendsto (fun j : ℕ => j + N) atTop atTop :=
    tendsto_add_atTop_nat N
  have htl : Tendsto t atTop (𝓝 1) := (hw.mono_right (inf_le_left.trans nhdsWithin_le_nhds)).comp hsft
  have htB (j : ℕ) : t j ∈ B := hN _ (Nat.le_add_left N j)
  have ht (j : ℕ) : t j ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans (htB j).1.1, (htB j).1.2⟩
  obtain ⟨S, hSI, σ, hσ, hS⟩ := (isCompact_Icc : IsCompact (Icc δ c)).tendsto_subseq
    (x := best ∘ t) (fun j => ⟨hδL (t j) (ht j), (htB j).2⟩)
  let s (j : ℕ) := t (σ j)
  have hs (j : ℕ) : s j ∈ Ioo (0 : ℝ) 1 := ht (σ j)
  have hsl : Tendsto s atTop (𝓝 1) := htl.comp hσ.tendsto_atTop
  have hbestlim : Tendsto (fun j => best (s j)) atTop (𝓝 S) := hS
  let ε (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf (j : ℕ) : ∃ f, P (s j) f ∧ ratio (s j) f < best (s j) + ε j := by
    obtain ⟨_, ⟨f, hf, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hRn (s j) (hs j).2.le)
      (lt_add_of_pos_right (best (s j)) (hε j))
    exact ⟨f, hf, h⟩
  choose f hf hfr using hf
  have hnormalized (j : ℕ) : ∃ g : TestSpace m → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∫ x, |g x| ^ q (s j)) = 1 ∧ normalizedDisplacementEnergy p (s j) g = ratio (s j) (f j) ∧
      (∀ x, (∫ y in ball x 1, |g y| ^ q (s j)) ≤ 1 / 2) ∧
      (1 / 2 ≤ ∫ y in closedBall (0 : TestSpace m) 2, |g y| ^ q (s j)) := by
    have hMass (x : ℝ) (hx : x = ∫ y, |f j y| ^ q (s j)) : 0 < x := by
      rw [hx]
      have hn : 0 ≤ ∫ y, |f j y| ^ q (s j) := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
      rcases hn.eq_or_lt with hz | hz
      · have hb := (hf j).2
        change 0 < (∫ y, |f j y| ^ q (s j)) ^ ((p : ℝ) / q (s j)) at hb
        rw [← hz, Real.zero_rpow (div_pos hp0 (hq _ (hs j).2.le)).ne'] at hb
        exact (lt_irrefl _ hb).elim
      · exact hz
    exact exists_normalized_half_mass_test_of_positive_power hp hpn (hs j) (hf j).1.1 (hf j).1.2 (hMass _ rfl)
  choose g hg hgc hgM hgE hgsmall hglarge using hnormalized
  have henergy : Tendsto (fun j => normalizedDisplacementEnergy p (s j) (g j)) atTop (𝓝 S) := by
    have hupper := hbestlim.add hεl
    rw [add_zero] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hbestlim hupper (fun j => ?_) (fun j => ?_)
    · have h := hbest (s j) (hs j) (g j) (hg j) (hgc j)
      rw [hgM j, Real.one_rpow, mul_one] at h
      exact h
    · exact (hgE j).trans_le (hfr j).le
  have hqI (j : ℕ) : Integrable (fun x => |g j x| ^ q (s j)) :=
    integrable_abs_rpow_of_hasCompactSupport (hg j).continuous (hgc j) (hq _ (hs j).2.le)
  have hlower := sharp_lower_bound_of_near_minimal_sequence hp hpQ hδ (hδ.trans_le hSI.1) hQcrit
    (by norm_num : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) hs (fun j => (htB (σ j)).1.1.le) hsl
    (fun j => hqP (s j) (hs j)) (fun j => hqQ (s j) (hs j).2.le) (hQc.tendsto.comp hsl)
    hg hgc hqI hgM hgsmall hglarge hbestlim henergy
    (fun j => hbest (s j) (hs j)) (fun j => hδE (s j) (hs j)) (by simpa only [Q, q, one_mul] using hsharp)
  exact hc.not_ge (hlower.trans hSI.2)

end SobolevSharp


open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ContDiff Topology

namespace SobolevSharp

open OMA.S_mo_426636

/-- The nonradial concentration proof gives the lower bound in the
canonical formulation of the sharp fractional inequality. -/
theorem eventually_canonical_energyInf_gt {n : ℕ} {p c : ℝ} (hp : 1 < p) (hpn : p < n)
    (hc : c < bbmFactor n p * sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}) :
    ∀ᶠ s in 𝓝[<] (1 : ℝ), c < sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f} := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  cases n with
  | zero => simp only [Nat.cast_zero] at hpn; exact (hp0.not_gt hpn).elim
  | succ m =>
    let P : ℝ≥0 := ⟨p, hp0.le⟩
    have hpP : (P : ℝ) = p := rfl
    let _ : Fact (1 ≤ (P : ℝ≥0∞)) := ⟨by exact_mod_cast hp.le⟩
    let Cset := {r : ℝ | ∃ f : TestSpace m → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical (m + 1) p 1) f ∧
      r = gradientEnergy p f / normPower p (critical (m + 1) p 1) f}
    let C := sInf Cset
    have hb : bbmFactor (m + 1) p = directionalGammaFactor m p / p := by
      simp only [bbmFactor, directionalGammaFactor, Nat.cast_succ, add_sub_cancel_right, div_div]
      rw [mul_comm p]
    rw [hb] at hc
    have hsharp (f : TestSpace m → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
        C * normPower p (critical (m + 1) p 1) f ≤ gradientEnergy p f := by
      have hN0 : 0 ≤ normPower p (critical (m + 1) p 1) f :=
        Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _
      have hG (g : TestSpace m → ℝ) : 0 ≤ gradientEnergy p g :=
        integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      rcases hN0.eq_or_lt with hN | hN
      · rw [← hN, mul_zero]
        exact hG f
      · have hbdd : BddBelow Cset := by
          refine ⟨0, ?_⟩
          rintro r ⟨g, _, hgn, rfl⟩
          exact div_nonneg (hG g) hgn.le
        exact (le_div_iff₀ hN).mp (csInf_le hbdd ⟨f, ⟨hf, hfc⟩, hN, rfl⟩)
    have hevent := eventually_normalized_displacement_inf_gt (m := m) (p := P) (C := C)
      hp (by simpa only [hpP, Nat.cast_succ] using hpn) hc (fun f hf hfc => by
        simpa only [hpP, normPower, critical, gradientEnergy, Nat.cast_succ, one_mul] using hsharp f hf hfc)
    have horder : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)),
        nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with s h1 h0
      exact ⟨h0, h1⟩
    filter_upwards [horder, hevent] with s hs he
    have hE (f : TestSpace m → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
        fractionalEnergy p s f = normalizedDisplacementEnergy p s f := by
      unfold fractionalEnergy normalizedDisplacementEnergy
      rw [Nat.cast_succ, ordered_pair_integral_eq_displacement
        (integrable_ordered_displacement_kernel hf hfc hp hs.1 hs.2)]
    let n : ℝ := (m : ℝ) + 1
    let q := n * p / (n - s * p)
    have hsets : {r : ℝ | ∃ f : TestSpace m → ℝ,
        (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical (m + 1) p s) f ∧
        r = fractionalEnergy p s f / normPower p (critical (m + 1) p s) f} =
        {r : ℝ | ∃ f : TestSpace m → ℝ,
          (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < (∫ x, |f x| ^ q) ^ (p / q) ∧
          r = normalizedDisplacementEnergy p s f / (∫ x, |f x| ^ q) ^ (p / q)} := by
      ext r
      constructor
      · rintro ⟨f, hf, hN, hR⟩
        rw [hE f hf.1 hf.2] at hR
        exact ⟨f, hf, by simpa only [normPower, critical, Nat.cast_succ, n, q] using hN,
          by simpa only [normPower, critical, Nat.cast_succ, n, q] using hR⟩
      · rintro ⟨f, hf, hN, hR⟩
        rw [← hE f hf.1 hf.2] at hR
        exact ⟨f, hf, by simpa only [normPower, critical, Nat.cast_succ, n, q] using hN,
          by simpa only [normPower, critical, Nat.cast_succ, n, q] using hR⟩
    rw [hsets]
    exact he

end SobolevSharp

open Filter Function MeasureTheory Set
open scoped Topology

namespace SobolevSharp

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


open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace SobolevSharpReduction

open OMA.S_mo_426636

theorem sharp_eq_inv_energyInf {α : Type*} (P : α → Prop) (N E : α → ℝ)
    (energy_nonneg : ∀ x, P x → 0 ≤ E x)
    (test : ∃ x, P x ∧ 0 < N x)
    (positive : 0 < sInf {s : ℝ | ∃ x, P x ∧ 0 < N x ∧ s = E x / N x}) :
    sInf {c : ℝ | 0 ≤ c ∧ ∀ x, P x → N x ≤ c * E x} =
      (sInf {s : ℝ | ∃ x, P x ∧ 0 < N x ∧ s = E x / N x})⁻¹ := by
  let R : Set ℝ := {s | ∃ x, P x ∧ 0 < N x ∧ s = E x / N x}
  let C : Set ℝ := {c | 0 ≤ c ∧ ∀ x, P x → N x ≤ c * E x}
  let s := sInf R
  change 0 < s at positive
  change sInf C = s⁻¹
  have R_nonempty : R.Nonempty := by
    obtain ⟨x, hx, hn⟩ := test
    exact ⟨E x / N x, x, hx, hn, rfl⟩
  have R_bdd : BddBelow R := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, hx, hn, rfl⟩
    exact div_nonneg (energy_nonneg x hx) hn.le
  have inv_member : s⁻¹ ∈ C := by
    refine ⟨(inv_pos.mpr positive).le, fun x hx => ?_⟩
    by_cases hn : 0 < N x
    · have hratio : s ≤ E x / N x := csInf_le R_bdd ⟨x, hx, hn, rfl⟩
      have henergy : N x * s ≤ E x := by
        simpa only [mul_comm] using (le_div_iff₀ hn).mp hratio
      simpa only [div_eq_inv_mul] using (le_div_iff₀ positive).mpr henergy
    · exact (le_of_not_gt hn).trans (mul_nonneg (inv_nonneg.mpr positive.le) (energy_nonneg x hx))
  have inv_least : IsLeast C s⁻¹ := by
    refine ⟨inv_member, ?_⟩
    intro c hc
    have hcpos : 0 < c := by
      refine lt_of_le_of_ne hc.1 ?_
      intro hc0
      obtain ⟨x, hx, hn⟩ := test
      have h := hc.2 x hx
      rw [← hc0, zero_mul] at h
      exact hn.not_ge h
    have hbound : c⁻¹ ≤ s := by
      apply le_csInf R_nonempty
      rintro r ⟨x, hx, hn, rfl⟩
      refine (le_div_iff₀ hn).mpr ?_
      have h : N x / c ≤ E x :=
        (div_le_iff₀ hcpos).mpr (by simpa only [mul_comm] using hc.2 x hx)
      simpa only [div_eq_inv_mul] using h
    apply (inv_le_iff_one_le_mul₀' positive).mpr
    have h := mul_le_mul_of_nonneg_right hbound hcpos.le
    rwa [inv_mul_cancel₀ hcpos.ne'] at h
  exact inv_least.csInf_eq

theorem integrable_abs_rpow_of_hasCompactSupport {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {g : E → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => |g x| ^ p) μ := by
  have hcont : Continuous (fun x => ‖g x‖ ^ p) :=
    hg.norm.rpow_const (fun _ => Or.inr hp.le)
  simpa only [Real.norm_eq_abs] using
    hcont.integrable_of_hasCompactSupport (μ := μ) (hs.norm.rpow_const hp.ne')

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

end SobolevSharpReduction

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace SobolevSharpReduction

open OMA.S_mo_426636

theorem toReal_eLpNorm_eq_rpow_integral {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {f : E → F} {q : ℝ≥0} (hq : 0 < q)
    (hi : Integrable (fun x => ‖f x‖ ^ (q : ℝ)) μ) :
    (eLpNorm f q μ).toReal = (∫ x, ‖f x‖ ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) := by
  have hnonneg : ∀ x, 0 ≤ ‖f x‖ ^ (q : ℝ) := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (q : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ (q : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm (f x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) q.coe_nonneg]
  rw [eLpNorm_nnreal_eq_lintegral hq.ne', hlin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

theorem canonical_gradient_coercivity {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    ∃ C > (0 : ℝ), ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      normPower p (critical n p 1) f ≤ C * gradientEnergy p f := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (hp₀.trans hpn)
  let q := critical n p 1
  have hq : 0 < q := by
    dsimp [q, critical]
    rw [one_mul]
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr hpn)
  let P : ℝ≥0 := p.toNNReal
  let Q : ℝ≥0 := q.toNNReal
  have hP : (P : ℝ) = p := Real.coe_toNNReal _ hp₀.le
  have hQ : (Q : ℝ) = q := Real.coe_toNNReal _ hq.le
  have hp' : 0 < P := NNReal.coe_pos.mp (by simpa only [hP] using hp₀)
  have hq' : 0 < Q := NNReal.coe_pos.mp (by simpa only [hQ] using hq)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hre : (Q : ℝ)⁻¹ = (P : ℝ)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    rw [hP, hQ, hdim]
    dsimp [q, critical]
    rw [one_mul]
    field_simp [hp₀.ne', (hp₀.trans hpn).ne', (sub_pos.mpr hpn).ne']
  let μ : Measure (Space n) := volume
  let K := SNormLESNormFDerivOfEqConst ℝ μ p
  refine ⟨max 1 ((K : ℝ) ^ p), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f hf hs
  have hCP : (1 : ℝ) ≤ P := by simpa only [hP] using hp.le
  have hG := eLpNorm_le_eLpNorm_fderiv_of_eq μ (hf.of_le (by simp)) hs
    (by exact_mod_cast hCP) (by rwa [hdim]) hre
  have hdcont := hf.continuous_fderiv (by simp)
  have hds := hs.fderiv ℝ
  have hdr : (eLpNorm (fderiv ℝ f) P μ) < ⊤ :=
    (hdcont.memLp_of_hasCompactSupport hds).eLpNorm_lt_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hdr.ne) hG
  have hfi : Integrable (fun x => ‖f x‖ ^ (Q : ℝ)) μ :=
    (hf.continuous.norm.rpow_const (fun _ => Or.inr Q.coe_nonneg)).integrable_of_hasCompactSupport
      (hs.norm.rpow_const (show (Q : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hq').ne'))
  have hdi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ (P : ℝ)) μ :=
    (hdcont.norm.rpow_const (fun _ => Or.inr P.coe_nonneg)).integrable_of_hasCompactSupport
      (hds.norm.rpow_const (show (P : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hp').ne'))
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm_eq_rpow_integral hq' hfi,
    toReal_eLpNorm_eq_rpow_integral hp' hdi, hP, hQ] at hreal
  have hn₀ : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hd₀ : 0 ≤ gradientEnergy p f :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hn₀ _) hreal hp₀.le
  change ((∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q)) ^ p ≤
    ((K : ℝ) * (gradientEnergy p f) ^ (1 / p)) ^ p at hpow
  rw [← Real.rpow_mul hn₀, Real.mul_rpow K.coe_nonneg (Real.rpow_nonneg hd₀ _),
    ← Real.rpow_mul hd₀, one_div_mul_cancel hp₀.ne', Real.rpow_one] at hpow
  have hexp : 1 / q * p = p / q := by ring
  rw [hexp] at hpow
  have hbound := mul_le_mul_of_nonneg_right (le_max_right 1 ((K : ℝ) ^ p)) hd₀
  simpa only [normPower, Real.norm_eq_abs] using hpow.trans hbound

theorem canonical_gradient_inf_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
        r = gradientEnergy p f / normPower p (critical n p 1) f} := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : 0 < critical n p 1 := by
    unfold critical
    rw [one_mul]
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr hpn)
  obtain ⟨C, hC, hcoerc⟩ := canonical_gradient_coercivity hp hpn
  obtain ⟨f, hf, hn⟩ := exists_positive_test_norm n p hq
  refine (inv_pos.mpr hC).trans_le (le_csInf ⟨_, f, hf, hn, rfl⟩ ?_)
  rintro r ⟨g, hg, hgn, rfl⟩
  apply (le_div_iff₀ hgn).mpr
  simpa only [div_eq_inv_mul] using (div_le_iff₀ hC).mpr (by
    simpa only [mul_comm] using hcoerc g hg.1 hg.2)

end SobolevSharpReduction

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace SobolevSharpRootAssembly

open OMA.S_mo_426636

def H1 : Prop := ∀ (n : ℕ) (p : ℝ), 1 < p → p < n →
  let classicalRatios : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}
  let fractionalRatios (s : ℝ) : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f}
  ∀ c > bbmFactor n p * sInf classicalRatios,
    ∀ᶠ s in 𝓝[<] (1 : ℝ), sInf (fractionalRatios s) < c

def H2 : Prop := ∀ (n : ℕ) (p : ℝ), 1 < p → p < n →
  let classicalRatios : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}
  let fractionalRatios (s : ℝ) : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f}
  ∀ c < bbmFactor n p * sInf classicalRatios,
    ∀ᶠ s in 𝓝[<] (1 : ℝ), c < sInf (fractionalRatios s)

private theorem canonical_sharp_eq_inv {n : ℕ} (p q : ℝ) (hq : 0 < q)
    (E : (Space n → ℝ) → ℝ) (hEnonneg : ∀ f, 0 ≤ E f)
    (hpos : 0 < sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f ∧ r = E f / normPower p q f}) :
    sharp n p q E = (sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f ∧ r = E f / normPower p q f})⁻¹ := by
  let IsTest (f : Space n → ℝ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f
  have hsets : {C : ℝ | 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      normPower p q f ≤ C * E f} = {C : ℝ | 0 ≤ C ∧ ∀ f, IsTest f → normPower p q f ≤ C * E f} := by
    ext C
    exact ⟨fun ⟨hC, h⟩ => ⟨hC, fun f hf => h f hf.1 hf.2⟩,
      fun ⟨hC, h⟩ => ⟨hC, fun f hf hcs => h f ⟨hf, hcs⟩⟩⟩
  unfold sharp
  rw [hsets]
  exact SobolevSharpReduction.sharp_eq_inv_energyInf IsTest (normPower p q) E
    (fun f _ => hEnonneg f) (SobolevSharpReduction.exists_positive_test_norm n p hq) hpos

theorem main : H1 → H2 → type_of% @OMA.S_mo_426636.main := by
  intro upper lower n p hp hpn
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (hp₀.trans hpn)
  let A := sInf {r : ℝ | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}
  let B (s : ℝ) := sInf {r : ℝ | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f}
  have ha : 0 < A := SobolevSharpReduction.canonical_gradient_inf_pos hp hpn
  have hκ : 0 < bbmFactor n p := SobolevSharpReduction.bbmFactor_pos hn hp₀
  have htarget : 0 < bbmFactor n p * A := mul_pos hκ ha
  have hlim : Tendsto B (𝓝[<] (1 : ℝ)) (𝓝 (bbmFactor n p * A)) :=
    tendsto_order.mpr ⟨lower n p hp hpn, upper n p hp hpn⟩
  have critical_pos {s : ℝ} (hs : s ≤ 1) : 0 < critical n p s := by
    have hsp : s * p ≤ p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hp₀.le
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr (hsp.trans_lt hpn))
  have hclassical : sharp n p (critical n p 1) (gradientEnergy p) = A⁻¹ :=
    canonical_sharp_eq_inv p (critical n p 1) (critical_pos le_rfl) _
      (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ha
  rw [hclassical, div_eq_mul_inv, ← mul_inv_rev]
  apply (hlim.inv₀ htarget.ne').congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)), lower n p hp hpn 0 htarget]
    with s hs hpos
  refine (canonical_sharp_eq_inv p (critical n p s) (critical_pos hs.le) _ ?_ hpos).symm
  intro f
  exact mul_nonneg (sub_nonneg.mpr hs.le) (integral_nonneg fun x => integral_nonneg fun y =>
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

end SobolevSharpRootAssembly


theorem _root_.OMA.anc_solution : type_of% @OMA.S_mo_426636.main := by
  apply SobolevSharpRootAssembly.main
  · intro n p hp hpn classicalRatios fractionalRatios c hc
    exact SobolevSharp.eventually_canonical_energyInf_lt hp hpn hc
  · intro n p hp hpn classicalRatios fractionalRatios c hc
    exact SobolevSharp.eventually_canonical_energyInf_gt hp hpn hc

end V2MO426636


-- Step mo-426636.R1.H2: hypothesis H2 of reduction mo-426636.R1
-- Credit: @ryoiwata
-- H2 := ∀ (n : ℕ) (p : ℝ), 1 < p → p < n →   let classicalRatios : Set ℝ := {r | ∃ f : Space n → ℝ,     (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧       r = gradientEnergy p f / normPower p (critical n p 1) f}   let fractionalRatios (s : ℝ) : Set ℝ := {r | ∃ f : Space n → ℝ,     (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧       r = fractionalEnergy p s f / normPower p (critical n p s) f}   ∀ c < bbmFactor n p * sInf classicalRatios,     ∀ᶠ s in 𝓝[<] (1 : ℝ), c < sInf (fractionalRatios s)  private theorem canonical_sharp_eq_inv {n : ℕ} (p q : ℝ) (hq : 0 < q)     (E : (Space n → ℝ) → ℝ) (hEnonneg : ∀ f, 0 ≤ E f)     (hpos : 0 < sInf {r : ℝ | ∃ f : Space n → ℝ,       (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f ∧ r = E f / normPower p q f}) :     sharp n p q E = (sInf {r : ℝ | ∃ f : Space n → ℝ,       (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f ∧ r = E f / normPower p q f})⁻¹ := by   let IsTest (f : Space n → ℝ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f   have hsets : {C : ℝ | 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →       normPower p q f ≤ C * E f} = {C : ℝ | 0 ≤ C ∧ ∀ f, IsTest f → normPower p q f ≤ C * E f} := by     ext C     exact ⟨fun ⟨hC, h⟩ => ⟨hC, fun f hf => h f hf.1 hf.2⟩,       fun ⟨hC, h⟩ => ⟨hC, fun f hf hcs => h f ⟨hf, hcs⟩⟩⟩   unfold sharp   rw [hsets]   exact SobolevSharpReduction.sharp_eq_inv_energyInf IsTest (normPower p q) E     (fun f _ => hEnonneg f) (SobolevSharpReduction.exists_positive_test_norm n p hq) hpos

theorem OMA.solution : OMA.R_mo_426636_R1.H2 := by
  intro n p hp hpn classicalRatios fractionalRatios c hc
  exact V2MO426636.SobolevSharp.eventually_canonical_energyInf_gt hp hpn hc
