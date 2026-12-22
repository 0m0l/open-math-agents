import OMAStatements.S_mo_86653
import Mathlib

/-!
Disproof of MathOverflow 86653: positive right directional derivatives along all
Minkowski segments do not imply that the unit ball is a local minimum in the
Hausdorff metric.

We take `μ = (1 + g) σ`, where `σ` is the normalized radial pushforward of
3D Lebesgue measure on the unit ball to `S²`, and
`g(u) = (1/4) ∑_{k ≥ 2} 2^{-k} Re((u₀ + i u₁)^k)`.
Then `μ` is a probability measure with center of mass `0`, nonzero projection onto
every harmonic degree `n ≥ 2` (witnessed by `Re((X₀ + i X₁)^n)`), and bounded
density `7/8 ≤ 1 + g ≤ 9/8`.
For the symmetrically shaved unit ball `K_δ = {x ∈ B | |x₂| ≤ 1 - δ}` with small
`δ > 0`, `f₁(K_δ)/f₁(B) = (1 - 3/2 δ² + 1/2 δ³)^(1/3) ≤ 1 - 0.49 δ²`, whereas
`f₂(K_δ) ≥ 1 - (9/8) ∫ (1 - h_{K_δ}) dσ ≥ 1 - 0.40 δ²`, so `f(K_δ) < f(B)`.
-/

open MeasureTheory WithLp Set Metric Filter
open scoped RealInnerProductSpace BigOperators ENNReal

namespace OMA.MO86653Disproof

open OMA.S_mo_86653

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Split `E3` into `ℝ × E2` (the last coordinate and the first two), preserving volume. -/
noncomputable def splitE3 : E3 ≃ᵐ (ℝ × E2) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.toMeasurableEquiv.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.toMeasurableEquiv.symm

lemma volume_preserving_splitE3 : MeasurePreserving splitE3 volume volume := by
  unfold splitE3
  have h1 : MeasurePreserving
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph.toMeasurableEquiv
      volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)
      volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h3 : MeasurePreserving
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph.toMeasurableEquiv.symm
      volume volume := PiLp.volume_preserving_toLp (Fin 2)
  exact ((MeasurePreserving.id volume).prod h3).comp (h2.comp h1)

lemma splitE3_fst (x : E3) : (splitE3 x).1 = x 2 := rfl

lemma splitE3_snd_apply (x : E3) (i : Fin 2) :
    (splitE3 x).2 i = x (Fin.castSucc i) := by
  fin_cases i <;> rfl

lemma norm_sq_e3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma norm_sq_e2 (y : E2) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma norm_sq_splitE3 (x : E3) : ‖x‖ ^ 2 = (splitE3 x).1 ^ 2 + ‖(splitE3 x).2‖ ^ 2 := by
  rw [norm_sq_e3, norm_sq_e2, splitE3_fst, splitE3_snd_apply, splitE3_snd_apply]
  change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = x 2 ^ 2 + (x 0 ^ 2 + x 1 ^ 2)
  ring

lemma unitBall_vol : volume unitBall = ENNReal.ofReal (Real.pi * 4 / 3) := by
  simpa [unitBall] using EuclideanSpace.volume_closedBall_fin_three (0 : E3) 1

lemma unitBall_vol_toReal : (volume unitBall).toReal = Real.pi * 4 / 3 := by
  rw [unitBall_vol, ENNReal.toReal_ofReal (by positivity)]

lemma unitBall_vol_pos : 0 < volume unitBall := by
  rw [unitBall_vol]
  exact ENNReal.ofReal_pos.mpr (by positivity)

lemma unitBall_vol_ne_top : volume unitBall ≠ ⊤ := by
  rw [unitBall_vol]
  exact ENNReal.ofReal_ne_top

/-- A fixed point on `S2` used as fallback for `0`. -/
noncomputable def northPole : S2 :=
  ⟨toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have h : ‖(toLp 2 ![0, 0, 1] : E3)‖ ^ 2 = 1 := by
      rw [norm_sq_e3]
      change (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1
      norm_num
    nlinarith [norm_nonneg (toLp 2 ![0, 0, 1] : E3)]⟩

/-- Radial projection from `E3` to `S2`. -/
noncomputable def radialProj (x : E3) : S2 :=
  if hx : x = 0 then northPole
  else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

lemma measurable_radialProj : Measurable radialProj := by
  have hm : Measurable (fun x : E3 => (radialProj x).1) := by
    have hval : (fun x : E3 => (radialProj x).1) =
        fun x : E3 => if x = 0 then northPole.1 else ‖x‖⁻¹ • x := by
      ext x; unfold radialProj; split_ifs <;> rfl
    rw [hval]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      ((continuous_norm.measurable.inv).smul measurable_id)
  exact hm.subtype_mk

/-- Uniform probability measure on `S2` as normalized pushforward of 3D Lebesgue measure on `unitBall`. -/
noncomputable def sigma : Measure S2 :=
  (volume unitBall)⁻¹ • Measure.map radialProj (volume.restrict unitBall)

instance : IsProbabilityMeasure sigma := by
  refine ⟨?_⟩
  rw [sigma, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_radialProj MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.inv_mul_cancel unitBall_vol_pos.ne' unitBall_vol_ne_top

/-- Integral with respect to `sigma` rewritten as normalized integral on `unitBall`. -/
lemma integral_sigma {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : S2 → F} (hf : AEStronglyMeasurable f (Measure.map radialProj (volume.restrict unitBall))) :
    ∫ u : S2, f u ∂sigma = (volume unitBall).toReal⁻¹ • ∫ x in unitBall, f (radialProj x) := by
  rw [sigma, integral_smul_measure, ENNReal.toReal_inv,
    integral_map measurable_radialProj.aemeasurable hf]

/-- Measurable equivalence on `S2` induced by a linear isometry equivalence of `E3`. -/
noncomputable def lieS2Equiv (L : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ᵐ S2 :=
  ({ toFun := fun u => ⟨L u.1, by
        rw [mem_sphere_zero_iff_norm, L.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩
     invFun := fun u => ⟨L.symm u.1, by
        rw [mem_sphere_zero_iff_norm, L.symm.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩
     left_inv := fun u => Subtype.ext (L.symm_apply_apply u.1)
     right_inv := fun u => Subtype.ext (L.apply_symm_apply u.1)
     continuous_toFun := (L.continuous.comp continuous_subtype_val).subtype_mk _
     continuous_invFun := (L.symm.continuous.comp continuous_subtype_val).subtype_mk _ } : S2 ≃ₜ S2).toMeasurableEquiv

/-- Any linear isometry equivalence of `E3` preserves `sigma` via `lieS2Equiv`. -/
lemma measurePreserving_of_lie (L : E3 ≃ₗᵢ[ℝ] E3) :
    MeasurePreserving (lieS2Equiv L) sigma sigma := by
  refine ⟨(lieS2Equiv L).measurable, ?_⟩
  rw [sigma, Measure.map_smul]
  congr 1
  rw [Measure.map_map (lieS2Equiv L).measurable measurable_radialProj]
  have hLmp : MeasurePreserving L (volume.restrict unitBall) (volume.restrict unitBall) := by
    have hpre : L ⁻¹' unitBall = unitBall := by
      ext x
      simp [unitBall]
    have h1 := L.measurePreserving.restrict_preimage_emb L.toHomeomorph.measurableEmbedding unitBall
    simpa [hpre] using h1
  have hae : ((lieS2Equiv L) ∘ radialProj) =ᵐ[volume.restrict unitBall] (radialProj ∘ L) := by
    have h0 : volume ({0} : Set E3) = 0 := measure_singleton 0
    have h0r : (volume.restrict unitBall) ({0} : Set E3) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq h0) (bot_le)
    filter_upwards [ae_iff.mpr (show (volume.restrict unitBall) {x | ¬ x ≠ 0} = 0 by
      simpa using h0r)] with x hx
    have hLx : L x ≠ 0 := fun h => hx (L.injective (by simpa using h))
    apply Subtype.ext
    simp [Function.comp_apply, lieS2Equiv, radialProj, dif_neg hx, dif_neg hLx, map_smul, L.norm_map]
  rw [Measure.map_congr hae, ← Measure.map_map measurable_radialProj L.continuous.measurable, hLmp.map_eq]

lemma integral_comp_lie (L : E3 ≃ₗᵢ[ℝ] E3) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : S2 → F) :
    ∫ u : S2, f (lieS2Equiv L u) ∂sigma = ∫ u : S2, f u ∂sigma :=
  (measurePreserving_of_lie L).integral_comp' (g := f)

/-- Linear isometry equivalence induced by an element of `SO(3)`. -/
noncomputable def rotEquiv (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : E3 ≃ₗᵢ[ℝ] E3 := by
  have hmem : ϑ.1 ∈ Matrix.orthogonalGroup (Fin 3) ℝ := ϑ.2.1
  have hmul1 : ϑ.1 * Matrix.transpose ϑ.1 = 1 := by
    simpa [Matrix.mem_orthogonalGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem
  have hmul2 : Matrix.transpose ϑ.1 * ϑ.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hmem.1
  let e : E3 ≃ₗ[ℝ] E3 :=
    { toFun := rotVec ϑ
      map_add' := fun x y => by
        ext i; simp [rotVec, Matrix.mulVec_add]
      map_smul' := fun c x => by
        ext i; simp [rotVec, Matrix.mulVec_smul]
      invFun := fun x => toLp 2 ((Matrix.transpose ϑ.1).mulVec (ofLp x))
      left_inv := fun x => by
        ext i
        have := congrFun (congrArg Matrix.mulVec hmul2) (ofLp x)
        simpa [rotVec, Matrix.mulVec_mulVec] using congrFun this i
      right_inv := fun x => by
        ext i
        have := congrFun (congrArg Matrix.mulVec hmul1) (ofLp x)
        simpa [rotVec, Matrix.mulVec_mulVec] using congrFun this i }
  refine ⟨e, fun x => ?_⟩
  have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hdot : dotProduct (ϑ.1.mulVec (ofLp x)) (ϑ.1.mulVec (ofLp x)) =
        dotProduct (ofLp x) (ofLp x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hmul2, Matrix.one_mulVec]
    have hnorm : ∀ v : E3, ‖v‖ ^ 2 = dotProduct (ofLp v) (ofLp v) := fun v => by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    simpa [e, rotVec, hnorm] using hdot
  nlinarith [norm_nonneg (e x), norm_nonneg x]

lemma rotEquiv_apply (ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : E3) :
    rotEquiv ϑ x = rotVec ϑ x := rfl

/-- Rotation in the `(0, 1)` plane by angle `α`. -/
noncomputable def rotZ (α : ℝ) : E3 ≃ₗᵢ[ℝ] E3 := by
  let f : E3 → E3 := fun x =>
    toLp 2 ![Real.cos α * x 0 - Real.sin α * x 1, Real.sin α * x 0 + Real.cos α * x 1, x 2]
  let g : E3 → E3 := fun x =>
    toLp 2 ![Real.cos α * x 0 + Real.sin α * x 1, -Real.sin α * x 0 + Real.cos α * x 1, x 2]
  have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  let e : E3 ≃ₗ[ℝ] E3 :=
    { toFun := f
      map_add' := fun x y => by ext i; fin_cases i <;> simp [f] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [f] <;> ring
      invFun := g
      left_inv := fun x => by
        ext i; fin_cases i <;> simp [f, g]
        · calc Real.cos α * (Real.cos α * x 0 - Real.sin α * x 1) +
              Real.sin α * (Real.sin α * x 0 + Real.cos α * x 1)
              = (Real.cos α ^ 2 + Real.sin α ^ 2) * x 0 := by ring
            _ = x 0 := by rw [hsc, one_mul]
        · calc -(Real.sin α * (Real.cos α * x 0 - Real.sin α * x 1)) +
              Real.cos α * (Real.sin α * x 0 + Real.cos α * x 1)
              = (Real.cos α ^ 2 + Real.sin α ^ 2) * x 1 := by ring
            _ = x 1 := by rw [hsc, one_mul]
      right_inv := fun x => by
        ext i; fin_cases i <;> simp [f, g]
        · calc Real.cos α * (Real.cos α * x 0 + Real.sin α * x 1) -
              Real.sin α * (-(Real.sin α * x 0) + Real.cos α * x 1)
              = (Real.cos α ^ 2 + Real.sin α ^ 2) * x 0 := by ring
            _ = x 0 := by rw [hsc, one_mul]
        · calc Real.sin α * (Real.cos α * x 0 + Real.sin α * x 1) +
              Real.cos α * (-(Real.sin α * x 0) + Real.cos α * x 1)
              = (Real.cos α ^ 2 + Real.sin α ^ 2) * x 1 := by ring
            _ = x 1 := by rw [hsc, one_mul] }
  refine ⟨e, fun x => ?_⟩
  have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_e3, norm_sq_e3]
    change (Real.cos α * x 0 - Real.sin α * x 1) ^ 2 +
      (Real.sin α * x 0 + Real.cos α * x 1) ^ 2 + x 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    nlinarith [hsc]
  nlinarith [norm_nonneg (e x), norm_nonneg x]

/-- Reflection `x₂ ↦ -x₂` on `E3`. -/
noncomputable def reflZ : E3 ≃ₗᵢ[ℝ] E3 := by
  let f : E3 → E3 := fun x => toLp 2 ![x 0, x 1, -x 2]
  let e : E3 ≃ₗ[ℝ] E3 :=
    { toFun := f
      map_add' := fun x y => by ext i; fin_cases i <;> simp [f] <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [f] <;> ring
      invFun := f
      left_inv := fun x => by ext i; fin_cases i <;> simp [f]
      right_inv := fun x => by ext i; fin_cases i <;> simp [f] }
  refine ⟨e, fun x => ?_⟩
  have hsq : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_e3, norm_sq_e3]
    change x 0 ^ 2 + x 1 ^ 2 + (-x 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    ring
  nlinarith [norm_nonneg (e x), norm_nonneg x]

/-- Complex horizontal coordinate `z(u) = u₀ + i u₁`. -/
def zCoord (x : E3) : ℂ := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

lemma norm_zCoord_le (u : S2) : ‖zCoord u.1‖ ≤ 1 := by
  have h1 : ‖zCoord u.1‖ ^ 2 = u.1 0 ^ 2 + u.1 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [zCoord, sq]
  have h2 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have h3 : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
    have := norm_sq_e3 u.1; rw [h2] at this; linarith
  nlinarith [norm_nonneg (zCoord u.1), sq_nonneg (u.1 2)]

lemma zCoord_rotZ (α : ℝ) (x : E3) :
    zCoord (rotZ α x) = Complex.exp (α * Complex.I) * zCoord x := by
  apply Complex.ext
  · simp [zCoord, rotZ, Complex.exp_mul_I]
  · simp [zCoord, rotZ, Complex.exp_mul_I]
    ring

lemma norm_sq_zCoord_rotZ (α : ℝ) (x : E3) :
    (rotZ α x 0) ^ 2 + (rotZ α x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have h : ‖zCoord (rotZ α x)‖ = ‖zCoord x‖ := by
    rw [zCoord_rotZ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖zCoord (rotZ α x)‖ ^ 2 = ‖zCoord x‖ ^ 2 := by rw [h]
  simp only [Complex.sq_norm, Complex.normSq_apply, zCoord] at hsq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add] at hsq
  linarith

/-- Any integral of `(x₀² + x₁²)^m * z(x)^k` over `sigma` vanishes for `k ≥ 1`. -/
lemma integral_zCoord_pow_eq_zero (m k : ℕ) (hk : 1 ≤ k) :
    ∫ u : S2, ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k ∂sigma = 0 := by
  let α : ℝ := Real.pi / (k : ℝ)
  let f : S2 → ℂ := fun u => ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k
  have hrot : ∫ u : S2, f (lieS2Equiv (rotZ α) u) ∂sigma = ∫ u : S2, f u ∂sigma :=
    integral_comp_lie (rotZ α) f
  have hpt : ∀ u : S2, f (lieS2Equiv (rotZ α) u) = -f u := by
    intro u
    change ((rotZ α u.1 0 ^ 2 + rotZ α u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord (rotZ α u.1)) ^ k = -f u
    rw [norm_sq_zCoord_rotZ, zCoord_rotZ, mul_pow, ← Complex.exp_nat_mul]
    have harg : (k : ℂ) * ((α : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [α, Complex.ofReal_div, Complex.ofReal_natCast]
      field_simp [hk0]
    rw [harg, Complex.exp_pi_mul_I]
    simp only [f]
    ring
  simp_rw [hpt, integral_neg] at hrot
  have h2 : (2 : ℂ) * ∫ u : S2, f u ∂sigma = 0 := by
    calc (2 : ℂ) * ∫ u : S2, f u ∂sigma
        = (∫ u : S2, f u ∂sigma) + (∫ u : S2, f u ∂sigma) := by ring
      _ = (∫ u : S2, f u ∂sigma) + (-(∫ u : S2, f u ∂sigma)) := by rw [hrot]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma integral_re_zCoord_pow_eq_zero (m k : ℕ) (hk : 1 ≤ k) :
    ∫ u : S2, (u.1 0 ^ 2 + u.1 1 ^ 2) ^ m * ((zCoord u.1) ^ k).re ∂sigma = 0 := by
  have h : Complex.reCLM (∫ u : S2, ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k ∂sigma) = 0 := by
    rw [integral_zCoord_pow_eq_zero m k hk, map_zero]
  have hint : Integrable (fun u : S2 => ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k) sigma := by
    have hcont : Continuous (fun u : S2 => ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k) := by
      have hc0 : Continuous (fun u : S2 => u.1 0) := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
      have hc1 : Continuous (fun u : S2 => u.1 1) := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
      have hzc : Continuous (fun u : S2 => zCoord u.1) :=
        (Complex.continuous_ofReal.comp hc0).add ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
      exact ((Complex.continuous_ofReal.comp ((hc0.pow 2).add (hc1.pow 2))).pow m).mul (hzc.pow k)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Complex.reCLM.integral_comp_comm hint] at h
  have hfn : (fun u : S2 => Complex.reCLM (((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k)) =
      fun u : S2 => (u.1 0 ^ 2 + u.1 1 ^ 2) ^ m * ((zCoord u.1) ^ k).re := by
    ext u
    rw [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rwa [hfn] at h

lemma integral_im_zCoord_pow_eq_zero (m k : ℕ) (hk : 1 ≤ k) :
    ∫ u : S2, (u.1 0 ^ 2 + u.1 1 ^ 2) ^ m * ((zCoord u.1) ^ k).im ∂sigma = 0 := by
  have h : Complex.imCLM (∫ u : S2, ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k ∂sigma) = 0 := by
    rw [integral_zCoord_pow_eq_zero m k hk, map_zero]
  have hint : Integrable (fun u : S2 => ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k) sigma := by
    have hcont : Continuous (fun u : S2 => ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k) := by
      have hc0 : Continuous (fun u : S2 => u.1 0) := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
      have hc1 : Continuous (fun u : S2 => u.1 1) := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
      have hzc : Continuous (fun u : S2 => zCoord u.1) :=
        (Complex.continuous_ofReal.comp hc0).add ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
      exact ((Complex.continuous_ofReal.comp ((hc0.pow 2).add (hc1.pow 2))).pow m).mul (hzc.pow k)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← Complex.imCLM.integral_comp_comm hint] at h
  have hfn : (fun u : S2 => Complex.imCLM (((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ m * (zCoord u.1) ^ k)) =
      fun u : S2 => (u.1 0 ^ 2 + u.1 1 ^ 2) ^ m * ((zCoord u.1) ^ k).im := by
    ext u
    rw [Complex.imCLM_apply, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  rwa [hfn] at h

/-- The explicit homogeneous harmonic polynomial `Re((X₀ + i X₁)^n)`. -/
noncomputable def harmPoly (n : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
      MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ (2 * k)

lemma harmPoly_eval (n : ℕ) (x : E3) :
    MvPolynomial.eval (ofLp x) (harmPoly n) = ((zCoord x) ^ n).re := by
  unfold harmPoly zCoord
  rw [map_sum]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [add_pow]
  rw [Complex.re_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((x 0 : ℂ) ^ j * ((x 1 : ℂ) * Complex.I) ^ (n - j) * (n.choose j : ℂ)).re =
      if Even (n - j) then
        (-1 : ℝ) ^ ((n - j) / 2) * (n.choose j : ℝ) * x 0 ^ j * x 1 ^ (n - j)
      else 0 := by
    intro j _
    have hrearr : (x 0 : ℂ) ^ j * ((x 1 : ℂ) * Complex.I) ^ (n - j) * (n.choose j : ℂ) =
        (((n.choose j : ℝ) * x 0 ^ j * x 1 ^ (n - j) : ℝ) : ℂ) * Complex.I ^ (n - j) := by
      rw [mul_pow]; push_cast; ring
    rw [hrearr]
    by_cases he : Even (n - j)
    · rw [if_pos he]
      obtain ⟨k, hk⟩ := he
      have hk' : (n - j) / 2 = k := by omega
      have hI2k : Complex.I ^ (n - j) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
        rw [show n - j = 2 * k by omega, pow_mul, Complex.I_sq]; push_cast; rfl
      rw [hk', hI2k, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · rw [if_neg he]
      have ho : Odd (n - j) := Nat.not_even_iff_odd.mp he
      obtain ⟨k, hk⟩ := ho
      have hIodd : Complex.I ^ (n - j) = (((-1 : ℝ) ^ k : ℝ) : ℂ) * Complex.I := by
        rw [hk, pow_succ, pow_mul, Complex.I_sq]; push_cast; rfl
      rw [hIodd, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_im]
      simp
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun k => n - 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, ⟨k, by omega⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ < n / 2 + 1 := Finset.mem_range.mp hk₁
    have h2 : k₂ < n / 2 + 1 := Finset.mem_range.mp hk₂
    dsimp only at heq
    omega
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjle : j < n + 1 := Finset.mem_range.mp hj'.1
    obtain ⟨k, hk⟩ := hj'.2
    exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hsub : n - (n - 2 * k) = 2 * k := by omega
    rw [hsub, show 2 * k / 2 = k by omega, Nat.choose_symm (by omega)]

lemma harmPoly_isHarmonicHomogeneous (n : ℕ) : IsHarmonicHomogeneousPoly n (harmPoly n) := by
  constructor
  · unfold harmPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
    rw [Finset.mem_range] at hk
    have h1 : (MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    have h3 : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    have hmul := (h1.mul (h2.pow (n - 2 * k))).mul (h3.pow (2 * k))
    have hdeg : 0 + 1 * (n - 2 * k) + 1 * (2 * k) = n := by omega
    rwa [hdeg] at hmul
  · rw [Fin.sum_univ_three]
    have hp2 : MvPolynomial.pderiv 2 (harmPoly n) = 0 := by
      unfold harmPoly
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C]
    rw [hp2, map_zero, add_zero]
    have hx00 : MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) = 1 :=
      MvPolynomial.pderiv_X_self 0
    have hx01 : MvPolynomial.pderiv (0 : Fin 3) (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    have hx11 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) ℝ) = 1 :=
      MvPolynomial.pderiv_X_self 1
    have hx10 : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℝ) = 0 :=
      MvPolynomial.pderiv_X_of_ne (by decide)
    have hpderiv_X_pow_two : ∀ (i : Fin 3) (m : ℕ),
        MvPolynomial.pderiv i (MvPolynomial.pderiv i ((MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ m)) =
          MvPolynomial.C ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) * (MvPolynomial.X i : MvPolynomial (Fin 3) ℝ) ^ (m - 2) := by
      intro i m
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
        MvPolynomial.pderiv_mul, ← map_natCast MvPolynomial.C m, MvPolynomial.pderiv_C, zero_mul, zero_add,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, Nat.sub_sub,
        map_mul, map_natCast, map_natCast]
      ring
    have hp0 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (harmPoly n)) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) *
            ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ)) *
            MvPolynomial.X 0 ^ (n - 2 * k - 2) * MvPolynomial.X 1 ^ (2 * k) := by
      unfold harmPoly
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hx1p : MvPolynomial.pderiv 0 ((MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ) ^ (2 * k)) = 0 := by
        rw [MvPolynomial.pderiv_pow, hx01, mul_zero]
      have hc : MvPolynomial.pderiv 0 (MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
          MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k) * MvPolynomial.X 1 ^ (2 * k)) =
          MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
            MvPolynomial.pderiv 0 (MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k)) * MvPolynomial.X 1 ^ (2 * k) := by
        rw [MvPolynomial.pderiv_mul, hx1p, mul_zero, add_zero,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
      have hc2 : MvPolynomial.pderiv 0 (MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
          MvPolynomial.pderiv 0 (MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k)) * MvPolynomial.X 1 ^ (2 * k)) =
          MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
            MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k))) *
            MvPolynomial.X 1 ^ (2 * k) := by
        rw [MvPolynomial.pderiv_mul, hx1p, mul_zero, add_zero,
          MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
      rw [hc, hc2, hpderiv_X_pow_two 0 (n - 2 * k)]
      simp only [map_mul]; ring
    have hp1 : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (harmPoly n)) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) *
            ((2 * k : ℕ) : ℝ) * ((2 * k - 1 : ℕ) : ℝ)) *
            MvPolynomial.X 0 ^ (n - 2 * k) * MvPolynomial.X 1 ^ (2 * k - 2) := by
      unfold harmPoly
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : MvPolynomial.pderiv 1 (MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
          MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k) * MvPolynomial.X 1 ^ (2 * k)) =
          MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
            MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k) * MvPolynomial.pderiv 1 (MvPolynomial.X 1 ^ (2 * k)) := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
          MvPolynomial.pderiv_pow, hx10, mul_zero, mul_zero, zero_mul, zero_add]
      have hc2 : MvPolynomial.pderiv 1 (MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
          MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k) * MvPolynomial.pderiv 1 (MvPolynomial.X 1 ^ (2 * k))) =
          MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ)) *
            MvPolynomial.X (0 : Fin 3) ^ (n - 2 * k) *
            MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (MvPolynomial.X 1 ^ (2 * k))) := by
        rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add,
          MvPolynomial.pderiv_pow, hx10, mul_zero, mul_zero, zero_mul, zero_add]
      rw [hc, hc2, hpderiv_X_pow_two 1 (2 * k)]
      simp only [map_mul]; ring
    rw [hp0, hp1]
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h0 : n / 2 + 1 = 1 := by omega
      rw [h0, Finset.sum_range_one, Finset.sum_range_one]
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hlast0 : MvPolynomial.C ((-1 : ℝ) ^ (n / 2) * (n.choose (2 * (n / 2)) : ℝ) *
          ((n - 2 * (n / 2) : ℕ) : ℝ) * ((n - 2 * (n / 2) - 1 : ℕ) : ℝ)) *
          MvPolynomial.X (0 : Fin 3) ^ (n - 2 * (n / 2) - 2) * MvPolynomial.X 1 ^ (2 * (n / 2)) = 0 := by
        have : n - 2 * (n / 2) = 0 ∨ n - 2 * (n / 2) = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hfirst1 : MvPolynomial.C ((-1 : ℝ) ^ 0 * (n.choose (2 * 0) : ℝ) *
          ((2 * 0 : ℕ) : ℝ) * ((2 * 0 - 1 : ℕ) : ℝ)) *
          MvPolynomial.X (0 : Fin 3) ^ (n - 2 * 0) * MvPolynomial.X 1 ^ (2 * 0 - 2) = 0 := by
        simp
      rw [hlast0, hfirst1, add_zero, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      have he1 : n - 2 * (k + 1) = n - 2 * k - 2 := by omega
      have he2 : 2 * (k + 1) - 2 = 2 * k := by omega
      rw [he1, he2]
      have hcomb : n.choose (2 * k) * (n - 2 * k) * (n - 2 * k - 1) =
          n.choose (2 * (k + 1)) * (2 * (k + 1)) * (2 * (k + 1) - 1) := by
        have h1 : n.choose (2 * k + 1) * (2 * k + 1) = n.choose (2 * k) * (n - 2 * k) := by
          have := Nat.choose_succ_right_eq n (2 * k)
          linarith
        have h2 : n.choose (2 * k + 2) * (2 * k + 2) = n.choose (2 * k + 1) * (n - (2 * k + 1)) := by
          have := Nat.choose_succ_right_eq n (2 * k + 1)
          linarith
        have h3 : n - (2 * k + 1) = n - 2 * k - 1 := by omega
        have h4 : 2 * (k + 1) = 2 * k + 2 := by omega
        have h5 : 2 * k + 2 - 1 = 2 * k + 1 := by omega
        rw [h4, h5]
        calc n.choose (2 * k) * (n - 2 * k) * (n - 2 * k - 1)
            = n.choose (2 * k + 1) * (2 * k + 1) * (n - (2 * k + 1)) := by rw [h1, h3]
          _ = n.choose (2 * k + 1) * (n - (2 * k + 1)) * (2 * k + 1) := by ring
          _ = n.choose (2 * k + 2) * (2 * k + 2) * (2 * k + 1) := by rw [← h2]
      have hcombR : (n.choose (2 * k) : ℝ) * ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ) =
          (n.choose (2 * (k + 1)) : ℝ) * ((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hcomb
      have hcoeff :
          (-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) * ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ) +
          (-1 : ℝ) ^ (k + 1) * (n.choose (2 * (k + 1)) : ℝ) * ((2 * (k + 1) : ℕ) : ℝ) *
            ((2 * (k + 1) - 1 : ℕ) : ℝ) = 0 := by
        rw [pow_succ]
        linear_combination (-1 : ℝ) ^ k * hcombR
      calc (MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) *
            ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ)) : MvPolynomial (Fin 3) ℝ) *
            MvPolynomial.X 0 ^ (n - 2 * k - 2) * MvPolynomial.X 1 ^ (2 * k) +
          MvPolynomial.C ((-1 : ℝ) ^ (k + 1) * (n.choose (2 * (k + 1)) : ℝ) *
            ((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) *
            MvPolynomial.X 0 ^ (n - 2 * k - 2) * MvPolynomial.X 1 ^ (2 * k)
          = MvPolynomial.C ((-1 : ℝ) ^ k * (n.choose (2 * k) : ℝ) *
            ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ) +
            (-1 : ℝ) ^ (k + 1) * (n.choose (2 * (k + 1)) : ℝ) *
            ((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) - 1 : ℕ) : ℝ)) *
            MvPolynomial.X 0 ^ (n - 2 * k - 2) * MvPolynomial.X 1 ^ (2 * k) := by
              rw [map_add]; ring
        _ = 0 := by rw [hcoeff, map_zero, zero_mul, zero_mul]

/-- The density perturbation `g(u) = (1/4) ∑_{k ≥ 2} 2^{-k} Re((u₀ + i u₁)^k)`. -/
noncomputable def gTerm (k : ℕ) (u : S2) : ℝ :=
  if 2 ≤ k then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ((zCoord u.1) ^ k).re else 0

noncomputable def gFun (u : S2) : ℝ := ∑' k : ℕ, gTerm k u

lemma norm_gTerm_le (k : ℕ) (u : S2) : ‖gTerm k u‖ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
  unfold gTerm
  split_ifs
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hre : |((zCoord u.1) ^ k).re| ≤ 1 := by
      calc |((zCoord u.1) ^ k).re| ≤ ‖(zCoord u.1) ^ k‖ := Complex.abs_re_le_norm _
        _ = ‖zCoord u.1‖ ^ k := norm_pow _ _
        _ ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg _) (norm_zCoord_le u) k
        _ = 1 := one_pow k
    nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k by positivity]
  · simp

lemma summable_gBound : Summable (fun k : ℕ => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma continuous_gTerm (k : ℕ) : Continuous (gTerm k) := by
  unfold gTerm
  split_ifs
  · have hc0 : Continuous (fun u : S2 => u.1 0) := (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
    have hc1 : Continuous (fun u : S2 => u.1 1) := (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    have hzc : Continuous (fun u : S2 => zCoord u.1) :=
      (Complex.continuous_ofReal.comp hc0).add ((Complex.continuous_ofReal.comp hc1).mul continuous_const)
    exact continuous_const.mul (Complex.continuous_re.comp (hzc.pow k))
  · exact continuous_const

lemma continuous_gFun : Continuous gFun :=
  continuous_tsum continuous_gTerm summable_gBound norm_gTerm_le

lemma abs_gFun_le (u : S2) : |gFun u| ≤ 1 / 8 := by
  have hsum_u : Summable (fun k : ℕ => ‖gTerm k u‖) :=
    summable_gBound.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_gTerm_le · u)
  have h1 : |gFun u| ≤ ∑' k : ℕ, ‖gTerm k u‖ := by
    simpa [gFun, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_u
  have h2 : ∑' k : ℕ, ‖gTerm k u‖ ≤ ∑' k : ℕ, (if 2 ≤ k then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) := by
    refine Summable.tsum_le_tsum (fun k => ?_) hsum_u
      (summable_gBound.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact le_rfl; positivity]))
    split_ifs with hk
    · exact norm_gTerm_le k u
    · simp [gTerm, hk]
  have h3 : (∑' k : ℕ, if 2 ≤ k then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) = 1 / 8 := by
    have hsum : ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsplit := summable_gBound.sum_add_tsum_nat_add 2
    have htail : (∑' k : ℕ, if 2 ≤ k then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) =
        ∑' k : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have h0 : Summable (fun k : ℕ => if 2 ≤ k then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k else 0) :=
        summable_gBound.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> [exact le_rfl; positivity])
      rw [← h0.sum_add_tsum_nat_add 2]
      have : ∑ i ∈ Finset.range 2, (if 2 ≤ i then (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i else 0) = 0 := by
        simp [Finset.sum_range_succ]
      rw [this, zero_add]
      refine tsum_congr fun k => ?_
      simp [show 2 ≤ k + 2 by omega]
    rw [htail]
    have hinit : ∑ i ∈ Finset.range 2, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ i = 3 / 8 := by
      simp [Finset.sum_range_succ]; norm_num
    linarith
  linarith

/-- The counterexample probability measure `μ = (1 + g) σ`. -/
noncomputable def mu : Measure S2 :=
  sigma.withDensity (fun u => ENNReal.ofReal (1 + gFun u))

lemma one_add_gFun_nonneg (u : S2) : 0 ≤ 1 + gFun u := by
  have := (abs_le.mp (abs_gFun_le u)).1; linarith

lemma one_add_gFun_le (u : S2) : 1 + gFun u ≤ 9 / 8 := by
  have := (abs_le.mp (abs_gFun_le u)).2; linarith

lemma integral_gFun_eq_zero : ∫ u : S2, gFun u ∂sigma = 0 := by
  unfold gFun
  rw [integral_tsum (fun k => (continuous_gTerm k).aestronglyMeasurable)
    (ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr (summable_gBound.toNNReal)) ?_)]
  · have hzero : ∀ k : ℕ, ∫ u : S2, gTerm k u ∂sigma = 0 := by
      intro k
      unfold gTerm
      split_ifs with hk
      · rw [integral_const_mul]
        have h0 := integral_re_zCoord_pow_eq_zero 0 k (by omega)
        simp only [pow_zero, one_mul] at h0
        rw [h0, mul_zero]
      · simp
    simp_rw [hzero, tsum_zero]
  · refine ENNReal.tsum_le_tsum fun k => ?_
    calc ∫⁻ u : S2, ‖gTerm k u‖ₑ ∂sigma
        ≤ ∫⁻ _ : S2, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ∂sigma := by
          refine lintegral_mono fun u => ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_gTerm_le k u)
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) := by simp
      _ = (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k).toNNReal : ℝ≥0∞) := by rw [ENNReal.ofReal]

lemma isProbabilityMeasure_mu : IsProbabilityMeasure mu := by
  refine ⟨?_⟩
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun u : S2 => 1 + gFun u) sigma :=
    (continuous_const.add continuous_gFun).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall one_add_gFun_nonneg)]
  rw [integral_add (integrable_const _) (continuous_gFun.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), integral_gFun_eq_zero, integral_const]
  simp

lemma integral_mu_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : S2 → F) :
    ∫ u : S2, f u ∂mu = ∫ u : S2, (1 + gFun u) • f u ∂sigma := by
  have hm : Measurable (fun u : S2 => ENNReal.ofReal (1 + gFun u)) :=
    (continuous_const.add continuous_gFun).measurable.ennreal_ofReal
  rw [mu, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun u => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (one_add_gFun_nonneg u)]

lemma mu_center_of_mass : ∫ u : S2, (u : E3) ∂mu = 0 := by
  rw [integral_mu_eq]
  have hint : Integrable (fun u : S2 => (1 + gFun u) • (u : E3)) sigma :=
    ((continuous_const.add continuous_gFun).smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  ext i
  have heval := (EuclideanSpace.proj i).integral_comp_comm hint
  change (EuclideanSpace.proj i) (∫ u : S2, (1 + gFun u) • (u : E3) ∂sigma) = 0
  rw [← heval]
  have hsplit : (fun u : S2 => (EuclideanSpace.proj i) ((1 + gFun u) • (u : E3))) =
      fun u : S2 => u.1 i + gFun u * u.1 i := by
    ext u
    change (1 + gFun u) * u.1 i = u.1 i + gFun u * u.1 i
    ring
  rw [hsplit, integral_add]
  · have hcoord0 : ∫ u : S2, u.1 i ∂sigma = 0 := by
      fin_cases i
      · have h0 := integral_re_zCoord_pow_eq_zero 0 1 le_rfl
        simpa [zCoord] using h0
      · have h0 := integral_im_zCoord_pow_eq_zero 0 1 le_rfl
        simpa [zCoord] using h0
      · change ∫ u : S2, u.1 2 ∂sigma = 0
        have hrot := integral_comp_lie reflZ (fun u : S2 => u.1 2)
        have hpt : ∀ u : S2, (lieS2Equiv reflZ u).1 2 = -(u.1 2) := fun u => rfl
        simp_rw [hpt, integral_neg] at hrot
        linarith
    have hg0 : ∫ u : S2, gFun u * u.1 i ∂sigma = 0 := by
      have hrew : (fun u : S2 => gFun u * u.1 i) = fun u : S2 => ∑' k : ℕ, gTerm k u * u.1 i := by
        ext u; rw [gFun, tsum_mul_right]
      rw [hrew, integral_tsum]
      · have hz : ∀ k : ℕ, ∫ u : S2, gTerm k u * u.1 i ∂sigma = 0 := by
          intro k
          unfold gTerm
          split_ifs with hk
          · have hpull : (fun u : S2 => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ((zCoord u.1) ^ k).re * u.1 i) =
                fun u : S2 => ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * (((zCoord u.1) ^ k).re * u.1 i) := by
              ext u; ring
            rw [hpull, integral_const_mul]
            have hzero : ∫ u : S2, ((zCoord u.1) ^ k).re * u.1 i ∂sigma = 0 := by
              fin_cases i
              · change ∫ u : S2, ((zCoord u.1) ^ k).re * u.1 0 ∂sigma = 0
                have hpt : ∀ u : S2, ((zCoord u.1) ^ k).re * u.1 0 =
                    (1 / 2 : ℝ) * (((zCoord u.1) ^ (k + 1)).re +
                      (u.1 0 ^ 2 + u.1 1 ^ 2) * ((zCoord u.1) ^ (k - 1)).re) := by
                  intro u
                  have hzk : (zCoord u.1) ^ k = (zCoord u.1) ^ (k - 1) * zCoord u.1 := by
                    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                  have hz1 : (zCoord u.1) ^ (k + 1) = (zCoord u.1) ^ k * zCoord u.1 := pow_succ _ _
                  rw [hz1]
                  have hre1 : ((zCoord u.1) ^ k * zCoord u.1).re =
                      ((zCoord u.1) ^ k).re * u.1 0 - ((zCoord u.1) ^ k).im * u.1 1 := by
                    simp [zCoord, Complex.mul_re]
                  have hre2 : ((zCoord u.1) ^ k * starRingEnd ℂ (zCoord u.1)).re =
                      ((zCoord u.1) ^ k).re * u.1 0 + ((zCoord u.1) ^ k).im * u.1 1 := by
                    simp [zCoord, Complex.mul_re]
                  have hprod : (zCoord u.1) ^ k * starRingEnd ℂ (zCoord u.1) =
                      ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) * (zCoord u.1) ^ (k - 1) := by
                    rw [hzk, mul_assoc]
                    have hzz : zCoord u.1 * starRingEnd ℂ (zCoord u.1) = ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) := by
                      rw [Complex.mul_conj, Complex.normSq_apply]
                      simp [zCoord, sq]
                    rw [hzz, mul_comm]
                  have hre3 : ((zCoord u.1) ^ k * starRingEnd ℂ (zCoord u.1)).re =
                      (u.1 0 ^ 2 + u.1 1 ^ 2) * ((zCoord u.1) ^ (k - 1)).re := by
                    rw [hprod, Complex.re_ofReal_mul]
                  linarith
                simp_rw [hpt]
                rw [integral_const_mul, integral_add]
                · have h1 := integral_re_zCoord_pow_eq_zero 0 (k + 1) (by omega)
                  have h2 := integral_re_zCoord_pow_eq_zero 1 (k - 1) (by omega)
                  simp only [pow_zero, one_mul, pow_one] at h1 h2
                  rw [h1, h2]; ring
                · exact (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
                    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
                    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
                    continuous_subtype_val)).mul continuous_const)).pow (k + 1))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                · exact ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2 |>.add
                    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2)).mul
                    (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
                    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
                    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
                    continuous_subtype_val)).mul continuous_const)).pow (k - 1)))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
              · change ∫ u : S2, ((zCoord u.1) ^ k).re * u.1 1 ∂sigma = 0
                have hpt : ∀ u : S2, ((zCoord u.1) ^ k).re * u.1 1 =
                    (1 / 2 : ℝ) * (((zCoord u.1) ^ (k + 1)).im -
                      (u.1 0 ^ 2 + u.1 1 ^ 2) * ((zCoord u.1) ^ (k - 1)).im) := by
                  intro u
                  have hzk : (zCoord u.1) ^ k = (zCoord u.1) ^ (k - 1) * zCoord u.1 := by
                    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                  have hz1 : (zCoord u.1) ^ (k + 1) = (zCoord u.1) ^ k * zCoord u.1 := pow_succ _ _
                  rw [hz1]
                  have him1 : ((zCoord u.1) ^ k * zCoord u.1).im =
                      ((zCoord u.1) ^ k).re * u.1 1 + ((zCoord u.1) ^ k).im * u.1 0 := by
                    simp [zCoord, Complex.mul_im]
                  have him2 : ((zCoord u.1) ^ k * starRingEnd ℂ (zCoord u.1)).im =
                      -((zCoord u.1) ^ k).re * u.1 1 + ((zCoord u.1) ^ k).im * u.1 0 := by
                    simp [zCoord, Complex.mul_im]
                  have hprod : (zCoord u.1) ^ k * starRingEnd ℂ (zCoord u.1) =
                      ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) * (zCoord u.1) ^ (k - 1) := by
                    rw [hzk, mul_assoc]
                    have hzz : zCoord u.1 * starRingEnd ℂ (zCoord u.1) = ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) := by
                      rw [Complex.mul_conj, Complex.normSq_apply]
                      simp [zCoord, sq]
                    rw [hzz, mul_comm]
                  have him3 : ((zCoord u.1) ^ k * starRingEnd ℂ (zCoord u.1)).im =
                      (u.1 0 ^ 2 + u.1 1 ^ 2) * ((zCoord u.1) ^ (k - 1)).im := by
                    rw [hprod, Complex.im_ofReal_mul]
                  linarith
                simp_rw [hpt]
                rw [integral_const_mul, integral_sub]
                · have h1 := integral_im_zCoord_pow_eq_zero 0 (k + 1) (by omega)
                  have h2 := integral_im_zCoord_pow_eq_zero 1 (k - 1) (by omega)
                  simp only [pow_zero, one_mul, pow_one] at h1 h2
                  rw [h1, h2]; ring
                · exact (Complex.continuous_im.comp (((Complex.continuous_ofReal.comp
                    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
                    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
                    continuous_subtype_val)).mul continuous_const)).pow (k + 1))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
                · exact ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2 |>.add
                    (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2)).mul
                    (Complex.continuous_im.comp (((Complex.continuous_ofReal.comp
                    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
                    ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
                    continuous_subtype_val)).mul continuous_const)).pow (k - 1)))).integrable_of_hasCompactSupport
                    (HasCompactSupport.of_compactSpace _)
              · change ∫ u : S2, ((zCoord u.1) ^ k).re * u.1 2 ∂sigma = 0
                have hrot := integral_comp_lie reflZ (fun u : S2 => ((zCoord u.1) ^ k).re * u.1 2)
                have hpt : ∀ u : S2, ((zCoord (lieS2Equiv reflZ u).1) ^ k).re * (lieS2Equiv reflZ u).1 2 =
                    -(((zCoord u.1) ^ k).re * u.1 2) := fun u => by
                  have hz : zCoord (lieS2Equiv reflZ u).1 = zCoord u.1 := by
                    simp [zCoord, lieS2Equiv, reflZ]
                  have h2 : (lieS2Equiv reflZ u).1 2 = -(u.1 2) := rfl
                  rw [hz, h2]; ring
                simp_rw [hpt, integral_neg] at hrot
                linarith
            rw [hzero, mul_zero]
          · simp
        simp_rw [hz, tsum_zero]
      · intro k
        exact ((continuous_gTerm k).mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)).aestronglyMeasurable
      · refine ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr summable_gBound.toNNReal) ?_
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc ∫⁻ u : S2, ‖gTerm k u * u.1 i‖ₑ ∂sigma
            ≤ ∫⁻ _ : S2, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ∂sigma := by
              refine lintegral_mono fun u => ?_
              rw [← ofReal_norm, norm_mul]
              have hui : ‖u.1 i‖ ≤ 1 := by
                have hle := PiLp.norm_apply_le u.1 i
                rwa [mem_sphere_zero_iff_norm.mp u.2] at hle
              exact ENNReal.ofReal_le_ofReal (by
                calc ‖gTerm k u‖ * ‖u.1 i‖ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * 1 :=
                      mul_le_mul (norm_gTerm_le k u) hui (norm_nonneg _) (by positivity)
                  _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := mul_one _)
          _ = (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k).toNNReal : ℝ≥0∞) := by simp [ENNReal.ofReal]
    rw [hcoord0, hg0, add_zero]
  · exact ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_gFun.mul ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Nonzero harmonic projection for every `n ≥ 2`. -/
lemma mu_harmonic_nonzero (n : ℕ) (hn : 2 ≤ n) :
    (∫ u : S2, MvPolynomial.eval (ofLp (u : E3)) (harmPoly n) ∂mu) ≠ 0 := by
  rw [integral_mu_eq]
  simp_rw [smul_eq_mul, harmPoly_eval]
  have hsplit : (fun u : S2 => (1 + gFun u) * ((zCoord u.1) ^ n).re) =
      fun u : S2 => ((zCoord u.1) ^ n).re + gFun u * ((zCoord u.1) ^ n).re := by
    ext u; ring
  rw [hsplit, integral_add]
  · have hfirst : ∫ u : S2, ((zCoord u.1) ^ n).re ∂sigma = 0 := by
      have := integral_re_zCoord_pow_eq_zero 0 n (by omega)
      simpa using this
    rw [hfirst, zero_add]
    have hrew : (fun u : S2 => gFun u * ((zCoord u.1) ^ n).re) =
        fun u : S2 => ∑' k : ℕ, gTerm k u * ((zCoord u.1) ^ n).re := by
      ext u; rw [gFun, tsum_mul_right]
    rw [hrew, integral_tsum]
    · have horth : ∀ k : ℕ, k ≠ n →
          ∫ u : S2, gTerm k u * ((zCoord u.1) ^ n).re ∂sigma = 0 := by
        intro k hkn
        unfold gTerm
        split_ifs with hk
        · have hpull : (fun u : S2 => (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k * ((zCoord u.1) ^ k).re * ((zCoord u.1) ^ n).re) =
              fun u : S2 => ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * (((zCoord u.1) ^ k).re * ((zCoord u.1) ^ n).re) := by
            ext u; ring
          rw [hpull, integral_const_mul]
          -- `2 Re(z^k) Re(z^n) = Re(z^{k+n}) + |z|^{2 min(k,n)} Re(z^{|k-n|})`
          have hpt : ∀ u : S2, ((zCoord u.1) ^ k).re * ((zCoord u.1) ^ n).re =
              (1 / 2 : ℝ) * (((zCoord u.1) ^ (k + n)).re +
                (u.1 0 ^ 2 + u.1 1 ^ 2) ^ (min k n) * ((zCoord u.1) ^ (max k n - min k n)).re) := by
            intro u
            set z : ℂ := zCoord u.1
            have h1 : (z ^ (k + n)).re = (z ^ k).re * (z ^ n).re - (z ^ k).im * (z ^ n).im := by
              rw [pow_add, Complex.mul_re]
            have hzz : z * starRingEnd ℂ z = ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) := by
              rw [Complex.mul_conj, Complex.normSq_apply]
              simp [z, zCoord, sq]
            have h2 : (z ^ (max k n) * starRingEnd ℂ (z ^ (min k n))).re =
                (z ^ (max k n)).re * (z ^ (min k n)).re + (z ^ (max k n)).im * (z ^ (min k n)).im := by
              rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
              ring
            have h3 : z ^ (max k n) * starRingEnd ℂ (z ^ (min k n)) =
                ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ (min k n) * z ^ (max k n - min k n) := by
              have hsplit_pow : z ^ (max k n) = z ^ (min k n) * z ^ (max k n - min k n) := by
                rw [← pow_add, Nat.add_sub_of_le (min_le_max : min k n ≤ max k n)]
              rw [hsplit_pow, map_pow]
              calc z ^ min k n * z ^ (max k n - min k n) * (starRingEnd ℂ z) ^ min k n
                  = (z * starRingEnd ℂ z) ^ min k n * z ^ (max k n - min k n) := by
                      rw [mul_pow]; ring
                _ = ((u.1 0 ^ 2 + u.1 1 ^ 2 : ℝ) : ℂ) ^ min k n * z ^ (max k n - min k n) := by
                      rw [hzz]
            have h4 : (z ^ (max k n) * starRingEnd ℂ (z ^ (min k n))).re =
                (u.1 0 ^ 2 + u.1 1 ^ 2) ^ (min k n) * (z ^ (max k n - min k n)).re := by
              rw [h3, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
            have hsymm : (z ^ (max k n)).re * (z ^ (min k n)).re + (z ^ (max k n)).im * (z ^ (min k n)).im =
                (z ^ k).re * (z ^ n).re + (z ^ k).im * (z ^ n).im := by
              rcases le_total k n with h | h
              · simp [max_eq_right h, min_eq_left h]; ring
              · simp [max_eq_left h, min_eq_right h]
            linarith
          simp_rw [hpt]
          rw [integral_const_mul, integral_add]
          · have h1 := integral_re_zCoord_pow_eq_zero 0 (k + n) (by omega)
            have h2 := integral_re_zCoord_pow_eq_zero (min k n) (max k n - min k n) (by
              rcases lt_or_gt_of_ne hkn with h | h <;> simp [min_eq_left_of_lt, max_eq_right_of_lt,
                min_eq_right_of_lt, max_eq_left_of_lt, h] <;> omega)
            simp only [pow_zero, one_mul] at h1
            rw [h1, h2]; ring
          · exact (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
              ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
              ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
              continuous_subtype_val)).mul continuous_const)).pow (k + n))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact ((((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).pow 2 |>.add
              (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).pow 2)).pow (min k n) |>.mul
              (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
              ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
              ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
              continuous_subtype_val)).mul continuous_const)).pow (max k n - min k n)))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · simp
      rw [tsum_eq_single n horth]
      have hpull : (fun u : S2 => gTerm n u * ((zCoord u.1) ^ n).re) =
          fun u : S2 => ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n) * (((zCoord u.1) ^ n).re ^ 2) := by
        ext u; simp only [gTerm, if_pos hn]; ring
      rw [hpull, integral_const_mul]
      refine mul_ne_zero (by positivity) (ne_of_gt ?_)
      -- Show `∫ (Re(z^n))^2 dσ > 0` by evaluating on a small ball around `(1/2, 0, 0) ∈ unitBall`
      have hcont : Continuous (fun u : S2 => ((zCoord u.1) ^ n).re ^ 2) :=
        (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
          ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
          continuous_subtype_val)).mul continuous_const)).pow n)).pow 2
      rw [integral_sigma hcont.aestronglyMeasurable, smul_eq_mul]
      refine mul_pos (inv_pos.mpr (by rw [unitBall_vol_toReal]; positivity)) ?_
      -- Near `p = (1/2, 0, 0)`, `radialProj x` is continuous and `(Re(z(radialProj p)^n))^2 = 1 > 0`
      let p : E3 := toLp 2 ![1 / 2, 0, 0]
      have hp0 : p ≠ 0 := by
        intro h
        have := congrArg (fun v : E3 => v 0) h
        norm_num [p] at this
      have hp_norm : ‖p‖ = 1 / 2 := by
        have hsq : ‖p‖ ^ 2 = (1 / 2) ^ 2 := by
          rw [norm_sq_e3]
          change (1 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = (1 / 2) ^ 2
          norm_num
        nlinarith [norm_nonneg p]
      have hval_p : ((zCoord (radialProj p).1) ^ n).re ^ 2 = 1 := by
        have hrp : (radialProj p).1 = toLp 2 ![1, 0, 0] := by
          simp only [radialProj, dif_neg hp0]
          ext i
          fin_cases i
          · change (‖p‖⁻¹ * p 0) = 1; rw [hp_norm]; change (1 / 2 : ℝ)⁻¹ * (1 / 2) = 1; norm_num
          · change (‖p‖⁻¹ * p 1) = 0; change (‖p‖⁻¹ * 0) = 0; ring
          · change (‖p‖⁻¹ * p 2) = 0; change (‖p‖⁻¹ * 0) = 0; ring
        rw [hrp]
        have hz : zCoord (toLp 2 ![1, 0, 0]) = 1 := by simp [zCoord]
        rw [hz, one_pow]; norm_num
      have hcont_at : ContinuousAt (fun x : E3 => ((zCoord (radialProj x).1) ^ n).re ^ 2) p := by
        have hproj_cont : ContinuousAt radialProj p := by
          have h1 : ContinuousAt (fun x : E3 => (radialProj x).1) p := by
            have heq : (fun x : E3 => (radialProj x).1) =ᶠ[nhds p] (fun x : E3 => ‖x‖⁻¹ • x) := by
              filter_upwards [isOpen_ne.mem_nhds hp0] with x hx
              simp [radialProj, dif_neg hx]
            exact ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hp0)).smul continuousAt_id).congr heq.symm
          exact tendsto_subtype_rng.mpr h1
        exact hcont.continuousAt.comp hproj_cont
      have hnhds : ∀ᶠ x in nhds p, (1 / 2 : ℝ) < ((zCoord (radialProj x).1) ^ n).re ^ 2 :=
        hcont_at.eventually (isOpen_Ioi.mem_nhds (by change (1 / 2 : ℝ) < ((zCoord (radialProj p).1) ^ n).re ^ 2; rw [hval_p]; norm_num))
      rw [Metric.eventually_nhds_iff] at hnhds
      obtain ⟨r, hr_pos, hr⟩ := hnhds
      let r' : ℝ := min r (1 / 4)
      have hr'_pos : 0 < r' := lt_min hr_pos (by norm_num)
      have hsub : ball p r' ⊆ unitBall := by
        intro x hx
        rw [unitBall, mem_closedBall_zero_iff]
        rw [mem_ball, dist_eq_norm] at hx
        have h1 : ‖x‖ ≤ ‖x - p‖ + ‖p‖ := by
          simpa using norm_add_le (x - p) p
        have h2 : r' ≤ 1 / 4 := min_le_right _ _
        linarith
      have hint_ball : IntegrableOn (fun x : E3 => ((zCoord (radialProj x).1) ^ n).re ^ 2) unitBall volume := by
        refine Integrable.mono' (integrableOn_const (hs := unitBall_vol_ne_top) (C := (1 : ℝ)))
          (hcont.measurable.comp measurable_radialProj).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |((zCoord (radialProj x).1) ^ n).re| ≤ 1 := by
          calc |((zCoord (radialProj x).1) ^ n).re| ≤ ‖(zCoord (radialProj x).1) ^ n‖ :=
                Complex.abs_re_le_norm _
            _ = ‖zCoord (radialProj x).1‖ ^ n := norm_pow _ _
            _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _) (norm_zCoord_le _) n
            _ = 1 := one_pow n
        nlinarith [abs_le.mp h1]
      calc (0 : ℝ) < (1 / 2 : ℝ) * (volume (ball p r')).toReal := by
            refine mul_pos (by norm_num) ?_
            rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
              ENNReal.toReal_ofReal hr'_pos.le, ENNReal.toReal_ofReal (by positivity)]
            positivity
        _ = ∫ _ in ball p r', (1 / 2 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ x in ball p r', ((zCoord (radialProj x).1) ^ n).re ^ 2 := by
            refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
              (hint_ball.mono_set hsub) measurableSet_ball fun x hx => ?_
            exact (hr (lt_of_lt_of_le (mem_ball.mp hx) (min_le_left _ _))).le
        _ ≤ ∫ x in unitBall, ((zCoord (radialProj x).1) ^ n).re ^ 2 :=
            setIntegral_mono_set hint_ball (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              hsub.eventuallyLE
    · intro k
      exact ((continuous_gTerm k).mul (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
        ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
        continuous_subtype_val)).mul continuous_const)).pow n))).aestronglyMeasurable
    · refine ne_top_of_le_ne_top (ENNReal.tsum_coe_ne_top_iff_summable.mpr summable_gBound.toNNReal) ?_
      refine ENNReal.tsum_le_tsum fun k => ?_
      calc ∫⁻ u : S2, ‖gTerm k u * ((zCoord u.1) ^ n).re‖ₑ ∂sigma
          ≤ ∫⁻ _ : S2, ENNReal.ofReal ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) ∂sigma := by
            refine lintegral_mono fun u => ?_
            rw [← ofReal_norm_eq_enorm, norm_mul]
            have hre : ‖((zCoord u.1) ^ n).re‖ ≤ 1 := by
              rw [Real.norm_eq_abs]
              calc |((zCoord u.1) ^ n).re| ≤ ‖(zCoord u.1) ^ n‖ := Complex.abs_re_le_norm _
                _ = ‖zCoord u.1‖ ^ n := norm_pow _ _
                _ ≤ 1 ^ n := pow_le_pow_left₀ (norm_nonneg _) (norm_zCoord_le u) n
                _ = 1 := one_pow n
            exact ENNReal.ofReal_le_ofReal (by
              calc ‖gTerm k u‖ * ‖((zCoord u.1) ^ n).re‖
                  ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) * 1 :=
                    mul_le_mul (norm_gTerm_le k u) hre (norm_nonneg _) (by positivity)
                _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := mul_one _)
        _ = (((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k).toNNReal : ℝ≥0∞) := by simp [ENNReal.ofReal]
  · exact (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
      continuous_subtype_val)).mul continuous_const)).pow n)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_gFun.mul (Complex.continuous_re.comp (((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)).add
      ((Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 1).comp
      continuous_subtype_val)).mul continuous_const)).pow n))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Symmetrically shaved unit ball `K_δ = {x ∈ unitBall | |x₂| ≤ 1 - δ}`. -/
def shavedBall (δ : ℝ) : Set E3 :=
  {x : E3 | x ∈ unitBall ∧ |x 2| ≤ 1 - δ}

lemma shavedBall_isConvexBody {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    IsConvexBody (shavedBall δ) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Convex
    have h1 : Convex ℝ unitBall := convex_closedBall 0 1
    have h2 : Convex ℝ {x : E3 | |x 2| ≤ 1 - δ} := by
      intro x hx y hy a b ha hb hab
      change |a * x 2 + b * y 2| ≤ 1 - δ
      calc |a * x 2 + b * y 2| ≤ |a * x 2| + |b * y 2| := abs_add_le _ _
        _ = a * |x 2| + b * |y 2| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (1 - δ) + b * (1 - δ) := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
        _ = (a + b) * (1 - δ) := by ring
        _ = 1 - δ := by rw [hab, one_mul]
    exact h1.inter h2
  · -- Compact
    refine (isCompact_closedBall (0 : E3) 1).of_isClosed_subset ?_ (fun _ h => h.1)
    exact isClosed_closedBall.inter
      (isClosed_le ((PiLp.continuous_apply 2 _ 2).abs) continuous_const)
  · -- Nonempty interior: `0 ∈ ball 0 (1 - δ) ⊆ shavedBall δ`
    refine ⟨0, mem_interior.mpr ⟨ball 0 (1 - δ), ?_, isOpen_ball, mem_ball_self (by linarith)⟩⟩
    intro x hx
    rw [mem_ball_zero_iff] at hx
    refine ⟨mem_closedBall_zero_iff.mpr (by linarith), ?_⟩
    have hle : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
    linarith

lemma hausdorffDist_shavedBall_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Metric.hausdorffDist (shavedBall δ) unitBall ≤ δ := by
  have h0K : (0 : E3) ∈ shavedBall δ := ⟨by simp [unitBall], by simp; linarith⟩
  have hK_ne : (shavedBall δ).Nonempty := ⟨0, h0K⟩
  have hB_ne : unitBall.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hK_bdd : Bornology.IsBounded (shavedBall δ) := isBounded_closedBall.subset (fun _ h => h.1)
  have hB_bdd : Bornology.IsBounded unitBall := isBounded_closedBall
  refine Metric.hausdorffDist_le_of_mem_dist hδ0.le ?_ ?_
  · intro x hx
    exact ⟨x, hx.1, by simp [hδ0.le]⟩
  · intro x hx
    let y : E3 := (1 - δ) • x
    have hy : y ∈ shavedBall δ := by
      have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      refine ⟨?_, ?_⟩
      · rw [unitBall, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith
      · have hx2 : |x 2| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2) hxnorm
        change |(1 - δ) * x 2| ≤ 1 - δ
        rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith
    refine ⟨y, hy, ?_⟩
    calc dist x y = ‖x - (1 - δ) • x‖ := dist_eq_norm x y
      _ = ‖δ • x‖ := by congr 1; module
      _ = δ * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ0]
      _ ≤ δ := by nlinarith [mem_closedBall_zero_iff.mp hx]

/-- Exact volume of `shavedBall δ` via Fubini slicing in `z = x₂`. -/
lemma volume_shavedBall {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (volume (shavedBall δ)).toReal = (Real.pi * 4 / 3) * (1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3) := by
  let S : Set (ℝ × E2) := {p | |p.1| ≤ 1 - δ ∧ ‖p.2‖ ^ 2 ≤ 1 - p.1 ^ 2}
  have hpre : splitE3 ⁻¹' S = shavedBall δ := by
    ext x
    simp only [mem_preimage, S, shavedBall, unitBall, mem_closedBall_zero_iff, mem_setOf_eq,
      splitE3_fst]
    constructor
    · rintro ⟨hz, hr⟩
      refine ⟨?_, hz⟩
      have hsq : ‖x‖ ^ 2 ≤ 1 := by rw [norm_sq_splitE3, splitE3_fst]; linarith
      nlinarith [norm_nonneg x]
    · rintro ⟨hnorm, hz⟩
      refine ⟨hz, ?_⟩
      have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      rw [norm_sq_splitE3, splitE3_fst] at hsq
      linarith
  have hSmeas : MeasurableSet S :=
    (isClosed_le continuous_fst.abs continuous_const).measurableSet.inter
      (isClosed_le (continuous_snd.norm.pow 2) (continuous_const.sub (continuous_fst.pow 2))).measurableSet
  have hvol : volume (shavedBall δ) = volume S := by
    rw [← hpre, volume_preserving_splitE3.measure_preimage hSmeas.nullMeasurableSet]
  rw [hvol, Measure.volume_eq_prod, Measure.prod_apply hSmeas]
  have hslice : ∀ z : ℝ,
      volume (Prod.mk z ⁻¹' S) =
        if z ∈ Icc (-(1 - δ)) (1 - δ) then ENNReal.ofReal (Real.pi * (1 - z ^ 2)) else 0 := by
    intro z
    by_cases hz : z ∈ Icc (-(1 - δ)) (1 - δ)
    · rw [if_pos hz]
      have hzabs : |z| ≤ 1 - δ := abs_le.mpr hz
      have h1z : 0 ≤ 1 - z ^ 2 := by nlinarith [abs_le.mp hzabs]
      have heq : Prod.mk z ⁻¹' S = closedBall (0 : E2) (Real.sqrt (1 - z ^ 2)) := by
        ext y
        simp only [mem_preimage, S, mem_setOf_eq, mem_closedBall_zero_iff, hzabs, true_and]
        constructor
        · intro h
          exact Real.le_sqrt_of_sq_le h
        · intro h
          calc ‖y‖ ^ 2 ≤ Real.sqrt (1 - z ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) h 2
            _ = 1 - z ^ 2 := Real.sq_sqrt h1z
      rw [heq, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt h1z, ← ENNReal.ofReal_mul h1z, mul_comm]
    · rw [if_neg hz]
      have heq : Prod.mk z ⁻¹' S = ∅ := by
        ext y
        simp only [mem_preimage, S, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro habs
        exact absurd (abs_le.mp habs) hz
      rw [heq, measure_empty]
  simp_rw [hslice]
  have hlint : ∫⁻ z : ℝ, (if z ∈ Icc (-(1 - δ)) (1 - δ) then ENNReal.ofReal (Real.pi * (1 - z ^ 2)) else 0) =
      ENNReal.ofReal (∫ z in (-(1 - δ))..(1 - δ), Real.pi * (1 - z ^ 2)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hfn : (fun z : ℝ => if z ∈ Icc (-(1 - δ)) (1 - δ) then ENNReal.ofReal (Real.pi * (1 - z ^ 2)) else 0) =
        Set.indicator (Icc (-(1 - δ)) (1 - δ)) (fun z => ENNReal.ofReal (Real.pi * (1 - z ^ 2))) := by
      ext z; simp [Set.indicator]
    rw [hfn, lintegral_indicator measurableSet_Icc]
    symm
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · exact (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).integrableOn_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      have : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      positivity
  rw [hlint]
  have hint_val : ∫ z in (-(1 - δ))..(1 - δ), Real.pi * (1 - z ^ 2) =
      (Real.pi * 4 / 3) * (1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [hint_val, ENNReal.toReal_ofReal]
  have hpos : 0 ≤ 1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3 := by
    have hfac : 1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3 = (1 - δ) * (1 + δ * (1 - δ / 2)) := by ring
    rw [hfac]
    have h1 : 0 ≤ 1 - δ := by linarith
    have h2 : 0 ≤ 1 - δ / 2 := by linarith
    exact mul_nonneg h1 (add_nonneg zero_le_one (mul_nonneg hδ0.le h2))
  exact mul_nonneg (by positivity) hpos

/-- Cone volume bound: `sigma {v : S2 | 1 - s₀ < |v₂|} ≤ (2 s₀ - s₀²) / (2 (1 - s₀)²)`. -/
lemma sigma_cap_le {s₀ : ℝ} (hs0 : 0 < s₀) (hs1 : s₀ < 1 / 2) :
    (sigma {v : S2 | 1 - s₀ < |v.1 2|}).toReal ≤ (2 * s₀ - s₀ ^ 2) / (2 * (1 - s₀) ^ 2) := by
  let α : ℝ := (2 * s₀ - s₀ ^ 2) / (1 - s₀) ^ 2
  have hα : 0 ≤ α := by
    refine div_nonneg ?_ (sq_nonneg _)
    nlinarith
  let C : Set E3 := {x : E3 | |x 2| ≤ 1 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ α * x 2 ^ 2}
  have hC_meas : MeasurableSet C :=
    (isClosed_le ((PiLp.continuous_apply 2 _ 2).abs) continuous_const).measurableSet.inter
      (isClosed_le (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
        (continuous_const.mul ((PiLp.continuous_apply 2 _ 2).pow 2))).measurableSet
  have hset_meas : MeasurableSet {v : S2 | 1 - s₀ < |v.1 2|} :=
    (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).abs).measurableSet
  have hsub : unitBall ∩ (radialProj ⁻¹' {v : S2 | 1 - s₀ < |v.1 2|}) ⊆ C ∪ {0} := by
    rintro x ⟨hxB, hxr⟩
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left
      have hxnorm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxB
      have hxz : |x 2| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2) hxnorm
      refine ⟨hxz, ?_⟩
      simp only [mem_preimage, mem_setOf_eq, radialProj, dif_neg hx0, PiLp.smul_apply, smul_eq_mul,
        abs_mul, abs_inv, abs_norm] at hxr
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlt : (1 - s₀) * ‖x‖ < |x 2| := by
        rwa [inv_mul_eq_div, lt_div_iff₀ hxpos] at hxr
      have hsq : (1 - s₀) ^ 2 * ‖x‖ ^ 2 ≤ x 2 ^ 2 := by
        have h1 : 0 ≤ (1 - s₀) * ‖x‖ := by nlinarith
        have h2 : ((1 - s₀) * ‖x‖) ^ 2 ≤ |x 2| ^ 2 := by nlinarith
        rwa [mul_pow, sq_abs] at h2
      rw [norm_sq_e3] at hsq
      have hden : 0 < (1 - s₀) ^ 2 := sq_pos_of_pos (by linarith)
      have hkey : (1 - s₀) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ≤ (2 * s₀ - s₀ ^ 2) * x 2 ^ 2 := by linarith
      rw [show α * x 2 ^ 2 = (2 * s₀ - s₀ ^ 2) * x 2 ^ 2 / (1 - s₀) ^ 2 by simp [α]; ring]
      exact (le_div_iff₀' hden).mpr (by linarith)
  have hvolC : volume C = ENNReal.ofReal (Real.pi * α * (2 / 3)) := by
    let S : Set (ℝ × E2) := {p | |p.1| ≤ 1 ∧ ‖p.2‖ ^ 2 ≤ α * p.1 ^ 2}
    have hpre : splitE3 ⁻¹' S = C := by
      ext x
      simp only [mem_preimage, S, C, mem_setOf_eq, splitE3_fst, norm_sq_e2,
        splitE3_snd_apply]
      rfl
    have hSmeas : MeasurableSet S :=
      (isClosed_le continuous_fst.abs continuous_const).measurableSet.inter
        (isClosed_le (continuous_snd.norm.pow 2) (continuous_const.mul (continuous_fst.pow 2))).measurableSet
    rw [← hpre, volume_preserving_splitE3.measure_preimage hSmeas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply hSmeas]
    have hslice : ∀ z : ℝ,
        volume (Prod.mk z ⁻¹' S) =
          if z ∈ Icc (-1 : ℝ) 1 then ENNReal.ofReal (Real.pi * α * z ^ 2) else 0 := by
      intro z
      by_cases hz : z ∈ Icc (-1 : ℝ) 1
      · rw [if_pos hz]
        have hzabs : |z| ≤ 1 := abs_le.mpr hz
        have heq : Prod.mk z ⁻¹' S = closedBall (0 : E2) (Real.sqrt α * |z|) := by
          ext y
          simp only [mem_preimage, S, mem_setOf_eq, mem_closedBall_zero_iff, hzabs, true_and]
          constructor
          · intro h
            have h1 : ‖y‖ ^ 2 ≤ (Real.sqrt α * |z|) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hα, sq_abs]; exact h
            nlinarith [norm_nonneg y, mul_nonneg (Real.sqrt_nonneg α) (abs_nonneg z)]
          · intro h
            calc ‖y‖ ^ 2 ≤ (Real.sqrt α * |z|) ^ 2 := pow_le_pow_left₀ (norm_nonneg y) h 2
              _ = α * z ^ 2 := by rw [mul_pow, Real.sq_sqrt hα, sq_abs]
        rw [heq, EuclideanSpace.volume_closedBall_fin_two,
          ← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg α) (abs_nonneg z)),
          mul_pow, Real.sq_sqrt hα, sq_abs, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [if_neg hz]
        have heq : Prod.mk z ⁻¹' S = ∅ := by
          ext y
          simp only [mem_preimage, S, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
          intro habs
          exact absurd (abs_le.mp habs) hz
        rw [heq, measure_empty]
    simp_rw [hslice]
    have hlint : ∫⁻ z : ℝ, (if z ∈ Icc (-1 : ℝ) 1 then ENNReal.ofReal (Real.pi * α * z ^ 2) else 0) =
        ENNReal.ofReal (∫ z in (-1 : ℝ)..1, Real.pi * α * z ^ 2) := by
      rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      have hfn : (fun z : ℝ => if z ∈ Icc (-1 : ℝ) 1 then ENNReal.ofReal (Real.pi * α * z ^ 2) else 0) =
          Set.indicator (Icc (-1 : ℝ) 1) (fun z => ENNReal.ofReal (Real.pi * α * z ^ 2)) := by
        ext z; simp [Set.indicator]
      rw [hfn, lintegral_indicator measurableSet_Icc]
      symm
      exact ofReal_integral_eq_lintegral_ofReal
        ((continuous_const.mul (continuous_id.pow 2)).integrableOn_Icc)
        (Filter.Eventually.of_forall fun z => by positivity)
    rw [hlint, intervalIntegral.integral_const_mul, integral_pow]
    congr 1; norm_num
  have hsig : sigma {v : S2 | 1 - s₀ < |v.1 2|} ≤ (volume unitBall)⁻¹ * volume C := by
    rw [sigma, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_radialProj hset_meas,
      Measure.restrict_apply (measurable_radialProj hset_meas), inter_comm]
    refine mul_le_mul_right ?_ _
    calc volume (unitBall ∩ radialProj ⁻¹' {v : S2 | 1 - s₀ < |v.1 2|})
        ≤ volume (C ∪ {0}) := measure_mono hsub
      _ ≤ volume C + volume ({0} : Set E3) := measure_union_le C {0}
      _ = volume C := by rw [measure_singleton, add_zero]
  have htoReal : (sigma {v : S2 | 1 - s₀ < |v.1 2|}).toReal ≤
      ((volume unitBall)⁻¹ * volume C).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr unitBall_vol_pos.ne')
      (by rw [hvolC]; exact ENNReal.ofReal_ne_top)) hsig
  calc (sigma {v : S2 | 1 - s₀ < |v.1 2|}).toReal
      ≤ ((volume unitBall)⁻¹ * volume C).toReal := htoReal
    _ = (Real.pi * 4 / 3)⁻¹ * (Real.pi * α * (2 / 3)) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_inv, unitBall_vol_toReal, hvolC,
          ENNReal.toReal_ofReal (by positivity)]
    _ = α / 2 := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]
        ring
    _ = (2 * s₀ - s₀ ^ 2) / (2 * (1 - s₀) ^ 2) := by
        simp only [α]
        have hne : (1 - s₀) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
        field_simp [hne]

/-- Elementary pointwise lower bound on `supportFun (shavedBall δ) v` for `v ∈ S2`. -/
lemma supportFun_shavedBall_le_one {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (v : S2) :
    supportFun (shavedBall δ) v.1 ≤ 1 := by
  unfold supportFun
  have h0K : (0 : E3) ∈ shavedBall δ := ⟨by simp [unitBall], by simp; linarith⟩
  refine csSup_le ⟨0, 0, h0K, by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx.1
  have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  calc ⟪x, v.1⟫ ≤ ‖x‖ * ‖v.1‖ := real_inner_le_norm x v.1
    _ ≤ 1 * 1 := mul_le_mul hx1 hv1.le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma supportFun_unitBall (v : S2) : supportFun unitBall v.1 = 1 := by
  have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hvB : v.1 ∈ unitBall := mem_closedBall_zero_iff.mpr hv1.le
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, 0, by simp [unitBall], by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    calc ⟪x, v.1⟫ ≤ ‖x‖ * ‖v.1‖ := real_inner_le_norm x v.1
      _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.mp hx) hv1.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · refine le_csSup ?_ ⟨v.1, hvB, by simp [real_inner_self_eq_norm_sq, hv1]⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc ⟪x, v.1⟫ ≤ ‖x‖ * ‖v.1‖ := real_inner_le_norm x v.1
      _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.mp hx) hv1.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma continuous_supportFun_shavedBall {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Continuous (fun v : E3 => supportFun (shavedBall δ) v) := by
  have h0K : (0 : E3) ∈ shavedBall δ := ⟨by simp [unitBall], by simp; linarith⟩
  refine LipschitzWith.continuous (K := 1) fun a b => ?_
  rw [edist_dist, edist_dist, ENNReal.coe_one, one_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, abs_le]
  have hbound : ∀ p q : E3, supportFun (shavedBall δ) p - supportFun (shavedBall δ) q ≤ dist p q := by
    intro p q
    have hbdd_q : BddAbove ((fun x : E3 => ⟪x, q⟫) '' shavedBall δ) := by
      refine ⟨‖q‖, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      calc ⟪x, q⟫ ≤ ‖x‖ * ‖q‖ := real_inner_le_norm x q
        _ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx.1) (norm_nonneg _)
        _ = ‖q‖ := one_mul _
    rw [sub_le_iff_le_add]
    refine csSup_le ⟨0, 0, h0K, by simp⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle_q : ⟪x, q⟫ ≤ supportFun (shavedBall δ) q := le_csSup hbdd_q ⟨x, hx, rfl⟩
    have hdiff : ⟪x, p⟫ - ⟪x, q⟫ ≤ dist p q := by
      rw [← inner_sub_right, dist_eq_norm]
      calc ⟪x, p - q⟫ ≤ ‖x‖ * ‖p - q‖ := real_inner_le_norm x (p - q)
        _ ≤ 1 * ‖p - q‖ := mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx.1) (norm_nonneg _)
        _ = ‖p - q‖ := one_mul _
    linarith
  exact ⟨by linarith [hbound b a, dist_comm a b], hbound a b⟩

lemma one_sub_supportFun_shavedBall_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (v : S2) :
    1 - supportFun (shavedBall δ) v.1 ≤
      (1 / 9 * δ + δ ^ 2) * ({u : S2 | 1 - δ < |u.1 2|}.indicator 1 v) +
      (3 / 9 * δ) * ({u : S2 | 1 - 4 / 9 * δ < |u.1 2|}.indicator 1 v) +
      (5 / 9 * δ) * ({u : S2 | 1 - 1 / 9 * δ < |u.1 2|}.indicator 1 v) := by
  have hbdd : BddAbove ((fun x : E3 => ⟪x, v.1⟫) '' shavedBall δ) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hv1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    calc ⟪x, v.1⟫ ≤ ‖x‖ * ‖v.1‖ := real_inner_le_norm x v.1
      _ ≤ 1 * 1 := mul_le_mul (mem_closedBall_zero_iff.mp hx.1) hv1.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hvnorm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hvsq : v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 = 1 := by
    have := norm_sq_e3 v.1; rw [hvnorm] at this; linarith
  set t : ℝ := |v.1 2|
  have ht0 : 0 ≤ t := abs_nonneg _
  have ht1 : t ≤ 1 := by nlinarith [sq_abs (v.1 2)]
  -- Case 1: `t ≤ 1 - δ`, so `v ∈ shavedBall δ` and `1 - supportFun = 0`.
  by_cases hle : t ≤ 1 - δ
  · have hvK : v.1 ∈ shavedBall δ := ⟨mem_closedBall_zero_iff.mpr hvnorm.le, hle⟩
    have hge : 1 ≤ supportFun (shavedBall δ) v.1 :=
      le_csSup hbdd ⟨v.1, hvK, by simp [real_inner_self_eq_norm_sq, hvnorm]⟩
    have h0 : 1 - supportFun (shavedBall δ) v.1 ≤ 0 := by linarith
    have hrhs : 0 ≤ (1 / 9 * δ + δ ^ 2) * ({u : S2 | 1 - δ < |u.1 2|}.indicator 1 v) +
        (3 / 9 * δ) * ({u : S2 | 1 - 4 / 9 * δ < |u.1 2|}.indicator 1 v) +
        (5 / 9 * δ) * ({u : S2 | 1 - 1 / 9 * δ < |u.1 2|}.indicator 1 v) := by
      have hi : ∀ (S : Set S2), (0 : ℝ) ≤ S.indicator 1 v := fun S => by
        by_cases h : v ∈ S <;> simp [Set.indicator, h]
      have h1 := hi {u : S2 | 1 - δ < |u.1 2|}
      have h2 := hi {u : S2 | 1 - 4 / 9 * δ < |u.1 2|}
      have h3 := hi {u : S2 | 1 - 1 / 9 * δ < |u.1 2|}
      nlinarith
    linarith
  -- Case 2: `1 - δ < t`, build optimal witness `x ∈ shavedBall δ`
  push_neg at hle
  set s : ℝ := 1 - t
  have hs0 : 0 ≤ s := by linarith
  have hsδ : s < δ := by linarith
  have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h2δ : 0 ≤ 2 * δ - δ ^ 2 := by nlinarith
  -- Lower bound `h(v) ≥ (1 - δ) * t + sqrt(2δ - δ²) * sqrt(1 - t²)`
  have hsupp_ge : (1 - δ) * t + Real.sqrt (2 * δ - δ ^ 2) * Real.sqrt (1 - t ^ 2) ≤
      supportFun (shavedBall δ) v.1 := by
    let sg : ℝ := if 0 ≤ v.1 2 then 1 else -1
    have hsg_abs : |sg| = 1 := by simp only [sg]; split_ifs <;> norm_num
    have hsg_mul : sg * v.1 2 = t := by
      simp only [sg, t]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    by_cases hr0 : v.1 0 ^ 2 + v.1 1 ^ 2 = 0
    · have ht_eq : t = 1 := by
        have : v.1 2 ^ 2 = 1 := by linarith
        nlinarith [sq_abs (v.1 2)]
      let x : E3 := toLp 2 ![0, 0, sg * (1 - δ)]
      have hxK : x ∈ shavedBall δ := by
        refine ⟨?_, ?_⟩
        · rw [unitBall, mem_closedBall_zero_iff]
          have hsq : ‖x‖ ^ 2 = (1 - δ) ^ 2 := by
            rw [norm_sq_e3]; simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            have hsg2 : sg ^ 2 = 1 := by simp only [sg]; split_ifs <;> norm_num
            nlinarith
          nlinarith [norm_nonneg x]
        · change |sg * (1 - δ)| ≤ 1 - δ
          rw [abs_mul, hsg_abs, one_mul, abs_of_pos (by linarith)]
      have hdot : ⟪x, v.1⟫ = (1 - δ) * t := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_trivial,
          mul_zero, zero_add]
        have : v.1 2 * (sg * (1 - δ)) = (1 - δ) * (sg * v.1 2) := by ring
        rw [this, hsg_mul]
      have hsq0 : Real.sqrt (1 - t ^ 2) = 0 := by rw [ht_eq]; norm_num
      rw [hsq0, mul_zero, add_zero]
      exact le_csSup hbdd ⟨x, hxK, hdot⟩
    · have hrpos : 0 < v.1 0 ^ 2 + v.1 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr0)
      have hr_eq : v.1 0 ^ 2 + v.1 1 ^ 2 = 1 - t ^ 2 := by
        have := sq_abs (v.1 2); linarith
      set ρ : ℝ := Real.sqrt (1 - t ^ 2)
      have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
      let c : ℝ := Real.sqrt (2 * δ - δ ^ 2) / ρ
      let x : E3 := toLp 2 ![c * v.1 0, c * v.1 1, sg * (1 - δ)]
      have hxK : x ∈ shavedBall δ := by
        refine ⟨?_, ?_⟩
        · rw [unitBall, mem_closedBall_zero_iff]
          have hsq : ‖x‖ ^ 2 = 1 := by
            rw [norm_sq_e3]
            change (c * v.1 0) ^ 2 + (c * v.1 1) ^ 2 + (sg * (1 - δ)) ^ 2 = 1
            have hsg2 : sg ^ 2 = 1 := by simp only [sg]; split_ifs <;> norm_num
            have hc2 : c ^ 2 * (v.1 0 ^ 2 + v.1 1 ^ 2) = 2 * δ - δ ^ 2 := by
              rw [hr_eq]
              simp only [c, div_pow, Real.sq_sqrt h2δ]
              have hρ2 : ρ ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t
              rw [hρ2, div_mul_cancel₀ _ (by linarith)]
            calc (c * v.1 0) ^ 2 + (c * v.1 1) ^ 2 + (sg * (1 - δ)) ^ 2
                = c ^ 2 * (v.1 0 ^ 2 + v.1 1 ^ 2) + sg ^ 2 * (1 - δ) ^ 2 := by ring
              _ = (2 * δ - δ ^ 2) + 1 * (1 - δ) ^ 2 := by rw [hc2, hsg2]
              _ = 1 := by ring
          nlinarith [norm_nonneg x]
        · change |sg * (1 - δ)| ≤ 1 - δ
          rw [abs_mul, hsg_abs, one_mul, abs_of_pos (by linarith)]
      have hdot : ⟪x, v.1⟫ = (1 - δ) * t + Real.sqrt (2 * δ - δ ^ 2) * ρ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
        change v.1 0 * (c * v.1 0) + v.1 1 * (c * v.1 1) + v.1 2 * (sg * (1 - δ)) = _
        have h1 : v.1 0 * (c * v.1 0) + v.1 1 * (c * v.1 1) = c * (1 - t ^ 2) := by
          rw [← hr_eq]; ring
        have h2 : c * (1 - t ^ 2) = Real.sqrt (2 * δ - δ ^ 2) * ρ := by
          simp only [c]
          have hρ2 : 1 - t ^ 2 = ρ ^ 2 := (Real.sq_sqrt h1t).symm
          rw [hρ2]
          field_simp [hρpos.ne']
        have h3 : v.1 2 * (sg * (1 - δ)) = (1 - δ) * t := by
          calc v.1 2 * (sg * (1 - δ)) = (1 - δ) * (sg * v.1 2) := by ring
            _ = (1 - δ) * t := by rw [hsg_mul]
        linarith
      exact le_csSup hbdd ⟨x, hxK, hdot⟩
  -- Purely algebraic bound: `1 - h ≤ (√δ - √s)² + δ²`
  have halg : 1 - supportFun (shavedBall δ) v.1 ≤ (Real.sqrt δ - Real.sqrt s) ^ 2 + δ ^ 2 := by
    have hprod : (2 - δ) * Real.sqrt δ * Real.sqrt s ≤
        Real.sqrt (2 * δ - δ ^ 2) * Real.sqrt (1 - t ^ 2) := by
      have hlhs : ((2 - δ) * Real.sqrt δ * Real.sqrt s) ^ 2 ≤
          (Real.sqrt (2 * δ - δ ^ 2) * Real.sqrt (1 - t ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hδ0.le, Real.sq_sqrt hs0,
          Real.sq_sqrt h2δ, Real.sq_sqrt h1t]
        have h1t_s : 1 - t ^ 2 = s * (2 - s) := by simp [s]; ring
        rw [h1t_s]
        have h2s : 2 - δ ≤ 2 - s := by linarith
        have h1 : (2 - δ) ^ 2 * δ * s = (2 - δ) * ((2 - δ) * (δ * s)) := by ring
        have h2 : (2 * δ - δ ^ 2) * (s * (2 - s)) = (2 - δ) * ((2 - s) * (δ * s)) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2s (mul_nonneg hδ0.le hs0)) (by linarith)
      have hnn1 : 0 ≤ (2 - δ) * Real.sqrt δ * Real.sqrt s := by
        have : 0 ≤ 2 - δ := by linarith
        positivity
      have hnn2 : 0 ≤ Real.sqrt (2 * δ - δ ^ 2) * Real.sqrt (1 - t ^ 2) := by positivity
      nlinarith
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    have hsq_d : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
    have hsqrt_le : Real.sqrt δ * Real.sqrt s ≤ δ := by
      have hle' : Real.sqrt s ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsδ.le
      calc Real.sqrt δ * Real.sqrt s ≤ Real.sqrt δ * Real.sqrt δ :=
            mul_le_mul_of_nonneg_left hle' (Real.sqrt_nonneg δ)
        _ = Real.sqrt δ ^ 2 := (sq _).symm
        _ = δ := hsq_d
    have hts : (1 - δ) * t = (1 - δ) * (1 - s) := by simp [s]
    have hexp : (Real.sqrt δ - Real.sqrt s) ^ 2 = δ - 2 * (Real.sqrt δ * Real.sqrt s) + s := by
      have h1 : (Real.sqrt δ - Real.sqrt s) ^ 2 = Real.sqrt δ ^ 2 - 2 * (Real.sqrt δ * Real.sqrt s) + Real.sqrt s ^ 2 := by ring
      rw [h1, hsq_d, hsq_s]
    have hmul_le : δ * (Real.sqrt δ * Real.sqrt s) ≤ δ ^ 2 := by
      calc δ * (Real.sqrt δ * Real.sqrt s) ≤ δ * δ := mul_le_mul_of_nonneg_left hsqrt_le hδ0.le
        _ = δ ^ 2 := (sq δ).symm
    have hds : 0 ≤ δ * s := mul_nonneg hδ0.le hs0
    have hcomb : 1 - ((Real.sqrt δ - Real.sqrt s) ^ 2 + δ ^ 2) ≤
        (1 - δ) * (1 - s) + (2 - δ) * Real.sqrt δ * Real.sqrt s := by
      rw [hexp]
      have hlin : (1 - δ) * (1 - s) + (2 - δ) * Real.sqrt δ * Real.sqrt s =
          1 - δ - s + δ * s + 2 * (Real.sqrt δ * Real.sqrt s) - δ * (Real.sqrt δ * Real.sqrt s) := by ring
      linarith [hmul_le, hds, hlin]
    linarith [hprod, hsupp_ge, hcomb, hts]
  -- Now match the 3 telescoping indicator zones
  have hmem3 : v ∈ {u : S2 | 1 - δ < |u.1 2|} := hle
  rw [Set.indicator_of_mem hmem3, Pi.one_apply, mul_one]
  have hsr_le : Real.sqrt s ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsδ.le
  by_cases h1 : v ∈ {u : S2 | 1 - 1 / 9 * δ < |u.1 2|}
  · have h2 : v ∈ {u : S2 | 1 - 4 / 9 * δ < |u.1 2|} := by
      change 1 - 4 / 9 * δ < t
      change 1 - 1 / 9 * δ < t at h1
      linarith
    rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1, Pi.one_apply, mul_one, mul_one]
    have hdiff : (Real.sqrt δ - Real.sqrt s) ^ 2 ≤ δ := by
      have h0 : 0 ≤ Real.sqrt δ - Real.sqrt s := sub_nonneg.mpr hsr_le
      have h1' : Real.sqrt δ - Real.sqrt s ≤ Real.sqrt δ := by linarith [Real.sqrt_nonneg s]
      calc (Real.sqrt δ - Real.sqrt s) ^ 2 ≤ Real.sqrt δ ^ 2 := pow_le_pow_left₀ h0 h1' 2
        _ = δ := Real.sq_sqrt hδ0.le
    linarith [halg, hdiff]
  · rw [Set.indicator_of_notMem h1, mul_zero, add_zero]
    have h1' : ¬ (1 - 1 / 9 * δ < t) := h1
    have hs1 : 1 / 9 * δ ≤ s := by linarith
    by_cases h2 : v ∈ {u : S2 | 1 - 4 / 9 * δ < |u.1 2|}
    · rw [Set.indicator_of_mem h2, Pi.one_apply, mul_one]
      have hsr : 1 / 3 * Real.sqrt δ ≤ Real.sqrt s := by
        have h1 : Real.sqrt (1 / 9 * δ) = 1 / 3 * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 9 : ℝ) = 1 / 3 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
        rw [← h1]
        exact Real.sqrt_le_sqrt hs1
      have hdiff : (Real.sqrt δ - Real.sqrt s) ^ 2 ≤ 4 / 9 * δ := by
        have h0 : 0 ≤ Real.sqrt δ - Real.sqrt s := sub_nonneg.mpr hsr_le
        have h1' : Real.sqrt δ - Real.sqrt s ≤ 2 / 3 * Real.sqrt δ := by linarith
        calc (Real.sqrt δ - Real.sqrt s) ^ 2 ≤ (2 / 3 * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ h0 h1' 2
          _ = 4 / 9 * δ := by rw [mul_pow, Real.sq_sqrt hδ0.le]; ring
      linarith [halg, hdiff]
    · rw [Set.indicator_of_notMem h2, mul_zero, add_zero]
      have h2' : ¬ (1 - 4 / 9 * δ < t) := h2
      have hs2 : 4 / 9 * δ ≤ s := by linarith
      have hsr : 2 / 3 * Real.sqrt δ ≤ Real.sqrt s := by
        have h1 : Real.sqrt (4 / 9 * δ) = 2 / 3 * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt (4 / 9 : ℝ) = 2 / 3 by
            rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
        rw [← h1]
        exact Real.sqrt_le_sqrt hs2
      have hdiff : (Real.sqrt δ - Real.sqrt s) ^ 2 ≤ 1 / 9 * δ := by
        have h0 : 0 ≤ Real.sqrt δ - Real.sqrt s := sub_nonneg.mpr hsr_le
        have h1' : Real.sqrt δ - Real.sqrt s ≤ 1 / 3 * Real.sqrt δ := by linarith
        calc (Real.sqrt δ - Real.sqrt s) ^ 2 ≤ (1 / 3 * Real.sqrt δ) ^ 2 := pow_le_pow_left₀ h0 h1' 2
          _ = 1 / 9 * δ := by rw [mul_pow, Real.sq_sqrt hδ0.le]; ring
      linarith [halg, hdiff]

/-- Lower bound on `f2 mu (shavedBall δ)` for `0 < δ ≤ 1/100`. -/
lemma f2_shavedBall_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    1 - (21 / 50 : ℝ) * δ ^ 2 ≤ f2 mu (shavedBall δ) := by
  haveI : IsProbabilityMeasure mu := isProbabilityMeasure_mu
  haveI : Nonempty (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := ⟨1⟩
  refine le_ciInf fun ϑ => ?_
  unfold fTheta
  have hcont_h : Continuous (fun v : E3 => supportFun (shavedBall δ) v) :=
    continuous_supportFun_shavedBall hδ0 (by linarith)
  have hrot_cont : Continuous (fun u : S2 => rotVec ϑ u.1) := by
    have : (fun u : S2 => rotVec ϑ u.1) = fun u : S2 => rotEquiv ϑ u.1 :=
      funext fun u => (rotEquiv_apply ϑ u.1).symm
    rw [this]
    exact (rotEquiv ϑ).continuous.comp continuous_subtype_val
  have hint_supp : Integrable (fun u : S2 => supportFun (shavedBall δ) (rotVec ϑ u.1)) mu :=
    (hcont_h.comp hrot_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsub_int : 1 - ∫ u : S2, supportFun (shavedBall δ) (rotVec ϑ u.1) ∂mu =
      ∫ u : S2, (1 - supportFun (shavedBall δ) (rotVec ϑ u.1)) ∂mu := by
    rw [integral_sub (integrable_const 1) hint_supp, integral_const]
    simp
  suffices h : ∫ u : S2, (1 - supportFun (shavedBall δ) (rotVec ϑ u.1)) ∂mu ≤ (21 / 50 : ℝ) * δ ^ 2 by
    linarith
  rw [integral_mu_eq]
  simp_rw [smul_eq_mul]
  let rotS : S2 → S2 := lieS2Equiv (rotEquiv ϑ)
  have hnonneg : ∀ u : S2, 0 ≤ 1 - supportFun (shavedBall δ) (rotS u).1 := fun u =>
    sub_nonneg.mpr (supportFun_shavedBall_le_one hδ0 (by linarith) (rotS u))
  have hint_diff : Integrable (fun u : S2 => 1 - supportFun (shavedBall δ) (rotS u).1) sigma :=
    (continuous_const.sub (hcont_h.comp ((rotEquiv ϑ).continuous.comp continuous_subtype_val))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hstep1 : ∫ u : S2, (1 + gFun u) * (1 - supportFun (shavedBall δ) (lieS2Equiv (rotEquiv ϑ) u).1) ∂sigma ≤
      (9 / 8 : ℝ) * ∫ u : S2, (1 - supportFun (shavedBall δ) (lieS2Equiv (rotEquiv ϑ) u).1) ∂sigma := by
    rw [← integral_const_mul]
    refine integral_mono ?_ (hint_diff.const_mul _) fun u =>
      mul_le_mul_of_nonneg_right (one_add_gFun_le u) (hnonneg u)
    exact ((continuous_const.add continuous_gFun).mul
      (continuous_const.sub (hcont_h.comp ((rotEquiv ϑ).continuous.comp continuous_subtype_val)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hstep2 : ∫ u : S2, (1 - supportFun (shavedBall δ) (lieS2Equiv (rotEquiv ϑ) u).1) ∂sigma =
      ∫ v : S2, (1 - supportFun (shavedBall δ) v.1) ∂sigma :=
    integral_comp_lie (rotEquiv ϑ) (fun v : S2 => 1 - supportFun (shavedBall δ) v.1)
  have hstep3 : ∫ v : S2, (1 - supportFun (shavedBall δ) v.1) ∂sigma ≤
      (1 / 9 * δ + δ ^ 2) * (sigma {u : S2 | 1 - δ < |u.1 2|}).toReal +
      (3 / 9 * δ) * (sigma {u : S2 | 1 - 4 / 9 * δ < |u.1 2|}).toReal +
      (5 / 9 * δ) * (sigma {u : S2 | 1 - 1 / 9 * δ < |u.1 2|}).toReal := by
    let S3 : Set S2 := {u : S2 | 1 - δ < |u.1 2|}
    let S2' : Set S2 := {u : S2 | 1 - 4 / 9 * δ < |u.1 2|}
    let S1 : Set S2 := {u : S2 | 1 - 1 / 9 * δ < |u.1 2|}
    have hm3 : MeasurableSet S3 :=
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).abs).measurableSet
    have hm2 : MeasurableSet S2' :=
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).abs).measurableSet
    have hm1 : MeasurableSet S1 :=
      (isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val).abs).measurableSet
    have hint_ind : ∀ {S : Set S2}, MeasurableSet S → Integrable (S.indicator (1 : S2 → ℝ)) sigma :=
      fun hS => (integrable_const (1 : ℝ)).indicator hS
    have hint_v : Integrable (fun v : S2 => 1 - supportFun (shavedBall δ) v.1) sigma :=
      (continuous_const.sub (hcont_h.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI3 : Integrable (fun v : S2 => (1 / 9 * δ + δ ^ 2) * S3.indicator 1 v) sigma :=
      (hint_ind hm3).const_mul _
    have hI2 : Integrable (fun v : S2 => (3 / 9 * δ) * S2'.indicator 1 v) sigma :=
      (hint_ind hm2).const_mul _
    have hI1 : Integrable (fun v : S2 => (5 / 9 * δ) * S1.indicator 1 v) sigma :=
      (hint_ind hm1).const_mul _
    have hmono : ∫ v : S2, (1 - supportFun (shavedBall δ) v.1) ∂sigma ≤
        ∫ v : S2, ((1 / 9 * δ + δ ^ 2) * S3.indicator 1 v + (3 / 9 * δ) * S2'.indicator 1 v +
          (5 / 9 * δ) * S1.indicator 1 v) ∂sigma :=
      integral_mono hint_v ((hI3.add hI2).add hI1) (one_sub_supportFun_shavedBall_le hδ0 (by linarith))
    have hsum_int : ∫ v : S2, ((1 / 9 * δ + δ ^ 2) * S3.indicator 1 v + (3 / 9 * δ) * S2'.indicator 1 v +
          (5 / 9 * δ) * S1.indicator 1 v) ∂sigma =
        (1 / 9 * δ + δ ^ 2) * (sigma S3).toReal +
        (3 / 9 * δ) * (sigma S2').toReal +
        (5 / 9 * δ) * (sigma S1).toReal := by
      rw [integral_add (f := fun v : S2 => (1 / 9 * δ + δ ^ 2) * S3.indicator 1 v + (3 / 9 * δ) * S2'.indicator 1 v)
        (g := fun v : S2 => (5 / 9 * δ) * S1.indicator 1 v) (hI3.add hI2) hI1,
        integral_add (f := fun v : S2 => (1 / 9 * δ + δ ^ 2) * S3.indicator 1 v)
        (g := fun v : S2 => (3 / 9 * δ) * S2'.indicator 1 v) hI3 hI2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator_one hm3, integral_indicator_one hm2, integral_indicator_one hm1]
      simp [Measure.real]
    exact hmono.trans_eq hsum_int
  have hc3 := sigma_cap_le hδ0 (by linarith : δ < 1 / 2)
  have hc2 := sigma_cap_le (by linarith : (0 : ℝ) < 4 / 9 * δ) (by linarith : 4 / 9 * δ < 1 / 2)
  have hc1 := sigma_cap_le (by linarith : (0 : ℝ) < 1 / 9 * δ) (by linarith : 1 / 9 * δ < 1 / 2)
  have hbound_ratio : ∀ s : ℝ, 0 < s → s ≤ 1 / 100 →
      (2 * s - s ^ 2) / (2 * (1 - s) ^ 2) ≤ (105 / 100 : ℝ) * s := by
    intro s hs0 hs1
    have h1s : 0 < 1 - s := by linarith
    rw [div_le_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos h1s))]
    nlinarith
  have hb3 : (sigma {u : S2 | 1 - δ < |u.1 2|}).toReal ≤ (105 / 100 : ℝ) * δ :=
    hc3.trans (hbound_ratio δ hδ0 hδ1)
  have hb2 : (sigma {u : S2 | 1 - 4 / 9 * δ < |u.1 2|}).toReal ≤ (105 / 100 : ℝ) * (4 / 9 * δ) :=
    hc2.trans (hbound_ratio (4 / 9 * δ) (by linarith) (by linarith))
  have hb1 : (sigma {u : S2 | 1 - 1 / 9 * δ < |u.1 2|}).toReal ≤ (105 / 100 : ℝ) * (1 / 9 * δ) :=
    hc1.trans (hbound_ratio (1 / 9 * δ) (by linarith) (by linarith))
  have hrot_eq : ∀ u : S2, rotVec ϑ u.1 = (rotS u).1 := fun u => (rotEquiv_apply ϑ u.1).symm
  simp_rw [hrot_eq]
  calc ∫ u : S2, (1 + gFun u) * (1 - supportFun (shavedBall δ) (rotS u).1) ∂sigma
      ≤ (9 / 8 : ℝ) * ∫ v : S2, (1 - supportFun (shavedBall δ) v.1) ∂sigma := by
        rw [← hstep2]; exact hstep1
    _ ≤ (9 / 8 : ℝ) * ((1 / 9 * δ + δ ^ 2) * ((105 / 100 : ℝ) * δ) +
          (3 / 9 * δ) * ((105 / 100 : ℝ) * (4 / 9 * δ)) +
          (5 / 9 * δ) * ((105 / 100 : ℝ) * (1 / 9 * δ))) := by
        refine mul_le_mul_of_nonneg_left (hstep3.trans ?_) (by norm_num)
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_left hb3 (by positivity)
        · exact mul_le_mul_of_nonneg_left hb2 (by positivity)
        · exact mul_le_mul_of_nonneg_left hb1 (by positivity)
    _ ≤ (21 / 50 : ℝ) * δ ^ 2 := by nlinarith

lemma disproof : ¬ (type_of% @OMA.S_mo_86653.main) := by
  intro hmain
  have hprob : IsProbabilityMeasure mu := isProbabilityMeasure_mu
  obtain ⟨ε, hε_pos, hmin⟩ := hmain mu hprob mu_center_of_mass
    (fun n hn => ⟨harmPoly n, harmPoly_isHarmonicHomogeneous n, mu_harmonic_nonzero n hn⟩)
  let δ : ℝ := min (ε / 2) (1 / 100)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := min_le_right _ _
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK_body : IsConvexBody (shavedBall δ) := shavedBall_isConvexBody hδ0 (by linarith)
  have hK_dist : Metric.hausdorffDist (shavedBall δ) unitBall < ε :=
    (hausdorffDist_shavedBall_le hδ0 (by linarith)).trans_lt hδ_lt_ε
  have hle := hmin (shavedBall δ) hK_body hK_dist
  have hf2B : f2 mu unitBall = 1 := by
    haveI : Nonempty (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := ⟨1⟩
    unfold f2 fTheta
    have hpt : ∀ ϑ : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        (∫ u : S2, supportFun unitBall (rotVec ϑ u.1) ∂mu) = 1 := fun ϑ => by
      have hu : ∀ u : S2, supportFun unitBall (rotVec ϑ u.1) = 1 := fun u =>
        supportFun_unitBall ⟨rotVec ϑ u.1, by
          rw [mem_sphere_zero_iff_norm, ← rotEquiv_apply ϑ u.1,
            (rotEquiv ϑ).norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩
      simp_rw [hu, integral_const]
      simp
    simp_rw [hpt]
    exact ciInf_const
  have hf1B_pos : 0 < f1 unitBall := by
    unfold f1
    rw [unitBall_vol_toReal]
    positivity
  have hf2K_ge : 1 - (21 / 50 : ℝ) * δ ^ 2 ≤ f2 mu (shavedBall δ) :=
    f2_shavedBall_ge hδ0 hδ1
  have hf2K_pos : 0 < f2 mu (shavedBall δ) := by nlinarith
  have hf1K_lt : f1 (shavedBall δ) < f1 unitBall * (1 - (21 / 50 : ℝ) * δ ^ 2) := by
    unfold f1
    rw [volume_shavedBall hδ0 (by linarith), unitBall_vol_toReal,
      Real.mul_rpow (by positivity) (by nlinarith)]
    refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos (by positivity) _)
    have hbase_pos : 0 < 1 - (21 / 50 : ℝ) * δ ^ 2 := by nlinarith
    have hcube : 1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3 < (1 - (21 / 50 : ℝ) * δ ^ 2) ^ 3 := by
      have h1 : (1 - (21 / 50 : ℝ) * δ ^ 2) ^ 3 =
          1 - 63 / 50 * δ ^ 2 + 1323 / 2500 * δ ^ 4 - 9261 / 125000 * δ ^ 6 := by ring
      rw [h1]
      nlinarith [sq_nonneg δ, sq_nonneg (δ ^ 2)]
    have hpow : ((1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) <
        (1 - (21 / 50 : ℝ) * δ ^ 2) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith)]
      norm_num
      exact hcube
    by_contra! hge
    have : (1 - (21 / 50 : ℝ) * δ ^ 2) ^ (3 : ℕ) ≤
        ((1 - 3 / 2 * δ ^ 2 + 1 / 2 * δ ^ 3) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ hbase_pos.le hge 3
    linarith
  have hobj_lt : objective mu (shavedBall δ) < objective mu unitBall := by
    unfold objective
    rw [hf2B, div_one, div_lt_iff₀ hf2K_pos]
    calc f1 (shavedBall δ) < f1 unitBall * (1 - (21 / 50 : ℝ) * δ ^ 2) := hf1K_lt
      _ ≤ f1 unitBall * f2 mu (shavedBall δ) :=
        mul_le_mul_of_nonneg_left hf2K_ge hf1B_pos.le
  linarith

end OMA.MO86653Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86653.main) :=
  OMA.MO86653Disproof.disproof
