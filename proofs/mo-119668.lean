import OMAStatements.S_mo_119668

open MeasureTheory OMA.S_mo_119668 InnerProductGeometry
open scoped InnerProductSpace

namespace RayProof

variable {n : ℕ} (A : SPD n) {x : E n}

lemma nz {u : E n} (hu : u ≠ 0) : A.val u ≠ 0 := by
  intro h
  simpa [h] using A.property.2 u hu

lemma xn (hx : ‖x‖ = 1) : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; norm_num)

lemma contRay : Continuous (rayRepresentative (n := n)) := by
  unfold rayRepresentative
  apply Continuous.subtype_mk
  suffices h : ∀ B : SPD n, ‖B.val‖ ≠ 0 by fun_prop (disch := exact h _)
  intro B
  obtain ⟨u, hu⟩ := exists_ne (0 : E n)
  exact norm_ne_zero_iff.mpr fun h => nz B hu (by rw [h]; rfl)

lemma contK (hx : ‖x‖ = 1) (v : E n) : Continuous (fun B : SPD n => kernel B x v) := by
  have hc (w : E n) : Continuous (fun B : SPD n => scaledImage B x w) := by
    unfold scaledImage
    fun_prop (disch := intro B; exact norm_ne_zero_iff.mpr (nz B (xn hx)))
  unfold kernel projectedImage
  exact ((hc v).sub (((hc x).inner (𝕜 := ℝ) (hc v)).smul (hc x))).norm

lemma rayScale (hx : ‖x‖ = 1) (v : E n) :
    scaledImage (rayRepresentative A) x v = scaledImage A x v := by
  have ha : A.val ≠ 0 := fun h => nz A (xn hx) (by rw [h]; rfl)
  simp only [scaledImage, rayRepresentative, smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr ha)), mul_one]

lemma geom (u w : E n) (hu : ‖u‖ = 1) :
    ‖w‖ * |Real.sin (angle u w)| = ‖w - ⟪u,w⟫_ℝ • u‖ := by
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w,
    norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs, mul_pow, sq_abs,
    ← cos_angle_mul_norm_mul_norm, hu, one_mul]
  linear_combination ‖w‖ ^ 2 * Real.sin_sq_add_cos_sq (angle u w)

lemma angular (hx : ‖x‖ = 1) (v : E n) : angularKernel A x v = kernel A x v := by
  have hn := norm_ne_zero_iff.mpr (nz A (xn hx))
  have hs (w : E n) : ‖scaledImage A x w‖ = ‖A.val w‖ / ‖A.val x‖ := by
    rw [scaledImage, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      div_eq_inv_mul]
  have h := geom (scaledImage A x x) (scaledImage A x v) (by rw [hs, div_self hn])
  rw [hs, show angle (scaledImage A x x) (scaledImage A x v) = angle (A.val x) (A.val v)
    from angle_smul_smul (inv_ne_zero hn) _ _] at h
  exact h

lemma strict (hx : ‖x‖ = 1) {v : E n} (hv : ⟪x,v⟫_ℝ = 0) (hne : v ≠ 0) :
    0 < kernel A x v := by
  apply norm_pos_iff.mpr
  intro h
  let c := ⟪scaledImage A x x, scaledImage A x v⟫_ℝ
  have he : scaledImage A x v = c • scaledImage A x x := sub_eq_zero.mp h
  unfold scaledImage at he
  rw [smul_comm c] at he
  have ha := smul_right_injective (E n) (inv_ne_zero (norm_ne_zero_iff.mpr (nz A (xn hx)))) he
  have hvx : v = c • x := by
    by_contra ht
    exact nz A (sub_ne_zero.mpr ht) (by rw [map_sub, map_smul, ha, sub_self])
  rw [hvx, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow, mul_one] at hv
  exact hne (by rw [hvx, hv, zero_smul])

lemma bound (hx : ‖x‖ = 1) (v : E n) : ‖kernel A x v‖ ≤ ratio A x * ‖v‖ := by
  rw [← angular A hx, Real.norm_eq_abs, angularKernel, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ‖A.val v‖ / ‖A.val x‖ := mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    _ ≤ (‖A.val‖ * ‖v‖) / ‖A.val x‖ :=
      div_le_div_of_nonneg_right (A.val.le_opNorm v) (norm_nonneg _)
    _ = _ := by unfold ratio; ring

lemma intK (hx : ‖x‖ = 1) {μ : Measure (SPD n)}
    (hi : Integrable (fun B => ratio B x) μ) (v : E n) :
    Integrable (fun B => kernel B x v) (μ.map rayRepresentative) := by
  apply (integrable_map_measure (contK hx v).aestronglyMeasurable
    contRay.measurable.aemeasurable).mpr
  apply (hi.mul_const ‖v‖).mono' ((contK hx v).comp contRay).aestronglyMeasurable
  apply ae_of_all
  intro B
  change ‖kernel (rayRepresentative B) x v‖ ≤ ratio B x * ‖v‖
  simpa only [kernel, projectedImage, rayScale B hx] using bound B hx v

lemma transfer (hx : ‖x‖ = 1) (μ : Measure (SPD n)) (v : E n) :
    (∫ B, angularKernel B x v ∂μ) = ∫ B, kernel B x v ∂(μ.map rayRepresentative) := by
  rw [integral_map contRay.measurable.aemeasurable (contK hx v).aestronglyMeasurable]
  simp only [angular _ hx, kernel, projectedImage, rayScale _ hx]

lemma laws (hx : ‖x‖ = 1) {μ : Measure (SPD n)} (hm : μ ≠ 0)
    (hi : ∀ v, Integrable (fun B => kernel B x v) μ) :
    IsTangentNorm x (fun v => ∫ B, kernel B x v ∂μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [kernel, projectedImage, scaledImage]
  · intro v hv hn
    apply (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all μ fun B => (strict B hx hv hn).le) (hi v)).mpr
    have hs : Function.support (fun B => kernel B x v) = Set.univ :=
      Set.eq_univ_of_forall fun B => (strict B hx hv hn).ne'
    rw [hs]
    exact Measure.measure_univ_pos.mpr hm
  · intro c v _
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro B
    have hs : scaledImage B x (c • v) = c • scaledImage B x v := by
      unfold scaledImage
      rw [map_smul, smul_comm]
    simp only [kernel, projectedImage, hs, real_inner_smul_right, mul_smul,
      ← smul_sub, norm_smul, Real.norm_eq_abs]
  · intro u v _ _
    rw [← integral_add (hi u) (hi v)]
    apply integral_mono (hi _) ((hi u).add (hi v))
    intro B
    have hs : projectedImage B x (u + v) = projectedImage B x u + projectedImage B x v := by
      simp only [projectedImage, scaledImage, map_add, smul_add, inner_add_right, add_smul]
      abel
    change kernel B x (u + v) ≤ kernel B x u + kernel B x v
    unfold kernel
    rw [hs]
    exact norm_add_le _ _

end RayProof

open RayProof

theorem OMA.solution : type_of% @OMA.S_mo_119668.main := by
  intro n p q _ _ hle hne hp hq x hx
  let μ := p.map rayRepresentative - q.map rayRepresentative
  have he : μ + q.map rayRepresentative = p.map rayRepresentative :=
    Measure.sub_add_cancel_of_le hle
  have hm : μ ≠ 0 := by
    intro hz
    rw [hz, zero_add] at he
    exact hne he
  have hi (v : E n) : Integrable (fun B => kernel B x v) μ :=
    (intK hx (hp x hx) v).mono_measure Measure.sub_le
  have hf : lagrangian p q x = fun v => ∫ B, kernel B x v ∂μ := by
    funext v
    unfold lagrangian
    rw [transfer hx p, transfer hx q, ← he,
      integral_add_measure (hi v) (intK hx (hq x hx) v), add_sub_cancel_right]
  rw [hf]
  exact laws hx hm hi
