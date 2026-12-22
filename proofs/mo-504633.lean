import OMAStatements.S_mo_504633

open MeasureTheory Metric Set
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hcompact hconv c d r ρ R hr hρ hR hin hout
  let E := EuclideanSpace ℝ (Fin n)
  have scaledBall (s : ℝ) (hs : 0 < s) :
      (r / s) • closedBall (0 : E) s = closedBall 0 r := by
    rw [smul_closedBall _ _ hs.le, smul_zero, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hs.le), div_mul_cancel₀ _ hs.ne']
  have lower : AffineMap.homothety d (1 + r / R) '' K ⊆ K + closedBall 0 r := by
    rintro _ ⟨x, hx, rfl⟩
    change (1 + r / R) • (x - d) + d ∈ K + closedBall 0 r
    rw [show (1 + r / R) • (x - d) + d = x + (r / R) • (x - d) by module,
      ← scaledBall R hR]
    apply Set.add_mem_add hx
    refine ⟨x - d, ?_, rfl⟩
    simpa [mem_closedBall, dist_eq_norm] using hout hx
  have upper : K + closedBall 0 r ⊆ AffineMap.homothety c (1 + r / ρ) '' K := by
    rw [← scaledBall ρ hρ]
    rintro _ ⟨x, hx, _, ⟨b, hb, rfl⟩, rfl⟩
    have hbc : b + c ∈ K := hin (by
      simpa [mem_closedBall, dist_eq_norm] using hb)
    obtain ⟨z, hz, heq⟩ := hconv.exists_mem_add_smul_eq hx hbc zero_le_one (div_nonneg hr hρ.le)
    refine ⟨z, hz, ?_⟩
    change (1 + r / ρ) • (z - c) + c = x + (r / ρ) • b
    rw [smul_sub, heq]
    module
  have volumeDilation (a : E) (t : ℝ) (ht : 0 ≤ t) :
      (volume (AffineMap.homothety a t '' K)).toReal = t ^ n * (volume K).toReal := by
    rw [Measure.addHaar_image_homothety, finrank_euclideanSpace_fin,
      abs_of_nonneg (pow_nonneg ht _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht _)]
  have hl := ENNReal.toReal_mono
    ((hcompact.add (isCompact_closedBall (0 : E) r)).measure_lt_top (μ := volume)).ne
    (measure_mono lower)
  have hu := ENNReal.toReal_mono
    ((hcompact.image (AffineMap.homothety_continuous c (1 + r / ρ))).measure_lt_top
      (μ := volume)).ne
    (measure_mono upper)
  rw [volumeDilation _ _ (by positivity)] at hl
  rw [volumeDilation _ _ (by positivity)] at hu
  dsimp only
  constructor
  · rw [sub_mul, one_mul]
    exact sub_le_sub_right hl _
  · rw [sub_mul, one_mul]
    exact sub_le_sub_right hu _
