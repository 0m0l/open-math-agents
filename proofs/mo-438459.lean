import OMAStatements.S_mo_438459

/-! Adjoining a local section to the restricted basis detects membership by the Gram determinant. -/

open OMA.S_mo_438459 MeasureTheory

private noncomputable def restrictLinear {n : ℕ} (R : ℝ) : Global n →ₗ[ℂ] Local n R := by
  have hμ : (volume : Measure (Ambient n)).restrict (Metric.ball 0 R) ≪ volume :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  exact {
    toFun := restrict R
    map_add' u v := by
      apply Lp.ext
      simp only [restrict]
      grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
      exact hμ.ae_eq (Lp.coeFn_add u v)
    map_smul' a u := by
      apply Lp.ext
      simp only [restrict]
      grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
      exact hμ.ae_eq (Lp.coeFn_smul a u) }

theorem OMA.solution : type_of% @OMA.S_mo_438459.main := by
  intro n R H _ hinj m b ψ
  let F : H →ₗ[ℂ] Local n R := (restrictLinear R).comp H.subtype
  have hlin : LinearIndependent ℂ (F ∘ b) :=
    b.linearIndependent.map' F (LinearMap.ker_eq_bot.mpr hinj)
  have hspan : Submodule.span ℂ (Set.range (F ∘ b)) = LinearMap.range F := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  change ψ ∈ LinearMap.range F ↔ (Matrix.gram ℂ (Fin.cons ψ (F ∘ b))).det = 0
  have hnon : (Matrix.gram ℂ (Fin.cons ψ (F ∘ b))).det ≠ 0 ↔ ψ ∉ LinearMap.range F := by
    rw [Matrix.det_gram_ne_zero_iff_linearIndependent, linearIndependent_finCons,
      and_iff_right hlin, hspan]
  simpa using not_congr hnon.symm
