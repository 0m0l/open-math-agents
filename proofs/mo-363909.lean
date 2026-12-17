import OMAStatements.S_mo_363909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_363909.main := by
  intro H _ _ _ T v hv
  set P := (ℂ ∙ v).starProjection with hP
  have hPx : ∀ x, P x = (inner ℂ v x) • v := fun x => Submodule.starProjection_unit_singleton ℂ hv x
  have hrange : LinearMap.range ((T * P - P * T : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤
      Submodule.span ℂ {T v, v} := by
    rintro _ ⟨x, rfl⟩
    change (T * P - P * T) x ∈ _
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      hPx, hPx, map_smul]
    apply Submodule.sub_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ ({T v, v} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  refine ⟨?_, ?_, Submodule.finiteDimensional_of_le hrange, ?_⟩
  · intro h0
    have := hPx v
    rw [h0, ContinuousLinearMap.zero_apply, inner_self_eq_norm_sq_to_K, hv] at this
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    simp at this
    exact hv0 this.symm
  · have hU : FiniteDimensional ℂ (ℂ ∙ v) := inferInstance
    have hid : IsCompactOperator (id : (ℂ ∙ v) → (ℂ ∙ v)) :=
      isCompactOperator_id_iff_finiteDimensional.2 hU
    have := (hid.comp_clm (ℂ ∙ v).orthogonalProjection).clm_comp (ℂ ∙ v).subtypeL
    exact this
  · calc Module.finrank ℂ (LinearMap.range ((T * P - P * T : H →L[ℂ] H) : H →ₗ[ℂ] H))
        ≤ Module.finrank ℂ (Submodule.span ℂ ({T v, v} : Set H)) := Submodule.finrank_mono hrange
      _ ≤ 2 := by
        classical
        have := finrank_span_finset_le_card (R := ℂ) ({T v, v} : Finset H)
        rw [Finset.coe_insert, Finset.coe_singleton] at this
        exact this.trans Finset.card_le_two
