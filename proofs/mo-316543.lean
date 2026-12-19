import OMAStatements.S_mo_316543
import Mathlib

theorem OMA.aux316543_test_zero {n : ℕ} (hn : 0 < n) (φ : (Fin n → ℝ) → ℝ)
    (hφ : ContDiff ℝ ⊤ φ) (hc : HasCompactSupport φ) : φ = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ tsupport φ := by
    by_contra h
    push Not at h
    have hu : tsupport φ = Set.univ := Set.eq_univ_of_forall h
    have hk : IsCompact (Set.univ : Set (Fin n → ℝ)) := hu ▸ hc
    exact noncompact_univ (Fin n → ℝ) hk
  have hev : φ =ᶠ[nhds x0] 0 := notMem_tsupport_iff_eventuallyEq.mp hx0
  have han : AnalyticOnNhd ℝ φ Set.univ := hφ.analyticOnNhd
  funext x
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x0) hev (Set.mem_univ x)

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_316543.main := by
  intro n Ω hn hΩo _ _ p q r _ _ _ _ _
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  let E : ((Fin n → ℝ) → ℝ) →ₗ[ℝ] ((Fin n → ℝ) → ℝ) :=
    { toFun := fun f => Ω.indicator f
      map_add' := fun f g => Set.indicator_add Ω f g
      map_smul' := fun c f => Set.indicator_const_smul Ω c f }
  refine ⟨E, 1, fun f g hfg => ⟨?_, 0, ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · exact indicator_ae_eq_restrict hΩm
  · show MemLp (Ω.indicator f) r (volume.restrict Set.univ)
    rw [Measure.restrict_univ, memLp_indicator_iff_restrict hΩm]
    exact hfg.1
  · intro i
    exact MemLp.zero
  · intro i φ hφ hcs _
    have h0 := OMA.aux316543_test_zero hn φ hφ hcs
    subst h0
    simp
  · show eLpNorm (Ω.indicator f) r (volume.restrict Set.univ) +
        ∑ i, eLpNorm ((0 : Fin n → (Fin n → ℝ) → ℝ) i) r (volume.restrict Set.univ) ≤
      ((1 : NNReal) : ENNReal) * (eLpNorm f r (volume.restrict Ω) +
        ∑ i, eLpNorm (g i) r (volume.restrict Ω))
    rw [Measure.restrict_univ, eLpNorm_indicator_eq_eLpNorm_restrict hΩm]
    simp

