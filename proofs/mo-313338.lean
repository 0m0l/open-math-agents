import OMAStatements.S_mo_313338
open MeasureTheory Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_313338.main := by
  intro X m μ _ H _ _ _ A hA hgen S hS J
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have ha := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ hA hgen
  have hd : Dense (S : Set (Lp ℝ 2 μ)) := by
    refine Lp.induction (by simp : (2 : ENNReal) ≠ ⊤)
      (motive := fun f : Lp ℝ 2 μ => f ∈ closure (S : Set (Lp ℝ 2 μ))) ?_ ?_ isClosed_closure
    · intro c s hs hμ
      rw [Lp.simpleFunc.coe_indicatorConst]
      apply closure_mono _ (ha.indicatorConstLp_subset_closure 2 c ⟨s, hs, hμ.ne, rfl⟩)
      rintro _ ⟨t, ht, _, rfl⟩
      exact hS t ht _ c
    · intro f g hf hg _ h₁ h₂
      exact S.topologicalClosure.add_mem h₁ h₂
  refine ⟨hd, ?_⟩
  have dr : DenseRange S.subtypeL := by
    simpa [DenseRange, Submodule.subtypeL] using hd
  let L := J.toContinuousLinearMap.extend S.subtypeL
  have he (s : S) : L s = J s :=
    J.toContinuousLinearMap.extend_eq dr S.subtypeₗᵢ.isometry.isUniformInducing s
  have hn (x : Lp ℝ 2 μ) : ‖L x‖ = ‖x‖ := by
    refine dr.induction_on (p := fun y => ‖L y‖ = ‖y‖) x
      (isClosed_eq L.continuous.norm continuous_norm) ?_
    intro s
    change ‖L s‖ = ‖(s : Lp ℝ 2 μ)‖
    rw [he, J.norm_map]
    rfl
  let I : Lp ℝ 2 μ →ₗᵢ[ℝ] H := ⟨L.toLinearMap, hn⟩
  refine ⟨I, he, ?_⟩
  intro s f h
  exact ((L.continuous.tendsto f).comp h).congr (fun n => he (s n))
