import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H1_R1

/-!
# Proof of `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H1.R1.H1`

Uses monotonicity of `partialDensity` (`partialDensity_mono`) and limit comparison
(`le_of_tendsto_of_tendsto`) to prove that `δ` is antitone, then applies monotone convergence
(`tendsto_atTop_ciInf`) to obtain the positive limit `x = ⨅ y, δ y ≥ c > 0`.
-/

theorem OMA.solution :
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H1_R1.H1 := by
  intro T P δ c hc hnest hδ
  have hanti : Antitone δ := fun y₁ y₂ hy => le_of_tendsto_of_tendsto (hδ y₂).2 (hδ y₁).2 (.of_forall fun b =>
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1.partialDensity_mono _ _ P (hnest y₁ y₂ hy) b)
  refine ⟨⨅ y, δ y, hc.trans_le (le_ciInf fun y => (hδ y).1), fun ε hε => ?_⟩
  obtain ⟨y₀, hy₀⟩ := Metric.tendsto_atTop.1 (tendsto_atTop_ciInf hanti ⟨c, by rintro _ ⟨y, rfl⟩; exact (hδ y).1⟩) ε hε
  exact ⟨y₀, fun y hy => ⟨δ y, (hy₀ y hy).le, (hδ y).2⟩⟩
