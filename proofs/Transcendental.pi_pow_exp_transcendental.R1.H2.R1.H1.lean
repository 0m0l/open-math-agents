import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1

-- Step Transcendental.pi_pow_exp_transcendental.R1.H2.R1.H1: hypothesis H1 of reduction Transcendental.pi_pow_exp_transcendental.R1.H2.R1
-- Credit: @yidakra

open IntermediateField in
theorem OMA.solution : OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1.H1 := by
  unfold OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1.H1
  refine ⟨fun z hz c hc i => ?_, fun z ⟨f, hf⟩ => ?_⟩
  · have h := Fintype.linearIndependent_iff.mp hz (fun i => (c i : ℚ)) (by
      rw [← hc]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Rat.smul_def]; push_cast; rfl)
    exact_mod_cast h i
  · set x := Fin.append z (Complex.exp ∘ z) ∘ f
    have hZ : AlgebraicIndependent ℤ x := algebraicIndependent_iff.mpr hf
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hQ : AlgebraicIndependent ℚ x := hZ.extendScalars ℚ
    have hmem : ∀ i, x i ∈ adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) := by
      intro i
      apply subset_adjoin
      simp only [x, Function.comp_apply]
      refine Fin.addCases (m := 3) (n := 3) (motive := fun k => Fin.append z (Complex.exp ∘ z) k ∈
        Set.range z ∪ Set.range (Complex.exp ∘ z)) (fun j => ?_) (fun j => ?_) (f i)
      · left; rw [Fin.append_left]; exact ⟨j, rfl⟩
      · right; rw [Fin.append_right]; exact ⟨j, rfl⟩
    let y : Fin 3 → adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)) :=
      fun i => ⟨x i, hmem i⟩
    have hy : AlgebraicIndependent ℚ y :=
      AlgebraicIndependent.of_comp (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))).val hQ
    have := hy.cardinalMk_le_trdeg
    simpa using this
