import OMAStatements.S_mo_485060
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace OMA.S_mo_485060
private noncomputable def enc : (ℝ × ℝ) ≃ᵐ ℝ :=
  PolishSpace.measurableEquivOfNotCountable not_countable not_countable

private noncomputable def mix (u v : ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac u + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v

private noncomputable def pairKernel : Kernel ℝ ℝ where
  toFun y := mix (enc.symm y).1 (enc.symm y).2
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    apply Measurable.add <;> apply Measurable.const_mul <;> apply (Measure.measurable_coe hA).comp <;>
      apply Measure.measurable_dirac.comp
    · exact enc.symm.measurable.fst
    · exact enc.symm.measurable.snd

private lemma kernel_eq (y : ℝ) : pairKernel y = mix (enc.symm y).1 (enc.symm y).2 := rfl

private instance : IsMarkovKernel pairKernel := ⟨fun y => ⟨by
  rw [kernel_eq]
  simp [mix, ENNReal.inv_two_add_inv_two]⟩⟩

private lemma mix_one_iff {A : Set ℝ} (hA : MeasurableSet A) (u v : ℝ) :
    mix u v A = 1 ↔ u ∈ A ∧ v ∈ A := by
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;>
    simp [mix, Measure.dirac_apply' _ hA, *, ENNReal.inv_two_add_inv_two,
      ENNReal.one_half_lt_one.ne, indicator]

private lemma mix_dirac_iff (u v : ℝ) : (∃ z, mix u v = Measure.dirac z) ↔ u = v := by
  constructor
  · rintro ⟨z,hz⟩
    have ht : mix u v {z} = 1 := by rw [hz]; simp
    obtain ⟨h₁,h₂⟩ := (mix_one_iff (measurableSet_singleton z) u v).mp ht
    exact h₁.trans h₂.symm
  · rintro rfl
    exact ⟨u, by simp [mix, ← add_smul, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def ν (μ : Measure ℝ) : Measure ℝ := (μ.prod μ).map enc

private noncomputable def joint (μ : Measure ℝ) : Measure (ℝ × ℝ) := ν μ ⊗ₘ pairKernel

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (ν μ) :=
  Measure.isProbabilityMeasure_map enc.measurable.aemeasurable

private instance (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsProbabilityMeasure (joint μ) := by
  unfold joint
  infer_instance

private lemma joint_fst (μ : Measure ℝ) [IsProbabilityMeasure μ] : (joint μ).fst = ν μ :=
  Measure.fst_compProd _ _

private lemma kernel_ae (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ y ∂(joint μ).fst, pairKernel y = (joint μ).condKernel y :=
  eq_condKernel_of_measure_eq_compProd pairKernel (by rw [joint_fst]; rfl)

private lemma joint_snd (μ : Measure ℝ) [IsProbabilityMeasure μ] : (joint μ).snd = μ := by
  ext A hA
  have H := Measure.compProd_apply_prod (μ := ν μ) (κ := pairKernel) MeasurableSet.univ hA
  rw [Measure.snd_apply hA]
  have e : Prod.snd ⁻¹' A = (univ : Set ℝ) ×ˢ A := by ext y; simp
  rw [e, joint, H, Measure.restrict_univ, ν, lintegral_map (Kernel.measurable_coe _ hA) enc.measurable]
  simp only [kernel_eq, enc.symm_apply_apply, mix, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h₁ : Measurable (fun a : ℝ × ℝ => Measure.dirac a.1 A) :=
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp measurable_fst)
  have h₂ : Measurable (fun a : ℝ × ℝ => Measure.dirac a.2 A) :=
    (Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp measurable_snd)
  have h₃ : Measurable (fun a : ℝ × ℝ => ((2:ℝ≥0∞)⁻¹) * Measure.dirac a.1 A) := h₁.const_mul _
  rw [lintegral_add_left h₃, lintegral_const_mul _ h₁,
    lintegral_const_mul _ h₂]
  have c₁ : ∫⁻ t : ℝ × ℝ, Measure.dirac t.1 A ∂μ.prod μ = μ A := by
    simp only [Measure.dirac_apply' _ hA]
    rw [show (fun t : ℝ × ℝ => A.indicator 1 t.1) = (A ×ˢ (univ : Set ℝ)).indicator 1 by
      ext t; by_cases h : t.1 ∈ A <;> simp [indicator, h]]
    simp [lintegral_indicator (hA.prod MeasurableSet.univ)]
  have c₂ : ∫⁻ t : ℝ × ℝ, Measure.dirac t.2 A ∂μ.prod μ = μ A := by
    simp only [Measure.dirac_apply' _ hA]
    rw [show (fun t : ℝ × ℝ => A.indicator 1 t.2) = ((univ : Set ℝ) ×ˢ A).indicator 1 by
      ext t; by_cases h : t.2 ∈ A <;> simp [indicator, h]]
    simp [lintegral_indicator (MeasurableSet.univ.prod hA)]
  rw [c₁, c₂, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
private lemma certainty_square (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set ℝ)
    (hA : MeasurableSet A) : (joint μ).fst (certainty (joint μ) A) = (μ A)^2 := by
  let S : Set ℝ := enc.symm ⁻¹' (A ×ˢ A)
  have he : certainty (joint μ) A =ᵐ[(joint μ).fst] S := by
    filter_upwards [kernel_ae μ] with y hy
    apply propext
    change (joint μ).condKernel y A = 1 ↔ (enc.symm y).1 ∈ A ∧ (enc.symm y).2 ∈ A
    rw [← hy, kernel_eq, mix_one_iff hA]
  rw [measure_congr he, joint_fst, ν, enc.map_apply]
  have eq : enc ⁻¹' S = A ×ˢ A := by ext t; simp [S]
  rw [eq, Measure.prod_prod, pow_two]

private lemma dirac_diagonal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (joint μ).fst (diracPoints (joint μ)) = (μ.prod μ) (diagonal ℝ) := by
  let S : Set ℝ := enc.symm ⁻¹' diagonal ℝ
  have he : diracPoints (joint μ) =ᵐ[(joint μ).fst] S := by
    filter_upwards [kernel_ae μ] with y hy
    apply propext
    change (∃ z, (joint μ).condKernel y = Measure.dirac z) ↔ (enc.symm y).1 = (enc.symm y).2
    rw [← hy, kernel_eq, mix_dirac_iff]
  rw [measure_congr he, joint_fst, ν, enc.map_apply]
  congr 1
  ext t
  simp [S]

private lemma diagonal_null (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (μ.prod μ) (diagonal ℝ) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  have h (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by ext y; simp [diagonal, eq_comm]
  simp [h]

private lemma certainty_atom (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π] (z : ℝ) :
    certainty π {z} ⊆ diracPoints π := by
  intro y hy
  change π.condKernel y {z} = 1 at hy
  refine ⟨z, ?_⟩
  have hp : (π.condKernel y) ({z} : Set ℝ)ᶜ = 0 := by
    rw [measure_compl (measurableSet_singleton z) (measure_ne_top _ _), measure_univ, hy, tsub_self]
  ext A hA
  by_cases hz : z ∈ A
  · rw [Measure.dirac_apply_of_mem hz]
    apply le_antisymm (prob_le_one)
    rw [← hy]
    exact measure_mono (singleton_subset_iff.mpr hz)
  · rw [(dirac_eq_zero_iff_not_mem hA).mpr hz]
    apply measure_mono_null _ hp
    intro x hx he
    exact hz ((mem_singleton_iff.mp he) ▸ hx)
end OMA.S_mo_485060
open OMA.S_mo_485060

theorem OMA.solution : type_of% @OMA.S_mo_485060.main := by
  refine ⟨fun μ _ => ⟨joint μ, inferInstance, joint_snd μ, certainty_square μ, dirac_diagonal μ⟩,
    ?_, ?_⟩
  · let μ := gaussianReal 0 1
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    refine ⟨joint μ, inferInstance, ?_, (dirac_diagonal μ).trans (diagonal_null μ)⟩
    intro A hA hμ
    rw [joint_snd] at hμ
    rw [certainty_square _ _ hA]
    exact pos_iff_ne_zero.mpr (pow_ne_zero 2 hμ.ne')
  · intro π _ hp ⟨z,hz⟩
    exact (hp {z} (measurableSet_singleton z) hz).trans_le (measure_mono (certainty_atom π z))
