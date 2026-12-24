import OMAStatements.S_mo_83941
/- References:
SBF, Green's formula for a Markov process, 2011, https://mathoverflow.net/questions/83941
-/

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  intro α m P hP π hπ f g A hf hg hfb hgb hA
  obtain ⟨C, _, hC⟩ := hfb
  obtain ⟨D, _, hD⟩ := hgb
  let μ := Measure.compProd π P
  let U := fun z : α × α => (f z.2 - f z.1) * g z.1
  let V := fun z : α × α => (f z.2 - f z.1) * g z.2
  have hb (z : α × α) : |f z.2 - f z.1| ≤ C + C :=
    (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  have hi (p : α × α → α) (hp : Measurable p) :
      Integrable (fun z : α × α => (f z.2 - f z.1) * g (p z)) μ := by
    apply (integrable_const ((C+C)*D)).mono'
    · exact (((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul (hg.comp hp)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hb z) (hD _) (abs_nonneg _) ((abs_nonneg _).trans (hb z))
  have hu : Integrable U μ := hi Prod.fst measurable_fst
  have hv : Integrable V μ := hi Prod.snd measurable_snd
  have hs : Prod.swap ⁻¹' (A ×ˢ A) = A ×ˢ A := by ext z; exact and_comm
  have hswap : (∫ z in A ×ˢ A, V z ∂μ.map Prod.swap) = -(∫ z in A ×ˢ A, U z ∂μ) := by
    have hV : Measurable V :=
      ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul (hg.comp measurable_snd)
    rw [setIntegral_map (hA.prod hA) hV.aestronglyMeasurable measurable_swap.aemeasurable,
      hs, ← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by dsimp [U,V]; ring
  have hgrad : (∫ z in A ×ˢ A, (f z.2 - f z.1) * (g z.2 - g z.1) ∂μ) =
      (∫ z in A ×ˢ A, V z ∂μ) - ∫ z in A ×ˢ A, U z ∂μ := by
    rw [← integral_sub hv.integrableOn hu.integrableOn]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => mul_sub _ _ _
  have hpartition : A ×ˢ (univ : Set α) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    ext z
    simp only [mem_prod, mem_univ, and_true, mem_union, mem_compl_iff]
    tauto
  have hdisj : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
    Set.disjoint_left.mpr fun _ hz hw => hw.2 hz.2
  have htotal : (∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π) =
      (∫ z in A ×ˢ A, U z ∂μ) + ∫ z in A ×ˢ Aᶜ, U z ∂μ := by
    rw [← setIntegral_union hdisj (hA.prod hA.compl) hu.integrableOn hu.integrableOn, ← hpartition,
      Measure.setIntegral_compProd hA MeasurableSet.univ hu.integrableOn]
    simp [U, OMA.S_mo_83941.Delta, integral_mul_const]
  change _ = _ * (∫ z in A ×ˢ A, _ ∂μ) + _ * ((∫ z in A ×ˢ A, V z ∂μ) -
    (∫ z in A ×ˢ A, V z ∂μ.map Prod.swap)) + ∫ z in A ×ˢ Aᶜ, U z ∂μ
  rw [htotal, hgrad, hswap]
  ring
