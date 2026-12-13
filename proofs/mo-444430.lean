import OMAStatements.S_mo_444430

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace

namespace OMA.S_mo_444430

universe u v

private theorem compactMeasure_aeStronglyMeasurable {G E : Type*}
    [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] (μ : CompactMeasure G) {f : G → E} (hf : Continuous f) :
    AEStronglyMeasurable f μ.measure := by
  obtain ⟨K, hK, hzero⟩ := μ.carried
  have hmem : ∀ᵐ g ∂μ.measure, g ∈ K := by
    rw [ae_iff]
    exact hzero
  have h := hf.continuousOn.aestronglyMeasurable_of_isCompact
    (μ := μ.measure) hK hK.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h

private noncomputable def mapCompactMeasure {G H : Type*}
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    {q : G → H} (hq : Continuous q) (μ : CompactMeasure G) : CompactMeasure H where
  measure := μ.measure.map q
  finite := by simpa [Measure.map_apply hq.measurable MeasurableSet.univ] using μ.finite
  carried := by
    obtain ⟨K, hK, hzero⟩ := μ.carried
    refine ⟨q '' K, hK.image hq, ?_⟩
    rw [Measure.map_apply hq.measurable (hK.image hq).measurableSet.compl]
    exact measure_mono_null (compl_subset_compl.mpr (subset_preimage_image q K)) hzero

private theorem quotientOfStrong {G H : Type u} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [T2Space H]
    (q : G →* H) (hq : Continuous q) (hsurj : Function.Surjective q)
    (hG : StrongPropertyT.{u, v} G) : StrongPropertyT.{u, v} H := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  unfold StrongPropertyT at hG ⊢
  intro ℓ
  let ℓG : Length G :=
    ⟨ℓ.toFun ∘ q, ℓ.continuous_toFun.comp hq, fun g ↦ ℓ.nonneg (q g),
      by simp [ℓ.map_one], fun g ↦ by simp [ℓ.map_inv],
      fun g h ↦ by simpa using ℓ.map_mul_le (q g) (q h)⟩
  obtain ⟨s, hs, hsG⟩ := hG ℓG
  refine ⟨s, hs, ?_⟩
  intro c hc
  obtain ⟨μ, hμ⟩ := hsG c hc
  refine ⟨fun n ↦ (mapCompactMeasure hq (μ n).1, mapCompactMeasure hq (μ n).2), ?_⟩
  intro E _ _ _ π hπ hbound
  obtain ⟨P, hP, hfixed, happrox⟩ :=
    hμ E (π.comp q) (fun x ↦ (hπ x).comp hq) (fun g ↦ hbound (q g))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x h
    obtain ⟨g, rfl⟩ := hsurj h
    exact hP x g
  · intro x hx
    exact hfixed x (fun g ↦ hx (q g))
  · intro n x
    have hmap (ν : CompactMeasure G) :
        (∫ h, π h x ∂(mapCompactMeasure hq ν).measure) =
          ∫ g, (π.comp q) g x ∂ν.measure :=
      integral_map hq.measurable.aemeasurable
        (compactMeasure_aeStronglyMeasurable (mapCompactMeasure hq ν) (hπ x))
    simpa only [integrateAction, hmap] using happrox n x

private theorem compactHasStrong {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] : StrongPropertyT.{u, v} G := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let K : PositiveCompacts G := ⟨⟨univ, isCompact_univ⟩, by simp⟩
  let μ : Measure G := haarMeasure K
  have hmass : μ univ = 1 := haarMeasure_self (K₀ := K)
  have : IsProbabilityMeasure μ := ⟨hmass⟩
  have : μ.IsMulLeftInvariant := inferInstanceAs (haarMeasure K).IsMulLeftInvariant
  let ν : CompactMeasure G :=
    ⟨μ, by simp [hmass], ⟨univ, isCompact_univ, by simp⟩⟩
  let z : CompactMeasure G :=
    ⟨0, by simp, ⟨univ, isCompact_univ, by simp⟩⟩
  unfold StrongPropertyT
  intro ℓ
  refine ⟨1, zero_lt_one, fun c hc ↦ ⟨fun _ ↦ (ν, z), ?_⟩⟩
  intro E _ _ _ π hπ hbound
  have hi (x : E) : Integrable (fun g ↦ π g x) μ := by
    simpa using (hπ x).continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  let average : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ ∫ g, π g x ∂μ
      map_add' := fun x y ↦ by
        simp only [map_add]
        exact integral_add (hi x) (hi y)
      map_smul' := fun a x ↦ by simp [integral_smul] }
  obtain ⟨B, hB⟩ := (isCompact_range ℓ.continuous_toFun).bddAbove
  have hnorm (x : E) : ‖average x‖ ≤ Real.exp (c + B) * ‖x‖ := by
    change ‖∫ g, π g x ∂μ‖ ≤ _
    calc
      _ ≤ ∫ g, ‖π g x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : G, Real.exp (c + B) * ‖x‖ ∂μ := by
        refine integral_mono (hi x).norm (integrable_const _) (fun g ↦ ?_)
        have hℓg := hB (mem_range_self g)
        have hπg : ‖π g‖ ≤ Real.exp (c + B) := by
          exact (by simpa only [one_mul] using hbound g :
            ‖π g‖ ≤ Real.exp (c + ℓ.toFun g)).trans
              (Real.exp_le_exp.mpr (add_le_add (le_refl c) hℓg))
        exact ((π g).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right hπg (norm_nonneg x))
      _ = _ := by simp
  let P := average.mkContinuous _ hnorm
  have hP (x : E) : P x = ∫ g, π g x ∂μ := rfl
  refine ⟨P, ?_, ?_, ?_⟩
  · intro x h
    calc
      π h (P x) = ∫ g, π h (π g x) ∂μ := by
        rw [hP, (π h).integral_comp_comm (hi x)]
      _ = ∫ g, π (h * g) x ∂μ := by simp only [map_mul, mul_apply_eq_comp]
      _ = P x := (integral_mul_left_eq_self (fun g ↦ π g x) h).trans (hP x).symm
  · intro x hx
    simp [hP, hx]
  · intro n x
    simp only [integrateAction, ν, z, integral_zero_measure, sub_zero, hP, sub_self, norm_zero]
    positivity

private theorem soHasStrong (n : ℕ) :
    StrongPropertyT.{0, v} (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  let S := Matrix.specialOrthogonalGroup (Fin n) ℝ
  have hclosed : IsClosed (S : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    change IsClosed {A : Matrix (Fin n) (Fin n) ℝ |
      A ∈ Matrix.unitaryGroup (Fin n) ℝ ∧ A.det = 1}
    exact (isClosed_unitary (R := Matrix (Fin n) (Fin n) ℝ)).inter
      (isClosed_singleton.preimage continuous_id.matrix_det)
  have hcompact : IsCompact (S : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have hbox : IsCompact ((Icc (-1 : ℝ) 1).matrix : Set (Matrix (Fin n) (Fin n) ℝ)) :=
      isCompact_Icc.matrix
    refine hbox.of_isClosed_subset hclosed ?_
    intro A hA i j
    apply abs_le.mp
    exact entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.mp hA).1 i j
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hcompact
  let _ : IsTopologicalGroup S :=
    { continuous_inv := by
        apply continuous_induced_rng.mpr
        exact continuous_subtype_val.star }
  exact compactHasStrong

end OMA.S_mo_444430

open OMA.S_mo_444430 in
theorem OMA.solution : type_of% @OMA.S_mo_444430.main := by
  refine ⟨fun n _ ↦ soHasStrong n, fun G _ _ _ _ _ ↦ compactHasStrong, ?_⟩
  intro G _ _ _ _ _ N _ hclosed hG
  have : IsClosed (N : Set G) := hclosed
  exact quotientOfStrong (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    QuotientGroup.mk_surjective hG
