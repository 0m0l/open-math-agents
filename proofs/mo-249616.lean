import OMAStatements.S_mo_249616

open OMA.S_mo_249616
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_249616.main := by
  intro X Y p i hp _ _ hY hi _
  obtain ⟨hX, hsep, hft, hqc⟩ := hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  let V := (i ≫ p).smoothLocus
  have hV : Dense (V : Set Y) := (i ≫ p).dense_smoothLocus_of_perfectField
  let U : X.Opens :=
    ⟨(i '' (V : Set Y)ᶜ)ᶜ, (i.isClosedEmbedding.isClosedMap _ V.2.isClosed_compl).isOpen_compl⟩
  have hpre : i ⁻¹ᵁ U = V := by
    apply Opens.ext
    change i ⁻¹' (i '' (V : Set Y)ᶜ)ᶜ = (V : Set Y)
    rw [Set.preimage_compl, Set.preimage_image_eq _ i.isClosedEmbedding.injective, compl_compl]
  let W := i ⁻¹ᵁ U
  have hW : Dense (W : Set Y) := by
    change Dense ((i ⁻¹ᵁ U : Y.Opens) : Set Y)
    rw [hpre]
    exact hV
  obtain ⟨y, hy⟩ := hW.nonempty
  have hU : (U : Set X).Nonempty := ⟨i y, hy⟩
  have : Nonempty U := ⟨⟨i y, hy⟩⟩
  have : Nonempty W := ⟨⟨y, hy⟩⟩
  let j := i ∣_ U
  have hj : Set.range j = U.ι ⁻¹' (Set.range i ∩ (U : Set X)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (j z).1 ∈ Set.range i ∩ (U : Set X)
      exact ⟨⟨z.1, (morphismRestrict_base_coe i U z).symm⟩, (j z).2⟩
    · intro hx
      change x.1 ∈ Set.range i ∩ (U : Set X) at hx
      obtain ⟨z, hz⟩ := hx.1
      have hzU : z ∈ W := by
        change i z ∈ U
        rw [hz]
        exact x.2
      refine ⟨⟨z, hzU⟩, Subtype.ext ?_⟩
      exact (morphismRestrict_base_coe i U ⟨z, hzU⟩).trans hz
  have hs : Smooth (W.ι ≫ i ≫ p) := by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.symm, ← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro z _
    change z.1 ∈ V
    exact hpre ▸ z.2
  refine ⟨U, U.ι, ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
    W, j, ⟨inferInstance, inferInstance, U, U.2.dense hU, ?_, hW, ?_⟩, ?_⟩
  · exact (isPullback_morphismRestrict U.ι U).isIso_fst_of_mono
  · rw [← hj, j.isClosedEmbedding.isClosed_range.closure_eq]
  · rwa [← Category.assoc, morphismRestrict_ι, Category.assoc]
