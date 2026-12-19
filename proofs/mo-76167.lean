import OMAStatements.S_mo_76167

theorem OMA.solution : type_of% @OMA.S_mo_76167.main := by
  intro X Y _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A hA f₁ f₂ hf₁ hf₂
    classical
    let g : X → Y := fun x => if hx : x ∈ A then f₁ ⟨x, hx⟩ else f₂ ⟨x, hx⟩
    have hg_meas : Measurable g := by
      intro s hs
      have hpre : g ⁻¹' s = (Subtype.val '' (f₁ ⁻¹' s)) ∪ (Subtype.val '' (f₂ ⁻¹' s)) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, g]
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      rw [hpre]
      have h1 : MeasurableSet (Subtype.val '' (f₁ ⁻¹' s) : Set X) := by
        rcases hf₁ hs with ⟨t, ht, hteq⟩
        have himg : (Subtype.val '' (f₁ ⁻¹' s) : Set X) = t ∩ A := by
          ext x
          simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
            Set.mem_inter_iff]
          constructor
          · rintro ⟨hx, hfx⟩
            have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' t := hteq.symm ▸ hfx
            exact ⟨this, hx⟩
          · rintro ⟨hxt, hx⟩
            refine ⟨hx, ?_⟩
            have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' t := hxt
            exact hteq ▸ this
        rw [himg]
        exact ht.inter hA
      have h2 : MeasurableSet (Subtype.val '' (f₂ ⁻¹' s) : Set X) := by
        rcases hf₂ hs with ⟨t, ht, hteq⟩
        have himg : (Subtype.val '' (f₂ ⁻¹' s) : Set X) = t ∩ Aᶜ := by
          ext x
          simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
            Set.mem_inter_iff]
          constructor
          · rintro ⟨hx, hfx⟩
            have : (⟨x, hx⟩ : (Aᶜ : Set X)) ∈ Subtype.val ⁻¹' t := hteq.symm ▸ hfx
            exact ⟨this, hx⟩
          · rintro ⟨hxt, hx⟩
            refine ⟨hx, ?_⟩
            have : (⟨x, hx⟩ : (Aᶜ : Set X)) ∈ Subtype.val ⁻¹' t := hxt
            exact hteq ▸ this
        rw [himg]
        exact ht.inter hA.compl
      exact h1.union h2
    refine ⟨g, ⟨hg_meas, ?_, ?_⟩, ?_⟩
    · intro ⟨x, hx⟩
      simp [g, hx]
    · intro ⟨x, hx⟩
      have hx' : x ∉ A := hx
      simp [g, hx']
    · intro g' ⟨_, hg'1, hg'2⟩
      funext x
      by_cases hx : x ∈ A
      · simp only [g, dif_pos hx]
        exact hg'1 ⟨x, hx⟩
      · simp only [g, dif_neg hx]
        exact hg'2 ⟨x, hx⟩
  · intro A hA y₀ f hf
    classical
    let g : X → Y := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else y₀
    have hg_meas : Measurable g := by
      intro s hs
      have hpre : g ⁻¹' s = (Subtype.val '' (f ⁻¹' s)) ∪ (if y₀ ∈ s then Aᶜ else ∅) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right, g]
        by_cases hx : x ∈ A
        · split_ifs <;> simp [hx]
        · split_ifs with hy <;> simp [hx, hy]
      rw [hpre]
      have h1 : MeasurableSet (Subtype.val '' (f ⁻¹' s) : Set X) := by
        rcases hf hs with ⟨t, ht, hteq⟩
        have himg : (Subtype.val '' (f ⁻¹' s) : Set X) = t ∩ A := by
          ext x
          simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right,
            Set.mem_inter_iff]
          constructor
          · rintro ⟨hx, hfx⟩
            have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' t := hteq.symm ▸ hfx
            exact ⟨this, hx⟩
          · rintro ⟨hxt, hx⟩
            refine ⟨hx, ?_⟩
            have : (⟨x, hx⟩ : A) ∈ Subtype.val ⁻¹' t := hxt
            exact hteq ▸ this
        rw [himg]
        exact ht.inter hA
      have h2 : MeasurableSet (if y₀ ∈ s then Aᶜ else ∅) := by
        split_ifs
        · exact hA.compl
        · exact MeasurableSet.empty
      exact h1.union h2
    refine ⟨g, hg_meas, ?_, ?_⟩
    · intro ⟨x, hx⟩
      simp [g, hx]
    · intro x hx
      simp [g, hx]
  · intro U hU
    refine ⟨disjointed U, MeasurableSet.disjointed hU, disjointed_subset U,
      disjoint_disjointed U, iUnion_disjointed⟩
