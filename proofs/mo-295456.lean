import OMAStatements.S_mo_295456

theorem OMA.solution : type_of% @OMA.S_mo_295456.main := by
  intro X _ I F hI hF hloc
  -- Show F ∩ I = U ∩ I for an open set U
  have hU : ∃ U : Set X, IsOpen U ∧ F ∩ I = U ∩ I := by
    refine ⟨⋃ (t₀ : X) (ht₀ : t₀ ∈ F ∩ I),
        Metric.ball t₀ (Classical.choose (hloc t₀ ht₀.2)), ?_, ?_⟩
    · exact isOpen_iUnion (fun t₀ => isOpen_iUnion (fun ht₀ => Metric.isOpen_ball))
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_ball]
      constructor
      · rintro ⟨hxF, hxI⟩
        refine ⟨⟨x, ⟨hxF, hxI⟩, ?_⟩, hxI⟩
        rw [dist_self]
        exact (Classical.choose_spec (hloc x hxI)).1
      · rintro ⟨⟨t₀, ⟨ht₀F, ht₀I⟩, hdist⟩, hxI⟩
        refine ⟨?_, hxI⟩
        by_contra hxnotF
        exact (Classical.choose_spec (hloc t₀ ht₀I)).2 x hxI hdist hxnotF ht₀F
  rcases hU with ⟨V, hVopen, hVeq⟩
  have hdichot : F ∩ I = ∅ ∨ I ⊆ F := by
    by_cases hne : (F ∩ I).Nonempty
    · right
      -- Cover I by open sets V and Fᶜ
      have hcov : I ⊆ V ∪ Fᶜ := by
        intro x hxI
        by_cases hxF : x ∈ F
        · left
          have hxFI : x ∈ F ∩ I := ⟨hxF, hxI⟩
          rw [hVeq] at hxFI
          exact hxFI.1
        · right; exact hxF
      have hdisj : I ∩ (V ∩ Fᶜ) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxI hxV hxnotF
        have hxVI : x ∈ V ∩ I := ⟨hxV, hxI⟩
        rw [← hVeq] at hxVI
        exact hxnotF hxVI.1
      have h1 : (I ∩ V).Nonempty := by
        rcases hne with ⟨x, hxF, hxI⟩
        have hxVI : x ∈ V ∩ I := hVeq ▸ ⟨hxF, hxI⟩
        exact ⟨x, hxI, hxVI.1⟩
      have h2 : ¬ (I ∩ Fᶜ).Nonempty := by
        intro hne2
        rcases hI V Fᶜ hVopen hF.isOpen_compl hcov h1 hne2 with ⟨x, hxI, hxV, hxnotF⟩
        have hxmem : x ∈ I ∩ (V ∩ Fᶜ) := ⟨hxI, hxV, hxnotF⟩
        rw [hdisj] at hxmem
        exact hxmem
      intro x hxI
      by_contra hxnotF
      exact h2 ⟨x, hxI, hxnotF⟩
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  refine ⟨⟨V, hVopen, hVeq⟩, hdichot, ?_, ?_⟩
  · rintro ⟨s, hsI, hsnotF⟩
    rcases hdichot with hemp | hsub
    · exact Set.disjoint_iff_inter_eq_empty.mpr hemp
    · exact absurd (hsub hsI) hsnotF
  · rintro ⟨t₀, ht₀I, ht₀F⟩
    rcases hdichot with hemp | hsub
    · exfalso
      have : t₀ ∈ F ∩ I := ⟨ht₀F, ht₀I⟩
      rw [hemp] at this
      exact this
    · exact hsub
