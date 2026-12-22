import OMAStatements.S_mo_320472

open OMA.S_mo_320472

abbrev Y : Type := CofiniteTopology ℝ

/-- The countable-or-cocountable sigma-algebra. -/
abbrev ccAlg : MeasurableSpace Y where
  MeasurableSet' s := s.Countable ∨ sᶜ.Countable
  measurableSet_empty := Or.inl Set.countable_empty
  measurableSet_compl s h := by
    rcases h with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  measurableSet_iUnion f h := by
    by_cases hall : ∀ i, (f i).Countable
    · exact Or.inl (Set.countable_iUnion hall)
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hc : (f i)ᶜ.Countable := (h i).resolve_left hi
      right
      exact hc.mono (by
        intro x hx
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx ⊢
        exact hx i)

lemma borel_cof_le : borel Y ≤ ccAlg := by
  apply MeasurableSpace.generateFrom_le
  intro U hU
  rcases CofiniteTopology.isOpen_iff'.mp hU with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (h.countable)

instance : Uncountable Y := (Equiv.uncountable_iff CofiniteTopology.of).mp inferInstance

theorem OMA.solution : type_of% @OMA.S_mo_320472.main := by
  refine ⟨Y, inferInstance, inferInstance, ?_, ?_⟩
  · obtain ⟨𝔅, hc, hb⟩ := TopologicalSpace.exists_countable_basis ℝ
    refine ⟨(fun B => (CofiniteTopology.of.symm ⁻¹' B : Set Y)) '' 𝔅, hc.image _, ?_⟩
    intro U hU x hx
    have hFin : Uᶜ.Finite := by
      rcases CofiniteTopology.isOpen_iff'.mp hU with h | h
      · exact absurd hx (by simp [h])
      · exact h
    have hFin' : ((CofiniteTopology.of : ℝ → Y) ⁻¹' Uᶜ).Finite :=
      hFin.preimage CofiniteTopology.of.injective.injOn
    have hopen : IsOpen ((CofiniteTopology.of : ℝ → Y) ⁻¹' Uᶜ)ᶜ := by
      rw [isOpen_compl_iff]; exact hFin'.isClosed
    obtain ⟨B, hB, hxB, hBU⟩ := hb.2.exists_subset_of_mem_open
      (a := CofiniteTopology.of.symm x) (by simpa using hx) hopen
    refine ⟨_, ⟨B, hB, rfl⟩, hxB, ?_⟩
    intro z hz
    have h1 := hBU hz
    simpa using h1
  · rintro ⟨𝒩, hc, hbor, hnet⟩
    have hcc : ∀ N ∈ 𝒩, N.Countable ∨ Nᶜ.Countable := fun N hN => borel_cof_le N (hbor N hN)
    set C : Set Y := ⋃ N ∈ {N ∈ 𝒩 | N.Countable}, N with hCdef
    set D : Set Y := ⋃ N ∈ {N ∈ 𝒩 | Nᶜ.Countable}, Nᶜ with hDdef
    have hCc : C.Countable := (hc.mono (fun N hN => hN.1)).biUnion_iff.mpr (fun N hN => hN.2)
    have hDc : D.Countable := (hc.mono (fun N hN => hN.1)).biUnion_iff.mpr (fun N hN => hN.2)
    have hE : (C ∪ D).Countable := hCc.union hDc
    have hfree : ∀ S : Set Y, S.Countable → ∃ x, x ∉ S := by
      intro S hS
      by_contra hcon
      push Not at hcon
      exact Set.not_countable_univ (hS.mono (fun x _ => hcon x))
    obtain ⟨x, hx⟩ := hfree _ hE
    obtain ⟨y, hy⟩ := hfree _ (hE.insert x)
    have hyx : y ≠ x := fun h => hy (by simp [h])
    have hyE : y ∉ C ∪ D := fun h => hy (Set.mem_insert_of_mem _ h)
    have hU : IsOpen ({y}ᶜ : Set Y) := by
      rw [isOpen_compl_iff]; exact isClosed_singleton
    obtain ⟨N, hN, hxN, hNU⟩ := hnet _ hU x (by simpa using hyx.symm)
    rcases hcc N hN with h | h
    · exact hx (Or.inl (Set.mem_biUnion ⟨hN, h⟩ hxN))
    · have hyN : y ∈ Nᶜ := fun hyN' => hNU hyN' rfl
      exact hyE (Or.inr (Set.mem_biUnion ⟨hN, h⟩ hyN))
