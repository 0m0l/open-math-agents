import OMAStatements.S_mo_454078

open OMA.S_mo_454078

theorem OMA.solution : type_of% @OMA.S_mo_454078.main := by
  intro G H _ _ ι _ S0 hS v hsurj hninj hconv C
  classical
  have key : ∀ T : ι → H, ∃ g : G, ∀ (m : ℕ) (α : H ≃* H),
      (fun i => α (v m (S0 i))) = T → g ≠ 1 ∧ v m g = 1 := by
    intro T
    by_cases h : ∃ m, ∃ α : H ≃* H, (fun i => α (v m (S0 i))) = T
    · obtain ⟨m, α, hm⟩ := h
      have hex : ∃ g, g ≠ 1 ∧ v m g = 1 := by
        by_contra hc
        push Not at hc
        apply hninj m
        rw [injective_iff_map_eq_one]
        intro a ha
        by_contra hne
        exact hc a hne ha
      obtain ⟨g, hg1, hg⟩ := hex
      refine ⟨g, fun m' α' hm' => ⟨hg1, ?_⟩⟩
      have heq : (α'.toMonoidHom.comp (v m')) = α.toMonoidHom.comp (v m) := by
        apply MonoidHom.eq_of_eqOn_dense hS
        rintro _ ⟨i, rfl⟩
        have := congrFun (hm'.trans hm.symm) i
        simpa using this
      have h2 := DFunLike.congr_fun heq g
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, hg,
        map_one] at h2
      exact (MulEquiv.map_eq_one_iff α').mp h2
    · exact ⟨1, fun m α hm => absurd ⟨m, α, hm⟩ h⟩
  obtain ⟨N, hN⟩ := hconv (insert 1 (C.image fun T => (key T).choose))
  refine ⟨N, fun α T hT heq => ?_⟩
  obtain ⟨h1, h2⟩ := (key T).choose_spec N α heq
  apply h1
  have hinj := hN N le_rfl
  apply hinj
  · simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe]
    exact Or.inr ⟨T, hT, rfl⟩
  · simp
  · rw [h2, map_one]
