import OMAStatements.S_mo_97362

open OMA.S_mo_97362

theorem OMA.solution : type_of% @OMA.S_mo_97362.main := by
  constructor
  · classical
    intro V W _ _ _ _ g hg
    have hs (v : V) : cover V (Finsupp.single v 1) = v := by
      simp [cover, Finsupp.linearCombination_single]
    let h : V →ₗ[F] W :=
      { toFun := fun v => g (Finsupp.single v 1)
        map_add' := by
          intro x y
          rw [← map_add]
          apply hg
          rw [hs, map_add, hs, hs]
        map_smul' := by
          intro a x
          change g (Finsupp.single (a • x) 1) = a • g (Finsupp.single x 1)
          rw [← map_smul]
          apply hg
          rw [hs, map_smul, hs] }
    have hh : h.comp (cover V) = g := by
      apply LinearMap.ext
      intro x
      change g (Finsupp.single (cover V x) 1) = g x
      exact hg _ _ (hs _)
    refine ⟨h, hh, ?_⟩
    intro k hk
    ext v
    have hv := LinearMap.congr_fun hk (Finsupp.single v 1)
    simpa [h, hs] using hv
  · let q : F × F → F := fun v => if v = 0 then 0 else 1
    refine ⟨q, ?_, ?_⟩
    · intro a v
      have ha : a = 0 ∨ a = 1 := by
        fin_cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases ha with rfl | rfl <;> simp [q]
    · rintro ⟨h, hh⟩
      have h1 : h (1, 0) = 1 := by rw [hh]; decide
      have h2 : h (0, 1) = 1 := by rw [hh]; decide
      have h3 : h ((1, 0) + (0, 1)) = 1 := by rw [hh]; decide
      rw [map_add, h1, h2] at h3
      exact (by decide : (1 : F) + 1 ≠ 1) h3
