import OMAStatements.S_mo_302055

open OMA.S_mo_302055

theorem OMA.solution : type_of% @OMA.S_mo_302055.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h2 : IsCompact (Prod.fst '' (Set.univ : Set (ℕ × Circle))) := h.image continuous_fst
    have h3 : Prod.fst '' (Set.univ : Set (ℕ × Circle)) = (Set.univ : Set ℕ) := by
      ext n
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨(n, 1), rfl⟩
    rw [h3] at h2
    exact (isCompact_univ_iff.mp h2 : CompactSpace ℕ) |> fun hc =>
      not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℕ) hc
  · let g : C(ℕ, ℂ) := ⟨fun n => if n = 0 then 1 else 0, continuous_of_discreteTopology⟩
    let p : C(ℕ × Circle, ℂ) := g.comp ⟨Prod.fst, continuous_fst⟩
    have hp : ∀ x : ℕ × Circle, p x = if x.1 = 0 then 1 else 0 := fun x => rfl
    refine ⟨p, ?_, ?_, ?_, ?_⟩
    · refine HasCompactSupport.intro
        (K := ({0} : Set ℕ) ×ˢ (Set.univ : Set Circle))
        (isCompact_singleton.prod isCompact_univ) ?_
      intro x hx
      rw [hp]
      have : x.1 ≠ 0 := by
        intro h0
        apply hx
        exact ⟨h0, Set.mem_univ _⟩
      simp [this]
    · intro h0
      have h1 : p (0, 1) = (0 : C(ℕ × Circle, ℂ)) (0, 1) := by rw [h0]
      rw [hp] at h1
      simp at h1
    · ext x
      rw [ContinuousMap.mul_apply, hp]
      split_ifs <;> simp
    · ext x
      rw [ContinuousMap.star_apply, hp]
      split_ifs <;> simp
