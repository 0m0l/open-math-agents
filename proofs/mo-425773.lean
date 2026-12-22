import OMAStatements.S_mo_425773

open Set

theorem OMA.solution : type_of% @OMA.S_mo_425773.main := by
  intro X _ n p f U dimension openU hp lipschitz openF complement
  obtain ⟨K, lipschitz⟩ := lipschitz
  obtain ⟨h, uniqueMax, regularOffMax⟩ := complement
  have allMax : ∀ x ∈ U, OMA.S_mo_425773.IsFiberMaximum U f h x := by
    intro x hx
    by_contra notMax
    obtain ⟨V, L, hxV, lip, openImage⟩ := regularOffMax x hx notMax
    let augmented : X → Fin (n + 1) → ℝ := fun z => Fin.snoc (α := fun _ => ℝ) (f z) (h z)
    have interiorNonempty : (interior (augmented '' V)).Nonempty := by
      rw [openImage.interior_eq]
      exact ⟨augmented x, mem_image_of_mem augmented hxV⟩
    have tooLarge : dimH (augmented '' V) = (↑(n + 1) : ENNReal) := by
      rw [Real.dimH_of_nonempty_interior interiorNonempty, Module.finrank_fin_fun]
    have impossible : (↑(n + 1) : ENNReal) ≤ (↑n : ENNReal) := by
      rw [← tooLarge]
      exact lip.dimH_image_le.trans ((dimH_mono (subset_univ V)).trans dimension)
    exact (Nat.not_succ_le_self n) (by exact_mod_cast impossible)
  refine ⟨U, openU, hp, Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ openF⟩
  · exact continuousOn_iff_continuous_domRestrict.mp lipschitz.continuousOn
  · intro x y eq
    exact Subtype.ext (uniqueMax x.val x.property y.val y.property eq
      (allMax x.val x.property) (allMax y.val y.property))
