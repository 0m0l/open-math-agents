import OMAStatements.S_mo_413049
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g hG hD hcpt hsub hf hg hfr
  set φ := OMA.S_mo_413049.modulusGap f g with hφ
  have hcont : ContinuousOn φ (closure D) :=
    ((hf.continuousOn.norm).sub (hg.continuousOn.norm)).mono hsub
  have hpos : ∀ w ∈ frontier D, 0 < φ w := fun w hw => sub_pos.mpr (hfr w hw)
  set m := sInf (φ '' frontier D) with hm
  have hfrc : IsCompact (frontier D) :=
    hcpt.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hm0 : ∀ z ∈ frontier D, m / 2 < φ z := by
    intro z hz
    obtain ⟨w, hw, hmin⟩ := hfrc.exists_isMinOn (⟨z, hz⟩ : (frontier D).Nonempty) (hcont.mono frontier_subset_closure)
    have hmw : m = φ w := by
      apply le_antisymm
      · exact csInf_le (hfrc.image_of_continuousOn
          (hcont.mono frontier_subset_closure)).bddBelow ⟨w, hw, rfl⟩
      · apply le_csInf (⟨φ z, z, hz, rfl⟩ : (φ '' frontier D).Nonempty)
        rintro _ ⟨y, hy, rfl⟩; exact hmin hy
    have h1 := hpos w hw
    have h2 : φ w ≤ φ z := hmin hz
    linarith
  have hmnn : 0 ≤ m := by
    apply Real.sInf_nonneg
    rintro _ ⟨w, hw, rfl⟩; exact (hpos w hw).le
  refine ⟨?_, ?_, ?_⟩
  · apply hcpt.of_isClosed_subset _ (fun z hz => hz.1)
    show IsClosed (closure D ∩ φ ⁻¹' Set.Iic (m / 2))
    exact hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  · rintro z ⟨hz1, hz2⟩
    by_contra hzD
    have hfz : z ∈ frontier D := ⟨hz1, by rwa [hD.interior_eq]⟩
    have := hm0 z hfz
    linarith
  · intro z hz hfg
    refine ⟨subset_closure hz, ?_⟩
    have h0 : φ z = 0 := by
      show ‖f z‖ - ‖g z‖ = 0
      rw [eq_neg_of_add_eq_zero_left hfg, norm_neg, sub_self]
    show φ z ≤ m / 2
    rw [h0]; linarith
