import OMAStatements.S_mo_423697
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423697.main := by
  intro G D _ _ _ s
  classical
  have key : ∀ p : G × G, p.1 ≠ p.2 → ∃ d : D, p.1 • d ≠ p.2 • d := by
    intro p hp
    by_contra h
    push Not at h
    exact hp (FaithfulSMul.eq_of_smul_eq_smul h)
  let u := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  refine ⟨u.attach.image (fun p => Classical.choose (key p.1 (Finset.mem_filter.mp (show p.1 ∈ (s ×ˢ s).filter (fun p => p.1 ≠ p.2) from p.2)).2)), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_attach, sq, ← Finset.card_product]
    exact Finset.card_filter_le _ _
  · intro g hg h hh H
    by_contra hne
    have hm : (g, h) ∈ u := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hg, hh⟩, hne⟩
    exact Classical.choose_spec (key (g, h) hne)
      (H _ (Finset.mem_image.mpr ⟨⟨(g, h), hm⟩, Finset.mem_attach _ _, rfl⟩))
