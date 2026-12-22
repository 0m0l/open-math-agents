import OMAStatements.S_mo_302412
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_302412.main := by
  intro G _ _ _ _ _ _ H K _ _ _ _
  have hf (g : G) : (g : G ⧸ H) ∈ {x : G ⧸ H | ∀ k ∈ K, k • x = x} ↔ ∀ k ∈ K, g⁻¹ * k * g ∈ H := by
    refine forall₂_congr fun k _ => ?_
    rw [eq_comm]
    exact QuotientGroup.eq.trans (by simp [mul_assoc])
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨U, ho, hn, h⟩ => (hn.image _).mono (interior_maximal (by rintro _ ⟨g, hg, rfl⟩; exact (hf g).2 (h g hg)) (QuotientGroup.isOpenMap_coe U ho))⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨_, isOpen_interior.preimage QuotientGroup.continuous_mk, ⟨g, hx⟩, fun t ht => (hf t).1 (interior_subset ht)⟩
