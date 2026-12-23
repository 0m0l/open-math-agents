import OMAStatements.S_mo_446988
import Mathlib
-- Credit: @pankajarm

theorem OMA.homeo_image_cc_446988 {X : Type} [TopologicalSpace X] (h : X ≃ₜ X) (x : X) :
    h '' connectedComponent x = connectedComponent (h x) := by
  rw [← connectedComponentIn_univ, ← connectedComponentIn_univ, h.image_connectedComponentIn (Set.mem_univ x),
    Set.image_univ_of_surjective h.surjective]

theorem OMA.trans_image_cc_446988 {G : Type} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] (P x : G) :
    (fun y => P + y) '' connectedComponent x = connectedComponent (P + x) :=
  OMA.homeo_image_cc_446988 (Homeomorph.addLeft P) x

theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  intro G _ _ _ P
  have h0 : ∀ x : G, (fun y => P + y) '' connectedComponent x = connectedComponent (P + x) :=
    fun x => OMA.trans_image_cc_446988 P x
  have key : (connectedComponent P = connectedComponent (0 : G)) ↔ P ∈ connectedComponent (0 : G) := by
    constructor
    · intro h; rw [← h]; exact mem_connectedComponent
    · intro h; exact (connectedComponent_eq h).symm
  refine ⟨by simpa using h0 0, ?_, ?_⟩
  · rw [h0 0, add_zero]; exact key
  · constructor
    · intro h; have := h 0; rw [h0 0, add_zero] at this; exact key.mp this
    · intro hP x
      rw [h0 x]
      have hmem : P + x ∈ connectedComponent x := by
        have e := OMA.homeo_image_cc_446988 (Homeomorph.addRight x) (0 : G)
        have : P + x ∈ (Homeomorph.addRight x) '' connectedComponent (0 : G) := ⟨P, hP, rfl⟩
        rw [e] at this; simpa using this
      exact (connectedComponent_eq hmem).symm
