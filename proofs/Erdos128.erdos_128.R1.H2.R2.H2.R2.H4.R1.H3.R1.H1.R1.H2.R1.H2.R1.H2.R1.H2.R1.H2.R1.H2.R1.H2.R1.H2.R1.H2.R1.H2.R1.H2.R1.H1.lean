import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Removing a vertex deletes exactly its incident edges in the induced graph. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ G U w hw
  classical
  let J := G.induce U
  let v : U := ⟨w, hw⟩
  let C : Set U := ({v} : Set U)ᶜ
  let iso : J.induce C ≃g G.induce (U \ {w}) :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, x.1.2, fun hx => x.2 (Subtype.ext hx)⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun hx => x.2.2 (congrArg Subtype.val hx)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  have hImage : Subtype.val '' J.neighborSet v = G.neighborSet w ∩ U := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
    · rintro ⟨hz, hU⟩
      exact ⟨⟨z, hU⟩, hz, rfl⟩
  have hN : (G.neighborSet w ∩ U).ncard = J.degree v := by
    rw [← hImage, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (congrArg Set.ncard (J.coe_neighborFinset v)).symm.trans (Set.ncard_coe_finset _)
  rw [← Set.ncard_congr' iso.mapEdgeSet, hN]
  rw [← (J.induce C).coe_edgeFinset, ← J.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  change (J.induce ({v} : Set U)ᶜ).edgeFinset.card + J.degree v = J.edgeFinset.card
  rw [J.card_edgeFinset_induce_compl_singleton, J.card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel (J.degree_le_card_edgeFinset v)
