import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Move the degree sum inside the deleted part to the left of the deletion cut. -/

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have countDeleted :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U : Set V) (W : Finset V), ↑W ⊆ U →
        let E := fun A : Set V => (G.induce A).edgeSet.ncard
        E (U \ ↑W) + ∑ w ∈ W, (G.neighborSet w ∩ U).ncard = E U + E ↑W := by
    intro V _ G
    classical
    let E (U : Set V) := (G.induce U).edgeSet.ncard
    have deleteOne (U : Set V) (w : V) (hw : w ∈ U) :
        E (U \ {w}) + (G.neighborSet w ∩ U).ncard = E U := by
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
      change (G.induce (U \ {w})).edgeSet.ncard + (G.neighborSet w ∩ U).ncard =
        (G.induce U).edgeSet.ncard
      rw [← Set.ncard_congr' iso.mapEdgeSet, hN]
      rw [← (J.induce C).coe_edgeFinset, ← J.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
      change (J.induce ({v} : Set U)ᶜ).edgeFinset.card + J.degree v = J.edgeFinset.card
      rw [J.card_edgeFinset_induce_compl_singleton, J.card_edgeFinset_deleteIncidenceSet]
      exact Nat.sub_add_cancel (J.degree_le_card_edgeFinset v)
    intro U W hW
    change E (U \ ↑W) + ∑ w ∈ W, (G.neighborSet w ∩ U).ncard = E U + E ↑W
    induction W using Finset.induction_on with
    | empty =>
        have hEmpty : E ∅ = 0 := by
          have : IsEmpty (∅ : Set V) := ⟨fun x => x.2⟩
          change (G.induce (∅ : Set V)).edgeSet.ncard = 0
          rw [Set.eq_empty_of_isEmpty (G.induce (∅ : Set V)).edgeSet, Set.ncard_empty]
        simp [hEmpty]
    | insert a W ha ih =>
        have hWU : (↑W : Set V) ⊆ U := fun _ hw => hW (Finset.mem_insert_of_mem hw)
        have haU : a ∈ U := hW (Finset.mem_insert_self a W)
        have haNot : a ∉ (↑W : Set V) := ha
        have hLeft := deleteOne (U \ ↑W) a ⟨haU, haNot⟩
        have hRight := deleteOne (↑(insert a W)) a (Finset.mem_insert_self a W)
        have hRemoved : (U \ (↑W : Set V)) \ {a} = U \ ↑(insert a W) := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff]
          tauto
        have hRemain : (↑(insert a W) : Set V) \ {a} = ↑W := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff]
          exact ⟨fun ⟨h, hne⟩ => h.resolve_left hne,
            fun hz => ⟨Or.inr hz, fun h => haNot (h ▸ hz)⟩⟩
        have hNoLoop : a ∉ G.neighborSet a := G.irrefl
        have hInter : G.neighborSet a ∩ (↑(insert a W) : Set V) = G.neighborSet a ∩ ↑W := by
          ext z
          simp only [Set.mem_inter_iff, Finset.coe_insert, Set.mem_insert_iff]
          exact ⟨fun ⟨hz, h⟩ => ⟨hz, h.resolve_left (fun hza => hNoLoop (hza ▸ hz))⟩,
            fun ⟨hz, h⟩ => ⟨hz, Or.inr h⟩⟩
        have hPartition : (G.neighborSet a ∩ (U \ (↑W : Set V))) ∪ (G.neighborSet a ∩ ↑W) =
            G.neighborSet a ∩ U := by
          ext z
          simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
          exact ⟨fun h => h.elim (fun ⟨hN, hU, _⟩ => ⟨hN, hU⟩)
            (fun ⟨hN, hM⟩ => ⟨hN, hWU hM⟩),
            fun ⟨hN, hU⟩ => by
              by_cases hw : z ∈ (↑W : Set V)
              · exact Or.inr ⟨hN, hw⟩
              · exact Or.inl ⟨hN, hU, hw⟩⟩
        have hDis : Disjoint (G.neighborSet a ∩ (U \ (↑W : Set V))) (G.neighborSet a ∩ ↑W) :=
          Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.2 h₂.2
        have hCount := Set.ncard_union_eq hDis
        rw [hPartition] at hCount
        rw [hRemoved] at hLeft
        rw [hRemain, hInter] at hRight
        rw [Finset.sum_insert ha]
        have hOld := ih hWU
        omega
  intro V _ G S R W x y t hW
  dsimp only
  intro hml hbound
  have hcount := countDeleted V G R W hW
  let l := x+y
  change (R \ (↑W : Set V)).ncard ≤ l at hml
  change _ + (∑ w ∈ W, (G.neighborSet w ∩ R).ncard) = _ + _ at hcount
  let m := (R \ (↑W : Set V)).ncard
  change m ≤ l at hml
  let E (U : Set V) := (G.induce U).edgeSet.ncard
  let z := ∑ w ∈ W, (G.neighborSet w ∩ R).ncard
  let a := m*(E S+∑ w ∈ W, (G.neighborSet w).ncard)
  let e := G.edgeSet.ncard
  let j := E ↑W
  let q := E R
  let Q := E (R \ ↑W)
  change Q+z = q+j at hcount
  change t*m^2*l+x*y*a ≤ x*y*(m*(e+j)+(l-m)*Q) ∧
    4*t*m^2+l*a ≤ l*(m*(e+j)+(l-m)*Q) at hbound
  change t*m^2*l+x*y*(a+(l-m)*z) ≤ x*y*(m*e+(l-m)*q+l*j) ∧
    4*t*m^2+l*(a+(l-m)*z) ≤ l*(m*e+(l-m)*q+l*j)
  obtain ⟨h₁, h₂⟩ := hbound
  zify [hml] at hcount h₁ h₂ ⊢
  constructor
  · have h := congrArg (fun w : ℤ => (x : ℤ)*y*((l : ℤ)-m)*w) hcount
    nlinarith only [h₁, h]
  · have h := congrArg (fun w : ℤ => (l : ℤ)*((l : ℤ)-m)*w) hcount
    nlinarith only [h₂, h]
