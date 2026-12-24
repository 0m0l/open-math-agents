import OMAStatements.S_mo_433631
import Mathlib

-- The preorder is order-embeddability, which is reflexive, transitive and invariant under order
-- isomorphisms. Fin 1 embeds into Fin 2 but not back, by cardinality. Same construction as the
-- merged proof.

open OMA.S_mo_433631

theorem OMA.solution : type_of% @OMA.S_mo_433631.main :=
  ⟨{ le P Q := Nonempty (P.carrier ↪o Q.carrier), le_refl _ := ⟨.refl _⟩, le_trans _ _ _ := fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩ }, fun _ _ => .rfl,
   fun _ _ _ _ e f => ⟨fun ⟨g⟩ => ⟨(e.symm.toOrderEmbedding.trans g).trans f.toOrderEmbedding⟩, fun ⟨g⟩ => ⟨(e.toOrderEmbedding.trans g).trans f.symm.toOrderEmbedding⟩⟩,
   ⟨ULift (Fin 1), inferInstance⟩, ⟨ULift (Fin 2), inferInstance⟩,
   ⟨(ULift.orderIso.toOrderEmbedding.trans (Fin.castLEOrderEmb (by decide))).trans ULift.orderIso.symm.toOrderEmbedding⟩,
   fun ⟨e⟩ => by simpa using Fintype.card_le_of_injective _ e.injective⟩
