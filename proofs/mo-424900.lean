import OMAStatements.S_mo_424900
import Mathlib

namespace OMA.MO424900

open OMA.S_mo_424900

open OMA.S_mo_424900

theorem main' : 
    ∀ (α β : Type) (r : α → β → Prop),
    (∀ (A : Set α) (B : Set β), B ⊆ perpR r A ↔ A ⊆ perpL r B) ∧
      (∀ A : Set α, A ⊆ perpL r (perpR r A)) ∧
        (∀ B : Set β, B ⊆ perpR r (perpL r B)) ∧
          (∀ A A' : Set α, A ⊆ A' → perpR r A' ⊆ perpR r A) ∧
            (∀ A : Set α, perpR r (perpL r (perpR r A)) = perpR r A)
    := by
  intro α β r
  refine ⟨fun _ _ => ⟨fun h a ha _ hb => h hb a ha, fun h b hb _ ha => h ha b hb⟩,
    fun _ a ha _ hb => hb a ha, fun _ b hb _ ha => ha b hb,
    fun _ _ h _ hb a ha => hb a (h ha), fun _ => ?_⟩
  exact Set.Subset.antisymm (fun _ hb a ha => hb a (fun _ hb' => hb' a ha))
    (fun b hb _ ha => ha b hb)

end OMA.MO424900

theorem OMA.solution : type_of% @OMA.S_mo_424900.main := by
  exact OMA.MO424900.main'
