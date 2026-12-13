import OMAStatements.S_mo_467259
import Mathlib

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_467259.main := by
  intro G _ _
  classical
  have h1 : Nat.card (MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G)) ≤ Nat.card (Subgroup G) :=
    Nat.card_le_card_of_surjective _ Quotient.mk''_surjective
  have h2 : Nat.card (Subgroup G) ≤ Nat.card (Finset {g : G // g ≠ 1}) := by
    apply Nat.card_le_card_of_injective (fun H : Subgroup G => Finset.univ.filter (fun g => g.1 ∈ H))
    intro H K hHK
    ext g
    by_cases hg : g = 1
    · subst hg; simp [one_mem]
    · have := congrArg (fun s => (⟨g, hg⟩ : {g : G // g ≠ 1}) ∈ s) hHK
      simpa using this
  have h3 : Nat.card (Finset {g : G // g ≠ 1}) = 2 ^ (Fintype.card G - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega
