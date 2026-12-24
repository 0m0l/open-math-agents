import OMAStatements.S_mo_368178
import Mathlib

def OMA.g368178 : SimpleGraph (Fin 3) where
  Adj a b := (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)
  symm := ⟨fun a b h => by tauto⟩
  loopless := ⟨fun a h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

open OMA.S_mo_368178 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178.main) := by
  intro h
  letI : DecidableRel OMA.g368178.Adj := fun a b =>
    inferInstanceAs (Decidable ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0)))
  have hg : greedy OMA.g368178 (Equiv.swap 0 1) := by
    unfold greedy remainingDegree
    decide +kernel
  have hm : majorizes (fun i => remainingDegree OMA.g368178 (Equiv.refl _) i i)
      (fun i => remainingDegree OMA.g368178 (Equiv.swap 0 1) i i) := by
    unfold majorizes remainingDegree
    decide +kernel
  have h2 := h 3 OMA.g368178 (Equiv.swap 0 1) hg (Equiv.refl _) hm
  revert h2
  unfold majorizes remainingDegree
  decide +kernel
