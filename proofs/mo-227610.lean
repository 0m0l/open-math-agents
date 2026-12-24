import OMAStatements.S_mo_227610
import Mathlib

/-!
Compose and invert coordinate permutations. Reindex satisfying assignments by precomposition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  intro n
  constructor
  · constructor
    · intro f
      exact ⟨Equiv.refl _, fun _ => rfl⟩
    · rintro f g ⟨π, h⟩
      refine ⟨π.symm, fun x => ?_⟩
      rw [h, Function.comp_assoc, π.symm_comp_self, Function.comp_id]
    · rintro f g k ⟨π, h⟩ ⟨ρ, l⟩
      exact ⟨ρ.trans π, fun x => (h x).trans (l _)⟩
  · rintro f g ⟨π, h⟩
    apply Finset.card_bij' (fun x _ => x ∘ π) (fun x _ => x ∘ π.symm)
    · simp [h]
    · simp [h, Function.comp_assoc]
    · simp [Function.comp_assoc]
    · simp [Function.comp_assoc]
