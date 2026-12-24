import Mathlib

namespace OMA.S_mo_257478

def IsSplitTorus {F : Type} [Field F] {n : ℕ}
    (T : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)) : Prop :=
  (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) ∧
  (∀ a ∈ T, ∃ P : Matrix.GeneralLinearGroup (Fin n) F, ∃ d : Fin n → F,
    ((P * a * P⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal d)

theorem main :
    ∀ {F : Type} [Field F] {n : ℕ}
      (G S : Subgroup (Matrix.GeneralLinearGroup (Fin n) F)),
      S ≤ G → IsSplitTorus S →
      ∃ T : Subgroup (Matrix.GeneralLinearGroup (Fin n) F),
        S ≤ T ∧ T ≤ G ∧ IsSplitTorus T ∧
        ∀ T' : Subgroup (Matrix.GeneralLinearGroup (Fin n) F),
          T' ≤ G → IsSplitTorus T' → T ≤ T' → T' = T := by
  sorry

end OMA.S_mo_257478
