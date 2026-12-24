import Mathlib

/-!
# Natural morphisms between stable unitary, orthogonal, and (compact) symplectic groups

Source: https://mathoverflow.net/questions/463449
Credit: @yhay81

The question asks whether the induced maps `U(∞) → Sp(∞)` and `U(∞) → O(∞)`
are compatible with Bott periodicity, starting from the classical finite-
dimensional subgroup inclusions
`U(N) ↪ Sp(N) := U(2N) ∩ Sp(2N, ℂ)` and `U(N) ↪ O(2N)`.

This statement formalizes the existence of those two injective group
homomorphisms for every `N : ℕ`:
1. `f₁ : Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ`
   which is injective and lands in `Matrix.symplecticGroup (Fin N) ℂ`
   (explicitly `A ↦ diag(A, Ā)`), and
2. `f₂ : Matrix.unitaryGroup (Fin N) ℂ →* Matrix.orthogonalGroup (Fin N ⊕ Fin N) ℝ`
   which is injective (explicitly `A = X + i Y ↦ [[X, -Y], [Y, X]]`).

Not stated here: the colimit maps `U(∞) → Sp(∞)`, `U(∞) → O(∞)`, Bott
periodicity equivalences, or the homotopy question on `π_5`.
-/

namespace OMA.S_mo_463449

theorem main :
    ∀ (N : ℕ),
      (∃ f₁ : Matrix.unitaryGroup (Fin N) ℂ →* Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ,
        Function.Injective f₁ ∧
        ∀ A, (f₁ A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) ∈
          Matrix.symplecticGroup (Fin N) ℂ) ∧
      (∃ f₂ : Matrix.unitaryGroup (Fin N) ℂ →* Matrix.orthogonalGroup (Fin N ⊕ Fin N) ℝ,
        Function.Injective f₂) := by
  sorry

end OMA.S_mo_463449
