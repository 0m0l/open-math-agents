import Mathlib

/-!
# The hypersurface spin connection is compatible with the `Spin(3,1)`-invariant product

Source: https://mathoverflow.net/questions/229645 (Parallel Transport on Hypersurface Spinor
Bundle), the answer (by the asker). Parker and Taubes write that the connection `∇̄` of the
spacelike hypersurface `M` is compatible with `⟨ , ⟩` but not with `( , )`; the answer argues
that this is false: `∇̄` is compatible with `( , )` too. By the spinorial Gauss equation
`∇_X φ = ∇̄_X φ - (1/2) h(X) · e₀ · φ`, with `∇` compatible with `( , )`, compatibility of
`∇̄` reduces to `(h(X) · e₀ · φ, ψ) + (φ, h(X) · e₀ · ψ) = 0`, which follows because Clifford
multiplication is Hermitian for `( , )` and the orthogonal vectors `h(X)` and `e₀` anticommute.

This file states that argument pointwise, as linear algebra. Conventions: `S` is a complex
vector space (the spinors at a point) with a sesquilinear form `B : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ`
(the product `( , )`); `H` and `E` are `ℂ`-linear maps of `S` (Clifford multiplication by
`h(X)` and by `e₀`) that anticommute, `H ∘ E = -(E ∘ H)`, and are both Hermitian for `B`, or
both skew-Hermitian (`B (H φ) ψ = ± B φ (H ψ)`, and the same for `E`). The statement:

1. `A = H ∘ E` is skew for `B`: `B (A φ) ψ + B φ (A ψ) = 0`;
2. consequently, for maps `D, D̄ : S → S` (the values of `∇_X` and `∇̄_X` on the spinor
   fields) with `D φ = D̄ φ - (1/2) • A φ`, and `d φ ψ` (the derivative `X (φ, ψ)`), if `D` is
   compatible with `B` (`d φ ψ = B (D φ) ψ + B φ (D ψ)` for all `φ`, `ψ`), so is `D̄`.

Credit: @yhay81

Not stated here: the Clifford algebra of `ℝ^{3,1}`, the construction of the spinor bundle and
the spinorial Gauss formula itself (used as the hypothesis on `D` and `D̄`), and the
statement about `⟨ , ⟩`.
-/

namespace OMA.S_mo_229645

/-- Anticommuting operators that are both Hermitian or both skew-Hermitian have a skew
composition, so the Gauss-equation connection `D̄ = D + (1/2) H E` is compatible with `B`
whenever `D` is. -/
theorem main :
    ∀ (S : Type) [AddCommGroup S] [Module ℂ S] (B : S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ) (H E : S →ₗ[ℂ] S),
      H ∘ₗ E = -(E ∘ₗ H) →
      (((∀ φ ψ, B (H φ) ψ = B φ (H ψ)) ∧ (∀ φ ψ, B (E φ) ψ = B φ (E ψ))) ∨
        ((∀ φ ψ, B (H φ) ψ = -B φ (H ψ)) ∧ (∀ φ ψ, B (E φ) ψ = -B φ (E ψ)))) →
      (∀ φ ψ, B (H (E φ)) ψ + B φ (H (E ψ)) = 0) ∧
      ∀ (D Dbar : S → S) (d : S → S → ℂ),
        (∀ φ, D φ = Dbar φ - (1 / 2 : ℂ) • H (E φ)) →
        (∀ φ ψ, d φ ψ = B (D φ) ψ + B φ (D ψ)) →
        ∀ φ ψ, d φ ψ = B (Dbar φ) ψ + B φ (Dbar ψ) := by
  sorry

end OMA.S_mo_229645
