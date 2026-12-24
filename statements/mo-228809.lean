import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# A nuclear bilinear form defines a continuous functional on the projective tensor product

Source: https://mathoverflow.net/questions/228809 (question body; the question has no answer).
Credit: @yhay81

The question recalls Grothendieck's theorem that every continuous bilinear form on `F × E`
(with `F` nuclear) is nuclear,
`B(f, φ) = ∑_k λ_k (f, f_k) (φ, φ_k)` with `f_k`, `φ_k` in the duals and `(λ_k)` summable,
and asks how this gives the Schwartz kernel theorem: a functional `K` on the tensor product with
`K(f ⊗ φ) = B(f, φ)`.

The step from a nuclear representation to the kernel `K` is stated here for real normed spaces
`F`, `E`: given continuous linear functionals `f_k` on `F` and `φ_k` on `E` with
`‖f_k‖ ≤ C₁`, `‖φ_k‖ ≤ C₂`, and `∑ |λ_k| < ∞`, the series defining `B(f, φ)` converges, and
there is a linear functional `K` on the algebraic tensor product `F ⊗ E` with
`K(f ⊗ φ) = B(f, φ)` which is bounded for the projective tensor norm with bound
`(∑ |λ_k|) C₁ C₂`: for every finite representation `w = ∑ᵢ fᵢ ⊗ φᵢ`,
`|K(w)| ≤ (∑ |λ_k|) C₁ C₂ ∑ᵢ ‖fᵢ‖ ‖φᵢ‖` (the projective norm of `w` is the infimum of the right
sum over all representations).

Not stated here: Grothendieck's nuclearity theorem itself, locally convex (non-normed) spaces
such as the space of test functions, and the identification of the completed tensor product of
test-function spaces with test functions on the product.
-/

namespace OMA.S_mo_228809

open TensorProduct

theorem main :
    ∀ (F E : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
      [NormedSpace ℝ E] (fk : ℕ → F →L[ℝ] ℝ) (φk : ℕ → E →L[ℝ] ℝ) (lam : ℕ → ℝ) (C₁ C₂ : ℝ),
      (∀ k, ‖fk k‖ ≤ C₁) → (∀ k, ‖φk k‖ ≤ C₂) → Summable (fun k => |lam k|) →
        ∃ K : F ⊗[ℝ] E →ₗ[ℝ] ℝ,
          (∀ (f : F) (φ : E), Summable (fun k => lam k * fk k f * φk k φ) ∧
            K (f ⊗ₜ φ) = ∑' k, lam k * fk k f * φk k φ) ∧
          ∀ (n : ℕ) (f : Fin n → F) (φ : Fin n → E),
            |K (∑ i, f i ⊗ₜ φ i)| ≤ (∑' k, |lam k|) * C₁ * C₂ * ∑ i, ‖f i‖ * ‖φ i‖ := by
  sorry

end OMA.S_mo_228809
