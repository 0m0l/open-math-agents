import Mathlib

/-!
# Equivariant forms as polynomial functions on the Lie algebra

Source: https://mathoverflow.net/questions/86419
Credit: @pankajarm

Question. Equivariant differential forms are elements of
`Ω_G(M) = ⊕ (S^i(𝔤^*) ⊗ Ω^j(M))^G`, and they are said to be polynomial functions on the Lie
algebra `𝔤` with values in `Ω(M)`. How is this done: what is the value of
`(x₁ ⋯ xᵢ) ⊗ ω` (with `xₖ ∈ 𝔤^*` and `ω` a form) at a point `a ∈ 𝔤`?

Answer formalized here: there is a linear evaluation map
`S(𝔤^*) ⊗ Ω(M) → (𝔤 → Ω(M))` which sends `(x₁ ⋯ xᵢ) ⊗ ω` to the function
`a ↦ x₁(a) ⋯ xᵢ(a) · ω`, and this map is injective, so that tensors (in particular equivariant
forms) really may be regarded as `Ω(M)`-valued polynomial functions on `𝔤`.

Reading choices:
* The Lie algebra `𝔤` of the compact group is an arbitrary finite-dimensional real vector space
  `V` (only its linear structure plays a role), and `𝔤^*` is its dual `Module.Dual ℝ V`.
* The space of forms `Ω(M)` is an arbitrary real vector space `W`; neither the grading nor the
  product of forms is needed for the evaluation.
* The full symmetric algebra `S(𝔤^*) = ⊕ S^i(𝔤^*)` is used; the space `Ω_G(M)` of `G`-invariants
  is a subspace of `S(𝔤^*) ⊗ Ω(M)`, so the evaluation and its injectivity restrict to it.
* The product `x₁ ⋯ xᵢ` (written `x₁ ⊗ ⋯ ⊗ xᵢ` in the question) is the product of the
  generators `ι xₖ` in the symmetric algebra; the empty product is `1`.
-/

namespace OMA.S_mo_86419

open scoped TensorProduct

universe u v

/-- The answer: an injective linear evaluation map `S(V^*) ⊗ W → (V → W)` sending
`(x₁ ⋯ xᵢ) ⊗ ω` to `a ↦ x₁(a) ⋯ xᵢ(a) • ω`. -/
theorem main : ∀ (V : Type u) (W : Type v) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W],
    ∃ E : (SymmetricAlgebra ℝ (Module.Dual ℝ V) ⊗[ℝ] W) →ₗ[ℝ] (V → W),
      Function.Injective E ∧
      ∀ (i : ℕ) (x : Fin i → Module.Dual ℝ V) (ω : W) (a : V),
        E ((∏ k, SymmetricAlgebra.ι ℝ (Module.Dual ℝ V) (x k)) ⊗ₜ[ℝ] ω) a =
          (∏ k, x k a) • ω := by
  sorry

end OMA.S_mo_86419
