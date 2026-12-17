import Mathlib

/-!
# Proper finite-dimensional Lie extensions of the affine group of the real line

Source: https://mathoverflow.net/questions/423565 (user3257842, 2022-05-29; CC BY-SA).
Credit: @Toolbloxindex

I was wondering if there can exist an even larger (but still finite-dimensional) Lie group of transformations over $\mathbb{R}^1$, which contains $\text{Aff}(1)$ as a subgroup.

Conventions: The real line is `ℝ` with its standard smooth structure and its affine
structure over itself. The full affine group consists of the real affine equivalences
`ℝ ≃ᵃ[ℝ] ℝ`, whose maps have the form `x ↦ a * x + b` with `a ≠ 0` and
`a, b : ℝ`. The ambient group is Hausdorff and second countable, with a manifold
structure without boundary modeled on `Fin n → ℝ` for `n : ℕ`. `IsManifold` and
`LieGroup` are used at smoothness `∞`. A group of transformations is represented by
a `MulAction` that is jointly smooth (`ContMDiffSMul`) and faithful (`FaithfulSMul`).
Proper containment is strict inclusion of the images of the two groups in
`Equiv.Perm ℝ`.

Not stated here: The introductory observations about translations and scaling, the
infinite-dimensional diffeomorphism group, and the comment about Möbius transformations
on the real line with a point at infinity.
-/

namespace OMA.S_mo_423565

open scoped Manifold ContDiff

theorem main :
    ∃ (n : ℕ) (G : Type) (_ : Group G) (_ : TopologicalSpace G)
      (_ : ChartedSpace (Fin n → ℝ) G) (_ : MulAction G ℝ),
      T2Space G ∧ SecondCountableTopology G ∧
        IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ G ∧
        LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ G ∧
        ContMDiffSMul 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ G ℝ ∧
        FaithfulSMul G ℝ ∧
        Set.range (fun f : ℝ ≃ᵃ[ℝ] ℝ => f.toEquiv) ⊂
          Set.range (MulAction.toPermHom G ℝ) := by
  sorry

end OMA.S_mo_423565
