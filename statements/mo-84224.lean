import Mathlib

/-!
# Triple transversal pullback of smooth maps is an embedded submanifold
Source: https://mathoverflow.net/questions/84224

For smooth maps `f₁ : M₁ → N`, `f₂ : M₂ → N`, `f₃ : M₃ → N` between smooth finite-dimensional
manifolds (without boundary), the asker wants the "three times pullback"
`S = {(x₁,x₂,x₃) | f₁ x₁ = f₂ x₂ ∧ f₂ x₂ = f₃ x₃} ⊆ M₁ × M₂ × M₃` to be a smooth manifold.
The natural transversality hypothesis is that `f₁ × f₂ × f₃ : M₁ × M₂ × M₃ → N × N × N` is
transversal to the small diagonal `Δ ⊆ N × N × N` along `S`, i.e. at every point of `S`
`range (d f₁ × d f₂ × d f₃) + T Δ = T (N × N × N)`; this is the hypothesis `htrans`.

Claim: `S` is then an embedded smooth submanifold of `M₁ × M₂ × M₃`: around every point `p ∈ S`
there is a smooth chart `Φ` (a partial diffeomorphism onto an open subset of
`E₁ × E₂ × E₃`) in which `S` becomes a linear subspace `K`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_84224

/-- The differential of `f : M → N` at `x`, as a continuous linear map between the model spaces
(tangent spaces of manifolds modelled on vector spaces are identified with the model space). -/
noncomputable def tder {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (x : M) : E →L[ℝ] F :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x

theorem main :
    ∀ {E₁ E₂ E₃ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M₁ M₂ M₃ N : Type*}
    [TopologicalSpace M₁] [ChartedSpace E₁ M₁] [IsManifold 𝓘(ℝ, E₁) ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂] [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
    [TopologicalSpace M₃] [ChartedSpace E₃ M₃] [IsManifold 𝓘(ℝ, E₃) ∞ M₃]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    (f₁ : M₁ → N) (f₂ : M₂ → N) (f₃ : M₃ → N),
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, F) ∞ f₁ →
    ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, F) ∞ f₂ →
    ContMDiff 𝓘(ℝ, E₃) 𝓘(ℝ, F) ∞ f₃ →
    (∀ (x₁ : M₁) (x₂ : M₂) (x₃ : M₃), f₁ x₁ = f₂ x₂ → f₂ x₂ = f₃ x₃ →
      ∀ w : F × F × F, ∃ (v₁ : E₁) (v₂ : E₂) (v₃ : E₃) (t : F),
        (tder f₁ x₁ v₁ + t,
          tder f₂ x₂ v₂ + t,
          tder f₃ x₃ v₃ + t) = w) →
    ∀ p ∈ {p : M₁ × M₂ × M₃ | f₁ p.1 = f₂ p.2.1 ∧ f₂ p.2.1 = f₃ p.2.2},
      ∃ Φ : PartialDiffeomorph (𝓘(ℝ, E₁).prod (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₃))) 𝓘(ℝ, E₁ × E₂ × E₃)
          (M₁ × M₂ × M₃) (E₁ × E₂ × E₃) ∞,
        p ∈ Φ.source ∧ ∃ K : Submodule ℝ (E₁ × E₂ × E₃), ∀ q ∈ Φ.source,
          (f₁ q.1 = f₂ q.2.1 ∧ f₂ q.2.1 = f₃ q.2.2) ↔ Φ q ∈ K := by
  sorry

end OMA.S_mo_84224
