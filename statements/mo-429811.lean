import Mathlib

/-!
# Discontinuous automorphisms of a Hilbert-space Clifford algebra

Source: https://mathoverflow.net/questions/429811

The question is whether the complex algebraic Clifford algebra of a real
separable infinite-dimensional Hilbert space admits a discontinuous
complex algebra automorphism for its canonical C*-norm. Complexifying the
real Clifford algebra gives the algebra in the question. A faithful
representation by bounded operators that sends real Clifford generators to
self-adjoint operators induces the canonical norm.
-/
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_429811

open scoped TensorProduct

/-- The complex algebraic Clifford algebra of a real inner product space. -/
noncomputable abbrev ComplexClifford (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :=
  ℂ ⊗[ℝ] CliffordAlgebra (LinearMap.BilinMap.toQuadraticMap (innerₗ (F := H)))

/-- The images of real vectors in the complex Clifford algebra. -/
noncomputable def generator {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (v : H) : ComplexClifford H :=
  1 ⊗ₜ[ℝ] CliffordAlgebra.ι (LinearMap.BilinMap.toQuadraticMap (innerₗ (F := H))) v

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H],
      ¬ FiniteDimensional ℝ H →
      ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : ComplexClifford H →ₐ[ℂ] (K →L[ℂ] K)),
        Function.Injective ρ →
        (∀ v : H, IsSelfAdjoint (ρ (generator v))) →
        ∃ α : ComplexClifford H ≃ₐ[ℂ] ComplexClifford H,
          ∀ C : ℝ, ∃ x : ComplexClifford H, C * ‖ρ x‖ < ‖ρ (α x)‖ := by
  sorry

end OMA.S_mo_429811
