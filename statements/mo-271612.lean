import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting with the syzygies of the Bianchi identities: `6`, not `12`

Source: https://mathoverflow.net/questions/271612 (question body; the question has no answer).
Credit: @yhay81

The question counts the independent components of a flat spin connection in four dimensions:
the connection has `24` components, the curvature `36`, and the second Bianchi identities give
`24` constraints, "leaving only `12` independent". It asks whether this count is complete.

The count omits that the `24` Bianchi identities are themselves dependent. In the linear
model of the count, the spaces of `so(1,3)`-valued `k`-forms on `ℝ⁴` have dimensions
`6 · C(4, k)`, that is `6, 24, 36, 24, 6`, and form an exact sequence
`0 → V₀ → V₁ → V₂ → V₃ → V₄ → 0` (gauge parameters, connections, curvatures, Bianchi
identities, their syzygies). Stated here: for any exact sequence of finite-dimensional vector
spaces over a field with these dimensions, the curvature map `d₁ : V₁ → V₂` has a kernel (the
flat directions) of dimension `6`, its range has dimension `18` (not `36 - 24 = 12`), and the
Bianchi map `d₂ : V₂ → V₃` has range of dimension `18` (only `18` of the `24` identities are
independent).

Not stated here: the exactness of the twisted de Rham complex for an actual Weitzenböck
connection, which is a hypothesis of the statement, and any nonlinear (non-local) statement
about flat connections.
-/

namespace OMA.S_mo_271612

open Module

theorem main :
    ∀ (K V₀ V₁ V₂ V₃ V₄ : Type) [Field K]
      [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
      [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
      [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
      [AddCommGroup V₃] [Module K V₃] [FiniteDimensional K V₃]
      [AddCommGroup V₄] [Module K V₄] [FiniteDimensional K V₄]
      (d₀ : V₀ →ₗ[K] V₁) (d₁ : V₁ →ₗ[K] V₂) (d₂ : V₂ →ₗ[K] V₃) (d₃ : V₃ →ₗ[K] V₄),
      Function.Injective d₀ → LinearMap.range d₀ = LinearMap.ker d₁ →
      LinearMap.range d₁ = LinearMap.ker d₂ → LinearMap.range d₂ = LinearMap.ker d₃ →
      Function.Surjective d₃ →
      finrank K V₀ = 6 → finrank K V₁ = 24 → finrank K V₂ = 36 → finrank K V₃ = 24 →
      finrank K V₄ = 6 →
        finrank K (LinearMap.ker d₁) = 6 ∧ finrank K (LinearMap.range d₁) = 18 ∧
          finrank K (LinearMap.range d₂) = 18 := by
  sorry

end OMA.S_mo_271612
