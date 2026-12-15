import Mathlib

/-!
# Extensions to symplectomorphisms

Source: https://mathoverflow.net/questions/265477
Credit: @bufoproover

Use coordinates (x₁, ξ₁; x₂, ξ₂) on T*ℝ² and let C be the hypersurface
ξ₁ = 0. Let φ be jointly smooth in (x₁, x₂, ξ₂), with
x₁ ↦ φ(x₁, x₂, ξ₂) a diffeomorphism of ℝ for every real pair (x₂, ξ₂).
Thus φ describes a smoothly parametrized family of diffeomorphisms, not
merely a family of differentiable bijections.

The map Ψ sends (x₁, 0; x₂, ξ₂) to (φ(x₁, x₂, ξ₂), 0; x₂, ξ₂) and
preserves the restricted form dξ₂ ∧ dx₂ on C. The question, stated
affirmatively, is whether Ψ always extends to a symplectomorphism Φ of
all of T*ℝ².

In Lean, the position and covector coordinates occupy the left and right
copies of Fin 2, respectively. Index 0 denotes the first coordinate pair
and index 1 the second. A solution is a global smooth diffeomorphism
whose Fréchet derivative at every point preserves dξ₁ ∧ dx₁ + dξ₂ ∧ dx₂
on every pair of tangent vectors and whose restriction to all of C is Ψ.
-/

namespace OMA.S_mo_265477

open scoped ContDiff Manifold Matrix

abbrev PhaseSpace := (Fin 2 ⊕ Fin 2) → ℝ

noncomputable def symplecticForm (u v : PhaseSpace) : ℝ :=
  u ⬝ᵥ (Matrix.J (Fin 2) ℝ *ᵥ v)

theorem main :
    ∀ φ : ℝ × ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ φ →
      (∀ x₂ ξ₂ : ℝ, ∃ G : ℝ ≃ₘ[ℝ] ℝ,
        ∀ x₁ : ℝ, G x₁ = φ (x₁, x₂, ξ₂)) →
      ∃ Φ : PhaseSpace ≃ₘ[ℝ] PhaseSpace,
        (∀ p u v : PhaseSpace,
          let A := fderiv ℝ (Φ : PhaseSpace → PhaseSpace) p
          symplecticForm (A u) (A v) = symplecticForm u v) ∧
        (∀ x₁ x₂ ξ₂ : ℝ,
          Φ (Sum.elim ![x₁, x₂] ![0, ξ₂]) =
            Sum.elim ![φ (x₁, x₂, ξ₂), x₂] ![0, ξ₂]) := by
  sorry

end OMA.S_mo_265477
