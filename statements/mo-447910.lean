import Mathlib

/-!
# *-homomorphisms from $L^\infty(0, 1)$ to itself that acts as the identity on continuous functions

Source: https://mathoverflow.net/questions/447910 (David Gao, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Let `π : L^∞([0, 1], λ) → L^∞([0, 1], λ)` be a *-homomorphism (where `λ` is the
Lebesgue measure on `[0, 1]`), not necessarily normal (otherwise the question is trivial).
Suppose further that `π|_{C([0, 1])} = Id_{C([0, 1])}`. Is it possible for `π` to be not normal
or equivalently for `π` to not be the identity map?"

`main` states the positive answer: there is a *-homomorphism of `L^∞([0, 1], λ)` into itself
that fixes every continuous function and is not the identity map.

Reading choices, where the source leaves something implicit:
* `L^∞([0, 1], λ)` is `Lp ℂ ∞ μ` for `μ` the restriction of Lebesgue measure on `ℝ` to `[0, 1]`.
* A *-homomorphism is a `ℂ`-linear map that preserves the involution and products. Mathlib has
  no product on `Lp ℂ ∞ μ`, so multiplicativity is stated with the product of almost everywhere
  equal classes of functions: whenever `h = f g` there, `π h = π f · π g`.
* The elements of `C([0, 1])` in `L^∞` are the classes that agree almost everywhere on `[0, 1]`
  with a continuous function on `ℝ` (every continuous function on `[0, 1]` extends continuously
  to `ℝ`).

Status (not part of the statement): no answer was posted. In the comments N. Ozawa first
argued that `π` has to be the identity map, using the decomposition of representations into
normal and singular parts, and after an objection of the author agreed that it is unclear.
-/

namespace OMA.S_mo_447910

open MeasureTheory

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

theorem main :
    ∃ π : Lp ℂ ⊤ μ →ₗ[ℂ] Lp ℂ ⊤ μ,
      (∀ f : Lp ℂ ⊤ μ, π (star f) = star (π f)) ∧
      (∀ f g h : Lp ℂ ⊤ μ, (h : ℝ →ₘ[μ] ℂ) = (f : ℝ →ₘ[μ] ℂ) * (g : ℝ →ₘ[μ] ℂ) →
        (π h : ℝ →ₘ[μ] ℂ) = (π f : ℝ →ₘ[μ] ℂ) * (π g : ℝ →ₘ[μ] ℂ)) ∧
      (∀ f : Lp ℂ ⊤ μ, (∃ φ : ℝ → ℂ, Continuous φ ∧ ⇑f =ᵐ[μ] φ) → π f = f) ∧
      π ≠ LinearMap.id := by
  sorry

end OMA.S_mo_447910
