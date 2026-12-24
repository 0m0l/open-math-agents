import Mathlib

/-!
# The ax+b group is not unimodular

Source: https://mathoverflow.net/questions/45667
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks about physically relevant symmetry groups that fail to be type I
or unimodular, mentioning the ax+b group of affine transformations of the line
as the known example.

Scope: the type I property and the status of the Galilei and Poincare groups
need direct integral theory that is absent from Mathlib and are not treated.
main proves the non-unimodularity of the ax+b group at the level of invariant
densities with respect to Lebesgue measure da db on the half plane a > 0. The
group law is (a0, b0) (a, b) = (a0 a, a0 b + b0). Left translation by (a0, b0)
has Jacobian a0 ^ 2 and right translation has Jacobian a0, so a density rho is
left invariant when rho (a0 a) (a0 b + b0) * a0 ^ 2 = rho a b and right
invariant when rho (a a0) (a b0 + b) * a0 = rho a b. main shows that every
left invariant density is rho(1,0) / a ^ 2, every right invariant density is
rho(1,0) / a, and no density that is nonzero at the identity is invariant on
both sides.
-/

namespace OMA.S_mo_45667

theorem main :
    (∀ ρ : ℝ → ℝ → ℝ,
        (∀ a₀ b₀ a b : ℝ, 0 < a₀ → 0 < a → ρ (a₀ * a) (a₀ * b + b₀) * a₀ ^ 2 = ρ a b) →
        ∀ a b : ℝ, 0 < a → ρ a b = ρ 1 0 / a ^ 2) ∧
    (∀ ρ : ℝ → ℝ → ℝ,
        (∀ a₀ b₀ a b : ℝ, 0 < a₀ → 0 < a → ρ (a * a₀) (a * b₀ + b) * a₀ = ρ a b) →
        ∀ a b : ℝ, 0 < a → ρ a b = ρ 1 0 / a) ∧
    ¬ ∃ ρ : ℝ → ℝ → ℝ, ρ 1 0 ≠ 0 ∧
        (∀ a₀ b₀ a b : ℝ, 0 < a₀ → 0 < a → ρ (a₀ * a) (a₀ * b + b₀) * a₀ ^ 2 = ρ a b) ∧
        (∀ a₀ b₀ a b : ℝ, 0 < a₀ → 0 < a → ρ (a * a₀) (a * b₀ + b) * a₀ = ρ a b) := by
  sorry

end OMA.S_mo_45667
