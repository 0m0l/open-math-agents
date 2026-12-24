import Mathlib

/-!
# Polar-decomposition projection fails to restrict to Hom(Gamma, SL(2, C)) -> Hom(Gamma, SU(2))

Source: https://mathoverflow.net/q/71551 (answer score 1).
The answer asserts that for a connected compact Lie group `K` with complexification `G`
(the question specializes to `K = SU(2)` and `G = SL(2, C)`), the polar-decomposition
projection `G -> K` induces `Hom(F_r, G) -> Hom(F_r, K)` for a rank-`r` free group `F_r`,
descends to `Hom(F_r, G)/K -> Hom(F_r, K)/K`, and thus restricts along inclusion to a
projection `Hom(Gamma, G)/K -> Hom(Gamma, K)/K` for any surjection `F_r -> Gamma`.

We formalize the restriction assertion for `K = SU(2)`, `G = SL(2, C)`, and
`Gamma = Z^2` (with standard surjection `F_2 -> Z^2`, whose relation is that the two
generators commute): if `g₁, g₂ ∈ SL(2, C)` commute and `u₁, u₂ ∈ SU(2)` are their
unitary polar factors (`gᵢ = uᵢ pᵢ` with `pᵢ` Hermitian positive definite; note that
left and right polar decompositions `g = u p = (u p u^*) u` share the same unique
unitary factor `u`, and `SU(2)`-conjugation preserves commutation), then `u₁` and `u₂`
commute.

Conventions:
- `IsSL2C g` states `g.det = 1` for `g : Matrix (Fin 2) (Fin 2) ℂ`.
- `IsSU2 u` states `uᴴ * u = 1 ∧ u.det = 1`.
- `IsHermPosDef p` states `p.IsHermitian ∧ ∀ v, v ≠ 0 → 0 < (star v ⬝ᵥ p.mulVec v).re`.
- `IsPolarProj g u` states `IsSU2 u ∧ ∃ p, IsHermPosDef p ∧ g = u * p`.

Not stated here: general compact Lie groups `K` beyond `SU(2)`, general finitely
presented groups `Gamma` beyond `Z^2`, and the main question on holomorphic sections
over character varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_71551

/-- Membership in `SL(2, ℂ)`. -/
def IsSL2C (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  g.det = 1

/-- Membership in `SU(2)`. -/
def IsSU2 (u : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  u.conjTranspose * u = 1 ∧ u.det = 1

/-- A `2 × 2` complex matrix is Hermitian and positive definite. -/
def IsHermPosDef (p : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  p.IsHermitian ∧ ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ p.mulVec v).re

/-- `u` is the unitary factor of a polar decomposition `g = u * p` with `u ∈ SU(2)` and
`p` Hermitian positive definite. -/
def IsPolarProj (g u : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  IsSU2 u ∧ ∃ p : Matrix (Fin 2) (Fin 2) ℂ, IsHermPosDef p ∧ g = u * p

/-- Restriction of the polar-decomposition map `Hom(F_2, SL(2, ℂ)) → Hom(F_2, SU(2))` to
`Hom(ℤ², SL(2, ℂ))` would require commuting elements of `SL(2, ℂ)` to have commuting
unitary polar factors in `SU(2)`. -/
theorem main :
    ∀ (g₁ g₂ u₁ u₂ : Matrix (Fin 2) (Fin 2) ℂ),
      IsSL2C g₁ → IsSL2C g₂ → g₁ * g₂ = g₂ * g₁ →
      IsPolarProj g₁ u₁ → IsPolarProj g₂ u₂ →
      u₁ * u₂ = u₂ * u₁ := by
  sorry

end OMA.S_mo_71551
