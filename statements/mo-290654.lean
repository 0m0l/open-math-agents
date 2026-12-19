import Mathlib.Data.Rat.Defs

/-!
# Completeness of 2D TQFT invariants for closed oriented surfaces

Source: https://mathoverflow.net/questions/290654

By the Abrams / Dijkgraaf-Witten classification, an oriented 2D TQFT over the
rationals corresponds to a commutative Frobenius algebra. For a semisimple
commutative Frobenius algebra with nonzero counit weights `θ₁, ..., θ_d`, the
invariant of a connected closed oriented surface of genus `g` is
`Z(Σ_g) = ∑_j θ_j * (θ_j⁻¹)^g = ∑_j θ_j^(1 - g)`, and by monoidality the
invariant of a closed oriented 2-manifold `M = ⨆_i Σ_{g_i}` is the product over
its connected components.

We formalize the 2D completeness dichotomy:
1. A single 1-dimensional 2D TQFT already separates all connected closed
   oriented surfaces (injective in the genus `g`).
2. No single 1-dimensional 2D TQFT separates disconnected surfaces: for every
   nonzero weight `θ`, `Z_θ(Σ_0 ⊔ Σ_2) = Z_θ(Σ_1 ⊔ Σ_1)`.
3. The family of all semisimple 2D TQFTs forms a complete invariant of all
   closed oriented 2-manifolds: two finite disjoint unions of closed oriented
   surfaces have equal invariants in every semisimple 2D TQFT if and only if
   they have the same multiplicity of every genus `g`.
-/

namespace OMA.S_mo_290654

/-- Integer power of a rational number by a natural exponent. -/
def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow x n * x

/-- Sum of a list of rational numbers. -/
def ratSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + ratSum xs

/-- Product of a list of rational numbers. -/
def ratProd : List Rat → Rat
  | [] => 1
  | x :: xs => x * ratProd xs

/-- 2D TQFT invariant of a connected closed oriented surface of genus `g` for the
semisimple commutative Frobenius algebra with counit weights `weights`. -/
def frobGenus (weights : List Rat) (g : Nat) : Rat :=
  ratSum (weights.map (fun θ => θ * ratPow θ⁻¹ g))

/-- 2D TQFT invariant of a closed oriented 2-manifold (represented by the list
of genera of its connected components). -/
def frobSurface (weights : List Rat) (genera : List Nat) : Rat :=
  ratProd (genera.map (frobGenus weights))

/-- Completeness dichotomy for 2D semisimple TQFT invariants of closed oriented
surfaces (connected and disconnected). -/
theorem main :
    (∃ θ : Rat, θ ≠ 0 ∧ ∀ g₁ g₂ : Nat,
      frobGenus [θ] g₁ = frobGenus [θ] g₂ → g₁ = g₂) ∧
    (∀ θ : Rat, θ ≠ 0 →
      frobSurface [θ] [0, 2] = frobSurface [θ] [1, 1]) ∧
    (∀ M₁ M₂ : List Nat,
      (∀ weights : List Rat, (∀ θ ∈ weights, θ ≠ 0) →
        frobSurface weights M₁ = frobSurface weights M₂) →
      ∀ g : Nat, M₁.count g = M₂.count g) := by
  sorry

end OMA.S_mo_290654
