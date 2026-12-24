import Mathlib

/-!
# Maximal holomorphic sectional curvature locus in the type I Hermitian symmetric space `SU(p, q)`

Source: https://mathoverflow.net/questions/171764 (question body).
The question asks for a classification-free proof that in a simple non-compact Hermitian symmetric
space `G / K` of rank `r` normalized to minimal holomorphic sectional curvature `-1`, if the locus
of maximal holomorphic sectional curvature `-1 / r` contains a complex `2`-plane in the
holomorphic tangent space, then `G` is `SU(p, q)` with `p ≥ 2q` or `q ≥ 2p` (noting also `SO*(10)`
and `SO*(14)`).

Here we formalize the exact algebraic statement for the classical type I family `SU(p, q)` with
`1 ≤ q ≤ p` (rank `r = q`). In the Harish-Chandra realization, the holomorphic tangent space is
`Matrix (Fin p) (Fin q) ℂ`, and the normalized holomorphic sectional curvature of a nonzero matrix
`Z` is `K(Z) = -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2`. We prove:
1. For every nonzero `Z`, `-1 ≤ K(Z) ≤ -1 / q`, and `K(Z) = -1 / q` iff `∃ c : ℝ, 0 < c ∧ Zᴴ * Z = (c : ℂ) • 1`.
2. There exist `ℂ`-linearly independent `A, B : Matrix (Fin p) (Fin q) ℂ` such that every nonzero
   `Z ∈ Submodule.span ℂ {A, B}` satisfies `K(Z) = -1 / q` if and only if `2 * q ≤ p`.

Not stated here: the classification of all simple Hermitian symmetric spaces, the curvature
formula derivation from the Killing form / Lie bracket on `𝔤 = 𝔨 ⊕ 𝔭`, or the other irreducible
families (including `SO*(10)` and `SO*(14)`).

Credit: @yhay81
-/

namespace OMA.S_mo_171764

open Matrix

theorem main :
    ∀ (p q : ℕ), 1 ≤ q → q ≤ p →
      (∀ Z : Matrix (Fin p) (Fin q) ℂ, Z ≠ 0 →
        0 < (Zᴴ * Z).trace.re ∧
        -1 ≤ -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 ∧
        -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 ≤ -(1 : ℝ) / q ∧
        (-((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 = -(1 : ℝ) / q ↔
          ∃ c : ℝ, 0 < c ∧ Zᴴ * Z = (c : ℂ) • 1)) ∧
      ((∃ A B : Matrix (Fin p) (Fin q) ℂ,
          LinearIndependent ℂ ![A, B] ∧
          ∀ Z ∈ Submodule.span ℂ ({A, B} : Set (Matrix (Fin p) (Fin q) ℂ)),
            Z ≠ 0 →
            -((Zᴴ * Z) ^ 2).trace.re / (Zᴴ * Z).trace.re ^ 2 = -(1 : ℝ) / q) ↔
        2 * q ≤ p) := by
  sorry

end OMA.S_mo_171764
