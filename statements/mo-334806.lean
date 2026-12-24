import Mathlib

/-!
# The Knizhnik-Zamolodchikov connection on three points is flat

Source: https://mathoverflow.net/questions/334806
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for the precise meaning of the statement that the Knizhnik-Zamolodchikov equation is a connection. Scope: main proves the algebraic content that makes the KZ system a flat connection, for three points: if t12, t13, t23 in a Lie algebra satisfy the infinitesimal braid relations, then the connection coefficients A_i = sum over j of t_ij / (z_i - z_j) pairwise commute at every configuration of distinct points. Together with the evident symmetry of the partial derivatives this is the zero curvature equation. The identification of the base with a specific slice in the sense of the lecture is not formalized.
-/

namespace OMA.S_mo_334806

theorem main :
    ∀ (K L : Type) [Field K] [LieRing L] [LieAlgebra K L]
      (t12 t13 t23 : L) (z1 z2 z3 : K),
      ⁅t12, t13 + t23⁆ = 0 → ⁅t13, t12 + t23⁆ = 0 → ⁅t23, t12 + t13⁆ = 0 →
      z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
      ⁅(z1 - z2)⁻¹ • t12 + (z1 - z3)⁻¹ • t13, (z2 - z1)⁻¹ • t12 + (z2 - z3)⁻¹ • t23⁆ = 0 ∧
      ⁅(z1 - z2)⁻¹ • t12 + (z1 - z3)⁻¹ • t13, (z3 - z1)⁻¹ • t13 + (z3 - z2)⁻¹ • t23⁆ = 0 ∧
      ⁅(z2 - z1)⁻¹ • t12 + (z2 - z3)⁻¹ • t23, (z3 - z1)⁻¹ • t13 + (z3 - z2)⁻¹ • t23⁆ = 0 := by
  sorry

end OMA.S_mo_334806
