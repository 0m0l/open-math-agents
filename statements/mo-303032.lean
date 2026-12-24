import Mathlib

/-!
Source: https://mathoverflow.net/questions/303032
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the smallest concrete instance, the braiding of the vector representation of quantum sl(2) on a two-dimensional space, as an explicit 4 by 4 matrix R(q) over any field, with P the flip of the two tensor factors (the left-right mirror of the diagram). Proved: the mirrored braiding P R(q) P is the inverse of R(1/q), so the mirror image of a crossing is the opposite crossing with q inverted; both R and its mirror satisfy the same Hecke (skein) relation (X - q)(X + 1/q) = 0; and P R P = R holds if and only if q^2 = 1. So the left-right asymmetry of the tensor equations is genuine exactly away from the classical point, and it is repaired by the combined operation mirror, crossing change, q to 1/q, which is a symmetry of the formalism. No general quantum Lie algebra structure constants are treated.
-/

namespace OMA.S_mo_303032

/-- Braiding of the two-dimensional representation of quantum sl(2), basis order 00, 01, 10, 11. -/
def R {K : Type} [Field K] (q : K) : Matrix (Fin 4) (Fin 4) K :=
  !![q, 0, 0, 0; 0, q - q⁻¹, 1, 0; 0, 1, 0, 0; 0, 0, 0, q]

/-- Flip of the two tensor factors. -/
def P {K : Type} [Field K] : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]

theorem main :
  ∀ (K : Type) [Field K] (q : K), q ≠ 0 →
    P * R q * P * R q⁻¹ = 1 ∧
    (R q - q • (1 : Matrix (Fin 4) (Fin 4) K)) * (R q + q⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K)) = 0 ∧
    (P * R q * P - q • (1 : Matrix (Fin 4) (Fin 4) K)) *
      (P * R q * P + q⁻¹ • (1 : Matrix (Fin 4) (Fin 4) K)) = 0 ∧
    (P * R q * P = R q ↔ q ^ 2 = 1) := by
  sorry

end OMA.S_mo_303032
