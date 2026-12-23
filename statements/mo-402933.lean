import Mathlib

/-!
# The three-constraint homogeneous QCQP is not equivalent to the claimed SDP
Source: https://mathoverflow.net/questions/402933

The asker considers  min { u^T A1 u : u^T u = 1, u^T A2 u = 0, u^T A3 u = 0 }  and a paper that
claims it equals the value of the semidefinite program
max { lambda : exists t1 t2, A1 + t1 A2 + t2 A3 - lambda I is positive semidefinite }.
The asker suspects the reduction is wrong as soon as A3 is nonzero (it is only valid with one
constraint).  The claim below confirms the suspicion with an explicit counterexample: there are
real symmetric 3x3 matrices A1, A2, A3 for which the minimum of the quadratic program exists and
the supremum of the SDP exists, and the SDP value is strictly smaller than the QCQP value.
(The matrices are the adjacency matrix of a triangle and two diagonal matrices; the QCQP feasible
set is the 8 sign points (+-1, +-1, +-1)/sqrt 3.)
-/

namespace OMA.S_mo_402933

open Matrix

theorem main : ∃ A1 A2 A3 : Matrix (Fin 3) (Fin 3) ℝ,
    A1.IsSymm ∧ A2.IsSymm ∧ A3.IsSymm ∧
    ∃ p s : ℝ,
      IsLeast {c : ℝ | ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ (A2 *ᵥ u) = 0 ∧ u ⬝ᵥ (A3 *ᵥ u) = 0 ∧
        c = u ⬝ᵥ (A1 *ᵥ u)} p ∧
      IsGreatest {l : ℝ | ∃ t₁ t₂ : ℝ,
        (A1 + t₁ • A2 + t₂ • A3 - l • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef} s ∧
      s < p := by
  sorry

end OMA.S_mo_402933
