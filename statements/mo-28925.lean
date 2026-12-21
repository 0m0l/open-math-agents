import Mathlib

/-!
# Best constant in `‖ |A| + |B| ‖_HS ≥ c ‖A + B‖_HS`
Source: https://mathoverflow.net/questions/28925

The asker recalls the Araki et al. inequality `‖ |A| - |B| ‖_HS ≤ √2 ‖A - B‖_HS` and asks for the best
constant `c` in `‖ |A| + |B| ‖_HS ≥ c ‖A + B‖_HS`.

Here `hs C = (∑ i j, |C i j|²)^{1/2}` is the Hilbert-Schmidt (Frobenius) norm of a square complex
matrix, and `|A|` is the unique positive semidefinite square root of `Aᴴ A`; it is encoded by the
hypotheses `P.PosSemidef`, `P * P = Aᴴ * A` on a matrix `P` (so `P = |A|`).

Claim: a real number `c` satisfies the inequality for all sizes `n` and all complex `n × n` matrices
`A, B` if and only if `c ≤ √(2√2 - 2) ≈ 0.9102`. So the best constant is `√(2√2 - 2)`, and it is
attained (already for `n = 2`, rank one matrices).
-/

namespace OMA.S_mo_28925

open Matrix ComplexOrder

/-- Hilbert-Schmidt (Frobenius) norm of a square complex matrix. -/
noncomputable def hs {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖C i j‖ ^ 2)

theorem main : ∀ c : ℝ,
    (∀ (n : ℕ) (A B P Q : Matrix (Fin n) (Fin n) ℂ),
      P.PosSemidef → P * P = Aᴴ * A → Q.PosSemidef → Q * Q = Bᴴ * B →
        c * hs (A + B) ≤ hs (P + Q)) ↔
      c ≤ Real.sqrt (2 * Real.sqrt 2 - 2) := by
  sorry

end OMA.S_mo_28925
