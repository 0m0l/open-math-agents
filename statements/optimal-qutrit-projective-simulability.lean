import Mathlib

/-!
# Optimal Projective-Simulability Threshold for Qutrit Measurements

Source: https://arxiv.org/abs/2508.03652
Credit: @cgaray

Let `N ≥ 1` and let `E = (E_1, …, E_N)` be a POVM on `ℂ³`: positive semidefinite complex `3 × 3`
matrices with `∑ₐ Eₐ = I₃`. With the visibility `c = (1 + 4 cos(π/9)) / 6`, the claim is that
every such POVM is projective-simulable at visibility `c`: there are a positive integer `L`,
weights `p_λ ≥ 0` with `∑ p_λ = 1`, and matrices `P_{a,λ}` with
`P_{a,λ} = P_{a,λ}† = P_{a,λ}²`, `P_{a,λ} P_{b,λ} = 0` for `a ≠ b` and `∑ₐ P_{a,λ} = I₃`, such that
for every outcome `a`
  `c Eₐ + (1 - c) (Tr Eₐ / 3) I₃ = ∑_λ p_λ P_{a,λ}`.
Zero projectors are allowed, and the projective measurements act on the same `ℂ³` (no
ancilla). The source asks to prove or disprove this; it is stated as the affirmative claim, the
universal lower-bound part of the conjectured optimality of the Hesse SIC-POVM (Cobucci et al.,
arXiv:2508.03652, PRL 136, 060201; Open Quantum Problems N22).

Conventions: outcomes `a` are `Fin N`, hidden variables `λ` are `Fin L`, and `†` is
`Matrix.conjTranspose`. Positive semidefinite is Mathlib's `Matrix.PosSemidef`, which includes
Hermitian.
-/

namespace OMA.S_optimal_qutrit_projective_simulability

open Matrix
open scoped ComplexOrder

/-- The visibility `c = (1 + 4 cos(π/9)) / 6`. -/
noncomputable def c : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- Every qutrit POVM with `N ≥ 1` outcomes is projective-simulable at visibility `c`. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N → ∀ E : Fin N → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 →
      ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin N → Fin L → Matrix (Fin 3) (Fin 3) ℂ),
        0 < L ∧ (∀ l, 0 ≤ p l) ∧ ∑ l, p l = 1 ∧
        (∀ a l, (P a l)ᴴ = P a l ∧ P a l * P a l = P a l) ∧
        (∀ a b l, a ≠ b → P a l * P b l = 0) ∧
        (∀ l, ∑ a, P a l = 1) ∧
        ∀ a, (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
          ∑ l, (p l : ℂ) • P a l := by
  sorry

end OMA.S_optimal_qutrit_projective_simulability
