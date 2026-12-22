import Mathlib

/-!
# A first order nonlinear PDE has no solution on a closed manifold in general
Source: https://mathoverflow.net/questions/366259

The asker asks whether `∑ a^{ij} u_i u_j + ∑ b_i u_i + c u = f` (with `a` uniformly elliptic, `f > 0`,
all coefficients smooth) always has a solution on a domain or on a closed `n`-manifold.
We answer in the negative on the closed manifold `T^n = ℝ^n / ℤ^n`: all coefficients are smooth and
`ℤ^n`-periodic, `a` is uniformly elliptic with constants `0 < lam ≤ Lam`, `f > 0`, and the zeroth order
coefficient is `c = 0`; then there is no `C^1` periodic solution `u`.
-/

namespace OMA.S_mo_366259

theorem main : ∀ (n : ℕ) (lam Lam : ℝ), 0 < lam → lam ≤ Lam →
    ∀ (a : (Fin n → ℝ) → Fin n → Fin n → ℝ) (b : (Fin n → ℝ) → Fin n → ℝ)
    (c f : (Fin n → ℝ) → ℝ),
    (∀ i j, ∀ k : ℕ, ContDiff ℝ k (fun x => a x i j)) →
    (∀ i, ∀ k : ℕ, ContDiff ℝ k (fun x => b x i)) →
    (∀ k : ℕ, ContDiff ℝ k c) → (∀ k : ℕ, ContDiff ℝ k f) →
    (∀ x i j k, a (x + Pi.single k 1) i j = a x i j) →
    (∀ x i k, b (x + Pi.single k 1) i = b x i) →
    (∀ x k, c (x + Pi.single k 1) = c x) →
    (∀ x k, f (x + Pi.single k 1) = f x) →
    (∀ x (ξ : Fin n → ℝ), lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ Lam * ∑ i, ξ i ^ 2) →
    (∀ x i j, a x i j = a x j i) →
    (∀ x, 0 < f x) → (∀ x, c x = 0) →
    ¬ ∃ u : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 u ∧ (∀ x k, u (x + Pi.single k 1) = u x) ∧
      ∀ x, ∑ i, ∑ j, a x i j * fderiv ℝ u x (Pi.single i 1) * fderiv ℝ u x (Pi.single j 1)
        + ∑ i, b x i * fderiv ℝ u x (Pi.single i 1) + c x * u x = f x := by
  sorry

end OMA.S_mo_366259
