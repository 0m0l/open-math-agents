import Mathlib

/-!
# Stability of rational interpolation coefficients
Source: https://mathoverflow.net/questions/140228

The asker has a rational function `f = (a_0 + ... + a_m x^m) / (1 + b_1 x + ... + b_n x^n)`
without poles on `[0,1]`, and approximations `g = f_n` of `f`. The coefficients
`a_i^{(n)}, b_j^{(n)}` of the rational function of type `(m,n)` interpolating `g` at `m+n+1`
nodes are computed, and the asker asks how `|a_i - a_i^{(n)}|`, `|b_j - b_j^{(n)}|` can be
controlled in terms of `sup |f - f_n|`.

Claim (answer): if `f = P/Q` is in lowest terms with `deg Q = n` exactly (the asker's "type
`(m,n)`"), then for any `m+n+1` distinct nodes in `[0,1]` there are constants `C, ε > 0`
such that whenever `|f - g| <= δ <= ε` on `[0,1]`, the interpolation problem for `g` has a
unique solution `(a', b')`, and every coefficient error is at most `C * δ`
(linear, Lipschitz-type control).
-/

namespace OMA.S_mo_140228

theorem main : ∀ (m n : ℕ) (P Q : Polynomial ℝ), P.natDegree ≤ m → Q.natDegree = n →
    Q.coeff 0 = 1 → IsCoprime P Q → (∀ t ∈ Set.Icc (0 : ℝ) 1, Q.eval t ≠ 0) →
    ∀ x : Fin (m + n + 1) → ℝ, Function.Injective x → (∀ k, x k ∈ Set.Icc (0 : ℝ) 1) →
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (g : ℝ → ℝ) (δ : ℝ), 0 ≤ δ → δ ≤ ε →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |P.eval t / Q.eval t - g t| ≤ δ) →
      (∃! s : (Fin (m + 1) → ℝ) × (Fin n → ℝ), ∀ k : Fin (m + n + 1),
          g (x k) * (1 + ∑ j : Fin n, s.2 j * x k ^ (j.val + 1)) =
            ∑ i : Fin (m + 1), s.1 i * x k ^ i.val) ∧
      (∀ s : (Fin (m + 1) → ℝ) × (Fin n → ℝ), (∀ k : Fin (m + n + 1),
          g (x k) * (1 + ∑ j : Fin n, s.2 j * x k ^ (j.val + 1)) =
            ∑ i : Fin (m + 1), s.1 i * x k ^ i.val) →
        (∀ i : Fin (m + 1), |P.coeff i.val - s.1 i| ≤ C * δ) ∧
        (∀ j : Fin n, |Q.coeff (j.val + 1) - s.2 j| ≤ C * δ)) := by
  sorry

end OMA.S_mo_140228
