import Mathlib

/-!
# On Clenshaw's summation formula

Source: https://mathoverflow.net/questions/35005
Credit: @bry789123-star

The post recalls Clenshaw summation: if F_{k+1}(x) = alpha_k F_k(x) + beta_k F_{k-1}(x),
and y_{n+2} = y_{n+1} = 0, y_k = alpha_k y_{k+1} + beta_{k+1} y_{k+2} + c_k for k = n down to 1,
then S = sum_{k=0}^{n} c_k F_k(x) equals y_1 F_1(x) + (beta_1 y_2 + c_0) F_0(x).
That identity is stated here at a fixed real point x (the coefficients alpha_k, beta_k, c_k
are arbitrary reals, so they may depend on x); the recurrence is used for k >= 1, where
F_{k-1} makes sense. The post's wider question, about the numerical stability of the
recurrence, is not what is stated.
-/

namespace OMA.S_mo_35005

theorem main : ∀ (n : ℕ) (x : ℝ) (α β c : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (y : ℕ → ℝ),
    (∀ k : ℕ, 1 ≤ k → F (k + 1) x = α k * F k x + β k * F (k - 1) x) →
    y (n + 2) = 0 → y (n + 1) = 0 →
    (∀ k : ℕ, 1 ≤ k → k ≤ n → y k = α k * y (k + 1) + β (k + 1) * y (k + 2) + c k) →
    ∑ k ∈ Finset.range (n + 1), c k * F k x = y 1 * F 1 x + (β 1 * y 2 + c 0) * F 0 x := by
  sorry

end OMA.S_mo_35005
