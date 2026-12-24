import Mathlib

/-!
# Linnik's sums of two squares and a mini-square

Source: https://arxiv.org/abs/1606.05880
Credit: @SkylerIreland

For every real `ε > 0` there is a real constant `C ≥ 0` such that for every natural number `n`
with `n mod 8 ∉ {0, 4, 7}` there exist natural numbers `x, y, z` with `x² + y² + z² = n` and
`z ≤ C n^ε`. Bourgain, Rudnick and Sarnak state this consequence of Linnik's shrinking-set
conjecture in Section 1 of arXiv:1606.05880. Sun and Zhao (arXiv:2609.13894) prove the bound for
almost all admissible `n`; Burrin and Groebner (arXiv:2502.17678) prove `z ≲ n^(1/3+ε)`
conditionally on the Lindelöf hypothesis.

`n^ε` is the real power `(n : ℝ) ^ ε`.
-/

namespace OMA.S_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n ∧ (z : ℝ) ≤ C * (n : ℝ) ^ ε := by
  sorry

end OMA.S_linnik_s_sums_of_two_squares_and_a_mini_square_p_0112
