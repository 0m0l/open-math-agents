import Mathlib

namespace OMA.S_mo_353251

/-!
MathOverflow 353251: Integral expressions for Bessel-like power series
https://mathoverflow.net/questions/353251

For any real parameter `α ≥ 1` and `z : ℝ`, consider the generalized Bessel-like power series
`f α z = ∑' k : ℕ, z ^ k / ((k.factorial : ℝ) ^ α)`.
We prove that for every real `α ≥ 1` and every `z : ℝ`:
1. The series `∑' k : ℕ, z ^ k / ((k.factorial : ℝ) ^ α)` is summable.
2. For `α = 1`, `f 1 z = Real.exp z`.
3. For every real `α ≥ 1` and `z : ℝ`, `f` satisfies the Laplace/Borel integral identity
   `∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * f (α + 1) (z * t) = f α z`.
-/

noncomputable def besselLike (α z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k / ((k.factorial : ℝ) ^ α)

theorem main :
    (∀ α : ℝ, 1 ≤ α → ∀ z : ℝ, Summable (fun k : ℕ => z ^ k / ((k.factorial : ℝ) ^ α))) ∧
    (∀ z : ℝ, besselLike 1 z = Real.exp z) ∧
    (∀ α : ℝ, 1 ≤ α → ∀ z : ℝ,
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * besselLike (α + 1) (z * t) = besselLike α z) := by
  sorry

end OMA.S_mo_353251
