import Mathlib

namespace OMA.S_mo_85330

/-- For any nonempty finite sample `x : Fin n → ℝ` and hypothesized mean `μ₀ : ℝ`,
reflecting the sample across `μ₀` to form the size-`2n` sample `x_i` and `2μ₀ - x_i`
yields a reflected sample whose mean is `μ₀` and whose variance about `μ₀` equals
the sample variance about the sample mean `M` plus `(M - μ₀)^2`. -/
theorem main :
    ∀ (n : ℕ) (hn : 0 < n) (x : Fin n → ℝ) (μ₀ : ℝ),
      let M : ℝ := (∑ i : Fin n, x i) / (n : ℝ)
      let y : Fin n ⊕ Fin n → ℝ := Sum.elim x (fun i => 2 * μ₀ - x i)
      (∑ j : Fin n ⊕ Fin n, y j) / (2 * (n : ℝ)) = μ₀ ∧
      (∑ j : Fin n ⊕ Fin n, (y j - μ₀) ^ 2) / (2 * (n : ℝ)) =
        (∑ i : Fin n, (x i - M) ^ 2) / (n : ℝ) + (M - μ₀) ^ 2 := by
  sorry

end OMA.S_mo_85330
