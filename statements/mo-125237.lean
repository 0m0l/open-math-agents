import Mathlib

/-!
# Multiple Integral (AMM problem 11621 and its generalization)

Source: https://mathoverflow.net/questions/125237

The MathOverflow post considers the `2n`-dimensional nested Fresnel-type multiple integral
generalizing American Mathematical Monthly problem 11621 (`n = 2`),

  `I_n = ∫_{-∞}^{∞} ds_1 ∫_{-∞}^{s_1} ds_2 ⋯ ∫_{-∞}^{s_{2n-1}} ds_{2n} ∏_{k=1}^n cos(s_{2k-1}^2 - s_{2k}^2)`,

and conjectures the equality (for all `n ≥ 1`):

  `∫_{s_1 > s_2 > ⋯ > s_{2n}} ∏_{k=1}^n cos(s_{2k-1}^2 - s_{2k}^2) ds`
  `= ∫_{s_1 > s_2 > ⋯ > s_{2n}} cos(∑_{k=1}^n (s_{2k-1}^2 - s_{2k}^2)) ds`.

Because the oscillatory integrands are not Lebesgue integrable over the unbounded ordered simplex
`{s : Fin (2 * n) → ℝ | StrictAnti s}`, both improper integrals are formalized via the standard
Gaussian (Abel) regularization `exp (-ε * ∑ i, (s i) ^ 2)` in the limit `ε → 0⁺`.

`theorem main` asserts that for every `n ≥ 1`, whenever the two Gaussian-regularized integrals
converge to limits `L₁` and `L₂` as `ε → 0⁺`, those limits are equal (`L₁ = L₂`).
-/

namespace OMA.S_mo_125237

open Filter MeasureTheory

/-- The open ordered simplex `{s : Fin m → ℝ | s 0 > s 1 > ⋯ > s (m - 1)}`. -/
def orderedSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {s | StrictAnti s}

/-- The Gaussian-regularized product-of-cosines integral over the ordered simplex
`s 0 > s 1 > ⋯ > s (2 * n - 1)`. -/
noncomputable def prodCosIntegral (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ s in orderedSimplex (2 * n),
    Real.exp (-ε * ∑ i : Fin (2 * n), (s i) ^ 2) *
      ∏ k : Fin n, Real.cos ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2)

/-- The Gaussian-regularized single-cosine integral over the ordered simplex
`s 0 > s 1 > ⋯ > s (2 * n - 1)`. -/
noncomputable def sumCosIntegral (n : ℕ) (ε : ℝ) : ℝ :=
  ∫ s in orderedSimplex (2 * n),
    Real.exp (-ε * ∑ i : Fin (2 * n), (s i) ^ 2) *
      Real.cos (∑ k : Fin n, ((s ⟨2 * k.1, by omega⟩) ^ 2 - (s ⟨2 * k.1 + 1, by omega⟩) ^ 2))

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∀ L₁ L₂ : ℝ,
        Tendsto (prodCosIntegral n) (nhdsWithin 0 (Set.Ioi 0)) (nhds L₁) →
        Tendsto (sumCosIntegral n) (nhdsWithin 0 (Set.Ioi 0)) (nhds L₂) →
        L₁ = L₂ := by
  sorry

end OMA.S_mo_125237
