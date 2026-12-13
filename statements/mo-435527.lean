import Mathlib

/-!
# A regular pair with the ambient-size threshold

Source: https://mathoverflow.net/questions/435527

The tests in the question use `ε * n`, where `n` is the size of each
whole vertex class. The theorem gives equal sides of size at least
`ε * n` and density at least that of the original graph. The extra
`floor (ε² * n / 8)` vertices beyond the rounded test threshold allow
proper test subsets on both sides in the two asymptotic regimes in
the question.
-/

open scoped BigOperators

namespace OMA.S_mo_435527

/-- Edge density, with edges represented by their Boolean indicators. -/
noncomputable def density {n : ℕ} (edge : Fin n → Fin n → Bool)
    (X Y : Finset (Fin n)) : ℝ :=
  (∑ p ∈ X ×ˢ Y, if edge p.1 p.2 then 1 else 0) / ((X.card : ℝ) * Y.card)

/-- The target side size leaves room for deletions of order `ε² * n`. -/
noncomputable def sideSize (ε : ℝ) (n : ℕ) : ℕ :=
  min n (⌈ε * n⌉₊ + ⌊ε ^ 2 * n / 8⌋₊)

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ (edge : Fin n → Fin n → Bool) (ε : ℝ),
    0 < ε → ε ≤ 1 →
    ∃ X Y : Finset (Fin n),
      X.card = sideSize ε n ∧ Y.card = sideSize ε n ∧
      ε * n ≤ (X.card : ℝ) ∧
      density edge Finset.univ Finset.univ ≤ density edge X Y ∧
      (ε ≤ 1 / 2 → 8 ≤ ε ^ 2 * n → ⌈ε * n⌉₊ < X.card ∧ ⌈ε * n⌉₊ < Y.card) ∧
      (∀ A ⊆ X, ∀ B ⊆ Y, ε * n ≤ (A.card : ℝ) → ε * n ≤ (B.card : ℝ) →
        |density edge A B - density edge X Y| < ε) := by
  sorry

end OMA.S_mo_435527
