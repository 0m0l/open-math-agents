import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Condition (BI) for the generalized Clifford tori

Source: https://arxiv.org/abs/2007.06527, the remark after Theorem `main'''` (Hiba Bibi, Eric
Loubeau and Cezar Oniciuc, "Unique Continuation Property for Biharmonic Hypersurfaces in
Spheres")
Credit: @yhay81

Condition (BI) of Theorem M is `∫_M [m(m+8) f² - 4(m-1)] Scal f² ≥ 0`. The remark says that the
generalized Clifford torus `S^{m₁}(1/√2) × S^{m₂}(1/√2) ⊂ S^{m+1}`, `m₁ < m₂`, `m = m₁ + m₂`,
has `Scal = 2m₁(m₁-1) + 2m₂(m₂-1)` and `f² = ((m₁ - m₂)/(m₁ + m₂))²`, and that by
straightforward calculations it satisfies (BI) if and only if
`m₁ ∈ [1, m/2 - √(m(m-1)/(m+8))]`, which includes `m₂ ≥ 2m₁ + 2`.

Both quantities are constant on the torus, so (BI) holds exactly when the integrand
`[m(m+8) f² - 4(m-1)] Scal f²` is nonnegative. Stated here, with these constants plugged in,
for all natural numbers `1 ≤ m₁ < m₂`: (1) the integrand is nonnegative if and only if
`m₁ ≤ m/2 - √(m(m-1)/(m+8))`; (2) this holds whenever `m₂ ≥ 2m₁ + 2`.

Not stated: the geometry (the Clifford torus as a biharmonic hypersurface, the values of
`Scal` and `f²`, which are taken from the remark), Theorems M and `main'''`, and the paper's
main results.
-/

namespace OMA.S_arxiv_2007_06527

/-- The scalar curvature of the Clifford torus, as given in the remark. -/
def scal (m₁ m₂ : ℕ) : ℝ := 2 * m₁ * (m₁ - 1) + 2 * m₂ * (m₂ - 1)

/-- `f²` for the Clifford torus, as given in the remark. -/
noncomputable def fsq (m₁ m₂ : ℕ) : ℝ := (((m₁ : ℝ) - m₂) / ((m₁ : ℝ) + m₂)) ^ 2

/-- The integrand of condition (BI) for the Clifford torus, with `m = m₁ + m₂`. -/
noncomputable def bi (m₁ m₂ : ℕ) : ℝ :=
  (((m₁ + m₂ : ℕ) : ℝ) * (((m₁ + m₂ : ℕ) : ℝ) + 8) * fsq m₁ m₂ - 4 * (((m₁ + m₂ : ℕ) : ℝ) - 1)) *
    scal m₁ m₂ * fsq m₁ m₂

/-- For `1 ≤ m₁ < m₂` and `m = m₁ + m₂`: (BI) holds exactly when
`m₁ ≤ m/2 - √(m(m-1)/(m+8))`, and it holds when `m₂ ≥ 2m₁ + 2`. -/
theorem main : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ →
    (0 ≤ bi m₁ m₂ ↔
      (m₁ : ℝ) ≤ ((m₁ + m₂ : ℕ) : ℝ) / 2 -
        Real.sqrt (((m₁ + m₂ : ℕ) : ℝ) * (((m₁ + m₂ : ℕ) : ℝ) - 1) / (((m₁ + m₂ : ℕ) : ℝ) + 8))) ∧
    (2 * m₁ + 2 ≤ m₂ → 0 ≤ bi m₁ m₂) := by
  sorry

end OMA.S_arxiv_2007_06527
