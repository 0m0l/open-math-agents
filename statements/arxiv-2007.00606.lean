import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The helix solution of the binormal flow

Source: arXiv:2007.00606, the explicit helix solution of the binormal flow
`γ_τ = 2c γ_s × γ_ss` recalled in the paper. With `R, h > 0`, a real constant `c`,
`L = √(h² + R²)`, `a₁ = 2ch/L²` and `b₁ = 2cR²/L²`, the curve
`γ(s, τ) = (R cos((s - a₁τ)/L), R sin((s - a₁τ)/L), (hs + b₁τ)/L)` is parametrised by arc length
(`|γ_s| = 1`) and solves `γ_τ = 2c γ_s × γ_ss`.
Credit: @yhay81

Conventions. The three components of `γ` are real functions `gx, gy, gz` of `(s, τ)`;
`ds f` and `dt f` are the partial derivatives in `s` and in `τ` (`deriv` in one variable with
the other fixed), and the cross product is written in components.

Stated here: for all `s, τ`, `(∂ₛγ)·(∂ₛγ) = 1` and `∂_τγ = 2c ∂ₛγ × ∂ₛ²γ`, componentwise.

Not stated: the paper's results on the binormal flow (its other solutions and estimates).
-/

namespace OMA.S_arxiv_2007_00606

/-- `L = √(h² + R²)`. -/
noncomputable def LL (R h : ℝ) : ℝ := Real.sqrt (h ^ 2 + R ^ 2)

/-- `a₁ = 2ch/L²`. -/
noncomputable def a1 (R h c : ℝ) : ℝ := 2 * c * h / LL R h ^ 2

/-- `b₁ = 2cR²/L²`. -/
noncomputable def b1 (R h c : ℝ) : ℝ := 2 * c * R ^ 2 / LL R h ^ 2

/-- First component `R cos((s - a₁τ)/L)`. -/
noncomputable def gx (R h c : ℝ) (s τ : ℝ) : ℝ := R * Real.cos ((s - a1 R h c * τ) / LL R h)

/-- Second component `R sin((s - a₁τ)/L)`. -/
noncomputable def gy (R h c : ℝ) (s τ : ℝ) : ℝ := R * Real.sin ((s - a1 R h c * τ) / LL R h)

/-- Third component `(hs + b₁τ)/L`. -/
noncomputable def gz (R h c : ℝ) (s τ : ℝ) : ℝ := (h * s + b1 R h c * τ) / LL R h

/-- Partial derivative in `s`. -/
noncomputable def ds (f : ℝ → ℝ → ℝ) (s τ : ℝ) : ℝ := deriv (fun s' => f s' τ) s

/-- Partial derivative in `τ`. -/
noncomputable def dt (f : ℝ → ℝ → ℝ) (s τ : ℝ) : ℝ := deriv (fun τ' => f s τ') τ

/-- The helix is parametrised by arc length and solves the binormal flow. -/
theorem main : ∀ R h c : ℝ, 0 < R → 0 < h → ∀ s τ : ℝ,
    ds (gx R h c) s τ ^ 2 + ds (gy R h c) s τ ^ 2 + ds (gz R h c) s τ ^ 2 = 1 ∧
    dt (gx R h c) s τ = 2 * c * (ds (gy R h c) s τ * ds (ds (gz R h c)) s τ -
      ds (gz R h c) s τ * ds (ds (gy R h c)) s τ) ∧
    dt (gy R h c) s τ = 2 * c * (ds (gz R h c) s τ * ds (ds (gx R h c)) s τ -
      ds (gx R h c) s τ * ds (ds (gz R h c)) s τ) ∧
    dt (gz R h c) s τ = 2 * c * (ds (gx R h c) s τ * ds (ds (gy R h c)) s τ -
      ds (gy R h c) s τ * ds (ds (gx R h c)) s τ) := by
  sorry

end OMA.S_arxiv_2007_00606
