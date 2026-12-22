import Mathlib

/-!
# Mahler measure and discriminant of a binary form

Source: https://mathoverflow.net/questions/242401
Asked on MathOverflow, no answers.

Let `F(x, y) = a₀ ∏_{i=1}^d (x - α_i y)` be a complex binary form of degree `d ≥ 2` with
nonzero discriminant `D(F) = a₀^(2d-2) ∏_{i < j} (α_i - α_j)^2`.
Its Mahler measure is `M(F) = |a₀| ∏_{i=1}^d max(1, |α_i|)`.
For `A = [[a, b], [c, d']] ∈ GL₂(ℤ)`, setting `F_A(x, y) = F(ax + by, cx + d'y)`,
the Mahler measure of `F_A` is `|a₀| ∏_{i=1}^d max(|a - α_i c|, |b - α_i d'|)`
(which equals `|a₀'| ∏_{i=1}^d max(1, |α_i'|)` whenever `F_A(1, 0) ≠ 0`, and agrees
with the analytic Mahler measure in general), and `M₀(F) = inf_{A ∈ GL₂(ℤ)} M(F_A)`.

The question asks whether, analogously to Mahler's upper bound
`|D(F)| ≤ d^d M₀(F)^(2d-2)`, there exist positive constants `c₀(d), c₁(d)` depending
only on `d` such that `|D(F)| ≥ c₀(d) M₀(F)^c₁(d)` for every binary form `F` of
degree `d` with nonzero discriminant.
-/

namespace OMA.S_mo_242401

/-- Discriminant of the binary form `a₀ ∏ i, (x - α i * y)`. -/
noncomputable def binaryFormDisc {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ) : ℂ :=
  a₀ ^ (2 * d - 2) * ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

/-- Mahler measure of `F_A(x, y) = F(ax + by, cx + d'y)` for `A ∈ GL₂(ℤ)`. -/
noncomputable def mahlerMeasureTransform {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ)
    (A : Matrix.GeneralLinearGroup (Fin 2) ℤ) : ℝ :=
  ‖a₀‖ * ∏ i : Fin d, max
    ‖((A.1 0 0 : ℤ) : ℂ) - α i * ((A.1 1 0 : ℤ) : ℂ)‖
    ‖((A.1 0 1 : ℤ) : ℂ) - α i * ((A.1 1 1 : ℤ) : ℂ)‖

/-- Infimum of the Mahler measure over `GL₂(ℤ)`. -/
noncomputable def infMahlerMeasure {d : ℕ} (a₀ : ℂ) (α : Fin d → ℂ) : ℝ :=
  sInf {m : ℝ | ∃ A : Matrix.GeneralLinearGroup (Fin 2) ℤ,
    m = mahlerMeasureTransform a₀ α A}

/-- Does there exist a lower bound `c₀(d) * M₀(F) ^ c₁(d) ≤ |D(F)|` with `c₀, c₁ > 0`
depending only on `d ≥ 2`, for all binary forms `F` of degree `d` with `D(F) ≠ 0`? -/
theorem main :
    ∀ d : ℕ, 2 ≤ d →
      ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
        ∀ (a₀ : ℂ) (α : Fin d → ℂ),
          binaryFormDisc a₀ α ≠ 0 →
            c₀ * infMahlerMeasure a₀ α ^ c₁ ≤ ‖binaryFormDisc a₀ α‖ := by
  sorry

end OMA.S_mo_242401
