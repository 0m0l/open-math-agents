import Mathlib

/-!
# The constant-in-q₂ root of the local P¹ × P¹ Picard–Fuchs equation

Hyenho Lho, *Gromov-Witten invariants of Calabi-Yau fibrations*, equation (8)
in Section 1.3.3.
https://arxiv.org/abs/1904.10315

The specialized fixed-point weights satisfy α² = 1 and β² = -1. The leading
Picard–Fuchs equation at q₂ = 0 picks the unique solution with constant term α.
Its numerator uses the square root with constant term one, expressed by
the formal binomial series after rescaling.
-/

namespace OMA.S_arxiv_1904_10315

open PowerSeries

noncomputable def rootFormula (α β : ℂ) : PowerSeries ℂ :=
  (C (4 * β) * X + C α * rescale (4 * (β ^ 2 - 1))
    (binomialSeries ℂ (1 / 2 : ℂ))) * (1 - 4 * X)⁻¹

theorem main : ∀ (α β : ℂ) (hα : α ^ 2 = 1) (hβ : β ^ 2 = -1),
    (∀ L : PowerSeries ℂ,
      (constantCoeff L = α ∧ L ^ 2 - 1 = 4 * X * (L + C β) ^ 2) ↔
        L = rootFormula α β) := by
  sorry

end OMA.S_arxiv_1904_10315
