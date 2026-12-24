import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the relative growth bound on discs of radius 3 about 2 + i t:
- H1: a uniform lower bound for L at the line Re s = 2 (from the Dirichlet series,
  the tail beyond n = 1 is at most zeta(2) - 1 < 1).
- H2: an absolute polynomial upper bound for |L(w)| on the disc of radius 3 about
  2 + i t (convexity bound via the functional equation and Phragmen-Lindelof).
The main proof divides the upper bound by the lower bound.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

open Real

-- Uniform lower bound for L on the line Re s = 2.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) [NeZero d], ∀ χ : DirichletCharacter ℂ d, ∀ t : ℝ,
    c ≤ ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖

-- Absolute polynomial growth of a real primitive L-function on the disc of radius 3.
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 →
      ∀ t : ℝ, ∀ w ∈ Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) 3,
        ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|t| + 2)) ^ 3

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨c, hc, hlow⟩ ⟨B, hB, hup⟩
  refine ⟨max 1 (B / c), le_max_left _ _, ?_⟩
  intro d _ hd χ hp hr t w hw
  have h1 := hup d hd χ hp hr t w hw
  have h2 := hlow d χ t
  have hX : 0 ≤ ((d : ℝ) * (|t| + 2)) ^ 3 := by positivity
  calc ‖χ.LFunction w‖ ≤ B * ((d : ℝ) * (|t| + 2)) ^ 3 := h1
    _ = (B / c) * ((d : ℝ) * (|t| + 2)) ^ 3 * c := by field_simp
    _ ≤ max 1 (B / c) * ((d : ℝ) * (|t| + 2)) ^ 3 *
          ‖χ.LFunction ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
      apply mul_le_mul _ h2 hc.le (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hX

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
