import OMAStatements.S_mo_99300
import Mathlib

/-!
# Rational approximations to π: the range certified by 355/113
Credit: @bigdegenenergy
-/

namespace OMA.R_mo_99300_R1

/-- The single fraction 355/113 works throughout the large-constant range. -/
def H1 : Prop :=
  ∀ c : ℝ, (1 : ℝ) / 290 ≤ c →
    |Real.pi - 355 / 113| < c / (113 : ℝ) ^ 2

/-- The open remainder: obtain approximants for the small positive constants. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < (1 : ℝ) / 290 → ∃ p q : ℤ, q ≠ 0 ∧
    |Real.pi - (p : ℝ) / (q : ℝ)| < c / (q : ℝ) ^ 2

theorem large_constants : H1 := by
  intro c hc
  have hu : Real.pi < (355 : ℝ) / 113 :=
    Real.pi_lt_d20.trans (by norm_num)
  have he : (355 : ℝ) / 113 - Real.pi < ((1 : ℝ) / 290) / (113 : ℝ) ^ 2 := by
    have hl := Real.pi_gt_d20
    linarith only [hl]
  rw [abs_of_nonpos (sub_nonpos.mpr hu.le), neg_sub]
  exact he.trans_le (div_le_div_of_nonneg_right hc (by positivity))

theorem main : H1 → H2 → type_of% @OMA.S_mo_99300.main := by
  intro h1 h2 c hc
  rcases lt_or_ge c ((1 : ℝ) / 290) with hlt | hge
  · exact h2 c hc hlt
  · refine ⟨355, 113, by norm_num, ?_⟩
    simpa only [Int.cast_ofNat] using h1 c hge

end OMA.R_mo_99300_R1
