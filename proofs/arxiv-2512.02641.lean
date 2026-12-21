import OMAStatements.S_arxiv_2512_02641
import Mathlib

open OMA.S_arxiv_2512_02641

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_02641.main := by
  intro s t₁ t₂ hs1 hs2 ht1 ht2
  have hD : 0 < s * t₁ + (1 - s) * t₂ := by nlinarith
  set D := s * t₁ + (1 - s) * t₂ with hDdef
  refine ⟨?_, ?_⟩
  · rcases le_total (s / t₂) (s ^ 2 / D) with h | h
    · rw [min_eq_left h]
      refine ⟨0, 1 / t₂, le_refl _, by positivity, by field_simp; ring, ?_⟩
      have : s * 0 ≤ s * (1 / t₂) + (2 * s - 1) * 0 := by
        simp only [mul_zero, add_zero]; positivity
      rw [max_eq_right this]
      ring
    · rw [min_eq_right h]
      refine ⟨s / D, (1 - s) / D, by positivity, div_nonneg (by linarith) hD.le, ?_, ?_⟩
      · field_simp
        rw [hDdef]; ring
      · have e1 : s * (s / D) = s ^ 2 / D := by ring
        have e2 : s * ((1 - s) / D) + (2 * s - 1) * (s / D) = s ^ 2 / D := by
          field_simp; ring
        rw [e1, e2, max_self]
  · rintro a ⟨b₁, b₂, hb1, hb2, hline, rfl⟩
    have hu : s * b₁ ≤ max (s * b₁) (s * b₂ + (2 * s - 1) * b₁) := le_max_left _ _
    have hv : s * b₂ + (2 * s - 1) * b₁ ≤ max (s * b₁) (s * b₂ + (2 * s - 1) * b₁) :=
      le_max_right _ _
    set m := max (s * b₁) (s * b₂ + (2 * s - 1) * b₁)
    rcases le_total ((2 * s - 1) * t₂) (s * t₁) with hl | hl
    · refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ hD]
      have key : (s * t₁ - (2 * s - 1) * t₂) * (s * b₁) +
          s * t₂ * (s * b₂ + (2 * s - 1) * b₁) = s ^ 2 := by
        linear_combination s ^ 2 * hline
      have h1 : (s * t₁ - (2 * s - 1) * t₂) * (s * b₁) ≤ (s * t₁ - (2 * s - 1) * t₂) * m :=
        mul_le_mul_of_nonneg_left hu (by linarith)
      have h2 : s * t₂ * (s * b₂ + (2 * s - 1) * b₁) ≤ s * t₂ * m :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      nlinarith
    · refine le_trans (min_le_left _ _) ?_
      rw [div_le_iff₀ ht2]
      have : s ≤ (s * b₂ + (2 * s - 1) * b₁) * t₂ := by
        have : s * t₁ * b₁ ≤ (2 * s - 1) * t₂ * b₁ := mul_le_mul_of_nonneg_right hl hb1
        nlinarith
      nlinarith
