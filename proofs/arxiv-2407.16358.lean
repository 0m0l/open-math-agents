import OMAStatements.S_arxiv_2407_16358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_16358.main := by
  intro G
  constructor
  · rintro ⟨v, hv, h⟩ g hg
    obtain ⟨r, hr⟩ := h g hg
    have hgr : (g : ℂ) = r := mul_right_cancel₀ hv hr
    have hn : ‖(g : ℂ)‖ = 1 := Circle.norm_coe g
    rw [hgr, Complex.norm_real, Real.norm_eq_abs] at hn
    rcases abs_eq (zero_le_one) |>.1 hn with h1 | h1
    · left
      apply Circle.ext
      rw [hgr, h1]
      simp
    · right
      apply Circle.ext
      rw [hgr, h1]
      simp
  · intro h
    refine ⟨1, one_ne_zero, fun g hg => ?_⟩
    rcases h g hg with h1 | h1
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [h1]⟩
