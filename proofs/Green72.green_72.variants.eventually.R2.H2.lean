import OMAReductions.R_Green72_green_72_variants_eventually_R2
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

theorem OMA.solution : OMA.R_Green72_green_72_variants_eventually_R2.H2 := by
  intro a b c h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show ((a.1 : ℝ), (a.2 : ℝ)) ∈
    ({((a.1 : ℝ), (a.2 : ℝ)), ((b.1 : ℝ), (b.2 : ℝ)), ((c.1 : ℝ), (c.2 : ℝ))} : Set (ℝ × ℝ)) by simp)).mp h
  obtain ⟨r, hr⟩ := hv ((b.1 : ℝ), (b.2 : ℝ)) (by simp)
  obtain ⟨s, hs⟩ := hv ((c.1 : ℝ), (c.2 : ℝ)) (by simp)
  have h1 : (b.1 : ℝ) - a.1 = r * v.1 := by
    have := congrArg Prod.fst hr
    simp at this
    linarith
  have h2 : (b.2 : ℝ) - a.2 = r * v.2 := by
    have := congrArg Prod.snd hr
    simp at this
    linarith
  have h3 : (c.1 : ℝ) - a.1 = s * v.1 := by
    have := congrArg Prod.fst hs
    simp at this
    linarith
  have h4 : (c.2 : ℝ) - a.2 = s * v.2 := by
    have := congrArg Prod.snd hs
    simp at this
    linarith
  have he : ((b.1 : ℝ) - a.1) * ((c.2 : ℝ) - a.2) =
      ((c.1 : ℝ) - a.1) * ((b.2 : ℝ) - a.2) := by
    rw [h1, h2, h3, h4]
    ring
  exact_mod_cast he
