import OMAStatements.S_arxiv_2510_20533
import Mathlib
open OMA.S_arxiv_2510_20533 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_20533.main := by
  have hf : ∀ z ∈ Set.Ioo (0 : ℝ) 1, curvatureFactor z = 1 / (1 + Real.sqrt (1 - z)) := by
    intro z hz
    have h1 : 0 < 1 - z := by linarith [hz.2]
    have hs : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1.le
    have hs0 : 0 ≤ Real.sqrt (1 - z) := Real.sqrt_nonneg _
    unfold curvatureFactor
    rw [div_eq_div_iff hz.1.ne' (by positivity)]
    linear_combination (-1 : ℝ) * hs
  have hb : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 < curvatureFactor z ∧ curvatureFactor z < 1 := by
    intro z hz
    rw [hf z hz]
    have : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 (by linarith [hz.2])
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  refine ⟨?_, hb, ?_⟩
  · intro a ha b hb' hab
    rw [hf a ha, hf b hb']
    have : Real.sqrt (1 - b) < Real.sqrt (1 - a) :=
      Real.sqrt_lt_sqrt (by linarith [hb'.2]) (by linarith)
    apply one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · intro L R κ hL hR _hκ hκb
    have hI : (∫ s in (0 : ℝ)..L, curvatureFactor ((κ s * R) ^ 2)) ≤ L := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L) (C := 1)
        (f := fun s => curvatureFactor ((κ s * R) ^ 2)) (by
          intro s hs
          rw [Set.uIoc_of_le hL.le] at hs
          have hs' : s ∈ Set.Icc 0 L := Set.Ioc_subset_Icc_self hs
          obtain ⟨h1, h2⟩ := hκb s hs'
          have hz : (κ s * R) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [← sq_abs]
            exact ⟨by positivity, by nlinarith [abs_nonneg (κ s * R)]⟩
          obtain ⟨h3, h4⟩ := hb _ hz
          rw [Real.norm_eq_abs, abs_of_pos h3]; exact h4.le)
      rw [sub_zero, abs_of_pos hL, one_mul] at this
      exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)
    have hc : 0 ≤ 2 * Real.pi * R ^ 2 / L ^ 2 := by positivity
    calc 2 * Real.pi * R ^ 2 / L ^ 2 * (∫ s in (0 : ℝ)..L, curvatureFactor ((κ s * R) ^ 2))
        ≤ 2 * Real.pi * R ^ 2 / L ^ 2 * L := mul_le_mul_of_nonneg_left hI hc
      _ = 2 * Real.pi * R ^ 2 / L := by field_simp
