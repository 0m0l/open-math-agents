import OMAStatements.S_arxiv_2109_13835
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G _ dilate hdilate γ blowDown hγ scale hscale _ hlim
  refine Isometry.of_dist_eq fun t u => ?_
  have hmem : ∀ v ∈ ({t, u} : Set ℝ), v ∈ Set.Icc (min t u) (max t u) := by
    intro v hv
    rcases hv with rfl | rfl
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  have ht := (hlim (min t u) (max t u)).tendsto_at (hmem t (by simp))
  have hu := (hlim (min t u) (max t u)).tendsto_at (hmem u (by simp))
  have hd := ht.dist hu
  have hconst : ∀ n, dist (dilate (scale n)⁻¹ (γ (scale n * t)))
      (dilate (scale n)⁻¹ (γ (scale n * u))) = dist t u := by
    intro n
    have hs := hscale n
    rw [hdilate _ (inv_pos.2 hs), hγ.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos hs, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  simp only [hconst] at hd
  exact tendsto_nhds_unique hd tendsto_const_nhds
