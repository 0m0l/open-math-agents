import OMAStatements.S_mo_133715
import Mathlib

/-- If x were outside F, the continuous function |f| would attain its maximum over the compact set F at a point y ≠ x, giving 1 = |f x| ≤ |f y| < 1; an empty F would force |f x| ≤ 0. -/
theorem OMA.solution : type_of% @OMA.S_mo_133715.main := by
  intro X _ _ A F x hF hbd ⟨f, hfA, hfx, hf⟩
  by_contra hx
  have h1 := hbd f hfA x
  rw [hfx, norm_one] at h1
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [Set.image_empty, Real.sSup_empty] at h1
    linarith
  · obtain ⟨y, hy, hmax⟩ := hF.isCompact.exists_isMaxOn hne (f.continuous.norm.continuousOn)
    have h2 : sSup ((fun w => ‖f w‖) '' F) ≤ ‖f y‖ := by
      apply csSup_le (hne.image _)
      rintro _ ⟨w, hw, rfl⟩
      exact hmax hw
    have h3 := hf y (fun h => hx (h ▸ hy))
    linarith
