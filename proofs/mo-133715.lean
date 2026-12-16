import OMAStatements.S_mo_133715
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_133715

theorem OMA.solution : type_of% @OMA.S_mo_133715.main := by
  intro X _ _ A F x hFclosed hFbdry ⟨f, hfA, hfx, hflt⟩
  by_contra hxF
  have h1 : (1 : ℝ) ≤ sSup ((fun w => ‖f w‖) '' F) := by
    have := hFbdry f hfA x
    rwa [hfx, norm_one] at this
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · simp at h1
    linarith
  · have hcont : ContinuousOn (fun w : X => ‖f w‖) F :=
      (continuous_norm.comp f.continuous).continuousOn
    obtain ⟨y, hyF, hymax⟩ := hFclosed.isCompact.exists_isMaxOn hFne hcont
    have hsup_le : sSup ((fun w => ‖f w‖) '' F) ≤ ‖f y‖ := by
      apply csSup_le (hFne.image _)
      rintro _ ⟨w, hwF, rfl⟩
      exact hymax hwF
    have hyx : y ≠ x := fun h => hxF (h ▸ hyF)
    have hlt : ‖f y‖ < 1 := hflt y hyx
    linarith
