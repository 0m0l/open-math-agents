import OMAStatements.S_mo_41505
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_41505.main := by
  intro f
  refine ⟨contDiff_id.pow 3, ?_, ?_, ?_⟩
  · intro g h e
    funext x
    have := congrFun e x
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective this
  · simpa using hasDerivAt_pow 3 (0:ℝ)
  · intro H
    obtain ⟨c, hc, hd⟩ := H 0
    have h0 : HasDerivAt f 0 0 := by simpa using hasDerivAt_pow 3 (0:ℝ)
    exact hc (hd.unique h0)
