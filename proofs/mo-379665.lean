import OMAStatements.S_mo_379665

/-!
Source: https://mathoverflow.net/questions/379665
Credit: @Kay0k1

Straight unobstructed head-on shot for unit balls along the horizontal axis. A clear strip excludes other collisions on both paths. Normal velocity transfer stops the cue strictly before the pocket. No universal separation threshold.
-/

open OMA.S_mo_379665

theorem OMA.solution : type_of% @OMA.S_mo_379665.main := by
  intro a b p v S hab hp hv hs
  refine ⟨(b-2-a)/v, (p-b)/v, div_pos (by linarith) hv, div_pos (by linarith) hv, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · intro t _ ht
    linarith [(lt_div_iff₀ hv).mp ht]
  · intro t ht
    constructor <;> nlinarith
  · intro w hw x
    linarith [hs w hw, sq_nonneg (x-w.1)]
