import OMAStatements.S_mo_327137

/-!
Source: https://mathoverflow.net/questions/327137
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the base case of the bounded-domain statement quoted in the post. The unit disc (which is Bergman complete) is holomorphically convex: for every compact K in the disc, the holomorphically convex hull of K stays inside a closed disc of radius r < 1. The Bergman metric, general complex manifolds and the Kobayashi question itself are not formalized.
-/

open OMA.S_mo_327137

theorem OMA.solution : type_of% @OMA.S_mo_327137.main := by
  intro K hK hsub
  rcases K.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, by norm_num, fun z _ h => ?_⟩
    obtain ⟨w, hw, _⟩ := h id differentiableOn_id
    simp at hw
  · obtain ⟨w0, hw0, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    refine ⟨‖w0‖, by simpa using hsub hw0, fun z _ h => ?_⟩
    obtain ⟨w, hw, hle⟩ := h id differentiableOn_id
    exact le_trans (by simpa using hle) (isMaxOn_iff.mp hmax w hw)
