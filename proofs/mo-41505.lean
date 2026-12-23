import OMAStatements.S_mo_41505
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41505.main := by
  intro f
  have hinj : Function.Injective f := by
    intro a b h
    simp only [f] at h
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective h
  refine ⟨contDiff_id.pow 3, fun g h hgh => ?_, ?_, ?_⟩
  · funext x
    exact hinj (congrFun hgh x)
  · have := hasDerivAt_pow 3 (0 : ℝ)
    simpa using this
  · intro h
    obtain ⟨c, hc, hd⟩ := h 0
    have := hasDerivAt_pow 3 (0 : ℝ)
    have e := hd.unique this
    simp at e
    exact hc e
