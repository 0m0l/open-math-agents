import OMAStatements.S_mo_398196
import Mathlib
open OMA.S_mo_398196
private theorem pullZero {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (f : E → F) : pull f (0 : Form F k) = 0 := by
  funext x
  ext u
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_398196.main := by
  refine ⟨0, 0, rfl, contDiff_const, contDiff_const, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    simp [extDeriv, Pi.zero_def]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · rw [pullZero, pullZero, sub_zero]
    funext x
    simp [extDeriv, Pi.zero_def]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  · simp [pullZero]
  · intro g v hv h1 h2
    cases v with
    | mk a b => simp_all
  · intro h
    have hz := h (0,0) (1,0)
    have hn : ((1,0) : G) ≠ (0,0) := by norm_num
    exact hn (hz (by simp [rad]))
