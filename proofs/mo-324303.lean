import OMAStatements.S_mo_324303
import Mathlib

/-!
The translation vector w has norm 1/2, so the triangle inequality gives the first claim; the derivative
of a translation is the identity; and a map equal to both the identity and the translation near 0
would force w = 0, contradicting its norm.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = 1/2 := by
    show ‖EuclideanSpace.single (0 : Fin 4) (1/2 : ℝ)‖ = 1/2
    norm_num
  refine ⟨fun y hy => ?_, fun y => (hasFDerivAt_id y).add_const w, ?_⟩
  · calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by rw [hw]; linarith
  · rintro ⟨φ, h1, h2⟩
    have h0 : ‖(0 : E)‖ < 1/4 := by norm_num
    have e : (0 : E) = 0 + w := (h1 0 h0).symm.trans (h2 0 h0)
    rw [zero_add] at e
    rw [← e, norm_zero] at hw
    norm_num at hw
