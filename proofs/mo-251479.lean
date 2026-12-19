import OMAStatements.S_mo_251479
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV hC hK hT _ hTd hTb hpd hpb x δ hx hxd
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hTd hTb hU hx hxd
  have h2 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hpd hpb hV (hT hx) (hT hxd)
  have h3 : x + δ - x = δ := by abel
  rw [h3] at h1
  calc ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ := h2
    _ ≤ K * (C * ‖δ‖) := by gcongr
    _ = K * C * ‖δ‖ := by ring
