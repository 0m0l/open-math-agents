import OMAStatements.S_mo_251479

theorem OMA.solution : type_of% @OMA.S_mo_251479.main := by
  intro n E _ _ T p U V C K hU hV _ hK hMaps _ hDiffT hBoundT hDiffp hBoundp x δ hx hxδ
  have hT : ‖T (x + δ) - T x‖ ≤ C * ‖δ‖ := by
    simpa only [add_sub_cancel_left] using
      hU.norm_image_sub_le_of_norm_fderiv_le hDiffT hBoundT hx hxδ
  calc
    ‖p (T (x + δ)) - p (T x)‖ ≤ K * ‖T (x + δ) - T x‖ :=
      hV.norm_image_sub_le_of_norm_fderiv_le hDiffp hBoundp (hMaps hx) (hMaps hxδ)
    _ ≤ K * (C * ‖δ‖) := mul_le_mul_of_nonneg_left hT hK
    _ = K * C * ‖δ‖ := (mul_assoc K C ‖δ‖).symm
