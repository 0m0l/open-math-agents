import OMAStatements.S_mo_41505

open OMA.S_mo_41505

theorem OMA.solution : type_of% @OMA.S_mo_41505.main := by
  dsimp only
  have hd : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    have hp := (hasDerivAt_id (0 : ℝ)).pow 3
    norm_num at hp
    exact hp
  refine ⟨contDiff_id.pow 3, ?_, hd, ?_⟩
  · intro g h heq
    funext x
    have hc := congrFun heq x
    change g x ^ 3 = h x ^ 3 at hc
    have hf : (g x - h x) * ((g x)^2 + g x * h x + (h x)^2) = 0 := by
      calc
        _ = (g x)^3 - (h x)^3 := by ring
        _ = 0 := sub_eq_zero.mpr hc
    rcases mul_eq_zero.mp hf with hsub | hquad
    · exact sub_eq_zero.mp hsub
    · by_contra hne
      nlinarith [sq_nonneg (g x + h x), sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]
  · intro hall
    obtain ⟨c, hc, hdc⟩ := hall 0
    exact hc (hdc.unique hd)
