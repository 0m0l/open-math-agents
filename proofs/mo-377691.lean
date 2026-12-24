import OMAStatements.S_mo_377691

open OMA.S_mo_377691

theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold doldInvolution
    exact (continuous_pi fun i => ((continuous_apply i).comp continuous_fst).star).prodMk
      ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)
  · rintro ⟨z, x⟩
    exact Prod.ext (funext fun i => star_star (z i)) (Subtype.ext (neg_neg x.val))
  · intro p h
    have e : -p.2.val = p.2.val := congrArg (fun q => q.2.val) h
    have hz : (2 : ℂ) * p.2.val = 0 := by
      rw [two_mul, ← neg_add_cancel p.2.val, e]
    have hn := p.2.property
    rw [(mul_eq_zero.mp hz).resolve_left two_ne_zero, norm_zero] at hn
    exact zero_ne_one hn
  · intro c z x
    funext i
    exact star_mul' c (z i)
