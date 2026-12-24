import OMAStatements.S_mo_377691

open OMA.S_mo_377691

theorem OMA.solution : type_of% @OMA.S_mo_377691.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => Complex.continuous_conj.comp ((continuous_apply i).comp continuous_fst)
    · exact Continuous.subtype_mk (continuous_neg.comp (continuous_subtype_val.comp continuous_snd)) _
  · rintro ⟨z, ⟨x, hx⟩⟩
    ext i
    · simp [doldInvolution]
    · simp [doldInvolution]
  · rintro ⟨z, ⟨x, hx⟩⟩ h
    have hneg : -x = x := congrArg (fun p : (Fin 3 → ℂ) × S1 => p.2.1) h
    have hx0 : x = 0 := by
      have h2 : (2 : ℂ) * x = 0 := by
        calc (2 : ℂ) * x = x + x := two_mul x
          _ = -x + x := by rw [hneg]
          _ = 0 := neg_add_cancel x
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hx0, norm_zero] at hx
    exact zero_ne_one hx
  · intro c z x
    funext i
    simp [doldInvolution, star_mul']
