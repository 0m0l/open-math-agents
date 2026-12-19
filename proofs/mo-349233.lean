import OMAStatements.S_mo_349233

open OMA.S_mo_349233

theorem OMA.solution : type_of% @OMA.S_mo_349233.main := by
  refine ⟨contDiff_snd.prodMk contDiff_fst.neg, ?_, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simp [Prod.dist_eq, dist_neg_neg, max_comm]
  · refine ⟨Real.sin, Real.cos, (fun _ => 0), (fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      exact ⟨Real.hasDerivAt_sin t, Real.hasDerivAt_cos t⟩
    · intro t
      simp only [neg_zero]
      exact ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩
    · exact Real.sin_zero
    · exact Real.cos_pi_div_two
    · rfl
    · rfl
    · intro h
      have hh := congrFun h 0
      simp at hh
  · rintro ⟨x, y, h, hx, hy⟩
    have hd (t : ℝ) : HasDerivAt (fun s => x s * Real.cos s - y s * Real.sin s) 0 t := by
      have e : y t * Real.cos t + x t * (-Real.sin t) -
          ((-x t) * Real.sin t + y t * Real.cos t) = 0 := by ring
      simpa only [e] using (((h t).1.fun_mul (Real.hasDerivAt_cos t)).fun_sub
        ((h t).2.fun_mul (Real.hasDerivAt_sin t)))
    have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) (0 : ℝ) (Real.pi / 2)
    simp [hx, hy] at hc
