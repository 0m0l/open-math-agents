import OMAStatements.S_mo_440153

theorem OMA.solution : type_of% @OMA.S_mo_440153.main := by
  have hmap : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I)
      (nhdsWithin 0 {0}ᶜ) (nhdsWithin 1 {1}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
      have h0 : Filter.Tendsto (fun t : ℝ => (1 : ℂ) + (t : ℂ) * Complex.I) (nhds 0) (nhds 1) := by
        simpa using hcont.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      intro h1
      have hti : (t : ℂ) * Complex.I = 0 := by linear_combination h1
      have ht0 : (t : ℂ) = 0 := (mul_eq_zero.mp hti).resolve_right Complex.I_ne_zero
      exact ht (Complex.ofReal_eq_zero.mp ht0)
  have hw : Filter.Tendsto (fun t : ℝ => (t : ℂ) * Complex.I * riemannZeta (1 + (t : ℂ) * Complex.I))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have hcomp := riemannZeta_residue_one.comp hmap
    refine hcomp.congr fun t => ?_
    simp [Function.comp]
  have hnorm : Filter.Tendsto
      (fun t : ℝ => (‖(t : ℂ) * Complex.I * riemannZeta (1 + (t : ℂ) * Complex.I)‖ : ℂ))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun t : ℝ => ‖(t : ℂ) * Complex.I * riemannZeta (1 + (t : ℂ) * Complex.I)‖)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa using hw.norm
    have h2 : Filter.Tendsto
        (Complex.ofReal ∘ fun t : ℝ => ‖(t : ℂ) * Complex.I * riemannZeta (1 + (t : ℂ) * Complex.I)‖)
        (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp h1
    exact h2
  have hdiv := hw.div hnorm one_ne_zero
  rw [div_one] at hdiv
  exact hdiv
