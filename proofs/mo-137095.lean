import OMAStatements.S_mo_137095

open OMA.S_mo_137095

theorem OMA.solution : type_of% @OMA.S_mo_137095.main := by
  intro N w hN _ _ _ hmax hnorm _
  have hc (i : Fin N) : coordinateDeriv i w 0 = 0 := by
    unfold coordinateDeriv
    apply IsLocalMax.deriv_eq_zero
    apply Filter.Eventually.of_forall
    intro t
    simpa using hmax (t • Pi.single i (1 : ℝ))
  intro hm
  have hz : dilationMode w 0 = 0 := by
    refine Submodule.span_induction (p := fun f _ => f 0 = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      exact hc i
    · rfl
    · intro f g _ _ hf hg
      change f 0 + g 0 = 0
      rw [hf, hg, add_zero]
    · intro a f _ hf
      change a * f 0 = 0
      rw [hf, mul_zero]
  have hd : dilationMode w 0 = ((N : ℝ) - 2) / 2 := by
    unfold dilationMode dilated
    simp only [smul_zero, hnorm, mul_one]
    change deriv (fun scale : ℝ => scale ^ (((N : ℝ) - 2) / 2)) 1 = _
    rw [Real.deriv_rpow_const, Real.one_rpow, mul_one]
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith
