import OMAStatements.S_mo_418175

open OMA.S_mo_418175

theorem OMA.solution : type_of% @OMA.S_mo_418175.main := by
  let h : ℝ × ℝ → ℝ := fun z => z.1 + z.2
  have hx : dx h = fun _ => 1 := by
    funext z
    simp [dx, h, deriv_add_const, deriv_id'']
  have hy : dy h = fun _ => 1 := by
    funext z
    simp [dy, h, deriv_const_add, deriv_id'']
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro n
    exact contDiff_fst.add contDiff_snd
  · intro z
    rw [hx, hy]
    simp [dx, dy]
  · intro x
    rw [hx, hy]
    simp
  · intro hd
    have hg : DifferentiableAt ℝ (fun t : ℝ => ((0 : ℝ), t)) 0 :=
      DifferentiableAt.prodMk (differentiableAt_const (0 : ℝ)) differentiableAt_id
    have hc := hd.comp 0 hg
    apply not_differentiableAt_abs_zero
    simpa [Function.comp_def, evenReflection, h] using hc
