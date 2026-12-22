import OMAStatements.S_mo_420637

open MvPolynomial OMA.S_mo_420637

theorem OMA.solution : type_of% @OMA.S_mo_420637.main := by
  have hall : ∀ v : Mat, v ∈ zariskiClosure (orbit 1) := by
    intro v f hf
    set D : MvPolynomial (Fin 2 × Fin 2) ℂ := X (0,0) * X (1,1) - X (0,1) * X (1,0) with hD
    have hDe : ∀ w : Mat, MvPolynomial.eval (fun ij => w ij.1 ij.2) D = w.det := by
      intro w; simp [hD, Matrix.det_fin_two]
    have hfD : f * D = 0 := by
      apply MvPolynomial.funext
      intro x
      let w : Mat := Matrix.of fun i j => x (i, j)
      have hx : x = fun ij => w ij.1 ij.2 := by funext ij; rfl
      rw [hx, map_mul, map_zero, hDe]
      by_cases h : w.det = 0
      · simp [h]
      · have hu : IsUnit w := (Matrix.isUnit_iff_isUnit_det w).mpr (isUnit_iff_ne_zero.mpr h)
        obtain ⟨g, hg⟩ := hu
        rw [hf w (by unfold orbit; exact ⟨g, by simp [hg]⟩), zero_mul]
    have hD0 : D ≠ 0 := by
      intro h0
      have := hDe 1
      rw [h0, map_zero] at this
      simp at this
    have hf0 : f = 0 := (mul_eq_zero.mp hfD).resolve_right hD0
    rw [hf0, map_zero]
  refine ⟨hall 0, fun t => !![-t, 1; 0, 0], fun t => hall _, ?_⟩
  intro s t h
  unfold orbit at h
  obtain ⟨g, hg⟩ := h
  have h1 := congrFun (congrFun hg 0) 0
  have h2 := congrFun (congrFun hg 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  rw [h2] at h1
  simpa using h1
