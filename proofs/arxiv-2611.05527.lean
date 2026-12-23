import OMAStatements.S_arxiv_2611_05527

open OMA.S_arxiv_2611_05527 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hconv x y H
  have hH : fderiv ℝ H x = fderiv ℝ F x + fderiv ℝ G x + L :=
    (((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)).fderiv
  have e : divergence H y x = divergence F y x + divergence G y x := by
    unfold divergence
    rw [hH]
    simp only [H, ContinuousLinearMap.add_apply, map_sub]
    ring
  refine ⟨e, ?_⟩
  have hGnn : 0 ≤ divergence G y x := by
    unfold divergence
    set φ : ℝ → ℝ := fun s => G (x + s • (y - x)) with hφ
    have hφc : ConvexOn ℝ Set.univ φ := by
      have h := hconv.comp_affineMap (AffineMap.lineMap x y)
      have hfun : G ∘ (AffineMap.lineMap x y : ℝ → EuclideanSpace ℝ (Fin d)) = φ := by
        funext s
        simp only [Function.comp_apply, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, φ]
        rw [add_comm]
      rw [hfun, Set.preimage_univ] at h
      exact h
    have hl : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hφd : HasDerivAt φ (fderiv ℝ G x (y - x)) 0 :=
      (hG x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have := hφc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hφd
    rw [slope_def_field] at this
    simp only [φ, one_smul, zero_smul, add_zero, sub_zero, div_one, add_sub_cancel] at this
    linarith
  linarith
