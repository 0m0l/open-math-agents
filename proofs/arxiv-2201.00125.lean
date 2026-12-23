import OMAStatements.S_arxiv_2201_00125

open OMA.S_arxiv_2201_00125

-- On a line every nonzero vector attains every functional's norm.
private lemma scalar_norm (f : ℝ →L[ℝ] ℝ) (v : ℝ) : ‖f v‖ = ‖f‖ * ‖v‖ := by
  rw [← (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.norm_map f, ← norm_mul]
  congr 1
  simpa [mul_comm] using f.map_smul v 1
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2201_00125.main) := by
  intro h
  have eqv := h ℝ ℝ 1 1 (by simp) (by decide) (by decide)
    (fun _ => 1) (fun _ => 1) (fun _ => 1/2) (by norm_num)
  have bal (v : Fin 1 → ℝ) : balanced 1 v 1 := fun i => by simp [Subsingleton.elim i 0]
  obtain ⟨f,v,c₀,_,_,hv⟩ := eqv.mpr ⟨1,1,1,by norm_num,by norm_num,by norm_num,bal _,bal _,bal _⟩
  obtain ⟨hf,hv',he⟩ := hv 0
  rw [scalar_norm, hf, hv'] at he
  norm_num at he
