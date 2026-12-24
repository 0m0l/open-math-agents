import OMAStatements.S_arxiv_1901_08393

theorem OMA.solution : type_of% @OMA.S_arxiv_1901_08393.main := by
  intro E _ _ energy load trial e d c C hc hC hsym henergy hload hdisc hex hgal
  have hdd : energy d d = load d := hgal d hdisc
  have hed : energy e d = load d := hex d
  have hde : energy d e = load d := by rw [hsym, hed]
  have hee : energy e e = load e := hex e
  have hsq : energy (e - d) (e - d) = load e - load d := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hee, hed, hde, hdd]; ring
  have hdne : d ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw, hw0⟩ := hload
    apply hw0
    rw [← hgal w hw]; simp
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hdne
  have h1 : 0 < load d := by
    rw [← hdd]
    have := (henergy d).1
    have : 0 < c * ‖d‖ ^ 2 := by positivity
    linarith [(henergy d).1]
  have h2 := (henergy (e - d)).1
  have h3 : 0 ≤ c * ‖e - d‖ ^ 2 := by positivity
  unfold OMA.S_arxiv_1901_08393.capacity
  refine ⟨by positivity, ?_, ?_, h2, (henergy (e - d)).2⟩
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · rw [hsq]; field_simp
