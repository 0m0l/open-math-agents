import OMAReductions.R_Erdos1132_erdos_1132_parts_i_R1

-- Credit: @timlantin

theorem OMA.solution : OMA.R_Erdos1132_erdos_1132_parts_i_R1.H2 := by
  intro f hf ⟨k, hk⟩
  haveI : LocallyCompactSpace {t : ℝ // t ∈ Set.Ioo (-1 : ℝ) 1} :=
    (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).locallyCompactSpace
  haveI : Nonempty {t : ℝ // t ∈ Set.Ioo (-1 : ℝ) 1} := ⟨⟨0, by norm_num⟩⟩
  have hopen (m : ℕ) : IsOpen {t : {t : ℝ // t ∈ Set.Ioo (-1 : ℝ) 1} |
      ∃ n : ℕ, m ≤ n ∧ -(k : ℝ) < f n t.1} := by
    convert isOpen_iUnion fun n => isOpen_iUnion fun (_ : m ≤ n) =>
      (isOpen_Ioi (a := -(k : ℝ))).preimage ((hf n).comp continuous_subtype_val) using 1
    ext t
    simp
  obtain ⟨t, ht⟩ := (dense_iInter_of_isOpen_nat hopen hk).nonempty
  exact ⟨t.1, t.2, -(k : ℝ), Filter.frequently_atTop.2 (Set.mem_iInter.mp ht)⟩
