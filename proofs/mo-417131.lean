import OMAStatements.S_mo_417131

open OMA.S_mo_417131

theorem OMA.solution : type_of% @OMA.S_mo_417131.main := by
  rintro ⟨V, hV, hdeck, h1, hunit⟩
  set f : Plane → ℝ := fun p => (V p).2 with hfdef
  have hf : Continuous f := continuous_snd.comp hV
  have hsq : ∀ p, f p ^ 2 = 1 := by
    intro p
    have := hunit p
    rw [h1 p] at this
    simpa [hfdef] using this
  have hb : f (deck 0) = - f 0 := by
    have := hdeck 0
    simp only [hfdef, this, linearPart]
  rcases le_total (f 0) 0 with h | h
  · have hmem : (0:ℝ) ∈ Set.Icc (f 0) (f (deck 0)) := ⟨h, by rw [hb]; linarith⟩
    obtain ⟨c, hc⟩ := intermediate_value_univ (0:Plane) (deck 0) hf hmem
    have := hsq c
    rw [hc] at this
    norm_num at this
  · have hmem : (0:ℝ) ∈ Set.Icc (f (deck 0)) (f 0) := ⟨by rw [hb]; linarith, h⟩
    obtain ⟨c, hc⟩ := intermediate_value_univ (deck 0) (0:Plane) hf hmem
    have := hsq c
    rw [hc] at this
    norm_num at this
