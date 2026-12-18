import OMAStatements.S_mo_510557

open OMA.S_mo_510557

theorem OMA.solution : type_of% @OMA.S_mo_510557.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ g K hsym hnondeg hK2 hanti
    constructor
    · intro u v
      have h1 := hanti u (K v)
      rw [hK2 v] at h1
      rw [h1, hsym u (K v)]
    · intro u hu
      have hKu : K u = 0 := hnondeg (K u) hu
      have h1 := congr_arg K hKu
      rw [hK2 u, map_zero] at h1
      exact h1
  · decide
  · intro Ω _ isForm d int6 hmul hleib hstokes hH2 ω hω2 hdω
    obtain ⟨α, hα1, hdα⟩ := hH2 ω hω2 hdω
    have hω4 : isForm 4 (ω * ω) := hmul hω2 hω2
    have hη5 : isForm 5 (α * (ω * ω)) := hmul hα1 hω4
    have hdω2 : d (ω * ω) = 0 := by
      rw [hleib hω2]
      simp [hdω]
    have hdη : d (α * (ω * ω)) = ω * ω * ω := by
      rw [hleib hα1]
      simp [hdα, hdω2, mul_assoc]
    have hint0 : int6 (ω * ω * ω) = 0 := by
      rw [← hdη]
      exact hstokes (α * (ω * ω)) hη5
    exact ⟨hint0, by rw [hint0]; exact lt_irrefl 0⟩
