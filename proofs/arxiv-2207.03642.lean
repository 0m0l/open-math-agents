import OMAStatements.S_arxiv_2207_03642

open OMA.S_arxiv_2207_03642 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03642.main := by
  intro M J _ _ _ _ _ action σ τ hσ
  obtain ⟨hc, hs⟩ := hσ
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨hτ, h⟩
      refine ⟨hτ.mul hc, fun g h' => ?_⟩
      have h1 := h g h'
      simp only [OMA.S_arxiv_2207_03642.twist] at h1
      simp only [map_mul]
      rw [hs g h', h1]
      group
    · rintro ⟨hc2, h⟩
      have hτ : Continuous τ := by
        have : τ = fun g => (τ g * σ g) * (σ g)⁻¹ := by
          funext g; simp
        rw [this]
        exact hc2.mul hc.inv
      refine ⟨hτ, fun g h' => ?_⟩
      have h1 := h g h'
      simp only [map_mul] at h1
      rw [hs g h'] at h1
      simp only [OMA.S_arxiv_2207_03642.twist]
      rw [← mul_left_inj (σ g * (action g) (σ h')), h1]
      group
  · funext g x
    simp only [OMA.S_arxiv_2207_03642.twist]
    group
