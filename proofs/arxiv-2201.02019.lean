import OMAStatements.S_arxiv_2201_02019

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019.main := by
  intro k hk
  unfold OMA.S_arxiv_2201_02019.p
  refine ⟨fun i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩,
    fun i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7 => ⟨fun h => ?_, ?_⟩⟩
  · have := Int.natCast_nonneg i₁; have := Int.natCast_nonneg i₂
    zify at *
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 2 * (j₂ : ℤ) - i₂ - (2 * j₁ - i₁) := ⟨_, rfl⟩
    have e : (i₁ : ℤ) - i₂ = (2 * k + 1) * d := by rw [hd]; linarith
    obtain rfl : d = 0 := by rcases lt_trichotomy d 0 with _ | _ | _ <;> nlinarith
    omega
  · have := Int.natCast_nonneg i₂
    zify at *
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 2 * (j₂ : ℤ) - i₂ - (2 * j₁ - i₁) := ⟨_, rfl⟩
    have e : (i₁ : ℤ) - i₂ = (2 * k + 1) * d := by rw [hd]; linarith
    have : 0 ≤ d := by nlinarith
    have : d < 2 := by nlinarith
    interval_cases d <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · rfl
    all_goals push_cast; ring
