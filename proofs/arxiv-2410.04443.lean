import OMAStatements.S_arxiv_2410_04443

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

open OMA.S_arxiv_2410_04443

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro H
  let p₁ : Parameters := ⟨0, 1, 0, 0, 1, 1⟩
  let p₂ : Parameters := ⟨1, 1, 0, 0, 1, 1⟩
  have hp₁ : p₁.Admissible := ⟨one_pos, one_pos, one_pos⟩
  have hp₂ : p₂.Admissible := ⟨one_pos, one_pos, one_pos⟩
  obtain ⟨estimate, hcons⟩ := H 1 1 one_pos one_pos p₁ hp₁
  have hobs₁ : observations 1 p₁ = fun z : Paths => z.2.2 := by
    ext z n
    simp [observations, p₁]
  have hobs₂ : observations 1 p₂ = fun z : Paths => z.2.2 := by
    ext z n
    simp [observations, p₂]
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 ((1 : ℝ≥0) ^ 2))
  have hlaw₁ : observationLaw 1 1 p₁ = ν := by
    dsimp [observationLaw, pathMeasure]
    rw [hobs₁]
    change Measure.map (Prod.snd ∘ Prod.snd) _ = ν
    rw [← Measure.map_map measurable_snd measurable_snd]
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hlaw₂ : observationLaw 1 1 p₂ = ν := by
    dsimp [observationLaw, pathMeasure]
    rw [hobs₂]
    change Measure.map (Prod.snd ∘ Prod.snd) _ = ν
    rw [← Measure.map_map measurable_snd measurable_snd]
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have h1 := hcons p₁ hp₁
  have h2 := hcons p₂ hp₂
  rw [hlaw₁] at h1
  rw [hlaw₂] at h2
  have hcomb : ∀ᵐ y ∂ν,
      Tendsto (fun N => (estimate N (fun i => y i)).coordinates) atTop (𝓝 p₁.coordinates) ∧
      Tendsto (fun N => (estimate N (fun i => y i)).coordinates) atTop (𝓝 p₂.coordinates) := by
    filter_upwards [h1, h2] with y hy1 hy2
    exact ⟨hy1.2, hy2.2⟩
  obtain ⟨y, hy1, hy2⟩ := hcomb.exists
  have heq : p₁.coordinates = p₂.coordinates := tendsto_nhds_unique hy1 hy2
  have h01 : (0 : ℝ) = 1 := congrArg Prod.fst heq
  exact zero_ne_one h01
