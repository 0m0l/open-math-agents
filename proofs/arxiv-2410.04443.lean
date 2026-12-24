import OMAStatements.S_arxiv_2410_04443

open Filter MeasureTheory ProbabilityTheory OMA.S_arxiv_2410_04443
open scoped Topology

private def p1 : Parameters := ⟨0, 1, 0, 0, 1, 1⟩
private def p2 : Parameters := ⟨1, 1, 0, 0, 1, 1⟩

private lemma p1_adm : p1.Admissible := by
  simp [Parameters.Admissible, p1]

private lemma p2_adm : p2.Admissible := by
  simp [Parameters.Admissible, p2]

private lemma obs_law_eq (p : Parameters) (hslope : p.slope = 0) (hint : p.intercept = 0)
    (hsd : p.observationSD = 1) :
    observationLaw 1 1 p = Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) := by
  have hobs : observations 1 p = Prod.snd ∘ Prod.snd := by
    ext z n
    simp [observations, hslope, hint]
  rw [observationLaw, hobs, ← Measure.map_map measurable_snd measurable_snd]
  dsimp only [pathMeasure]
  rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  simp [hsd]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro hmain
  obtain ⟨estimate, hcons⟩ := hmain 1 1 zero_lt_one zero_lt_one p1 p1_adm
  have h1 := hcons p1 p1_adm
  have h2 := hcons p2 p2_adm
  have hlaw1 : observationLaw 1 1 p1 = Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) :=
    obs_law_eq p1 rfl rfl rfl
  have hlaw2 : observationLaw 1 1 p2 = Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) :=
    obs_law_eq p2 rfl rfl rfl
  rw [hlaw1] at h1
  rw [hlaw2] at h2
  have hboth := h1.and h2
  obtain ⟨y, ⟨_, ht1⟩, ⟨_, ht2⟩⟩ := hboth.exists
  have heq : p1.coordinates = p2.coordinates := tendsto_nhds_unique ht1 ht2
  have h01 : (0 : ℝ) = 1 := congrArg Prod.fst heq
  norm_num at h01
