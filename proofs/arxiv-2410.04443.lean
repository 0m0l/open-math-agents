import OMAStatements.S_arxiv_2410_04443
import Mathlib

open MeasureTheory Filter Topology
open OMA.S_arxiv_2410_04443

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro H
  have hadm1 : (⟨0, 1, 0, 0, 1, 1⟩ : Parameters).Admissible := by
    unfold Parameters.Admissible
    norm_num
  have hadm2 : (⟨0, 2, 0, 0, 1, 1⟩ : Parameters).Admissible := by
    unfold Parameters.Admissible
    norm_num
  obtain ⟨est, hest⟩ := H 1 1 one_pos one_pos ⟨0, 1, 0, 0, 1, 1⟩ hadm1
  unfold AIGConsistent at hest
  have f1 := (hest ⟨0, 1, 0, 0, 1, 1⟩ hadm1).mono (fun y hy => hy.2)
  have f2 := (hest ⟨0, 2, 0, 0, 1, 1⟩ hadm2).mono (fun y hy => hy.2)
  have hpm : pathMeasure 1 1 ⟨0, 1, 0, 0, 1, 1⟩ = pathMeasure 1 1 ⟨0, 2, 0, 0, 1, 1⟩ := by
    simp [pathMeasure, drift]
  have hob : observations 1 ⟨0, 1, 0, 0, 1, 1⟩ = observations 1 ⟨0, 2, 0, 0, 1, 1⟩ := by
    funext z
    funext n
    simp [observations]
  have hL : observationLaw 1 1 ⟨0, 1, 0, 0, 1, 1⟩ = observationLaw 1 1 ⟨0, 2, 0, 0, 1, 1⟩ := by
    unfold observationLaw
    rw [hpm, hob]
  have hmeas : Measurable (observations 1 ⟨0, 1, 0, 0, 1, 1⟩) := by
    have hfun : observations 1 ⟨0, 1, 0, 0, 1, 1⟩ = fun z => z.2.2 := by
      funext z
      funext n
      simp [observations]
    rw [hfun]
    exact measurable_snd.comp measurable_snd
  haveI : IsProbabilityMeasure (pathMeasure 1 1 ⟨0, 1, 0, 0, 1, 1⟩) := by
    unfold pathMeasure
    infer_instance
  haveI : IsProbabilityMeasure (observationLaw 1 1 ⟨0, 1, 0, 0, 1, 1⟩) := by
    unfold observationLaw
    refine ⟨?_⟩
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  rw [← hL] at f2
  obtain ⟨y, hy1, hy2⟩ := (f1.and f2).exists
  have heq := tendsto_nhds_unique hy1 hy2
  have hc := congrArg (fun c => c.2.1) heq
  norm_num [Parameters.coordinates] at hc
