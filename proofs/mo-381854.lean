import OMAStatements.S_mo_381854
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  intro h
  let P : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)
  have : IsProbabilityMeasure P := ⟨by simp [P]⟩
  let X : (Fin 1 → ℝ) → ℝ → ℝ := fun t => Set.indicator {t 0} (fun _ => (1:ℝ))
  have hXm : ∀ t, Measurable (X t) := fun t =>
    measurable_const.indicator (measurableSet_singleton _)
  have hae : ∀ t, (fun _ => (0:ℝ)) =ᵐ[P] X t := by
    intro t
    have h0 : P {t 0} = 0 := measure_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    show (0:ℝ) = Set.indicator {t 0} (fun _ => (1:ℝ)) ω
    rw [Set.indicator_of_notMem hω]
  have hZ : IsGaussianProcess (fun (_ : Fin 1 → ℝ) (_ : ℝ) => (0:ℝ)) P := by
    constructor
    intro I
    constructor
    rw [Measure.map_const, measure_univ, one_smul]
    infer_instance
  have hX : IsGaussianProcess X P := hZ.congr hae
  have hY := (h 1 ℝ P X hXm hX).2 ⟨fun _ _ => 0, fun _ => measurable_const,
    fun t => (hae t).symm, Filter.Eventually.of_forall (fun _ => continuous_const)⟩
  have hdisc : ∀ ω : ℝ, ¬ Continuous (fun t => X t ω) := by
    intro ω hc
    have hc2 : Continuous (fun s : ℝ => X (fun _ => s) ω) :=
      hc.comp (continuous_pi fun _ => continuous_id)
    have hopen : IsOpen ((fun s : ℝ => X (fun _ => s) ω) ⁻¹' {y | (1:ℝ)/2 < y}) :=
      (isOpen_lt continuous_const continuous_id).preimage hc2
    have hpre : ((fun s : ℝ => X (fun _ => s) ω) ⁻¹' {y | (1:ℝ)/2 < y}) = {ω} := by
      ext s
      by_cases hs : s = ω
      · subst hs; simp [X]; norm_num
      · have : ω ≠ s := fun e => hs e.symm
        simp [X, this, hs]
    rw [hpre] at hopen
    exact not_isOpen_singleton ω hopen
  rw [ae_iff] at hY
  simp only [hdisc, not_false_eq_true, Set.ofPred_true, measure_univ] at hY
  exact one_ne_zero hY
