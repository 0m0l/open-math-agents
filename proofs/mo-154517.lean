import OMAStatements.S_mo_154517

open MeasureTheory Set OMA.S_mo_154517
open scoped ENNReal

private noncomputable def spread : Measure ℝ :=
  ENNReal.ofReal (1/4) • ((Measure.dirac 0 + Measure.dirac 1) +
    (Measure.dirac 1 + Measure.dirac 2))

private lemma finite_atoms (a : ℝ) (f : ℝ → ℝ) : Integrable f (Measure.dirac a) :=
  integrable_dirac (by simp)

private lemma spread_integrable (f : ℝ → ℝ) : Integrable f spread :=
  (((finite_atoms 0 f).add_measure (finite_atoms 1 f)).add_measure
    ((finite_atoms 1 f).add_measure (finite_atoms 2 f))).smul_measure ENNReal.ofReal_ne_top

private lemma spread_eval (f : ℝ → ℝ) :
    (∫ x, f x ∂spread) = (f 0 + f 1 + (f 1 + f 2))/4 := by
  unfold spread
  rw [integral_smul_measure,integral_add_measure
      ((finite_atoms 0 f).add_measure (finite_atoms 1 f))
      ((finite_atoms 1 f).add_measure (finite_atoms 2 f)),
    integral_add_measure (finite_atoms 0 f) (finite_atoms 1 f),
    integral_add_measure (finite_atoms 1 f) (finite_atoms 2 f)]
  norm_num [smul_eq_mul,ENNReal.toReal_ofReal]
  ring

private lemma median_at_one (μ : Measure ℝ)
    (h₁ : μ (Iio 1) < ENNReal.ofReal (1/2))
    (h₂ : μ (Ioi 1) < ENNReal.ofReal (1/2))
    (h₃ : IsMedian μ 1) (r : ℝ) : IsMedian μ r ↔ r = 1 := by
  refine ⟨fun h => ?_,fun e => e ▸ h₃⟩
  rcases lt_trichotomy r 1 with hlt | he | hgt
  · exact False.elim ((not_le_of_gt h₁) (h.1.trans
       (measure_mono (show Iic r ⊆ Iio (1:ℝ) from fun _ h' => lt_of_le_of_lt h' hlt))))
  · exact he
  · exact False.elim ((not_le_of_gt h₂) (h.2.trans
       (measure_mono (show Ici r ⊆ Ioi (1:ℝ) from fun _ h' => lt_of_lt_of_le hgt h'))))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by
  intro h
  have mass : IsProbabilityMeasure spread := by
    constructor
    norm_num [spread,Measure.smul_apply,Measure.add_apply,smul_eq_mul,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one]
    apply (ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num)).mp
    norm_num [ENNReal.toReal_add]
  have sup0 : ∀ᵐ x ∂spread, 0 ≤ x := by
    unfold spread
    apply Measure.ae_smul_measure
    simp [ae_add_measure_iff]
  have common : ∃ m, (∀ r, IsMedian (Measure.dirac (1:ℝ)) r ↔ r = m) ∧
      (∀ r, IsMedian spread r ↔ r = m) := by
    refine ⟨1,?_,?_⟩
    · apply median_at_one <;> norm_num [IsMedian,Measure.dirac_apply,Set.indicator,ENNReal.ofReal_div_of_pos]
    · apply median_at_one <;>
        norm_num [IsMedian,spread,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
          Measure.dirac_apply,Set.indicator,ENNReal.ofReal_div_of_pos]
      constructor <;> apply (ENNReal.toReal_le_toReal (by norm_num) (by norm_num)).mp <;> norm_num [ENNReal.toReal_add]
  have same : (∫ z : ℝ, z ∂Measure.dirac 1) = (∫ z : ℝ, z ∂spread) := by
    rw [spread_eval]; norm_num
  have fail := h 1 zero_lt_one (Measure.dirac 1) spread inferInstance mass (by simp)
    sup0 (finite_atoms 1 id) (spread_integrable id) same common 1 zero_le_one
  unfold expectedPopulation at fail
  rw [spread_eval] at fail
  norm_num at fail
