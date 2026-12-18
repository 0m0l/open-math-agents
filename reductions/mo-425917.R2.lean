import OMAStatements.S_mo_425917

/-! Credit: @bigdegenenergy. -/

namespace OMA.R_mo_425917_R2

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The uniform case: the two factors are uniform on `(0, 1/2)` and fair on `{0, 1/2}`.
The choice of a closed right endpoint for the first interval does not change its law. -/
def H1 : Prop :=
  let μ : Measure ℝ := (2 : ℝ≥0∞) • volume.restrict (Ioc 0 (1 / 2 : ℝ))
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac (1 / 2 : ℝ))
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∀ c : ℝ, μ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν ≠ Measure.dirac c) ∧
    μ.conv ν = betaMeasure 1 1

section UniformCase

private lemma beta_one_one : betaMeasure 1 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
  have hβ : beta 1 1 = 1 := by
    rw [beta, Real.Gamma_add_one (s := 1) one_ne_zero, Real.Gamma_one]
    norm_num
  have hpdf : betaPDF 1 1 = (Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hx' : 0 < x ∧ x < 1 := hx
      simp [betaPDF, betaPDFReal, hβ, hx, hx']
    · have hx' : ¬ (0 < x ∧ x < 1) := hx
      simp [betaPDF, betaPDFReal, hx, hx']
  rw [betaMeasure, hpdf, withDensity_indicator_one measurableSet_Ioo,
    restrict_Ioo_eq_restrict_Ioc]

private lemma translate_half :
    (volume.restrict (Ioc (0 : ℝ) (1 / 2))).map (fun x => x + 1 / 2) =
      volume.restrict (Ioc (1 / 2 : ℝ) 1) := by
  have hp : (fun x : ℝ => x + 1 / 2) ⁻¹' Ioc (1 / 2 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) := by
    ext x
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hm := (measurePreserving_add_right (volume : Measure ℝ) (1 / 2)).restrict_preimage
    (s := Ioc (1 / 2 : ℝ) 1) measurableSet_Ioc
  rw [hp] at hm
  exact hm.map_eq

/-- The two translated half-intervals tile the unit interval, with equal mixing weights. -/
theorem uniform_case : H1 := by
  let ρ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  let κ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 / 2 : ℝ)
  change IsProbabilityMeasure ((2 : ℝ≥0∞) • ρ) ∧
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • κ) ∧
    (∀ c : ℝ, (2 : ℝ≥0∞) • ρ ≠ Measure.dirac c) ∧
    (∀ c : ℝ, (2 : ℝ≥0∞)⁻¹ • κ ≠ Measure.dirac c) ∧
    ((2 : ℝ≥0∞) • ρ).conv ((2 : ℝ≥0∞)⁻¹ • κ) = betaMeasure 1 1
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2z : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hc : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel h2z h2t
  have : IsProbabilityMeasure ((2 : ℝ≥0∞) • ρ) := by
    constructor
    simp only [ρ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, hhalf, mul_comm (2 : ℝ≥0∞), hc]
  have : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • κ) := by
    constructor
    simpa [κ, Measure.smul_apply, smul_eq_mul, div_eq_mul_inv] using
      (ENNReal.add_halves (1 : ℝ≥0∞))
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro c h
    have he := congrArg (fun m : Measure ℝ => m {c}) h
    simp [ρ, Measure.smul_apply] at he
  · intro c h
    have he := congrArg (fun m : Measure ℝ => m ({0} : Set ℝ)) h
    have hv : ((2 : ℝ≥0∞)⁻¹ • κ) ({0} : Set ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      simp [κ, Measure.dirac_apply']
    change ((2 : ℝ≥0∞)⁻¹ • κ) ({0} : Set ℝ) = Measure.dirac c {0} at he
    rw [hv, Measure.dirac_apply' _ (measurableSet_singleton _)] at he
    by_cases hcz : c = 0 <;> simp [hcz] at he
  · have : SFinite κ := by dsimp [κ]; infer_instance
    rw [Measure.conv_smul_right, Measure.conv_smul_left, smul_smul, hc, one_smul]
    dsimp only [κ]
    rw [Measure.conv_add, Measure.conv_dirac_zero, Measure.conv_dirac, translate_half,
      beta_one_one]
    unfold ρ
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)]

end UniformCase

/-- The remaining parameters in the requested range. -/
def H2 : Prop :=
  ∀ α β : ℝ, 1 ≤ α → 1 ≤ β → (1 < α ∨ 1 < β) →
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure α β

theorem main : H1 → H2 → type_of% @OMA.S_mo_425917.main := by
  intro h₁ h₂ α β hα hβ
  by_cases ha : α = 1
  · by_cases hb : β = 1
    · subst α
      subst β
      exact ⟨_, _, h₁⟩
    · exact h₂ α β hα hβ (Or.inr (lt_of_le_of_ne hβ (Ne.symm hb)))
  · exact h₂ α β hα hβ (Or.inl (lt_of_le_of_ne hα (Ne.symm ha)))

end OMA.R_mo_425917_R2
