import OMAStatements.S_mo_41855
import Mathlib
-- Credit: @pankajarm

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace OMA.X177w5B

open OMA.S_mo_41855

variable {α : Type*} [MeasurableSpace α]

theorem part2 (μ : Measure α) [IsFiniteMeasure μ] (hV : 0 < μ.real univ)
    (π : Measure α) [IsProbabilityMeasure π] (v : ℝ) :
    (∀ f : α → ℝ, Integrable f μ → (∫ x, f x ∂μ) = v * (∫ x, f x ∂π)) ↔
      v = μ.real univ ∧ π = stationaryLaw μ (fun _ => 1) := by
  have hst : stationaryLaw μ (fun _ => (1:ℝ)) = ENNReal.ofReal (1 / μ.real univ) • μ := by
    unfold stationaryLaw normalizer
    rw [withDensity_const]
    simp
  rw [hst]
  constructor
  · intro h
    have h1 := h (fun _ => 1) (integrable_const 1)
    simp at h1
    refine ⟨h1.symm, ?_⟩
    ext s hs
    have h2 := h (s.indicator 1) ((integrable_const (1:ℝ)).indicator hs)
    rw [integral_indicator_one hs, integral_indicator_one hs] at h2
    rw [Measure.smul_apply, smul_eq_mul, ← ofReal_measureReal (s := s) (μ := μ),
      ← ofReal_measureReal (s := s) (μ := π), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [h2, ← h1]
    field_simp
  · rintro ⟨rfl, rfl⟩ f _
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    field_simp

theorem dens (μ : Measure α) (q : α → ℝ) (hq : Measurable q) (Z : ℝ) (g : α → ℝ) :
    (Integrable g (μ.withDensity fun x => ENNReal.ofReal (q x / Z)) ↔
      Integrable (fun x => max (q x / Z) 0 * g x) μ) ∧
    (∫ x, g x ∂ (μ.withDensity fun x => ENNReal.ofReal (q x / Z))) =
      ∫ x, max (q x / Z) 0 * g x ∂μ := by
  have hm : Measurable fun x => ENNReal.ofReal (q x / Z) :=
    ENNReal.measurable_ofReal.comp (hq.div_const Z)
  have hlt : ∀ᵐ x ∂μ, ENNReal.ofReal (q x / Z) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integrable_withDensity_iff_integrable_smul' hm hlt,
    integral_withDensity_eq_integral_toReal_smul hm hlt]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  simp

theorem part1 (μ : Measure α) (q : α → ℝ)
    (hq : Measurable q) (hqi : Integrable q μ) (hpos : ∀ᵐ x ∂μ, 0 < q x)
    (hZ : 0 < normalizer μ q) :
      IsProbabilityMeasure (stationaryLaw μ q) ∧
      ∀ (f : α → ℝ), Integrable f μ →
        Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
        (∫ x, f x / q x ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) / normalizer μ q ∧
        (∀ᵐ x ∂μ, f x = (normalizer μ q * (f x / q x)) * (q x / normalizer μ q)) ∧
        Integrable (fun x => normalizer μ q * (f x / q x)) (stationaryLaw μ q) ∧
        (∫ x, normalizer μ q * (f x / q x) ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) ∧
        ∀ (sample : ℕ → α),
          Tendsto (sampleMean sample (fun x => f x / q x)) atTop
            (𝓝 (∫ x, f x / q x ∂ stationaryLaw μ q)) →
          Tendsto (fun n => normalizer μ q * sampleMean sample (fun x => f x / q x) n)
            atTop (𝓝 (∫ x, f x ∂μ)) ∧
          ∀ (r : α → ℝ), Integrable r μ → (∫ x, r x ∂μ) = 1 →
            Tendsto (sampleMean sample (fun x => r x / q x)) atTop
              (𝓝 (∫ x, r x / q x ∂ stationaryLaw μ q)) →
            (∀ᶠ n in atTop, 0 < sampleMean sample (fun x => r x / q x) n) ∧
            Tendsto
              (fun n => sampleMean sample (fun x => f x / q x) n /
                sampleMean sample (fun x => r x / q x) n)
              atTop (𝓝 (∫ x, f x ∂μ)) := by
  set Z := normalizer μ q with hZdef
  have hZne : Z ≠ 0 := hZ.ne'
  -- key: for any integrable f, f/q is integrable wrt the law, with integral ∫ f / Z
  have key : ∀ f : α → ℝ, Integrable f μ →
      Integrable (fun x => f x / q x) (stationaryLaw μ q) ∧
      (∫ x, f x / q x ∂ stationaryLaw μ q) = (∫ x, f x ∂μ) / Z := by
    intro f hf
    have hae : (fun x => max (q x / Z) 0 * (f x / q x)) =ᵐ[μ] fun x => f x / Z := by
      filter_upwards [hpos] with x hx
      rw [max_eq_left (by positivity)]
      field_simp
    obtain ⟨h1, h2⟩ := dens μ q hq Z (fun x => f x / q x)
    refine ⟨?_, ?_⟩
    · unfold stationaryLaw
      rw [h1]
      exact (hf.div_const Z).congr hae.symm
    · unfold stationaryLaw
      rw [h2, integral_congr_ae hae, integral_div]
  refine ⟨⟨?_⟩, ?_⟩
  · unfold stationaryLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hqi.div_const Z)]
    · rw [integral_div]
      change ENNReal.ofReal (Z / Z) = 1
      rw [div_self hZne, ENNReal.ofReal_one]
    · filter_upwards [hpos] with x hx
      exact (div_pos hx hZ).le
  intro f hf
  obtain ⟨hfi, hfint⟩ := key f hf
  have hfZ : (∫ x, Z * (f x / q x) ∂ stationaryLaw μ q) = ∫ x, f x ∂μ := by
    rw [integral_const_mul, hfint]; field_simp
  refine ⟨hfi, hfint, ?_, hfi.const_mul Z, hfZ, ?_⟩
  · filter_upwards [hpos] with x hx
    have : q x ≠ 0 := hx.ne'
    field_simp
  intro sample hs
  have hlim1 : Tendsto (fun n => Z * sampleMean sample (fun x => f x / q x) n)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
    have := hs.const_mul Z
    rwa [hfint, mul_div_cancel₀ _ hZne] at this
  refine ⟨hlim1, ?_⟩
  intro r hr hr1 hrs
  obtain ⟨_, hrint⟩ := key r hr
  rw [hrint, hr1] at hrs
  have hpos' : (0:ℝ) < 1 / Z := by positivity
  refine ⟨hrs.eventually (lt_mem_nhds hpos'), ?_⟩
  have := hs.div hrs hpos'.ne'
  rw [hfint] at this
  rw [div_div_div_cancel_right₀ hZne, div_one] at this
  exact this

end OMA.X177w5B

theorem OMA.solution : type_of% @OMA.S_mo_41855.main := by
  intro α _
  exact ⟨fun μ q hq hqi hpos hZ => OMA.X177w5B.part1 μ q hq hqi hpos hZ,
    fun μ _ hV π _ v => OMA.X177w5B.part2 μ hV π v⟩
