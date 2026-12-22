import OMAStatements.S_mo_419577
open OMA.S_mo_419577
open MeasureTheory
namespace OMAAux_S_mo_419577
open MeasureTheory
theorem main_aux : ¬ (∀ (X : Set (ℝ → ℝ)) (N : (ℝ → ℝ) → ℝ), IsQBFS X N →
    ∃ p : ℝ, 0 < p ∧ ∀ f ∈ X, MemLp f (ENNReal.ofReal p) μ01) := by
  intro H
  let w : ℝ → ENNReal := fun x => ENNReal.ofReal (Real.exp (-|x⁻¹|))
  have hwm : Measurable w :=
    (Real.measurable_exp.comp (measurable_inv.abs.neg)).ennreal_ofReal
  have hw0 : ∀ x, w x ≠ 0 := fun x => by
    simp only [w, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have hw1 : ∀ x, w x ≤ 1 := fun x => by
    simp only [w]
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (abs_nonneg _)
  set ν := μ01.withDensity w with hν
  have h1 : ν ≪ μ01 := withDensity_absolutelyContinuous _ _
  have h2 : μ01 ≪ ν := withDensity_absolutelyContinuous' hwm.aemeasurable
    (Filter.Eventually.of_forall hw0)
  have hνle : ν ≤ μ01 := by
    have : ν ≤ μ01.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall hw1)
    rwa [withDensity_one] at this
  have : IsFiniteMeasure ν := ⟨lt_of_le_of_lt (hνle _) (measure_lt_top μ01 _)⟩
  have hae : ∀ f g : ℝ → ℝ, f =ᵐ[ν] g ↔ f =ᵐ[μ01] g := fun f g =>
    ⟨fun h => h2.ae_le h, fun h => h1.ae_le h⟩
  have hsm : ∀ f : ℝ → ℝ, AEStronglyMeasurable f μ01 ↔ AEStronglyMeasurable f ν := fun f =>
    ⟨fun h => h.mono_ac h1, fun h => h.mono_ac h2⟩
  let X : Set (ℝ → ℝ) := {f | MemLp f 1 ν}
  let N : (ℝ → ℝ) → ℝ := fun f => (eLpNorm f 1 ν).toReal
  have tri : ∀ f g : ℝ → ℝ, f ∈ X → g ∈ X → N (f + g) ≤ N f + N g := by
    intro f g hf hg
    have h := eLpNorm_add_le hf.1 hg.1 (le_refl (1 : ENNReal))
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
    rwa [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at this
  have hX : IsQBFS X N := by
    refine ⟨fun f hf => (hsm f).mpr hf.1, MemLp.zero, fun f hf g hg => hf.add hg,
      fun c f hf => hf.const_smul c, fun f _ => ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      simp only [N]
      rw [ENNReal.toReal_eq_zero_iff, or_iff_left hf.eLpNorm_ne_top,
        eLpNorm_eq_zero_iff hf.1 one_ne_zero, hae]
    · intro c f _
      simp only [N]
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp
    · exact ⟨1, le_rfl, fun f hf g hg => by rw [one_mul]; exact tri f g hf hg⟩
    · intro f hf g hg hle
      have hg' := (hsm g).mp hg
      have hle' : ∀ᵐ x ∂ν, ‖g x‖ ≤ ‖f x‖ := h1.ae_le hle
      exact ⟨MemLp.mono hf hg' hle', ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_ae hle')⟩
    · intro u hu hcau
      let U : ℕ → Lp ℝ 1 ν := fun n => (hu n).toLp (u n)
      have hd : ∀ m n, dist (U m) (U n) = N (u m - u n) := by
        intro m n
        rw [dist_eq_norm]
        show ‖(hu m).toLp (u m) - (hu n).toLp (u n)‖ = _
        rw [← MemLp.toLp_sub, Lp.norm_toLp]
      have hC : CauchySeq U := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨M, hM⟩ := hcau ε hε
        exact ⟨M, fun m hm n hn => by rw [hd]; exact hM m hm n hn⟩
      obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hC
      refine ⟨G, Lp.memLp G, ?_⟩
      have e : ∀ n, N (u n - ⇑G) = dist (U n) G := by
        intro n
        rw [Lp.dist_def]
        simp only [N]
        congr 1
        refine eLpNorm_congr_ae ?_
        filter_upwards [(hu n).coeFn_toLp] with x hx
        simp only [Pi.sub_apply, U, hx]
      simp only [e]
      exact tendsto_iff_dist_tendsto_zero.mp hG
    · exact memLp_const 1
  obtain ⟨p, hp, h⟩ := H X N hX
  let f : ℝ → ℝ := fun x => Real.exp (x⁻¹ / 2)
  have hfm : Measurable f := Real.measurable_exp.comp (measurable_inv.div_const 2)
  have hIoc : ∀ᵐ x ∂μ01, x ∈ Set.Ioc (0:ℝ) 1 := by
    have : μ01 = volume.restrict (Set.Ioc (0:ℝ) 1) := (Measure.restrict_congr_set Ioc_ae_eq_Icc).symm
    rw [this]
    exact ae_restrict_mem measurableSet_Ioc
  have hfX : f ∈ X := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm, hν,
      lintegral_withDensity_eq_lintegral_mul _ hwm hfm.enorm]
    have : ∫⁻ x, (w * fun x => ‖f x‖ₑ) x ∂μ01 ≤ ∫⁻ _, 1 ∂μ01 := by
      refine lintegral_mono_ae ?_
      filter_upwards [hIoc] with x hx
      have hx0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.1.le
      simp only [Pi.mul_apply, w, f]
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ENNReal.ofReal_le_one, Real.exp_le_one_iff, abs_of_nonneg hx0]
      linarith
    refine lt_of_le_of_lt this ?_
    rw [lintegral_one]
    exact measure_lt_top _ _
  have hm := h f hfX
  have hint := hm.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hint
  have hinv : Integrable (fun x : ℝ => x⁻¹) μ01 := by
    have : Integrable (fun x : ℝ => (p/2) * x⁻¹) μ01 := by
      refine hint.mono' (measurable_inv.const_mul _).aestronglyMeasurable ?_
      filter_upwards [hIoc] with x hx
      have hx0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx.1.le
      have h0 : 0 ≤ p / 2 * x⁻¹ := mul_nonneg (by linarith) hx0
      rw [Real.norm_of_nonneg h0]
      simp only [f]
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_mul]
      have e : x⁻¹ / 2 * p = p / 2 * x⁻¹ := by ring
      rw [e]
      have := Real.add_one_le_exp (p / 2 * x⁻¹)
      linarith
    have h3 := this.const_mul (2/p)
    refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
    show 2 / p * (p / 2 * x⁻¹) = x⁻¹
    have := hp.ne'
    field_simp
  have : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    exact hinv
  rw [intervalIntegrable_inv_iff] at this
  rcases this with h3 | h3
  · exact zero_ne_one h3
  · exact h3 Set.left_mem_uIcc
end OMAAux_S_mo_419577

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419577.main) := by exact @OMAAux_S_mo_419577.main_aux
