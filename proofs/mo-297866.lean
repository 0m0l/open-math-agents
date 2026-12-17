import OMAStatements.S_mo_297866

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_297866.main := by
  intro Ω _ P _ X hX ⟨C, hC_lt, hC⟩ T
  let I : Set ℝ := Set.Icc (-T) T
  have hI_meas : MeasurableSet I := measurableSet_Icc
  let f : ℝ × Ω → ℝ≥0∞ := fun p => if p.1 ∈ I then ‖X p‖ₑ else 0
  have hf_meas : Measurable f :=
    Measurable.ite (hI_meas.preimage measurable_fst) hX.enorm measurable_const
  have h_pt : ∀ a : ℝ≥0∞, a ≤ 1 + a ^ 2 := by
    intro a
    rcases le_total a 1 with ha | ha
    · exact le_trans ha le_self_add
    · calc
        a = a * 1 := (mul_one a).symm
        _ ≤ a * a := mul_le_mul' le_rfl ha
        _ = a ^ 2 := (sq a).symm
        _ ≤ 1 + a ^ 2 := le_add_self
  have h_inner_bound : ∀ t : ℝ, (∫⁻ ω, f (t, ω) ∂P) ≤ I.indicator (fun _ => 1 + C) t := by
    intro t
    by_cases ht : t ∈ I
    · simp only [f, ht, ↓reduceIte, Set.indicator_of_mem]
      calc
        ∫⁻ ω, ‖X (t, ω)‖ₑ ∂P ≤ ∫⁻ ω, (1 + ‖X (t, ω)‖ₑ ^ 2) ∂P :=
          lintegral_mono (fun ω => h_pt ‖X (t, ω)‖ₑ)
        _ = (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) + ∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P :=
          lintegral_add_left measurable_const _
        _ = 1 + ∫⁻ ω, ‖X (t, ω)‖ₑ ^ 2 ∂P := by
          simp [lintegral_one]
        _ ≤ 1 + C := add_le_add le_rfl (hC t)
    · simp [f, ht]
  have h_total_lt : (∫⁻ ω, (∫⁻ t, f (t, ω) ∂volume) ∂P) < ∞ := by
    rw [← lintegral_lintegral_swap hf_meas.aemeasurable]
    calc
      ∫⁻ t, (∫⁻ ω, f (t, ω) ∂P) ∂volume
          ≤ ∫⁻ t, I.indicator (fun _ => 1 + C) t ∂volume := lintegral_mono h_inner_bound
      _ = (1 + C) * volume I := lintegral_indicator_const hI_meas (1 + C)
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hC_lt⟩) measure_Icc_lt_top
  have h_ae_lt : ∀ᵐ ω ∂P, (∫⁻ t, f (t, ω) ∂volume) < ∞ :=
    ae_lt_top hf_meas.lintegral_prod_left' h_total_lt.ne
  filter_upwards [h_ae_lt] with ω hω
  have h_meas_slice : Measurable (fun t => X (t, ω)) :=
    hX.comp (measurable_id.prodMk measurable_const)
  have h_ind_meas : Measurable (I.indicator (fun t => X (t, ω))) :=
    h_meas_slice.indicator hI_meas
  refine ⟨h_ind_meas.aestronglyMeasurable, ?_⟩
  have h_eq : (∫⁻ t, ‖I.indicator (fun t => X (t, ω)) t‖ₑ ∂volume) = ∫⁻ t, f (t, ω) ∂volume := by
    refine lintegral_congr (fun t => ?_)
    by_cases ht : t ∈ I <;> simp [f, ht]
  rw [HasFiniteIntegral, h_eq]
  exact hω
