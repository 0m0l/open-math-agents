import OMAStatements.S_mo_124903

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_124903

private theorem unifIntegrable_one_of_bound_two {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} {D : ℕ → Ω → ℝ} {C : ℝ≥0}
    (hD : ∀ n, AEStronglyMeasurable (D n) P)
    (hC : ∀ n, eLpNorm (D n) 2 P ≤ C) :
    UnifIntegrable D 1 P := by
  intro ε hε
  obtain ⟨r, hr, hrC⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (C : ℝ≥0∞)) (b := ENNReal.ofReal ε) ENNReal.coe_ne_top
    (by simp [hε])
  refine ⟨(r : ℝ) ^ 2, by positivity, ?_⟩
  intro n s hs hsmall
  have hsqrt : P s ^ (1 / 2 : ℝ) ≤ (r : ℝ≥0∞) := by
    calc
      P s ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((r : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsmall (by norm_num)
      _ = (r : ℝ≥0∞) := by
        rw [ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
  have hHolder :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
      (by norm_num) (μ := P.restrict s) (hD n).restrict
  calc
    eLpNorm (s.indicator (D n)) 1 P = eLpNorm (D n) 1 (P.restrict s) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hs
    _ ≤ eLpNorm (D n) 2 (P.restrict s) * P s ^ (1 / 2 : ℝ) := by
      norm_num [Measure.restrict_apply_univ] at hHolder ⊢
      exact hHolder
    _ ≤ (C : ℝ≥0∞) * r :=
      mul_le_mul' ((eLpNorm_restrict_le _ _ _ _).trans (hC n)) hsqrt
    _ ≤ ENNReal.ofReal ε := by simpa only [mul_comm] using hrC.le

end OMA.P_mo_124903

theorem OMA.solution : type_of% @OMA.S_mo_124903.main := by
  intro Ω 𝓕 P hP 𝓕₁ hsub D d hD hd hbound hlim hmean
  letI : MeasurableSpace Ω := 𝓕
  obtain ⟨C, hC⟩ := hbound
  have hD₁ : ∀ n, Integrable (D n) P := fun n => (hD n).integrable (by norm_num)
  have hd₁ : Integrable d P := hd.integrable (by norm_num)
  have hUI := OMA.P_mo_124903.unifIntegrable_one_of_bound_two
    (fun n => (hD n).aestronglyMeasurable) hC
  have hL₁ := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hD n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hd₁) hUI hlim
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsub hd₁
    (g := (0 : Ω → ℝ)) (fun s _ _ => integrable_zero Ω ℝ (P.restrict s))
    ?_ stronglyMeasurable_zero.aestronglyMeasurable).symm
  intro s hs _
  have hzero (n : ℕ) : ∫ x in s, D n x ∂P = 0 := by
    rw [← setIntegral_condExp hsub (hD₁ n) hs]
    calc
      _ = ∫ x in s, (0 : Ω → ℝ) x ∂P :=
        setIntegral_congr_ae (hsub s hs) ((hmean n).mono fun x hx _ => hx)
      _ = 0 := integral_zero _ _
  have hInt := tendsto_setIntegral_of_L1' d hd₁.aestronglyMeasurable
    (Eventually.of_forall hD₁) hL₁ s
  simp only [hzero] at hInt
  simpa only [Pi.zero_apply, integral_zero] using
    (tendsto_nhds_unique tendsto_const_nhds hInt)
