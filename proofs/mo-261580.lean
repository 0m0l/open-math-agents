import OMAStatements.S_mo_261580

/-!
# Disproof for MathOverflow 261580

Take `a = [1, 1]`, `b = [1]`, `Ω = ℝ × ℝ`, and `μ = (expMeasure 1).prod (expMeasure 1)`.
Define `pos₁ ω = if 0 < ω.1 then ω.1 else 1` and `pos₂ ω = if 0 < ω.2 then ω.2 else 1`,
which agree `μ`-a.e. with `ω.1` and `ω.2`.
1. First coupling: `X ω = pos₁ ω + pos₂ ω`, `Y ω = pos₁ ω`. Then `Y ω < X ω` everywhere,
   and `X - Y = pos₂` has distribution `expMeasure 1`, giving `ℙ(X - Y ≤ log 2) = 1 / 2`.
2. Second coupling: `X' ω = pos₁ ω + pos₂ ω`, `Y' ω = X' ω - log (1 + X' ω)`.
   For `x > 0`, `0 < log (1 + x) < x`, so `Y' ω < X' ω` everywhere. Since `x ↦ x - log (1 + x)`
   maps `hypoexp [1, 1]` to `expMeasure 1`, `Y' ~ expMeasure 1`, while
   `X' - Y' = log (1 + X')` satisfies `ℙ(X' - Y' ≤ log 2) = ℙ(X' ≤ 1) = 1 - 2 e⁻¹ < 1 / 2`.
-/

namespace OMA.S_mo_261580_Proof

open MeasureTheory ProbabilityTheory
open OMA.S_mo_261580 (hypoexp)

private lemma expMeasure_one_eq :
    expMeasure (1 : ℝ) =
      volume.withDensity (fun x => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) := by
  unfold expMeasure gammaMeasure gammaPDF gammaPDFReal
  congr 1
  ext x
  congr 1
  simp [Real.Gamma_one]

private lemma expMeasure_one_Iic_nonpos {t : ℝ} (ht : t ≤ 0) :
    expMeasure 1 (Set.Iic t) = 0 := by
  have hsub : Set.Iic t ⊆ Set.Iic 0 := Set.Iic_subset_Iic.mpr ht
  refine measure_mono_null hsub ?_
  rw [expMeasure_one_eq, withDensity_apply _ measurableSet_Iic]
  have hae : (fun x => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) =ᵐ[volume.restrict (Set.Iic 0)] 0 := by
    change ∀ᵐ x ∂volume.restrict (Set.Iic 0),
      ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0) = 0
    rw [ae_restrict_iff' measurableSet_Iic]
    have h0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [h0] with x hx hmem
    have hlt : x < 0 := lt_of_le_of_ne hmem hx
    simp [not_le.mpr hlt]
  rw [lintegral_congr_ae hae]
  simp

private lemma expMeasure_one_Iic_nonneg {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Set.Iic t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
  rw [expMeasure_one_eq, withDensity_apply _ measurableSet_Iic]
  have hsplit : (∫⁻ x in Set.Iic t, ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0)) =
      ∫⁻ x in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-x)) := by
    have hle : Set.Ioc (0 : ℝ) t ⊆ Set.Iic t := Set.Ioc_subset_Iic_self
    have hnull : Set.Iic t \ Set.Ioc 0 t ⊆ Set.Iic 0 := by
      intro x hx
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_and, not_le] at hx
      by_contra! hpos
      have hxpos : 0 < x := not_le.mp (by simpa using hpos)
      exact hx.2 hxpos |>.not_ge hx.1
    have hzero : ∫⁻ x in Set.Iic t \ Set.Ioc 0 t,
        ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0) = 0 := by
      have hm : (expMeasure 1) (Set.Iic t \ Set.Ioc 0 t) = 0 :=
        measure_mono_null hnull (expMeasure_one_Iic_nonpos le_rfl)
      rwa [expMeasure_one_eq,
        withDensity_apply _ (measurableSet_Iic.diff measurableSet_Ioc)] at hm
    have hpart := lintegral_add_compl (fun x => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0))
      (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) t)) (μ := volume.restrict (Set.Iic t))
    rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hle] at hpart
    have hcompl : (volume.restrict (Set.Iic t)).restrict (Set.Ioc 0 t)ᶜ =
        volume.restrict (Set.Iic t \ Set.Ioc 0 t) := by
      rw [Measure.restrict_restrict (measurableSet_Ioc.compl), Set.inter_comm]
      rfl
    rw [hcompl, hzero, add_zero] at hpart
    rw [← hpart]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp [hx.1.le]
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal]
  · have hint : ∫ x in Set.Ioc (0 : ℝ) t, Real.exp (-x) = 1 - Real.exp (-t) := by
      rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_comp_neg Real.exp,
        integral_exp, neg_zero, Real.exp_zero]
    rw [hint]
  · refine (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le

private lemma hypoexp_two_Iic_nonpos {u : ℝ} (hu : u ≤ 0) :
    hypoexp [1, 1] (Set.Iic u) = 0 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  simp only [hypoexp, Measure.map_apply (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 + z.2))
    measurableSet_Iic]
  have hsub : (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Set.Iic u ⊆
      {z : ℝ × ℝ | z.1 ≤ 0} ∪ {z : ℝ × ℝ | z.2 ≤ 0} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union] at hz ⊢
    by_contra! h
    rcases h with ⟨h1, h2⟩
    have h1' : 0 < z.1 := by simpa using h1
    have h2' : 0 < z.2 := by simpa using h2
    linarith
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have hpre : {z : ℝ × ℝ | z.1 ≤ 0} = Set.Iic (0 : ℝ) ×ˢ Set.univ := by ext; simp
    rw [hpre, Measure.prod_prod, expMeasure_one_Iic_nonpos le_rfl, zero_mul]
  · have hpre : {z : ℝ × ℝ | z.2 ≤ 0} = Set.univ ×ˢ Set.Iic (0 : ℝ) := by ext; simp
    rw [hpre, Measure.prod_prod, expMeasure_one_Iic_nonpos le_rfl, mul_zero]

private lemma hypoexp_two_Iic_nonneg {u : ℝ} (hu : 0 ≤ u) :
    hypoexp [1, 1] (Set.Iic u) = ENNReal.ofReal (1 - (1 + u) * Real.exp (-u)) := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  simp only [hypoexp]
  rw [Measure.map_apply (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1 + z.2)) measurableSet_Iic]
  have hS : MeasurableSet ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Set.Iic u) :=
    measurableSet_Iic.preimage (by fun_prop)
  rw [Measure.prod_apply hS]
  have hcongr : (fun x : ℝ => expMeasure 1 (Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Set.Iic u)))
      =ᵐ[expMeasure 1] fun x : ℝ =>
        if x ∈ Set.Ioc 0 u then ENNReal.ofReal (1 - Real.exp (-(u - x))) else 0 := by
    have h0 : expMeasure 1 {a | a ≤ 0} = 0 := expMeasure_one_Iic_nonpos le_rfl
    have hae : ∀ᵐ x ∂expMeasure 1, 0 < x := by
      rw [ae_iff]
      simpa [not_lt] using h0
    filter_upwards [hae] with x hx
    have hpre : Prod.mk x ⁻¹' ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Set.Iic u) = Set.Iic (u - x) := by
      ext y; simp [le_sub_iff_add_le']
    rw [hpre]
    by_cases hxu : x ≤ u
    · have hmem : x ∈ Set.Ioc 0 u := ⟨hx, hxu⟩
      rw [if_pos hmem, expMeasure_one_Iic_nonneg (sub_nonneg.mpr hxu)]
    · have hnot : x ∉ Set.Ioc 0 u := fun h => hxu h.2
      rw [if_neg hnot, expMeasure_one_Iic_nonpos (by linarith)]
  rw [lintegral_congr_ae hcongr, expMeasure_one_eq,
    lintegral_withDensity_eq_lintegral_mul (μ := volume)
      (f := fun x => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0))
      (g := fun x => if x ∈ Set.Ioc 0 u then ENNReal.ofReal (1 - Real.exp (-(u - x))) else 0)
      (Measurable.ennreal_ofReal
        (Measurable.ite (measurableSet_le measurable_const measurable_id)
          (by fun_prop) measurable_const))
      (Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const)]
  have hmul : (fun x : ℝ => ENNReal.ofReal (if 0 ≤ x then Real.exp (-x) else 0) *
      if x ∈ Set.Ioc 0 u then ENNReal.ofReal (1 - Real.exp (-(u - x))) else 0) =
      Set.indicator (Set.Ioc 0 u) (fun x => ENNReal.ofReal (Real.exp (-x) - Real.exp (-u))) := by
    ext x
    by_cases hx : x ∈ Set.Ioc 0 u
    · rw [Set.indicator_of_mem hx, if_pos hx, if_pos hx.1.le]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hsub : Real.exp (-x) * Real.exp (-(u - x)) = Real.exp (-u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linarith
    · rw [Set.indicator_of_notMem hx, if_neg hx, mul_zero]
  simp only [Pi.mul_apply]
  rw [hmul, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · have hint : ∫ x in Set.Ioc (0 : ℝ) u, (Real.exp (-x) - Real.exp (-u)) =
        1 - (1 + u) * Real.exp (-u) := by
      rw [← intervalIntegral.integral_of_le hu,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 u)
          intervalIntegrable_const,
        intervalIntegral.integral_comp_neg Real.exp, integral_exp, intervalIntegral.integral_const]
      simp only [neg_zero, Real.exp_zero, sub_zero, smul_eq_mul]
      ring
    rw [hint]
  · refine (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · change ∀ᵐ x ∂volume.restrict (Set.Ioc 0 u), 0 ≤ Real.exp (-x) - Real.exp (-u)
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx => ?_
    have hle : Real.exp (-u) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hx.2)
    linarith

private lemma phi_pos {x : ℝ} (hx : 0 < x) : 0 < x - Real.log (1 + x) := by
  have hlt : 1 + x < Real.exp x := by
    simpa [add_comm] using Real.add_one_lt_exp hx.ne'
  have hlog : Real.log (1 + x) < x := (Real.log_lt_iff_lt_exp (by linarith)).mpr hlt
  linarith

private lemma phi_strictMonoOn : StrictMonoOn (fun x => x - Real.log (1 + x)) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 + x := by linarith [Set.mem_Ici.mp hx]
  have hy1 : 0 < 1 + y := by linarith [Set.mem_Ici.mp hy]
  have hratio : (1 + y) / (1 + x) = 1 + (y - x) / (1 + x) := by field_simp; ring
  have hlog_sub : Real.log (1 + y) - Real.log (1 + x) = Real.log ((1 + y) / (1 + x)) :=
    (Real.log_div hy1.ne' hx1.ne').symm
  have hle : Real.log ((1 + y) / (1 + x)) ≤ (1 + y) / (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy1 hx1)
  rw [hratio] at hlog_sub hle
  have hdiv_lt : (y - x) / (1 + x) < y - x ∨ (x = 0 ∧ (y - x) / (1 + x) = y - x) := by
    rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hxpos
    · right; simp
    · left; exact div_lt_self (by linarith) (by linarith)
  rcases hdiv_lt with hlt | ⟨rfl, _⟩
  · linarith
  · have hpos : 0 < y := by linarith
    simpa using phi_pos hpos

private lemma phi_large {t : ℝ} (ht : 0 < t) :
    t < (2 * t + 4) - Real.log (1 + (2 * t + 4)) := by
  have hy : 0 ≤ t + 2 := by linarith
  have hexp : 1 + (t + 2) + (t + 2) ^ 2 / 2 ≤ Real.exp (t + 2) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hy 3
  have hquad : 1 + (2 * t + 4) < 1 + (t + 2) + (t + 2) ^ 2 / 2 := by
    nlinarith
  have hlt : 1 + (2 * t + 4) < Real.exp (t + 2) := lt_of_lt_of_le hquad hexp
  have hlog : Real.log (1 + (2 * t + 4)) < t + 2 :=
    (Real.log_lt_iff_lt_exp (by linarith)).mpr hlt
  linarith

private lemma map_phi_hypoexp :
    (hypoexp [1, 1]).map (fun x => x - Real.log (1 + x)) = expMeasure 1 := by
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (hypoexp [1, 1]) := by
    simp only [hypoexp]
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure ((hypoexp [1, 1]).map (fun x => x - Real.log (1 + x))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (by fun_prop : Measurable (fun x => x - Real.log (1 + x))) measurableSet_Iic]
  rcases le_or_gt t 0 with ht | ht
  · rw [expMeasure_one_Iic_nonpos ht]
    have hsub : (fun x => x - Real.log (1 + x)) ⁻¹' Set.Iic t ⊆ Set.Iic 0 := by
      intro x hx
      by_contra! hpos
      have hxpos : 0 < x := not_le.mp (by simpa using hpos)
      have := phi_pos hxpos
      simp only [Set.mem_preimage, Set.mem_Iic] at hx
      linarith
    exact measure_mono_null hsub (hypoexp_two_Iic_nonpos le_rfl)
  · rw [expMeasure_one_Iic_nonneg ht.le]
    have hcont : ContinuousOn (fun x => x - Real.log (1 + x)) (Set.Icc 0 (2 * t + 4)) := by
      refine ContinuousOn.sub continuousOn_id (ContinuousOn.log (by fun_prop) fun x hx => ?_)
      linarith [hx.1]
    have hmem_iv : t ∈ Set.Icc ((0 : ℝ) - Real.log (1 + 0))
        ((2 * t + 4) - Real.log (1 + (2 * t + 4))) := by
      simp only [add_zero, Real.log_one, sub_zero]
      exact ⟨ht.le, (phi_large ht).le⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * t + 4) hcont hmem_iv
    have hu_nn : 0 ≤ u := hu_mem.1
    have hset : (fun x => x - Real.log (1 + x)) ⁻¹' Set.Iic t ∩ Set.Ioi 0 = Set.Ioc 0 u := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]
      constructor
      · rintro ⟨hxle, hxpos⟩
        refine ⟨hxpos, ?_⟩
        by_contra! hux
        have hlt := phi_strictMonoOn hu_nn hxpos.le hux
        linarith
      · rintro ⟨hxpos, hxu⟩
        refine ⟨?_, hxpos⟩
        rcases hxu.eq_or_lt with rfl | hlt
        · exact hu_eq.le
        · exact (phi_strictMonoOn hxpos.le hu_nn hlt).le.trans hu_eq.le
    have hnull : hypoexp [1, 1] {a | a ≤ 0} = 0 := hypoexp_two_Iic_nonpos le_rfl
    have hpos_ae : ∀ᵐ x ∂hypoexp [1, 1], 0 < x := by
      rw [ae_iff]
      simpa [not_lt] using hnull
    have hae : (fun x => x - Real.log (1 + x)) ⁻¹' Set.Iic t =ᵐ[hypoexp [1, 1]] Set.Iic u := by
      filter_upwards [hpos_ae] with x hx
      change (x - Real.log (1 + x) ≤ t) = (x ≤ u)
      have hx1 := Set.ext_iff.mp hset x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc] at hx1
      exact propext ⟨fun h => (hx1.mp ⟨h, hx⟩).2, fun h => (hx1.mpr ⟨hx, h⟩).1⟩
    rw [measure_congr hae, hypoexp_two_Iic_nonneg hu_nn]
    congr 2
    have hlog : Real.log (1 + u) = u - t := by linarith
    have hexp : 1 + u = Real.exp (u - t) := by
      rw [← hlog, Real.exp_log (by linarith)]
    rw [hexp, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_comm (Real.exp u) _,
      mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma not_main : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro hAll
  let pos1 : ℝ × ℝ → ℝ := fun ω => if 0 < ω.1 then ω.1 else 1
  let pos2 : ℝ × ℝ → ℝ := fun ω => if 0 < ω.2 then ω.2 else 1
  let X : ℝ × ℝ → ℝ := fun ω => pos1 ω + pos2 ω
  let Y : ℝ × ℝ → ℝ := pos1
  let X' : ℝ × ℝ → ℝ := X
  let Y' : ℝ × ℝ → ℝ := fun ω => X ω - Real.log (1 + X ω)
  let μ : Measure (ℝ × ℝ) := (expMeasure 1).prod (expMeasure 1)
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpos1_ae : pos1 =ᵐ[μ] Prod.fst := by
    have hprod : ∀ᵐ ω ∂μ, 0 < ω.1 := by
      rw [ae_iff]
      have hpre : {ω : ℝ × ℝ | ¬ 0 < ω.1} = Set.Iic (0 : ℝ) ×ˢ Set.univ := by
        ext ω; simp [not_lt]
      rw [hpre, Measure.prod_prod, expMeasure_one_Iic_nonpos le_rfl, zero_mul]
    filter_upwards [hprod] with ω hω
    simp [pos1, hω]
  have hpos2_ae : pos2 =ᵐ[μ] Prod.snd := by
    have hprod : ∀ᵐ ω ∂μ, 0 < ω.2 := by
      rw [ae_iff]
      have hpre : {ω : ℝ × ℝ | ¬ 0 < ω.2} = Set.univ ×ˢ Set.Iic (0 : ℝ) := by
        ext ω; simp [not_lt]
      rw [hpre, Measure.prod_prod, expMeasure_one_Iic_nonpos le_rfl, mul_zero]
    filter_upwards [hprod] with ω hω
    simp [pos2, hω]
  have hm1 : Measurable pos1 :=
    measurable_fst.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
  have hm2 : Measurable pos2 :=
    measurable_snd.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
  have hmX : Measurable X := hm1.add hm2
  have hmY' : Measurable Y' := hmX.sub ((measurable_const.add hmX).log)
  have hfst : μ.map Prod.fst = expMeasure 1 := by
    change μ.fst = expMeasure 1
    simp [μ]
  have hsnd : μ.map Prod.snd = expMeasure 1 := by
    change μ.snd = expMeasure 1
    simp [μ]
  have hmapX : μ.map X = hypoexp [1, 1] := by
    have hae : X =ᵐ[μ] fun ω => ω.1 + ω.2 := hpos1_ae.add hpos2_ae
    rw [Measure.map_congr hae]
    rfl
  have hmapY : μ.map Y = hypoexp [1] := by
    rw [Measure.map_congr hpos1_ae, hfst]
    simp [hypoexp]
  have hmapY' : μ.map Y' = hypoexp [1] := by
    have hcomp : Y' = (fun x => x - Real.log (1 + x)) ∘ X := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) hmX, hmapX, map_phi_hypoexp]
    rfl
  have hYX : ∀ ω, Y ω < X ω := fun ω => by
    have h2 : 0 < pos2 ω := by dsimp [pos2]; split_ifs with h <;> linarith
    dsimp [X, Y]
    linarith
  have hY'X' : ∀ ω, Y' ω < X' ω := fun ω => by
    have h1 : 0 < pos1 ω := by dsimp [pos1]; split_ifs with h <;> linarith
    have h2 : 0 < pos2 ω := by dsimp [pos2]; split_ifs with h <;> linarith
    have hXpos : 0 < X ω := add_pos h1 h2
    have hlog : 0 < Real.log (1 + X ω) := Real.log_pos (by linarith)
    dsimp [X', Y']
    linarith
  have heq := hAll [1, 1] [1] (by simp) (by simp) (by simp) (by simp) (ℝ × ℝ) μ
    X Y X' Y' hmX hm1 hmX hmY' hmapX hmapY hmapX hmapY' hYX hY'X'
  have hL : (μ.map (fun ω => X ω - Y ω)) (Set.Iic (Real.log 2)) = ENNReal.ofReal (1 / 2) := by
    have hsub : (fun ω => X ω - Y ω) = pos2 := by ext ω; dsimp [X, Y]; ring
    rw [hsub, Measure.map_congr hpos2_ae, hsnd,
      expMeasure_one_Iic_nonneg (Real.log_nonneg (by norm_num))]
    congr 1
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hR : (μ.map (fun ω => X' ω - Y' ω)) (Set.Iic (Real.log 2)) =
      ENNReal.ofReal (1 - 2 * Real.exp (-1)) := by
    have hsub : (fun ω => X' ω - Y' ω) = (fun x => Real.log (1 + x)) ∘ X := by
      ext ω; dsimp [X', Y']; ring
    rw [hsub, ← Measure.map_map (by fun_prop) hmX, hmapX,
      Measure.map_apply (by fun_prop) measurableSet_Iic]
    have hnull : hypoexp [1, 1] {a | a ≤ 0} = 0 := hypoexp_two_Iic_nonpos le_rfl
    have hpos_ae : ∀ᵐ x ∂hypoexp [1, 1], 0 < x := by
      rw [ae_iff]
      simpa [not_lt] using hnull
    have hae : (fun x => Real.log (1 + x)) ⁻¹' Set.Iic (Real.log 2) =ᵐ[hypoexp [1, 1]]
        Set.Iic 1 := by
      filter_upwards [hpos_ae] with x hx
      change (Real.log (1 + x) ≤ Real.log 2) = (x ≤ 1)
      exact propext (by
        rw [Real.log_le_log_iff (by linarith) (by norm_num)]
        constructor <;> intro h <;> linarith)
    rw [measure_congr hae, hypoexp_two_Iic_nonneg zero_le_one]
    norm_num
  have hEqVal := congrArg (fun ν : Measure ℝ => ν (Set.Iic (Real.log 2))) heq
  rw [hL, hR] at hEqVal
  have hexp : Real.exp 1 < (1 / 4 : ℝ)⁻¹ := by linarith [Real.exp_one_lt_d9]
  have hneg : 1 / 4 < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact (lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)).mpr hexp
  have hlt1 : 1 - 2 * Real.exp (-1) < 1 / 2 := by linarith
  have hlt_enn : ENNReal.ofReal (1 - 2 * Real.exp (-1)) < ENNReal.ofReal (1 / 2) :=
    ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hlt1
  exact hlt_enn.ne' hEqVal

end OMA.S_mo_261580_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) :=
  OMA.S_mo_261580_Proof.not_main
