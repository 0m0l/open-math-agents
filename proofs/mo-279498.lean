import OMAStatements.S_mo_279498
import Mathlib

open Finset BigOperators MeasureTheory Set Filter Topology
open OMA.S_mo_279498

private lemma measurableSet_stdSimplex (n : ℕ) : MeasurableSet (OMA.S_mo_279498.stdSimplex n) := by
  have h : OMA.S_mo_279498.stdSimplex n =
      (⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i}) ∩ {x : Fin n → ℝ | ∑ i : Fin n, x i ≤ 1} := by
    ext x; simp [OMA.S_mo_279498.stdSimplex]
  rw [h]
  exact (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ measurable_pi_apply i) measurable_const)

private lemma real_beta_eval {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (v - 1) * x ^ (u - 1)) (Ioo (0 : ℝ) 1) ∧
    ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (v - 1) * x ^ (u - 1) =
      Real.Gamma v * Real.Gamma u / Real.Gamma (u + v) := by
  have huC : 0 < (u : ℂ).re := by simpa using hu
  have hvC : 0 < (v : ℂ).re := by simpa using hv
  have hconv : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1))
      volume 0 1 := Complex.betaIntegral_convergent huC hvC
  have hEqOn : EqOn (fun x : ℝ ↦ (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1))
      (fun x : ℝ ↦ (((1 - x) ^ (v - 1) * x ^ (u - 1) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    dsimp only
    rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (v : ℂ) - 1 = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow h1x, ← Complex.ofReal_mul]
    congr 1; ring
  have hintC : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1))
      (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hconv
  have hintR_C : IntegrableOn (fun x : ℝ ↦ (((1 - x) ^ (v - 1) * x ^ (u - 1) : ℝ) : ℂ))
      (Ioo (0 : ℝ) 1) := hintC.congr_fun hEqOn measurableSet_Ioo
  have hintR : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (v - 1) * x ^ (u - 1)) (Ioo (0 : ℝ) 1) := by
    have h := Complex.reCLM.integrable_comp hintR_C
    exact h.congr (Filter.Eventually.of_forall fun x ↦ by simp [Complex.reCLM_apply])
  refine ⟨hintR, ?_⟩
  have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral huC hvC
  have hGpos : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hu hv)).ne'
  have hbeta : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ((∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (v - 1) * x ^ (u - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hEqOn,
      integral_complex_ofReal]
  rw [hbeta, Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hG
  have hGR : Real.Gamma u * Real.Gamma v =
      Real.Gamma (u + v) * ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ (v - 1) * x ^ (u - 1) := by
    exact_mod_cast hG
  field_simp [hGpos]
  linarith

set_option maxHeartbeats 800000 in
private lemma dirichlet_simplex_eval :
    ∀ (n : ℕ) (δ : ℝ) (a : Fin n → ℝ), -1 < δ → (∀ i, -1 < a i) →
      IntegrableOn (fun x : Fin n → ℝ ↦ (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i))
        (OMA.S_mo_279498.stdSimplex n) ∧
      ∫ x in OMA.S_mo_279498.stdSimplex n, (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i) =
        dirichletBeta n δ a := by
  intro n
  induction n with
  | zero =>
    intro δ a hδ _
    have hsimp : OMA.S_mo_279498.stdSimplex 0 = univ := by
      ext x; simp [OMA.S_mo_279498.stdSimplex]
    have hvol : volume (univ : Set (Fin 0 → ℝ)) = 1 := by
      show MeasureTheory.Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ = 1
      rw [MeasureTheory.Measure.pi_univ]; simp
    have hf : (fun x : Fin 0 → ℝ ↦ (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i)) = fun _ ↦ 1 := by
      funext x; simp
    rw [hsimp, hf]
    refine ⟨integrableOn_const (by rw [hvol]; exact ENNReal.one_ne_top), ?_⟩
    rw [setIntegral_const, smul_eq_mul, mul_one]
    have hGne : Real.Gamma (δ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    simp [dirichletBeta, Measure.real, hvol, hGne]
  | succ n ih =>
    intro δ a hδ ha
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hset : e ⁻¹' {p : ℝ × (Fin n → ℝ) |
        0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ 1 - p.1} =
        OMA.S_mo_279498.stdSimplex (n + 1) := by
      ext x
      simp only [Set.mem_preimage, mem_setOf_eq, OMA.S_mo_279498.stdSimplex, e,
        MeasurableEquiv.piFinSuccAbove_apply, Fin.sum_univ_succ]
      change (0 ≤ x 0 ∧ x 0 ≤ 1 ∧ (∀ i : Fin n, 0 ≤ x i.succ) ∧ ∑ i : Fin n, x i.succ ≤ 1 - x 0) ↔ _
      constructor
      · rintro ⟨h0, _, ht, hsum⟩
        refine ⟨fun i ↦ Fin.cases h0 (fun j ↦ ht j) i, by linarith⟩
      · rintro ⟨hx, hsum⟩
        have hsum_tail : 0 ≤ ∑ j : Fin n, x j.succ := Finset.sum_nonneg fun j _ ↦ hx j.succ
        exact ⟨hx 0, by linarith, fun j ↦ hx j.succ, by linarith⟩
    -- Define the open-boundary version (ae-equal!)
    let S' : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ 1 - p.1}
    let S0 : Set (ℝ × (Fin n → ℝ)) :=
      {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ 1 - p.1}
    have hS0_meas : MeasurableSet S0 := by
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} := measurableSet_le measurable_const measurable_fst
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.1 ≤ 1} := measurableSet_le measurable_fst measurable_const
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} := by
        rw [show {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} = ⋂ i : Fin n, {p | 0 ≤ p.2 i} by ext p; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      have h4 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∑ i, p.2 i ≤ 1 - p.1} :=
        measurableSet_le (Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      exact h1.inter (h2.inter (h3.inter h4))
    have hS'_meas : MeasurableSet S' := by
      have h3 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} := by
        rw [show {p : ℝ × (Fin n → ℝ) | ∀ i, 0 ≤ p.2 i} = ⋂ i : Fin n, {p | 0 ≤ p.2 i} by ext p; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
      have h4 : MeasurableSet {p : ℝ × (Fin n → ℝ) | ∑ i, p.2 i ≤ 1 - p.1} :=
        measurableSet_le (Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
          (measurable_const.sub measurable_fst)
      exact (measurableSet_Ioo.preimage measurable_fst).inter (h3.inter h4)
    have hdiff_null : (volume.prod volume) (S0 \ S') = 0 := by
      have hsub : S0 \ S' ⊆ ({0, 1} : Set ℝ) ×ˢ (univ : Set (Fin n → ℝ)) := by
        rintro ⟨t, y⟩ ⟨⟨h0, h1, _, _⟩, hnot⟩
        refine ⟨?_, mem_univ _⟩
        by_contra ht
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht
        exact hnot ⟨⟨lt_of_le_of_ne h0 (Ne.symm ht.1), lt_of_le_of_ne h1 ht.2⟩, ‹_›, ‹_›⟩
      refine measure_mono_null hsub ?_
      rw [Measure.prod_prod]
      have h01 : volume ({0, 1} : Set ℝ) = 0 := by
        rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} by ext x; simp [or_comm]]
        exact measure_union_null (measure_singleton 0) (measure_singleton 1)
      rw [h01, zero_mul]
    let g : ℝ × (Fin n → ℝ) → ℝ := fun p ↦
      S'.indicator (fun p ↦ (1 - p.1 - ∑ i, p.2 i) ^ δ * (p.1 ^ a 0 * ∏ i, p.2 i ^ a i.succ)) p
    have hg_nonneg : ∀ p, 0 ≤ g p := by
      intro p; by_cases hp : p ∈ S'
      · simp only [g, indicator_of_mem hp]
        exact mul_nonneg (Real.rpow_nonneg (by linarith [hp.2.2]) _)
          (mul_nonneg (Real.rpow_nonneg hp.1.1.le _) (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hp.2.1 i) _))
      · simp [g, indicator_of_notMem hp]
    have hg_meas : Measurable g := by
      refine Measurable.indicator ?_ hS'_meas
      have hm1 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ (1 - p.1 - ∑ i, p.2 i) ^ δ) :=
        ((measurable_const.sub measurable_fst).sub
          (Finset.measurable_sum univ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)).pow_const δ
      have hm2 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ p.1 ^ a 0) := measurable_fst.pow_const (a 0)
      have hm3 : Measurable (fun p : ℝ × (Fin n → ℝ) ↦ ∏ i, p.2 i ^ a i.succ) :=
        Finset.measurable_prod univ fun i _ ↦ ((measurable_pi_apply i).comp measurable_snd).pow_const (a i.succ)
      exact hm1.mul (hm2.mul hm3)
    have hih := ih δ (fun i ↦ a i.succ) hδ (fun i ↦ ha i.succ)
    -- Compute inner integral for t ∈ Ioo 0 1 by scaling y = (1 - t) • u
    let β_exp : ℝ := δ + 1 + ∑ i : Fin n, (a i.succ + 1)
    have hβ_pos : 0 < β_exp := by
      have : 0 ≤ ∑ i : Fin n, (a i.succ + 1) := Finset.sum_nonneg fun i _ ↦ by linarith [ha i.succ]
      linarith
    have hinner_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
        Integrable (fun y : Fin n → ℝ ↦ g (t, y)) volume ∧
        ∫ y : Fin n → ℝ, g (t, y) =
          dirichletBeta n δ (fun i ↦ a i.succ) * ((1 - t) ^ (β_exp - 1) * t ^ a 0) := by
      intro t ht
      set s : ℝ := 1 - t
      have hs : 0 < s := by linarith [ht.2]
      have hsc_fn : (fun y : Fin n → ℝ ↦ g (t, y)) = fun y ↦
          (t ^ a 0 * s ^ (δ + ∑ i : Fin n, a i.succ)) *
          ((OMA.S_mo_279498.stdSimplex n).indicator
            (fun u : Fin n → ℝ ↦ (1 - ∑ r, u r) ^ δ * (∏ i, u i ^ a i.succ)) (s⁻¹ • y)) := by
        funext y
        have hmem_iff : (t, y) ∈ S' ↔ s⁻¹ • y ∈ OMA.S_mo_279498.stdSimplex n := by
          simp only [S', OMA.S_mo_279498.stdSimplex, mem_setOf_eq, ht, true_and, Pi.smul_apply,
            smul_eq_mul, ← Finset.mul_sum]
          constructor
          · rintro ⟨hy, hsy⟩
            exact ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hy i),
              by rw [inv_mul_le_iff₀ hs]; linarith⟩
          · rintro ⟨hu, hsu⟩
            refine ⟨fun i ↦ ?_, ?_⟩
            · have := mul_nonneg hs.le (hu i); rwa [mul_inv_cancel_left₀ hs.ne'] at this
            · rw [inv_mul_le_iff₀ hs] at hsu; linarith
        by_cases hm : (t, y) ∈ S'
        · have hmu := hmem_iff.mp hm
          simp only [g, indicator_of_mem hm, indicator_of_mem hmu, Pi.smul_apply, smul_eq_mul]
          have h1 : 1 - t - ∑ i, y i = s * (1 - ∑ i, s⁻¹ * y i) := by
            rw [← Finset.mul_sum, mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
          have h2 : (∏ i, (s⁻¹ * y i) ^ a i.succ) =
              s ^ (-(∑ i : Fin n, a i.succ)) * ∏ i, y i ^ a i.succ := by
            have : ∀ i, (s⁻¹ * y i) ^ a i.succ = s ^ (-a i.succ) * y i ^ a i.succ := fun i ↦ by
              rw [Real.mul_rpow (inv_nonneg.mpr hs.le) (hm.2.1 i), Real.inv_rpow hs.le,
                Real.rpow_neg hs.le]
            simp_rw [this, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hs, Finset.sum_neg_distrib]
          have hmu_s : ∑ i : Fin n, s⁻¹ * y i ≤ 1 := by
            simpa [OMA.S_mo_279498.stdSimplex, Pi.smul_apply, smul_eq_mul] using hmu.2
          rw [h1, Real.mul_rpow hs.le (by linarith), h2]
          have hpow : s ^ (δ + ∑ i : Fin n, a i.succ) * s ^ (-(∑ i : Fin n, a i.succ)) = s ^ δ := by
            rw [← Real.rpow_add hs]; congr 1; ring
          calc s ^ δ * (1 - ∑ i : Fin n, s⁻¹ * y i) ^ δ * (t ^ a 0 * ∏ i : Fin n, y i ^ a i.succ)
              = t ^ a 0 * (s ^ (δ + ∑ i : Fin n, a i.succ) * s ^ (-(∑ i : Fin n, a i.succ))) *
                ((1 - ∑ i : Fin n, s⁻¹ * y i) ^ δ * ∏ i : Fin n, y i ^ a i.succ) := by rw [hpow]; ring
            _ = _ := by ring
        · have hmu : s⁻¹ • y ∉ OMA.S_mo_279498.stdSimplex n := fun h ↦ hm (hmem_iff.mpr h)
          simp [g, indicator_of_notMem hm, indicator_of_notMem hmu]
      rw [hsc_fn]
      have hbase_int : Integrable ((OMA.S_mo_279498.stdSimplex n).indicator
          (fun u : Fin n → ℝ ↦ (1 - ∑ r, u r) ^ δ * (∏ i, u i ^ a i.succ))) volume :=
        (integrable_indicator_iff (measurableSet_stdSimplex n)).mpr hih.1
      have hs_int : Integrable (fun y : Fin n → ℝ ↦
          (OMA.S_mo_279498.stdSimplex n).indicator
            (fun u : Fin n → ℝ ↦ (1 - ∑ r, u r) ^ δ * (∏ i, u i ^ a i.succ)) (s⁻¹ • y)) volume :=
        hbase_int.comp_smul (inv_ne_zero hs.ne')
      refine ⟨hs_int.const_mul _, ?_⟩
      rw [integral_const_mul, Measure.integral_comp_smul,
        show Module.finrank ℝ (Fin n → ℝ) = n by simp,
        inv_pow, inv_inv, abs_of_pos (pow_pos hs n), smul_eq_mul]
      rw [integral_indicator (measurableSet_stdSimplex n), hih.2]
      have hexp : s ^ (δ + ∑ i : Fin n, a i.succ) * s ^ n = s ^ (β_exp - 1) := by
        rw [← Real.rpow_natCast s n, ← Real.rpow_add hs]
        congr 1; dsimp only [β_exp]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
        simp; ring
      calc t ^ a 0 * s ^ (δ + ∑ i : Fin n, a i.succ) * (s ^ n * dirichletBeta n δ (fun i ↦ a i.succ))
          = dirichletBeta n δ (fun i ↦ a i.succ) *
            ((s ^ (δ + ∑ i : Fin n, a i.succ) * s ^ n) * t ^ a 0) := by ring
        _ = dirichletBeta n δ (fun i ↦ a i.succ) * (s ^ (β_exp - 1) * t ^ a 0) := by rw [hexp]
    have hbeta := real_beta_eval (by linarith [ha 0] : 0 < a 0 + 1) hβ_pos
    have hD_nn : 0 ≤ dirichletBeta n δ (fun i ↦ a i.succ) := by
      unfold dirichletBeta
      refine div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (by linarith [ha i.succ])).le))
        (Real.Gamma_pos_of_pos hβ_pos).le
    -- Apply Tonelli via lintegral first to get both Integrable AND exact integral!
    have hlin : ∫⁻ p, ENNReal.ofReal (g p) ∂(volume.prod volume) =
        ENNReal.ofReal (dirichletBeta (n + 1) δ a) := by
      rw [lintegral_prod _ hg_meas.ennreal_ofReal.aemeasurable]
      have hsec : ∀ t : ℝ, ∫⁻ y : Fin n → ℝ, ENNReal.ofReal (g (t, y)) =
          (Ioo (0 : ℝ) 1).indicator
            (fun t ↦ ENNReal.ofReal (dirichletBeta n δ (fun i ↦ a i.succ) *
              ((1 - t) ^ (β_exp - 1) * t ^ a 0))) t := by
        intro t
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem ht]
          have hi := hinner_eq t ht
          rw [← ofReal_integral_eq_lintegral_ofReal hi.1 (Eventually.of_forall fun y ↦ hg_nonneg (t, y)), hi.2]
        · rw [indicator_of_notMem ht]
          have hz : ∀ y : Fin n → ℝ, ENNReal.ofReal (g (t, y)) = 0 := fun y ↦ by
            simp [g, indicator_of_notMem (fun h : (t, y) ∈ S' ↦ ht h.1)]
          simp_rw [hz]; exact lintegral_zero
      simp_rw [hsec]
      rw [lintegral_indicator measurableSet_Ioo]
      have ha0_eq : (fun t : ℝ ↦ ENNReal.ofReal ((dirichletBeta n δ fun i ↦ a i.succ) * ((1 - t) ^ (β_exp - 1) * t ^ a 0))) =
          fun t : ℝ ↦ ENNReal.ofReal ((dirichletBeta n δ fun i ↦ a i.succ) * ((1 - t) ^ (β_exp - 1) * t ^ (a 0 + 1 - 1))) := by
        funext t; rw [add_sub_cancel_right]
      rw [ha0_eq, ← ofReal_integral_eq_lintegral_ofReal (hbeta.1.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
            mul_nonneg hD_nn (mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg ht.1.le _)))]
      congr 1
      rw [integral_const_mul, hbeta.2]
      unfold dirichletBeta
      have hGne : Real.Gamma β_exp ≠ 0 := (Real.Gamma_pos_of_pos hβ_pos).ne'
      have hsum_eq : a 0 + 1 + β_exp = δ + 1 + ∑ i : Fin (n + 1), (a i + 1) := by
        dsimp only [β_exp]; rw [Fin.sum_univ_succ]; ring
      rw [hsum_eq, Fin.prod_univ_succ]
      change (Real.Gamma (δ + 1) * ∏ i : Fin n, Real.Gamma (a i.succ + 1)) / Real.Gamma β_exp *
          (Real.Gamma β_exp * Real.Gamma (a 0 + 1) / Real.Gamma (δ + 1 + ∑ i, (a i + 1))) = _
      field_simp [hGne]
    have hg_int : Integrable g (volume.prod volume) := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hg_nonneg), hlin]
      exact ENNReal.ofReal_lt_top
    have hg_val : ∫ p, g p ∂(volume.prod volume) = dirichletBeta (n + 1) δ a := by
      have := ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg)
      rw [hlin] at this
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nonneg)
        (div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Finset.prod_nonneg fun i _ ↦ (Real.Gamma_pos_of_pos (by linarith [ha i])).le))
          (Real.Gamma_pos_of_pos (by
            have : 0 ≤ ∑ i : Fin (n + 1), (a i + 1) := Finset.sum_nonneg fun i _ ↦ by linarith [ha i]
            linarith)).le)).mp this
    -- Transport back via MeasurePreserving e
    have hcomp_eq : (fun x : Fin (n + 1) → ℝ ↦ g (e x)) =ᵐ[volume]
        (OMA.S_mo_279498.stdSimplex (n + 1)).indicator
          (fun x ↦ (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i)) := by
      have hnull_pre : volume (e ⁻¹' (S0 \ S')) = 0 := by
        rw [hmp.measure_preimage (hS0_meas.diff hS'_meas).nullMeasurableSet, hdiff_null]
      filter_upwards [compl_mem_ae_iff.mpr hnull_pre] with x hx
      have hx_iff : e x ∈ S0 ↔ x ∈ OMA.S_mo_279498.stdSimplex (n + 1) := by
        rw [← hset]; rfl
      by_cases hm : x ∈ OMA.S_mo_279498.stdSimplex (n + 1)
      · have h0 : e x ∈ S0 := hx_iff.mpr hm
        have h' : e x ∈ S' := by
          by_contra hnot; exact hx ⟨h0, hnot⟩
        dsimp only [g]; rw [indicator_of_mem h', indicator_of_mem hm]
        have he_eq : e x = (x 0, fun i : Fin n ↦ x i.succ) := rfl
        rw [he_eq, Fin.sum_univ_succ, Fin.prod_univ_succ]
        ring
      · have h0 : e x ∉ S0 := fun h ↦ hm (hx_iff.mp h)
        have h' : e x ∉ S' := fun h ↦ h0 ⟨h.1.1.le, h.1.2.le, h.2.1, h.2.2⟩
        simp [g, indicator_of_notMem h', indicator_of_notMem hm]
    have hcomp_int : Integrable (fun x : Fin (n + 1) → ℝ ↦ g (e x)) volume :=
      hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hg_int
    have hind_int : Integrable ((OMA.S_mo_279498.stdSimplex (n + 1)).indicator
        (fun x ↦ (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i))) volume :=
      hcomp_int.congr hcomp_eq
    have hS_meas : MeasurableSet (OMA.S_mo_279498.stdSimplex (n + 1)) := measurableSet_stdSimplex (n + 1)
    refine ⟨(integrable_indicator_iff hS_meas).mp hind_int, ?_⟩
    rw [← integral_indicator hS_meas, ← integral_congr_ae hcomp_eq,
      hmp.integral_comp' g, hg_val]

private lemma linear_factor_bounds {n : ℕ} (c : Fin n → ℝ) (hc : ∀ j, c j < 1) :
    ∃ L U : ℝ, 0 < L ∧ L ≤ U ∧
      ∀ x ∈ OMA.S_mo_279498.stdSimplex n, L ≤ 1 - ∑ j, c j * x j ∧ 1 - ∑ j, c j * x j ≤ U := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, 1, one_pos, le_rfl, fun _ _ ↦ by simp⟩
  · have hne : (univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, mem_univ _⟩
    let L : ℝ := min 1 ((Finset.univ.image fun j : Fin n ↦ 1 - c j).min' (hne.image _))
    let U : ℝ := 1 + ∑ j : Fin n, |c j|
    have hLpos : 0 < L := by
      refine lt_min one_pos ?_
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      linarith [hc j]
    have hLU : L ≤ U := by
      calc L ≤ 1 := min_le_left _ _
        _ ≤ 1 + ∑ j : Fin n, |c j| := by linarith [Finset.sum_nonneg fun (j : Fin n) (_ : j ∈ Finset.univ) ↦ abs_nonneg (c j)]
    refine ⟨L, U, hLpos, hLU, fun x hx ↦ ⟨?_, ?_⟩⟩
    · have hsum_le : ∑ j : Fin n, (1 - c j) * x j ≥ L * ∑ j : Fin n, x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hx.1 j)
        exact (min_le_right _ _).trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_univ j)))
      have h1 : 1 - ∑ j, c j * x j = (1 - ∑ j, x j) + ∑ j, (1 - c j) * x j := by
        have : ∑ j : Fin n, (1 - c j) * x j = ∑ j, x j - ∑ j, c j * x j := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      rw [h1]
      have hL1 : L ≤ 1 := min_le_left _ _
      nlinarith [hx.2]
    · have hsum_abs : -(∑ j, c j * x j) ≤ ∑ j, |c j| := by
        calc -(∑ j, c j * x j) ≤ |∑ j, c j * x j| := neg_le_abs _
          _ ≤ ∑ j, |c j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_of_nonneg (hx.1 j)]
              exact mul_le_of_le_one_right (abs_nonneg _)
                ((Finset.single_le_sum (fun i _ ↦ hx.1 i) (mem_univ j)).trans hx.2)
      linarith

private lemma real_binomial_hasSum {γ c x : ℝ} (hc : |c| < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Summable (fun k : ℕ ↦ |Ring.choose γ k| * |c| ^ k) ∧
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose γ k * c ^ k * x ^ k) ((1 - c * x) ^ γ) := by
  have hps := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (γ : ℂ))
  have hchoose_cast : ∀ k : ℕ, Ring.choose (γ : ℂ) k = ((Ring.choose γ k : ℝ) : ℂ) := by
    intro k
    rw [Ring.choose_eq_smul, Ring.choose_eq_smul,
      show (descPochhammer ℤ k).smeval (γ : ℂ) =
        (((descPochhammer ℤ k).smeval γ : ℝ) : ℂ) by
        rw [← Polynomial.eval₂_smulOneHom_eq_smeval ℤ (descPochhammer ℤ k) (γ : ℂ),
          ← Polynomial.eval₂_smulOneHom_eq_smeval ℤ (descPochhammer ℤ k) γ]
        symm
        refine (Polynomial.hom_eval₂ (descPochhammer ℤ k) RingHom.smulOneHom Complex.ofRealHom γ).trans ?_
        congr 1; exact RingHom.ext_int _ _]
    simp [Algebra.smul_def]
  have hcx_lt : ‖(-(c * x) : ℂ)‖ < 1 := by
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0]
    calc |c| * x ≤ |c| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      _ = |c| := mul_one _
      _ < 1 := hc
  have hcx_mem : (-(c * x) : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ENNReal.ofReal_one]
    rw [show ‖(-(c * x) : ℂ)‖ₑ = ENNReal.ofReal ‖(-(c * x) : ℂ)‖ from (ofReal_norm_eq_enorm _).symm]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr hcx_lt
  have hsumC := hps.hasSum hcx_mem
  have hsumR : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * Ring.choose γ k * c ^ k * x ^ k) ((1 - c * x) ^ γ) := by
    have hre := Complex.reCLM.hasSum hsumC
    have hpos : 0 ≤ 1 - c * x := by
      have : |c * x| < 1 := by
        rw [abs_mul, abs_of_nonneg hx0]; nlinarith [abs_nonneg c]
      linarith [abs_lt.mp this]
    rw [show (0 : ℂ) + (-(c * x) : ℂ) = (-(c * x) : ℂ) by simp,
      show (1 : ℂ) + (-(c * x) : ℂ) = ((1 - c * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hpos] at hre
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr_fun fun k ↦ ?_
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, hchoose_cast k]
    rw [show (-(c * x) : ℂ) = (((-1 : ℝ) * c * x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_pow, mul_pow]
    ring
  have hrad_mem : ((|c| : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ (γ : ℂ)).radius := by
    rw [Metric.mem_eball, edist_zero_right]
    refine lt_of_lt_of_le ?_ binomialSeries_radius_ge_one
    rw [show ‖((|c| : ℝ) : ℂ)‖ₑ = ENNReal.ofReal ‖((|c| : ℝ) : ℂ)‖ from (ofReal_norm_eq_enorm _).symm,
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by simpa [Complex.norm_real, abs_abs] using hc)
  have hsumm_norm : Summable (fun k : ℕ ↦ ‖binomialSeries ℂ (γ : ℂ) k (fun _ ↦ ((|c| : ℝ) : ℂ))‖) :=
    (binomialSeries ℂ (γ : ℂ)).summable_norm_apply (by
      simpa [edist_zero_right] using hrad_mem)
  refine ⟨hsumm_norm.congr fun k ↦ ?_, hsumR⟩
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, hchoose_cast k,
    norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_abs]

set_option maxHeartbeats 400000 in
private lemma pi_hasSum_mul :
    ∀ (m : ℕ) (f : Fin m → ℕ → ℝ) (v : Fin m → ℝ) (B : Fin m → ℕ → ℝ),
      (∀ s, HasSum (f s) (v s)) →
      (∀ s, Summable (B s)) →
      (∀ s k, |f s k| ≤ B s k) →
      Summable (fun k : Fin m → ℕ ↦ ∏ s, B s (k s)) ∧
      HasSum (fun k : Fin m → ℕ ↦ ∏ s, f s (k s)) (∏ s, v s) := by
  intro m
  induction m with
  | zero =>
    intro f v B _ _ _
    exact ⟨(hasSum_fintype _).summable, by
      convert hasSum_fintype (fun k : Fin 0 → ℕ ↦ ∏ s : Fin 0, f s (k s)) using 1
      simp⟩
  | succ m ih =>
    intro f v B hf hB hle
    have hprev := ih (fun s ↦ f s.castSucc) (fun s ↦ v s.castSucc) (fun s ↦ B s.castSucc)
      (fun s ↦ hf s.castSucc) (fun s ↦ hB s.castSucc) (fun s k ↦ hle s.castSucc k)
    have hB_nn : ∀ s k, 0 ≤ B s k := fun s k ↦ (abs_nonneg _).trans (hle s k)
    let e : (Fin (m + 1) → ℕ) ≃ (ℕ × (Fin m → ℕ)) :=
      { toFun := fun k ↦ (k (Fin.last m), fun s ↦ k s.castSucc)
        invFun := fun p ↦ Fin.snoc p.2 p.1
        left_inv := fun k ↦ Fin.snoc_init_self k
        right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp }
    have hB_prod : Summable (fun p : ℕ × (Fin m → ℕ) ↦ B (Fin.last m) p.1 * ∏ s : Fin m, B s.castSucc (p.2 s)) := by
      refine summable_of_sum_le
        (c := (∑' k : ℕ, B (Fin.last m) k) * (∑' k : Fin m → ℕ, ∏ s : Fin m, B s.castSucc (k s)))
        (fun p ↦ mul_nonneg (hB_nn _ _) (Finset.prod_nonneg fun s _ ↦ hB_nn _ _)) fun F ↦ ?_
      calc ∑ p ∈ F, B (Fin.last m) p.1 * ∏ s : Fin m, B s.castSucc (p.2 s)
          ≤ ∑ p ∈ (F.image Prod.fst) ×ˢ (F.image Prod.snd), B (Fin.last m) p.1 * ∏ s : Fin m, B s.castSucc (p.2 s) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun p hp ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩)
              (fun _ _ _ ↦ mul_nonneg (hB_nn _ _) (Finset.prod_nonneg fun s _ ↦ hB_nn _ _))
        _ = (∑ k ∈ F.image Prod.fst, B (Fin.last m) k) * (∑ k ∈ F.image Prod.snd, ∏ s : Fin m, B s.castSucc (k s)) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul
            ((hB (Fin.last m)).sum_le_tsum _ fun _ _ ↦ hB_nn _ _)
            (hprev.1.sum_le_tsum _ fun _ _ ↦ Finset.prod_nonneg fun s _ ↦ hB_nn _ _)
            (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun s _ ↦ hB_nn _ _)
            (tsum_nonneg fun _ ↦ hB_nn _ _)
    have hB_snoc : Summable (fun k : Fin (m + 1) → ℕ ↦ ∏ s : Fin (m + 1), B s (k s)) := by
      refine (e.summable_iff.mpr hB_prod).congr fun k ↦ ?_
      change B (Fin.last m) (k (Fin.last m)) * ∏ s : Fin m, B s.castSucc (k s.castSucc) = _
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hf_prod_norm : Summable (fun p : ℕ × (Fin m → ℕ) ↦ ‖f (Fin.last m) p.1 * ∏ s : Fin m, f s.castSucc (p.2 s)‖) := by
      refine hB_prod.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      exact mul_le_mul (hle _ _) (Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun s _ ↦ hle _ _))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (hB_nn _ _)
    have hf_prod : HasSum (fun p : ℕ × (Fin m → ℕ) ↦ f (Fin.last m) p.1 * ∏ s : Fin m, f s.castSucc (p.2 s))
        (v (Fin.last m) * ∏ s : Fin m, v s.castSucc) :=
      (hf (Fin.last m)).mul hprev.2 hf_prod_norm.of_norm
    have hf_snoc : HasSum (fun k : Fin (m + 1) → ℕ ↦ ∏ s : Fin (m + 1), f s (k s)) (∏ s : Fin (m + 1), v s) := by
      rw [Fin.prod_univ_castSucc, mul_comm]
      refine (e.hasSum_iff.mpr hf_prod).congr_fun fun k ↦ ?_
      change (∏ s : Fin (m + 1), f s (k s)) = f (Fin.last m) (k (Fin.last m)) * ∏ s : Fin m, f s.castSucc (k s.castSucc)
      rw [Fin.prod_univ_castSucc, mul_comm]
    exact ⟨hB_snoc, hf_snoc⟩

theorem OMA.solution : type_of% @OMA.S_mo_279498.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. m = 1 reduction
    intro n δ γ a c
    simp [genLauricella, lauricellaFDEuler]
  · -- 2. S_m factor permutation invariance
    intro n m δ γ a c σ
    unfold genLauricella
    refine setIntegral_congr_fun (measurableSet_stdSimplex n) fun x _ ↦ ?_
    congr 2
    exact Equiv.prod_comp σ (fun s ↦ (1 - ∑ j, c s j * x j) ^ γ s)
  · -- 3. Drop factor with γ (Fin.last m) = 0
    intro n m δ γ a c h0
    unfold genLauricella
    refine setIntegral_congr_fun (measurableSet_stdSimplex n) fun x _ ↦ ?_
    rw [Fin.prod_univ_castSucc, h0, Real.rpow_zero, mul_one]
  · -- 4. Merge identical linear factors
    intro n δ γ₁ γ₂ a c hc
    unfold genLauricella lauricellaFDEuler
    refine setIntegral_congr_fun (measurableSet_stdSimplex n) fun x hx ↦ ?_
    obtain ⟨L, _, hLpos, _, hbd⟩ := linear_factor_bounds c hc
    have hpos : 0 < 1 - ∑ j, c j * x j := lt_of_lt_of_le hLpos (hbd x hx).1
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [← Real.rpow_add hpos]
  · -- 5. Dirichlet simplex Beta evaluation (m = 0 and c = 0)
    intro n δ a hδ ha
    have h0 := (dirichlet_simplex_eval n δ a hδ ha).2
    refine ⟨by simpa [genLauricella] using h0, fun m γ ↦ ?_⟩
    simpa [genLauricella] using h0
  · -- 6. Strict positivity on Δ_n
    intro n m δ γ a c hδ ha hc
    have hdir := dirichlet_simplex_eval n δ a hδ ha
    have hS_meas : MeasurableSet (OMA.S_mo_279498.stdSimplex n) := measurableSet_stdSimplex n
    have hbd_all : ∀ s : Fin m, ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧
        ∀ x ∈ OMA.S_mo_279498.stdSimplex n,
          l ≤ (1 - ∑ j, c s j * x j) ^ γ s ∧ (1 - ∑ j, c s j * x j) ^ γ s ≤ u := by
      intro s
      obtain ⟨L, U, hL, hLU, hlu⟩ := linear_factor_bounds (c s) (hc s)
      refine ⟨min (L ^ γ s) (U ^ γ s), max (L ^ γ s) (U ^ γ s),
        lt_min (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos (lt_of_lt_of_le hL hLU) _),
        min_le_max, fun x hx ↦ ?_⟩
      by_cases hγ : 0 ≤ γ s
      · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hL.le (hlu x hx).1 hγ),
          (Real.rpow_le_rpow (lt_of_lt_of_le hL (hlu x hx).1).le (hlu x hx).2 hγ).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hL (hlu x hx).1) (hlu x hx).2 (by linarith)),
          (Real.rpow_le_rpow_of_nonpos hL (hlu x hx).1 (by linarith)).trans (le_max_left _ _)⟩
    choose lf uf hlf_pos hlf_le hlf_bd using hbd_all
    let Ltot : ℝ := ∏ s : Fin m, lf s
    let Utot : ℝ := ∏ s : Fin m, uf s
    have hLtot_pos : 0 < Ltot := Finset.prod_pos fun s _ ↦ hlf_pos s
    have hmeas_int : AEStronglyMeasurable (fun x : Fin n → ℝ ↦
        (1 - ∑ r, x r) ^ δ * (∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s) * (∏ i, x i ^ a i))
        (volume.restrict (OMA.S_mo_279498.stdSimplex n)) := by
      refine Measurable.aestronglyMeasurable ?_
      exact (((measurable_const.sub (Finset.measurable_sum univ fun r _ ↦ measurable_pi_apply r)).pow_const δ).mul
        (Finset.measurable_prod univ fun s _ ↦
          (measurable_const.sub (Finset.measurable_sum univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))).pow_const (γ s))).mul
        (Finset.measurable_prod univ fun i _ ↦ (measurable_pi_apply i).pow_const (a i))
    have hdom : IntegrableOn (fun x : Fin n → ℝ ↦
        (1 - ∑ r, x r) ^ δ * (∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s) * (∏ i, x i ^ a i))
        (OMA.S_mo_279498.stdSimplex n) := by
      refine (hdir.1.const_mul Utot).mono' hmeas_int (ae_restrict_of_forall_mem hS_meas fun x hx ↦ ?_)
      have hdir_nn : 0 ≤ (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i) :=
        mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx.1 i) _)
      have hprod_nn : 0 ≤ ∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s :=
        Finset.prod_nonneg fun s _ ↦ (hlf_pos s).le.trans (hlf_bd s x hx).1
      have hprod_le : ∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s ≤ Utot :=
        Finset.prod_le_prod (fun s _ ↦ (hlf_pos s).le.trans (hlf_bd s x hx).1) fun s _ ↦ (hlf_bd s x hx).2
      rw [Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
      nlinarith
    have hle_int : ∫ x in OMA.S_mo_279498.stdSimplex n,
          Ltot * ((1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i)) ≤
        genLauricella n m δ γ a c := by
      refine setIntegral_mono_on (hdir.1.const_mul Ltot) hdom hS_meas fun x hx ↦ ?_
      have hdir_nn : 0 ≤ (1 - ∑ r, x r) ^ δ * (∏ i, x i ^ a i) :=
        mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
          (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx.1 i) _)
      have hprod_ge : Ltot ≤ ∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s :=
        Finset.prod_le_prod (fun s _ ↦ (hlf_pos s).le) fun s _ ↦ (hlf_bd s x hx).1
      nlinarith
    have hD_pos : 0 < dirichletBeta n δ a := by
      unfold dirichletBeta
      exact div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
        (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by linarith [ha i])))
        (Real.Gamma_pos_of_pos (by
          have : 0 ≤ ∑ i : Fin n, (a i + 1) := Finset.sum_nonneg fun i _ ↦ by linarith [ha i]
          linarith))
    rw [integral_const_mul, hdir.2] at hle_int
    exact lt_of_lt_of_le (mul_pos hLtot_pos hD_pos) hle_int
  · -- 7. n = 1, ∀ m duality to Lauricella F_D^{(m)}
    intro m δ γ a c hδ ha0 hc
    let e1 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp1 : MeasurePreserving e1 volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have hgen_eq : genLauricella 1 m δ γ a c =
        ∫ x in Ioo (0 : ℝ) 1,
          (1 - x) ^ δ * (∏ s : Fin m, (1 - c s 0 * x) ^ γ s) * x ^ a 0 := by
      have hS1 : OMA.S_mo_279498.stdSimplex 1 = e1 ⁻¹' Icc (0 : ℝ) 1 := by
        ext x; simp [OMA.S_mo_279498.stdSimplex, e1]
      have hS1_meas : MeasurableSet (OMA.S_mo_279498.stdSimplex 1) := by
        rw [hS1]; exact measurableSet_Icc.preimage e1.measurable
      unfold genLauricella
      rw [← integral_indicator hS1_meas]
      have hcomp : (OMA.S_mo_279498.stdSimplex 1).indicator
          (fun x : Fin 1 → ℝ ↦
            (1 - ∑ r, x r) ^ δ * (∏ s : Fin m, (1 - ∑ j, c s j * x j) ^ γ s) * (∏ i, x i ^ a i)) =
          fun x ↦ (Icc (0 : ℝ) 1).indicator
            (fun t : ℝ ↦ (1 - t) ^ δ * (∏ s : Fin m, (1 - c s 0 * t) ^ γ s) * t ^ a 0) (e1 x) := by
        funext x
        by_cases hx : e1 x ∈ Icc (0 : ℝ) 1
        · have hx' : x ∈ OMA.S_mo_279498.stdSimplex 1 := by rw [hS1]; exact hx
          rw [indicator_of_mem hx', indicator_of_mem hx]
          simp [e1, Fin.sum_univ_one]
        · have hx' : x ∉ OMA.S_mo_279498.stdSimplex 1 := by rw [hS1]; exact hx
          simp [indicator_of_notMem hx, indicator_of_notMem hx']
      rw [hcomp, hmp1.integral_comp', integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hgen_eq]
    let coeff : (Fin m → ℕ) → ℝ := fun k ↦
      ∏ s : Fin m, (-1 : ℝ) ^ k s * Ring.choose (γ s) (k s) * c s 0 ^ k s
    let B : Fin m → ℕ → ℝ := fun s k ↦ |Ring.choose (γ s) k| * |c s 0| ^ k
    have hB_summ : ∀ s : Fin m, Summable (B s) := fun s ↦
      (real_binomial_hasSum (γ := γ s) (x := 0) (hc s) le_rfl zero_le_one).1
    have hB_pi : Summable (fun k : Fin m → ℕ ↦ ∏ s, B s (k s)) :=
      (pi_hasSum_mul m (fun s k ↦ 0) (fun _ ↦ 0) B (fun _ ↦ hasSum_zero) hB_summ
        (fun s k ↦ by simp; exact mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))).1
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    let F : (Fin m → ℕ) → ℝ → ℝ := fun k x ↦
      coeff k * ((1 - x) ^ δ * x ^ (a 0 + ∑ s, (k s : ℝ)))
    let bnd : (Fin m → ℕ) → ℝ → ℝ := fun k x ↦
      (∏ s, B s (k s)) * ((1 - x) ^ δ * x ^ a 0)
    have hbeta0 := real_beta_eval (by linarith : 0 < a 0 + 1) (by linarith : 0 < δ + 1)
    have hF_meas : ∀ k : Fin m → ℕ, AEStronglyMeasurable (F k) μ := fun k ↦
      (measurable_const.mul ((measurable_const.sub measurable_id).pow_const δ |>.mul
        (measurable_id.pow_const (a 0 + ∑ s, (k s : ℝ))))).aestronglyMeasurable
    have hF_bnd : ∀ k : Fin m → ℕ, ∀ᵐ x ∂μ, ‖F k x‖ ≤ bnd k x := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      have h1x : 0 ≤ 1 - x := by linarith [hx.2]
      have hx_pow_le : x ^ (a 0 + ∑ s, (k s : ℝ)) ≤ x ^ a 0 := by
        rw [Real.rpow_add hx.1]
        exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
          (Real.rpow_le_one hx.1.le hx.2.le (Finset.sum_nonneg fun s _ ↦ Nat.cast_nonneg _))
      have hcoeff_le : |coeff k| ≤ ∏ s, B s (k s) := by
        dsimp only [coeff, B]
        rw [Finset.abs_prod]
        refine Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) fun s _ ↦ ?_
        simp [abs_mul, abs_pow]
      rw [Real.norm_eq_abs]
      dsimp only [F, bnd]
      rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg h1x _) (Real.rpow_nonneg hx.1.le _))]
      exact mul_le_mul hcoeff_le (mul_le_mul_of_nonneg_left hx_pow_le (Real.rpow_nonneg h1x _))
        (mul_nonneg (Real.rpow_nonneg h1x _) (Real.rpow_nonneg hx.1.le _))
        (Finset.prod_nonneg fun s _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
    have hbnd_summ : ∀ᵐ x ∂μ, Summable (fun k : Fin m → ℕ ↦ bnd k x) :=
      Eventually.of_forall fun x ↦ hB_pi.mul_right _
    have hbnd_int : Integrable (fun x ↦ ∑' k : Fin m → ℕ, bnd k x) μ := by
      simp_rw [show ∀ x, (∑' k : Fin m → ℕ, bnd k x) =
        (∑' k : Fin m → ℕ, ∏ s, B s (k s)) * ((1 - x) ^ δ * x ^ a 0) from fun x ↦ tsum_mul_right]
      have h0 : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ δ * x ^ a 0) (Ioo 0 1) := by
        simpa only [add_sub_cancel_right] using hbeta0.1
      exact h0.const_mul _
    have hlim : ∀ᵐ x ∂μ, HasSum (fun k : Fin m → ℕ ↦ F k x)
        ((1 - x) ^ δ * (∏ s : Fin m, (1 - c s 0 * x) ^ γ s) * x ^ a 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      have hpi := pi_hasSum_mul m
        (fun s k ↦ (-1 : ℝ) ^ k * Ring.choose (γ s) k * c s 0 ^ k * x ^ k)
        (fun s ↦ (1 - c s 0 * x) ^ γ s) B
        (fun s ↦ (real_binomial_hasSum (γ := γ s) (hc s) hx.1.le hx.2.le).2)
        hB_summ
        (fun s k ↦ by
          simp only [B, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx.1.le]
          exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _))
            (pow_le_one₀ hx.1.le hx.2.le))
      have hm := hpi.2.mul_left ((1 - x) ^ δ * x ^ a 0)
      rw [show (1 - x) ^ δ * x ^ a 0 * ∏ s : Fin m, (1 - c s 0 * x) ^ γ s =
        (1 - x) ^ δ * (∏ s : Fin m, (1 - c s 0 * x) ^ γ s) * x ^ a 0 by ring] at hm
      refine hm.congr_fun fun k ↦ ?_
      dsimp only [F, coeff]
      rw [show (∏ s : Fin m, (-1 : ℝ) ^ k s * Ring.choose (γ s) (k s) * c s 0 ^ k s * x ^ k s) =
        (∏ s : Fin m, (-1 : ℝ) ^ k s * Ring.choose (γ s) (k s) * c s 0 ^ k s) *
        (∏ s : Fin m, x ^ k s) by rw [← Finset.prod_mul_distrib]]
      have hxprod : x ^ a 0 * ∏ s : Fin m, x ^ k s = x ^ (a 0 + ∑ s : Fin m, (k s : ℝ)) := by
        rw [Finset.prod_congr rfl fun s _ ↦ (Real.rpow_natCast x (k s)).symm,
          ← Real.rpow_sum_of_pos hx.1, ← Real.rpow_add hx.1]
      rw [← hxprod]; ring
    have hdct := hasSum_integral_of_dominated_convergence (μ := μ) bnd hF_meas hF_bnd hbnd_summ hbnd_int hlim
    refine hdct.congr_fun fun k ↦ ?_
    dsimp only [F]
    rw [integral_const_mul]
    have hbk := (real_beta_eval
      (by have : 0 ≤ ∑ s : Fin m, (k s : ℝ) := Finset.sum_nonneg fun s _ ↦ Nat.cast_nonneg _; linarith :
        0 < a 0 + 1 + ∑ s : Fin m, (k s : ℝ))
      (by linarith : 0 < δ + 1)).2
    have hbk' : ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ δ * x ^ (a 0 + ∑ s : Fin m, (k s : ℝ)) =
        Real.Gamma (δ + 1) * Real.Gamma (a 0 + 1 + ∑ s : Fin m, (k s : ℝ)) /
          Real.Gamma (δ + 2 + a 0 + ∑ s : Fin m, (k s : ℝ)) := by
      convert hbk using 1
      · refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by ring_nf
      · congr 2; ring
    rw [show ∫ x, (1 - x) ^ δ * x ^ (a 0 + ∑ s : Fin m, (k s : ℝ)) ∂μ =
      ∫ x in Ioo (0 : ℝ) 1, (1 - x) ^ δ * x ^ (a 0 + ∑ s : Fin m, (k s : ℝ)) from rfl, hbk']
