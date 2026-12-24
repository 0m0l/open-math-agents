import OMAStatements.S_mo_158638
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.StrongLaw

open Finset Real Nat

namespace MO158638

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Real Topology BigOperators

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f P) (hf_sq : Integrable (fun ω => f ω ^ 2) P) :
    Integrable f P ∧ ∫ ω, |f ω| ∂P ≤ √(∫ ω, f ω ^ 2 ∂P) := by
  have h1 : ∀ ω, ‖f ω‖ ≤ 1 + f ω ^ 2 := fun ω => by
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f ω), sq_nonneg (|f ω| - 1)]
  have hint : Integrable f P :=
    ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_meas (Eventually.of_forall h1)
  refine ⟨hint, ?_⟩
  have hsq_nn : 0 ≤ ∫ ω, f ω ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  by_cases h0 : ∫ ω, f ω ^ 2 ∂P = 0
  · rw [h0, Real.sqrt_zero]
    have hae : ∀ᵐ ω ∂P, f ω ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (f ω)) hf_sq).mp h0
    have hae0 : ∀ᵐ ω ∂P, |f ω| = 0 := by
      filter_upwards [hae] with ω hω
      simp [sq_eq_zero_iff.mp hω]
    rw [integral_eq_zero_of_ae hae0]
  · have hpos : 0 < ∫ ω, f ω ^ 2 ∂P := lt_of_le_of_ne hsq_nn (Ne.symm h0)
    set c : ℝ := √(∫ ω, f ω ^ 2 ∂P)
    have hc : 0 < c := Real.sqrt_pos.mpr hpos
    have hle : ∀ ω, |f ω| ≤ c / 2 + f ω ^ 2 / (2 * c) := fun ω => by
      have hsq : 0 ≤ (c - |f ω|) ^ 2 := sq_nonneg _
      have hsq2 : |f ω| ^ 2 = f ω ^ 2 := sq_abs _
      have hdiff : c / 2 + f ω ^ 2 / (2 * c) - |f ω| = (c - |f ω|) ^ 2 / (2 * c) := by
        field_simp [hc.ne']
        nlinarith [hsq2]
      have hnn : 0 ≤ (c - |f ω|) ^ 2 / (2 * c) := div_nonneg hsq (by positivity)
      linarith
    calc ∫ ω, |f ω| ∂P
        ≤ ∫ ω, (c / 2 + f ω ^ 2 / (2 * c)) ∂P :=
          integral_mono hint.abs ((integrable_const _).add (hf_sq.div_const _)) hle
      _ = c / 2 + (∫ ω, f ω ^ 2 ∂P) / (2 * c) := by
          rw [integral_add (integrable_const _) (hf_sq.div_const _), integral_const,
            integral_div, probReal_univ, one_smul]
      _ = c := by
          have hc2 : c ^ 2 = ∫ ω, f ω ^ 2 ∂P := Real.sq_sqrt hsq_nn
          field_simp [hc.ne']
          linarith

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp (↑a * Complex.I) - Complex.exp (↑b * Complex.I) =
      Complex.exp (↑b * Complex.I) * (Complex.exp (↑(a - b) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set x : ℝ := a - b
  have hnorm : ‖Complex.exp (↑x * Complex.I) - 1‖ = √((Real.cos x - 1) ^ 2 + Real.sin x ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hnorm]
  have htrig : (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq x
    have h2 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul' (x / 2)
      rw [show 2 * (x / 2) = x by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    nlinarith
  rw [htrig]
  have hsin : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq_le : 4 * Real.sin (x / 2) ^ 2 ≤ x ^ 2 := by
    have h1 : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (x / 2)), ← sq_abs (x / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    linarith
  calc √(4 * Real.sin (x / 2) ^ 2) ≤ √(x ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = |x| := Real.sqrt_sq_eq_abs x

private lemma charFun_sub_le_mul_integral_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → ℝ}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hint : Integrable (fun ω => U ω - V ω) P) (t : ℝ) :
    ‖charFun (P.map U) t - charFun (P.map V) t‖ ≤ |t| * ∫ ω, |U ω - V ω| ∂P := by
  have hU_cf : charFun (P.map U) t = ∫ ω, Complex.exp (↑(t * U ω) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hU (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hV_cf : charFun (P.map V) t = ∫ ω, Complex.exp (↑(t * V ω) * Complex.I) ∂P := by
    rw [charFun_apply_real, integral_map hV (by fun_prop)]
    simp only [Complex.ofReal_mul]
  rw [hU_cf, hV_cf]
  have hintU : Integrable (fun ω => Complex.exp (↑(t * U ω) * Complex.I)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hintV : Integrable (fun ω => Complex.exp (↑(t * V ω) * Complex.I)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub hintU hintV]
  calc ‖∫ ω, (Complex.exp (↑(t * U ω) * Complex.I) - Complex.exp (↑(t * V ω) * Complex.I)) ∂P‖
      ≤ ∫ ω, ‖Complex.exp (↑(t * U ω) * Complex.I) - Complex.exp (↑(t * V ω) * Complex.I)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |t * U ω - t * V ω| ∂P := by
        refine integral_mono (hintU.sub hintV).norm ?_ fun ω =>
          norm_exp_I_mul_sub_exp_I_mul_le (t * U ω) (t * V ω)
        have : (fun ω => |t * U ω - t * V ω|) = fun ω => |t| * |U ω - V ω| := by
          ext ω; rw [← mul_sub, abs_mul]
        rw [this]
        exact hint.abs.const_mul |t|
    _ = |t| * ∫ ω, |U ω - V ω| ∂P := by
        have : (fun ω => |t * U ω - t * V ω|) = fun ω => |t| * |U ω - V ω| := by
          ext ω; rw [← mul_sub, abs_mul]
        rw [this, integral_const_mul]

private lemma lag1Autocorr_affine {Ω : Type*} (X : ℕ → Ω → ℝ) (μ σ : ℝ) (hσ : σ ≠ 0)
    (n : ℕ) (ω : Ω) :
    OMA.S_mo_158638.lag1Autocorr (fun i ω => (X i ω - μ) / σ) n ω =
      OMA.S_mo_158638.lag1Autocorr X n ω := by
  unfold OMA.S_mo_158638.lag1Autocorr
  set mX : ℝ := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), X t ω
  have hmZ : ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), (X t ω - μ) / σ = (mX - μ) / σ := by
    have hsum : (∑ t ∈ range (n + 1), (X t ω - μ) / σ) =
        ((∑ t ∈ range (n + 1), X t ω) - ((n : ℝ) + 1) * μ) / σ := by
      rw [← sum_div, sum_sub_distrib, sum_const, card_range,
        nsmul_eq_mul, cast_add, cast_one]
    rw [hsum]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [mX]
    field_simp [hσ, hn1]
  rw [hmZ]
  have hsub : ∀ k, (X k ω - μ) / σ - (mX - μ) / σ = (X k ω - mX) / σ := fun k => by
    field_simp [hσ]
    ring
  simp_rw [hsub]
  have hnum : (∑ t ∈ Icc 1 n, (X t ω - mX) / σ * ((X (t - 1) ω - mX) / σ)) =
      (∑ t ∈ Icc 1 n, (X t ω - mX) * (X (t - 1) ω - mX)) / σ ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    ring
  have hden : (∑ t ∈ Icc 1 n, ((X (t - 1) ω - mX) / σ) ^ 2) =
      (∑ t ∈ Icc 1 n, (X (t - 1) ω - mX) ^ 2) / σ ^ 2 := by
    rw [sum_div]
    refine sum_congr rfl fun t _ => ?_
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ (pow_ne_zero 2 hσ)]

section Standardized

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Z : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
private lemma prod_lag_integrable_and_mean_zero
    (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_int : ∀ i, Integrable (Z i) P)
    (hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hZ1 : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = 1)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => Z t ω * Z (t - 1) ω) P ∧
    Integrable (fun ω => (Z t ω * Z (t - 1) ω) ^ 2) P ∧
    (∫ ω, Z t ω * Z (t - 1) ω ∂P = 0) ∧
    (∫ ω, (Z t ω * Z (t - 1) ω) ^ 2 ∂P = 1) := by
  have hne : t ≠ t - 1 := by omega
  have hind := hZ_indep.indepFun hne
  have hint1 : Integrable (fun ω => Z t ω * Z (t - 1) ω) P :=
    hind.integrable_mul (hZ_int t) (hZ_int (t - 1))
  have hmean : ∫ ω, Z t ω * Z (t - 1) ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral (hZ_meas t).aestronglyMeasurable
      (hZ_meas (t - 1)).aestronglyMeasurable, hZ0 t, zero_mul]
  have hind_sq : IndepFun (fun ω => Z t ω ^ 2) (fun ω => Z (t - 1) ω ^ 2) P :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hsq_eq : (fun ω => (Z t ω * Z (t - 1) ω) ^ 2) = fun ω => Z t ω ^ 2 * Z (t - 1) ω ^ 2 := by
    ext ω; ring
  have hint2 : Integrable (fun ω => (Z t ω * Z (t - 1) ω) ^ 2) P := by
    rw [hsq_eq]
    exact hind_sq.integrable_mul (hZ_sq t) (hZ_sq (t - 1))
  have hvar : ∫ ω, (Z t ω * Z (t - 1) ω) ^ 2 ∂P = 1 := by
    rw [hsq_eq, hind_sq.integral_fun_mul_eq_mul_integral
      ((hZ_meas t).pow_const 2).aestronglyMeasurable
      ((hZ_meas (t - 1)).pow_const 2).aestronglyMeasurable, hZ1 t, hZ1 (t - 1), mul_one]
  exact ⟨hint1, hint2, hmean, hvar⟩

omit [IsProbabilityMeasure P] in
private lemma prod_lag_orthog
    (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_int : ∀ i, Integrable (Z i) P)
    (hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0)
    {s t : ℕ} (hs : 1 ≤ s) (hst : s < t) :
    Integrable (fun ω => (Z t ω * Z (t - 1) ω) * (Z s ω * Z (s - 1) ω)) P ∧
    ∫ ω, (Z t ω * Z (t - 1) ω) * (Z s ω * Z (s - 1) ω) ∂P = 0 := by
  have hdisj : Disjoint ({t} : Finset ℕ) ({t - 1, s, s - 1} : Finset ℕ) := by
    simp only [disjoint_singleton_left, mem_insert, mem_singleton]
    omega
  have hind_fin := hZ_indep.indepFun_finset₀ {t} {t - 1, s, s - 1} hdisj hZ_meas
  have hm1 : Measurable (fun v : ({t} : Finset ℕ) → ℝ => v ⟨t, mem_singleton_self t⟩) :=
    measurable_pi_apply _
  have hm2 : Measurable (fun v : ({t - 1, s, s - 1} : Finset ℕ) → ℝ =>
      v ⟨t - 1, by simp⟩ * (v ⟨s, by simp⟩ * v ⟨s - 1, by simp⟩)) := by
    fun_prop
  have hind : IndepFun (Z t) (fun ω => Z (t - 1) ω * (Z s ω * Z (s - 1) ω)) P :=
    hind_fin.comp hm1 hm2
  have hint_rest : Integrable (fun ω => Z (t - 1) ω * (Z s ω * Z (s - 1) ω)) P := by
    by_cases heq : s = t - 1
    · have h1 : (fun ω => Z (t - 1) ω * (Z s ω * Z (s - 1) ω)) =
          fun ω => Z (t - 1) ω ^ 2 * Z (s - 1) ω := by
        ext ω; rw [heq]; ring
      rw [h1]
      have hne : t - 1 ≠ s - 1 := by omega
      have hind2 : IndepFun (fun ω => Z (t - 1) ω ^ 2) (Z (s - 1)) P :=
        (hZ_indep.indepFun hne).comp (measurable_id.pow_const 2) measurable_id
      exact hind2.integrable_mul (hZ_sq (t - 1)) (hZ_int (s - 1))
    · have hdisj2 : Disjoint ({t - 1} : Finset ℕ) ({s, s - 1} : Finset ℕ) := by
        simp only [disjoint_singleton_left, mem_insert, mem_singleton]
        omega
      have hind2 : IndepFun (Z (t - 1)) (fun ω => Z s ω * Z (s - 1) ω) P :=
        (hZ_indep.indepFun_finset₀ {t - 1} {s, s - 1} hdisj2 hZ_meas).comp
          (measurable_pi_apply (⟨t - 1, mem_singleton_self _⟩ : ({t - 1} : Finset ℕ)))
          ((measurable_pi_apply (⟨s, mem_insert_self _ _⟩ : ({s, s - 1} : Finset ℕ))).mul
            (measurable_pi_apply (⟨s - 1, mem_insert_of_mem (mem_singleton_self _)⟩ :
              ({s, s - 1} : Finset ℕ))))
      have hne_s : s ≠ s - 1 := by omega
      have hint_s : Integrable (fun ω => Z s ω * Z (s - 1) ω) P :=
        (hZ_indep.indepFun hne_s).integrable_mul (hZ_int s) (hZ_int (s - 1))
      exact hind2.integrable_mul (hZ_int (t - 1)) hint_s
  have hrew : (fun ω => (Z t ω * Z (t - 1) ω) * (Z s ω * Z (s - 1) ω)) =
      fun ω => Z t ω * (Z (t - 1) ω * (Z s ω * Z (s - 1) ω)) := by
    ext ω; ring
  rw [hrew]
  refine ⟨hind.integrable_mul (hZ_int t) hint_rest, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral (hZ_meas t).aestronglyMeasurable
    (((hZ_meas (t - 1)).mul ((hZ_meas s).mul (hZ_meas (s - 1)))).aestronglyMeasurable),
    hZ0 t, zero_mul]

omit [IsProbabilityMeasure P] in
private lemma sum_prod_lag_sq_integral
    (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_int : ∀ i, Integrable (Z i) P)
    (hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hZ1 : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = 1)
    (S : Finset ℕ) (hS : ∀ t ∈ S, 1 ≤ t) :
    Integrable (fun ω => (∑ t ∈ S, Z t ω * Z (t - 1) ω) ^ 2) P ∧
    ∫ ω, (∑ t ∈ S, Z t ω * Z (t - 1) ω) ^ 2 ∂P = (S.card : ℝ) := by
  have hpair : ∀ s ∈ S, ∀ t ∈ S,
      Integrable (fun ω => (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω)) P ∧
      ∫ ω, (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω) ∂P = if s = t then 1 else 0 := by
    intro s hs t ht
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have h := prod_lag_orthog hZ_indep hZ_meas hZ_int hZ_sq hZ0 (hS s hs) hlt
      have hcomm : (fun ω => (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω)) =
          fun ω => (Z t ω * Z (t - 1) ω) * (Z s ω * Z (s - 1) ω) := by ext ω; ring
      rw [hcomm, if_neg hlt.ne]
      exact h
    · have h := prod_lag_integrable_and_mean_zero hZ_indep hZ_meas hZ_int hZ_sq hZ0 hZ1 (hS s hs)
      have hsq : (fun ω => (Z s ω * Z (s - 1) ω) * (Z s ω * Z (s - 1) ω)) =
          fun ω => (Z s ω * Z (s - 1) ω) ^ 2 := by ext ω; ring
      rw [hsq, if_pos rfl]
      exact ⟨h.2.1, h.2.2.2⟩
    · have h := prod_lag_orthog hZ_indep hZ_meas hZ_int hZ_sq hZ0 (hS t ht) hgt
      rw [if_neg hgt.ne']
      exact h
  have hexp : (fun ω => (∑ t ∈ S, Z t ω * Z (t - 1) ω) ^ 2) =
      fun ω => ∑ s ∈ S, ∑ t ∈ S, (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω) := by
    ext ω
    rw [sq, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum]
  rw [hexp]
  have hint_inner : ∀ s ∈ S,
      Integrable (fun ω => ∑ t ∈ S, (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω)) P :=
    fun s hs => integrable_finsetSum S fun t ht => (hpair s hs t ht).1
  refine ⟨integrable_finsetSum S hint_inner, ?_⟩
  rw [integral_finsetSum S hint_inner]
  have h1 : ∀ s ∈ S,
      (∫ ω, ∑ t ∈ S, (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω) ∂P) = 1 := by
    intro s hs
    rw [integral_finsetSum S fun t ht => (hpair s hs t ht).1]
    calc (∑ t ∈ S, ∫ ω, (Z s ω * Z (s - 1) ω) * (Z t ω * Z (t - 1) ω) ∂P)
        = ∑ t ∈ S, if s = t then (1 : ℝ) else 0 :=
          sum_congr rfl fun t ht => (hpair s hs t ht).2
      _ = 1 := by simp [hs]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]

omit [IsProbabilityMeasure P] in
private lemma sum_Z_sq_integral
    (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_int : ∀ i, Integrable (Z i) P)
    (hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hZ1 : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = 1)
    (S : Finset ℕ) :
    Integrable (fun ω => (∑ t ∈ S, Z t ω) ^ 2) P ∧
    ∫ ω, (∑ t ∈ S, Z t ω) ^ 2 ∂P = (S.card : ℝ) := by
  have hpair : ∀ s ∈ S, ∀ t ∈ S,
      Integrable (fun ω => Z s ω * Z t ω) P ∧
      ∫ ω, Z s ω * Z t ω ∂P = if s = t then 1 else 0 := by
    intro s _ t _
    by_cases hst : s = t
    · subst hst
      have hsq : (fun ω => Z s ω * Z s ω) = fun ω => Z s ω ^ 2 := by ext ω; ring
      rw [hsq, if_pos rfl]
      exact ⟨hZ_sq s, hZ1 s⟩
    · have hind := hZ_indep.indepFun hst
      rw [if_neg hst]
      refine ⟨hind.integrable_mul (hZ_int s) (hZ_int t), ?_⟩
      rw [hind.integral_fun_mul_eq_mul_integral (hZ_meas s).aestronglyMeasurable
        (hZ_meas t).aestronglyMeasurable, hZ0 s, zero_mul]
  have hexp : (fun ω => (∑ t ∈ S, Z t ω) ^ 2) = fun ω => ∑ s ∈ S, ∑ t ∈ S, Z s ω * Z t ω := by
    ext ω; rw [sq, sum_mul]; refine sum_congr rfl fun s _ => mul_sum ..
  rw [hexp]
  have hint_inner : ∀ s ∈ S, Integrable (fun ω => ∑ t ∈ S, Z s ω * Z t ω) P :=
    fun s hs => integrable_finsetSum S fun t ht => (hpair s hs t ht).1
  refine ⟨integrable_finsetSum S hint_inner, ?_⟩
  rw [integral_finsetSum S hint_inner]
  have h1 : ∀ s ∈ S, (∫ ω, ∑ t ∈ S, Z s ω * Z t ω ∂P) = 1 := by
    intro s hs
    rw [integral_finsetSum S fun t ht => (hpair s hs t ht).1]
    calc (∑ t ∈ S, ∫ ω, Z s ω * Z t ω ∂P)
        = ∑ t ∈ S, if s = t then (1 : ℝ) else 0 :=
          sum_congr rfl fun t ht => (hpair s hs t ht).2
      _ = 1 := by simp [hs]
  rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]

/-- Block sum `W L k ω = ∑ j ∈ Icc 1 L, Z (k*(L+1)+j) ω * Z (k*(L+1)+j-1) ω`. -/
private def blockSum (Z : ℕ → Ω → ℝ) (L k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Icc 1 L, Z (k * (L + 1) + j) ω * Z (k * (L + 1) + j - 1) ω

omit [IsProbabilityMeasure P] in
private lemma blockSum_aemeasurable (hZ_meas : ∀ i, AEMeasurable (Z i) P) (L k : ℕ) :
    AEMeasurable (blockSum Z L k) P := by
  unfold blockSum
  exact aemeasurable_fun_sum _ fun j _ => (hZ_meas _).mul (hZ_meas _)

private lemma blockSum_identDistrib
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (L k : ℕ) :
    IdentDistrib (blockSum Z L k) (blockSum Z L 0) P P := by
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i => (hZ_ident i).aemeasurable_fst
  let idx (r : ℕ) : Fin (L + 1) → ℕ := fun j => r * (L + 1) + j.val
  have hidx_inj : ∀ r, Function.Injective (idx r) := fun r a b h => by
    apply Fin.ext
    dsimp [idx] at h
    omega
  let tup (r : ℕ) (ω : Ω) : Fin (L + 1) → ℝ := fun j => Z (idx r j) ω
  have htup_map : ∀ r, P.map (tup r) = Measure.pi (fun _ : Fin (L + 1) => P.map (Z 0)) := by
    intro r
    have hind : iIndepFun (fun j : Fin (L + 1) => Z (idx r j)) P :=
      hZ_indep.precomp (hidx_inj r)
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => hZ_meas (idx r j))).mp hind]
    congr 1
    funext j
    exact (hZ_ident (idx r j)).map_eq
  have htup_id : IdentDistrib (tup k) (tup 0) P P :=
    ⟨aemeasurable_pi_lambda _ fun j => hZ_meas _,
     aemeasurable_pi_lambda _ fun j => hZ_meas _,
     by rw [htup_map k, htup_map 0]⟩
  let g : (Fin (L + 1) → ℝ) → ℝ := fun v =>
    ∑ j : Fin L, v ⟨j.val + 1, by omega⟩ * v ⟨j.val, by omega⟩
  have hg_meas : Measurable g := by fun_prop
  have hcomp : ∀ r, g ∘ tup r = blockSum Z L r := by
    intro r
    funext ω
    dsimp [g, tup, idx, blockSum]
    refine sum_bij (fun (j : Fin L) _ => j.val + 1) ?_ ?_ ?_ ?_
    · intro j _; simp only [mem_Icc]; omega
    · intro a _ b _ h; exact Fin.ext (by omega)
    · intro m hm
      rw [mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      have hsub : r * (L + 1) + (j.val + 1) - 1 = r * (L + 1) + j.val := by omega
      rw [hsub]
  rw [← hcomp k, ← hcomp 0]
  exact htup_id.comp hg_meas

private lemma charFun_sum_blockSum
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (L m : ℕ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ k ∈ range m, blockSum Z L k ω)) t =
      (charFun (P.map (blockSum Z L 0)) t) ^ m := by
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i => (hZ_ident i).aemeasurable_fst
  induction m with
  | zero =>
    simp [charFun_apply_real]
  | succ m ih =>
    have hadd : (fun ω => ∑ k ∈ range (m + 1), blockSum Z L k ω) =
        fun ω => (∑ k ∈ range m, blockSum Z L k ω) + blockSum Z L m ω := by
      ext ω; exact sum_range_succ _ m
    rw [hadd]
    let S₁ : Finset ℕ := range (m * (L + 1))
    let S₂ : Finset ℕ := Icc (m * (L + 1)) (m * (L + 1) + L)
    have hdisj : Disjoint S₁ S₂ := by
      rw [disjoint_left]
      intro x hx1 hx2
      simp only [S₁, S₂, mem_range, mem_Icc] at hx1 hx2
      omega
    have hind_fin := hZ_indep.indepFun_finset₀ S₁ S₂ hdisj hZ_meas
    let f₁ : (S₁ → ℝ) → ℝ := fun v =>
      ∑ k : Fin m, ∑ j : Fin L,
        v ⟨k.val * (L + 1) + (j.val + 1), by
          simp only [S₁, mem_range]
          have hk := k.isLt
          have hj := j.isLt
          nlinarith⟩ *
        v ⟨k.val * (L + 1) + j.val, by
          simp only [S₁, mem_range]
          have hk := k.isLt
          have hj := j.isLt
          nlinarith⟩
    let f₂ : (S₂ → ℝ) → ℝ := fun v =>
      ∑ j : Fin L,
        v ⟨m * (L + 1) + (j.val + 1), by simp only [S₂, mem_Icc]; omega⟩ *
        v ⟨m * (L + 1) + j.val, by simp only [S₂, mem_Icc]; omega⟩
    have hf₁_meas : Measurable f₁ := by fun_prop
    have hf₂_meas : Measurable f₂ := by fun_prop
    have hf₁_eq : (fun ω => f₁ (fun i => Z i.val ω)) =
        fun ω => ∑ k ∈ range m, blockSum Z L k ω := by
      funext ω
      dsimp [f₁, blockSum]
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun k _ => ?_
      refine sum_bij (fun (j : Fin L) _ => j.val + 1) ?_ ?_ ?_ ?_
      · intro j _; simp only [mem_Icc]; omega
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro r hr
        rw [mem_Icc] at hr
        exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro j _
        have hsub : k.val * (L + 1) + (j.val + 1) - 1 = k.val * (L + 1) + j.val := by omega
        rw [hsub]
    have hf₂_eq : (fun ω => f₂ (fun i => Z i.val ω)) = blockSum Z L m := by
      funext ω
      dsimp [f₂, blockSum]
      refine sum_bij (fun (j : Fin L) _ => j.val + 1) ?_ ?_ ?_ ?_
      · intro j _; simp only [mem_Icc]; omega
      · intro a _ b _ h; exact Fin.ext (by omega)
      · intro r hr
        rw [mem_Icc] at hr
        exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro j _
        have hsub : m * (L + 1) + (j.val + 1) - 1 = m * (L + 1) + j.val := by omega
        rw [hsub]
    have hind : IndepFun (fun ω => ∑ k ∈ range m, blockSum Z L k ω) (blockSum Z L m) P := by
      have h := hind_fin.comp hf₁_meas hf₂_meas
      rwa [show f₁ ∘ (fun ω (i : S₁) => Z i.val ω) = _ from hf₁_eq,
           show f₂ ∘ (fun ω (i : S₂) => Z i.val ω) = _ from hf₂_eq] at h
    have hm1 : AEMeasurable (fun ω => ∑ k ∈ range m, blockSum Z L k ω) P :=
      aemeasurable_fun_sum _ fun k _ => blockSum_aemeasurable hZ_meas L k
    have hm2 := blockSum_aemeasurable hZ_meas L m
    have hcf := congrFun (hind.charFun_map_fun_add_eq_mul hm1 hm2) t
    simp only [Pi.mul_apply] at hcf
    rw [hcf, ih, (blockSum_identDistrib hZ_indep hZ_ident L m).map_eq, pow_succ]

private lemma tendsto_charFun_main_term
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hZ_sq0 : Integrable (fun ω => Z 0 ω ^ 2) P)
    (hZ0 : ∫ ω, Z 0 ω ∂P = 0)
    (hZ1 : ∫ ω, Z 0 ω ^ 2 ∂P = 1)
    (t : ℝ) :
    Tendsto (fun n : ℕ =>
      charFun (P.map (fun ω => (√(n : ℝ))⁻¹ * ∑ j ∈ Icc 1 n, Z j ω * Z (j - 1) ω)) t)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i => (hZ_ident i).aemeasurable_fst
  have hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P := fun i =>
    ((hZ_ident i).comp (measurable_id.pow_const 2)).integrable_iff.mpr hZ_sq0
  have hZ_int : ∀ i, Integrable (Z i) P := fun i =>
    (integral_abs_le_sqrt_integral_sq (hZ_meas i).aestronglyMeasurable (hZ_sq i)).1
  have hZ0_all : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i => (hZ_ident i).integral_eq.trans hZ0
  have hZ1_all : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = 1 := fun i =>
    ((hZ_ident i).comp (measurable_id.pow_const 2)).integral_eq.trans hZ1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose block length L large enough
  have h_lim_exp : Tendsto (fun L : ℕ =>
      Complex.exp (-((√((L : ℝ) / ((L : ℝ) + 1)) * t : ℝ) : ℂ) ^ 2 / 2))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
    have hratio : Tendsto (fun L : ℕ => (L : ℝ) / ((L : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : ∀ᶠ L : ℕ in atTop, (L : ℝ) / ((L : ℝ) + 1) = 1 - 1 / ((L : ℝ) + 1) := by
        filter_upwards [eventually_ge_atTop 1] with L hL
        have hpos : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring
      rw [tendsto_congr' h1]
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hsqrt : Tendsto (fun L : ℕ => √((L : ℝ) / ((L : ℝ) + 1))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.sqrt_one] using (continuous_sqrt.tendsto 1).comp hratio
    have hmul : Tendsto (fun L : ℕ => √((L : ℝ) / ((L : ℝ) + 1)) * t) atTop (𝓝 t) := by
      simpa only [one_mul] using hsqrt.mul_const t
    have hcont : Continuous (fun s : ℝ => Complex.exp (-(s : ℂ) ^ 2 / 2)) := by fun_prop
    exact (hcont.tendsto t).comp hmul
  have h_lim_err : Tendsto (fun L : ℕ => |t| * √(2 / ((L : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => 2 / ((L : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_one_div, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have h2 : Tendsto (fun L : ℕ => √(2 / ((L : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (continuous_sqrt.tendsto 0).comp h1
    simpa only [mul_zero] using h2.const_mul |t|
  have hev_L : ∃ L : ℕ, 1 ≤ L ∧
      ‖Complex.exp (-((√((L : ℝ) / ((L : ℝ) + 1)) * t : ℝ) : ℂ) ^ 2 / 2) -
        Complex.exp (-(t : ℂ) ^ 2 / 2)‖ < ε / 4 ∧
      |t| * √(2 / ((L : ℝ) + 1)) < ε / 4 := by
    have h1 := (Metric.tendsto_atTop.mp h_lim_exp) (ε / 4) (by linarith)
    have h2 := (Metric.tendsto_atTop.mp h_lim_err) (ε / 4) (by linarith)
    rcases h1 with ⟨L₁, hL₁⟩
    rcases h2 with ⟨L₂, hL₂⟩
    refine ⟨max 1 (max L₁ L₂), le_max_left 1 _, ?_, ?_⟩
    · have hge1 : L₁ ≤ max 1 (max L₁ L₂) := le_trans (le_max_left L₁ L₂) (le_max_right 1 _)
      have h := hL₁ _ hge1
      rw [Complex.dist_eq] at h
      exact h
    · have hge2 : L₂ ≤ max 1 (max L₁ L₂) := le_trans (le_max_right L₁ L₂) (le_max_right 1 _)
      have h := hL₂ _ hge2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      exact h
  rcases hev_L with ⟨L, hL1, hL_exp, hL_err⟩
  set cL : ℝ := √((L : ℝ) / ((L : ℝ) + 1))
  -- Normalized block W0 = blockSum Z L 0 / √L has mean 0 and variance 1
  let W0 : Ω → ℝ := fun ω => (√(L : ℝ))⁻¹ * blockSum Z L 0 ω
  have hW0_meas : AEMeasurable W0 P := (blockSum_aemeasurable hZ_meas L 0).const_mul _
  have hW0_mean : ∫ ω, W0 ω ∂P = 0 := by
    dsimp only [W0, blockSum]
    rw [integral_const_mul, integral_finsetSum]
    · simp only [zero_mul, zero_add]
      have : ∀ j ∈ Icc 1 L, ∫ ω, Z j ω * Z (j - 1) ω ∂P = 0 := fun j hj =>
        (prod_lag_integrable_and_mean_zero hZ_indep hZ_meas hZ_int hZ_sq hZ0_all hZ1_all
          (mem_Icc.mp hj).1).2.2.1
      rw [sum_congr rfl this, sum_const_zero, mul_zero]
    · intro j hj
      simp only [zero_mul, zero_add]
      exact (prod_lag_integrable_and_mean_zero hZ_indep hZ_meas hZ_int hZ_sq hZ0_all hZ1_all
        (mem_Icc.mp hj).1).1
  have hW0_var : ∫ ω, W0 ω ^ 2 ∂P = 1 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := cast_pos.mpr (by omega)
    have hrew : (fun ω => W0 ω ^ 2) = fun ω => (L : ℝ)⁻¹ * (∑ j ∈ Icc 1 L, Z j ω * Z (j - 1) ω) ^ 2 := by
      ext ω
      dsimp only [W0, blockSum]
      simp only [zero_mul, zero_add, mul_pow, inv_pow, sq_sqrt hLpos.le]
    rw [hrew, integral_const_mul]
    have hsq := (sum_prod_lag_sq_integral hZ_indep hZ_meas hZ_int hZ_sq hZ0_all hZ1_all
      (Icc 1 L) (fun j hj => (mem_Icc.mp hj).1)).2
    rw [hsq, card_Icc]
    have : L + 1 - 1 = L := by omega
    rw [this, inv_mul_cancel₀ hLpos.ne']
  -- By Mathlib's tendsto_charFun_inv_sqrt_mul_pow, the block-sum charFun converges
  have hclt := tendsto_charFun_inv_sqrt_mul_pow hW0_meas hW0_mean hW0_var (cL * t)
  have hm_tendsto : Tendsto (fun n : ℕ => n / (L + 1)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * (L + 1), fun n hn => by
      exact (le_div_iff_mul_le (by omega)).mpr hn⟩
  have hclt_n := hclt.comp hm_tendsto
  rcases (Metric.tendsto_atTop.mp hclt_n) (ε / 4) (by linarith) with ⟨N₁, hN₁⟩
  -- Scaling difference (√(m*L / n) - cL) → 0
  have hscale_tendsto : Tendsto (fun n : ℕ => |t| * |√(((n / (L + 1) : ℕ) : ℝ) * (L : ℝ) / (n : ℝ)) - cL|)
      atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ => ((n / (L + 1) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / ((L : ℝ) + 1))) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ => (1 : ℝ) / ((L : ℝ) + 1) - 1 / (n : ℝ))
        (h := fun _ : ℕ => (1 : ℝ) / ((L : ℝ) + 1)) ?_ tendsto_const_nhds ?_ ?_
      · simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        have hnat : n < (n / (L + 1) + 1) * (L + 1) := by
          have := div_add_mod n (L + 1)
          have hmod := mod_lt n (show 0 < L + 1 by omega)
          nlinarith
        have hreal : (n : ℝ) < (((n / (L + 1) : ℕ) : ℝ) + 1) * ((L : ℝ) + 1) := by exact_mod_cast hnat
        have hdiff : ((n / (L + 1) : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ) - 1 / ((L : ℝ) + 1) =
            ((((n / (L + 1) : ℕ) : ℝ) + 1) * ((L : ℝ) + 1) - (n : ℝ)) / ((n : ℝ) * ((L : ℝ) + 1)) := by
          field_simp [hn_pos.ne', hL1_pos.ne']
        have hnn : 0 ≤ ((((n / (L + 1) : ℕ) : ℝ) + 1) * ((L : ℝ) + 1) - (n : ℝ)) /
            ((n : ℝ) * ((L : ℝ) + 1)) := div_nonneg (by linarith) (by positivity)
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
        have hnat : (n / (L + 1)) * (L + 1) ≤ n := div_mul_le_self n (L + 1)
        have hreal : ((n / (L + 1) : ℕ) : ℝ) * ((L : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnat
        rw [div_le_div_iff₀ hn_pos hL1_pos]
        linarith
    have hmul : Tendsto (fun n : ℕ => ((n / (L + 1) : ℕ) : ℝ) * (L : ℝ) / (n : ℝ))
        atTop (𝓝 ((L : ℝ) / ((L : ℝ) + 1))) := by
      have h := hdiv.mul_const (L : ℝ)
      convert h using 1
      · ext n; ring
      · congr 1; ring
    have hsq := (continuous_sqrt.tendsto _).comp hmul
    have hsub0 : Tendsto (fun n : ℕ => √(((n / (L + 1) : ℕ) : ℝ) * (L : ℝ) / (n : ℝ)) - cL) atTop (𝓝 0) := by
      simpa only [cL, sub_self, Function.comp_def] using hsq.sub_const cL
    have hsub : Tendsto (fun n : ℕ => |√(((n / (L + 1) : ℕ) : ℝ) * (L : ℝ) / (n : ℝ)) - cL|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub0
    simpa using hsub.const_mul |t|
  rcases (Metric.tendsto_atTop.mp hscale_tendsto) (ε / 4) (by linarith) with ⟨N₂, hN₂⟩
  -- Pick N large enough so n ≥ L*(L+1), N₁, N₂
  refine ⟨max (max (L * (L + 1)) (L + 1)) (max N₁ N₂), fun n hn => ?_⟩
  have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_N2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_LL : L * (L + 1) ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hn_L1 : L + 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := cast_pos.mpr (by omega)
  set m : ℕ := n / (L + 1)
  have hm_pos : 1 ≤ m := (le_div_iff_mul_le (by omega)).mpr (by omega)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  -- Define A_n, B_n (actual scaled block sum), C_n (cL-scaled block sum)
  let A : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * ∑ j ∈ Icc 1 n, Z j ω * Z (j - 1) ω
  let B : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * ∑ k ∈ range m, blockSum Z L k ω
  let C : Ω → ℝ := fun ω => (cL * (√((m : ℝ) * (L : ℝ)))⁻¹) * ∑ k ∈ range m, blockSum Z L k ω
  have hA_meas : AEMeasurable A P :=
    (aemeasurable_fun_sum _ fun j _ => (hZ_meas _).mul (hZ_meas _)).const_mul _
  have hB_meas : AEMeasurable B P :=
    (aemeasurable_fun_sum _ fun k _ => blockSum_aemeasurable hZ_meas L k).const_mul _
  have hC_meas : AEMeasurable C P :=
    (aemeasurable_fun_sum _ fun k _ => blockSum_aemeasurable hZ_meas L k).const_mul _
  -- Express block indices as a Finset subset of Icc 1 n
  let blkSet : Finset ℕ := (range m).biUnion fun k =>
    (Icc 1 L).image fun j => k * (L + 1) + j
  have hblk_sub : blkSet ⊆ Icc 1 n := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨k, hk, hxk⟩
    rcases mem_image.mp hxk with ⟨j, hj, rfl⟩
    rw [mem_range] at hk
    rw [mem_Icc] at hj ⊢
    have hmul : (k + 1) * (L + 1) ≤ m * (L + 1) := mul_le_mul_right _ hk
    have hmn : m * (L + 1) ≤ n := div_mul_le_self n (L + 1)
    constructor <;> nlinarith
  have hblk_sum : ∀ ω, (∑ k ∈ range m, blockSum Z L k ω) =
      ∑ x ∈ blkSet, Z x ω * Z (x - 1) ω := by
    intro ω
    dsimp only [blkSet, blockSum]
    rw [sum_biUnion]
    · refine sum_congr rfl fun k _ => ?_
      rw [sum_image]
      intro a _ b _ h; dsimp only at h; omega
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro x hx1 hx2
      rcases mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
      rcases mem_image.mp hx2 with ⟨j₂, hj₂, heq⟩
      rw [mem_Icc] at hj₁ hj₂
      have h1 : (k₁ * (L + 1) + j₁) / (L + 1) = k₁ := by
        rw [Nat.add_comm, add_mul_div_right _ _ (by omega), div_eq_of_lt (by omega), zero_add]
      have h2 : (k₂ * (L + 1) + j₂) / (L + 1) = k₂ := by
        rw [Nat.add_comm, add_mul_div_right _ _ (by omega), div_eq_of_lt (by omega), zero_add]
      rw [← heq] at h1
      exact hne (h1.symm.trans h2)
  have hblk_card : blkSet.card = m * L := by
    dsimp only [blkSet]
    rw [card_biUnion]
    · have hc : ∀ k ∈ range m, ((Icc 1 L).image fun j => k * (L + 1) + j).card = L := by
        intro k _
        rw [card_image_of_injective _ (fun a b h => by omega), card_Icc]
        omega
      rw [sum_congr rfl hc, sum_const, card_range, smul_eq_mul]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro x hx1 hx2
      rcases mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
      rcases mem_image.mp hx2 with ⟨j₂, hj₂, heq⟩
      rw [mem_Icc] at hj₁ hj₂
      have h1 : (k₁ * (L + 1) + j₁) / (L + 1) = k₁ := by
        rw [Nat.add_comm, add_mul_div_right _ _ (by omega), div_eq_of_lt (by omega), zero_add]
      have h2 : (k₂ * (L + 1) + j₂) / (L + 1) = k₂ := by
        rw [Nat.add_comm, add_mul_div_right _ _ (by omega), div_eq_of_lt (by omega), zero_add]
      rw [← heq] at h1
      exact hne (h1.symm.trans h2)
  -- Bound 1: ‖charFun A - charFun B‖ < ε / 4
  have hbound1 : ‖charFun (P.map A) t - charFun (P.map B) t‖ < ε / 4 := by
    let remSet : Finset ℕ := Icc 1 n \ blkSet
    have hAB : (fun ω => A ω - B ω) = fun ω => (√(n : ℝ))⁻¹ * ∑ x ∈ remSet, Z x ω * Z (x - 1) ω := by
      ext ω
      dsimp only [A, B]
      rw [hblk_sum ω, ← mul_sub, ← sum_sdiff hblk_sub, add_sub_cancel_right]
    have hrem_sq := sum_prod_lag_sq_integral hZ_indep hZ_meas hZ_int hZ_sq hZ0_all hZ1_all
      remSet (fun x hx => (mem_Icc.mp (mem_sdiff.mp hx).1).1)
    have hAB_sq_eq : (fun ω => (A ω - B ω) ^ 2) =
        fun ω => (n : ℝ)⁻¹ * (∑ x ∈ remSet, Z x ω * Z (x - 1) ω) ^ 2 := by
      ext ω; rw [congrFun hAB ω, mul_pow, inv_pow, sq_sqrt hn_pos.le]
    have hAB_sq_int : Integrable (fun ω => (A ω - B ω) ^ 2) P := by
      rw [hAB_sq_eq]; exact hrem_sq.1.const_mul _
    have hL1 := integral_abs_le_sqrt_integral_sq (hA_meas.sub hB_meas).aestronglyMeasurable hAB_sq_int
    have hcf1 := charFun_sub_le_mul_integral_abs hA_meas hB_meas hL1.1 t
    have hsq_val : ∫ ω, (A ω - B ω) ^ 2 ∂P = (remSet.card : ℝ) / (n : ℝ) := by
      rw [hAB_sq_eq, integral_const_mul, hrem_sq.2, div_eq_inv_mul]
    have hrem_card : remSet.card ≤ m + L := by
      have hc : remSet.card = n - m * L := by
        rw [card_sdiff, inter_eq_left.mpr hblk_sub, card_Icc, hblk_card]
        omega
      have hdiv : n < (m + 1) * (L + 1) := by
        have hdm : (L + 1) * m + n % (L + 1) = n := div_add_mod n (L + 1)
        have hmod := mod_lt n (show 0 < L + 1 by omega)
        nlinarith
      have hexp : (m + 1) * (L + 1) = m * L + m + L + 1 := by ring
      omega
    have hrem_le : (remSet.card : ℝ) / (n : ℝ) ≤ 2 / ((L : ℝ) + 1) := by
      have h1 : (remSet.card : ℝ) ≤ (m : ℝ) + (L : ℝ) := by exact_mod_cast hrem_card
      have hm_le : (m : ℝ) ≤ (n : ℝ) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
        exact_mod_cast div_mul_le_self n (L + 1)
      have hL_le : (L : ℝ) ≤ (n : ℝ) / ((L : ℝ) + 1) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) + 1)]
        exact_mod_cast hn_LL
      calc (remSet.card : ℝ) / (n : ℝ)
          ≤ ((n : ℝ) / ((L : ℝ) + 1) + (n : ℝ) / ((L : ℝ) + 1)) / (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hn_pos.le
        _ = 2 / ((L : ℝ) + 1) := by field_simp [hn_pos.ne']; ring
    calc ‖charFun (P.map A) t - charFun (P.map B) t‖
        ≤ |t| * ∫ ω, |A ω - B ω| ∂P := hcf1
      _ ≤ |t| * √(∫ ω, (A ω - B ω) ^ 2 ∂P) := mul_le_mul_of_nonneg_left hL1.2 (abs_nonneg t)
      _ ≤ |t| * √(2 / ((L : ℝ) + 1)) := by
          rw [hsq_val]
          exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hrem_le) (abs_nonneg t)
      _ < ε / 4 := hL_err
  -- Bound 2: ‖charFun B - charFun C‖ < ε / 4
  have hbound2 : ‖charFun (P.map B) t - charFun (P.map C) t‖ < ε / 4 := by
    set δ : ℝ := (√(n : ℝ))⁻¹ - cL * (√((m : ℝ) * (L : ℝ)))⁻¹
    have hBC : (fun ω => B ω - C ω) = fun ω => δ * ∑ x ∈ blkSet, Z x ω * Z (x - 1) ω := by
      ext ω; dsimp only [B, C, δ]; rw [hblk_sum ω]; ring
    have hblk_sq := sum_prod_lag_sq_integral hZ_indep hZ_meas hZ_int hZ_sq hZ0_all hZ1_all
      blkSet (fun x hx => (mem_Icc.mp (hblk_sub hx)).1)
    have hBC_sq_eq : (fun ω => (B ω - C ω) ^ 2) =
        fun ω => δ ^ 2 * (∑ x ∈ blkSet, Z x ω * Z (x - 1) ω) ^ 2 := by
      ext ω; rw [congrFun hBC ω, mul_pow]
    have hBC_sq_int : Integrable (fun ω => (B ω - C ω) ^ 2) P := by
      rw [hBC_sq_eq]; exact hblk_sq.1.const_mul _
    have hL1 := integral_abs_le_sqrt_integral_sq (hB_meas.sub hC_meas).aestronglyMeasurable hBC_sq_int
    have hcf2 := charFun_sub_le_mul_integral_abs hB_meas hC_meas hL1.1 t
    have hsq_val : ∫ ω, (B ω - C ω) ^ 2 ∂P = (√(((m : ℝ) * (L : ℝ)) / (n : ℝ)) - cL) ^ 2 := by
      rw [hBC_sq_eq, integral_const_mul, hblk_sq.2, hblk_card, cast_mul]
      dsimp only [δ]
      have hml_pos := mul_pos hm_rpos hL_rpos
      rw [sqrt_div hml_pos.le]
      have h1 : (√(n : ℝ))⁻¹ - cL * (√((m : ℝ) * (L : ℝ)))⁻¹ =
          (√((m : ℝ) * (L : ℝ)) / √(n : ℝ) - cL) / √((m : ℝ) * (L : ℝ)) := by
        field_simp [sqrt_pos.mpr hn_pos |>.ne', sqrt_pos.mpr hml_pos |>.ne']
      rw [h1, div_pow, sq_sqrt hml_pos.le, div_mul_cancel₀ _ hml_pos.ne']
    have hN2_bound := hN₂ n hn_N2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN2_bound
    calc ‖charFun (P.map B) t - charFun (P.map C) t‖
        ≤ |t| * ∫ ω, |B ω - C ω| ∂P := hcf2
      _ ≤ |t| * √(∫ ω, (B ω - C ω) ^ 2 ∂P) := mul_le_mul_of_nonneg_left hL1.2 (abs_nonneg t)
      _ = |t| * |√(((m : ℝ) * (L : ℝ)) / (n : ℝ)) - cL| := by
          rw [hsq_val, sqrt_sq_eq_abs]
      _ < ε / 4 := hN2_bound
  -- Bound 3: charFun C = (charFun W0 ((√m)⁻¹ * (cL * t))) ^ m, within ε / 4 of exp(-cL^2 t^2 / 2)
  have hC_cf : charFun (P.map C) t = (charFun (P.map W0) ((√(m : ℝ))⁻¹ * (cL * t))) ^ m := by
    have hC_eq : C = fun ω => (cL * (√((m : ℝ) * (L : ℝ)))⁻¹) * ∑ k ∈ range m, blockSum Z L k ω := rfl
    rw [hC_eq, charFun_map_mul_comp (aemeasurable_fun_sum _ fun k _ => blockSum_aemeasurable hZ_meas L k),
      charFun_sum_blockSum hZ_indep hZ_ident L m]
    congr 1
    dsimp only [W0]
    rw [charFun_map_mul_comp (blockSum_aemeasurable hZ_meas L 0)]
    congr 1
    rw [sqrt_mul hm_rpos.le, mul_inv]
    ring
  have hbound3 : ‖charFun (P.map C) t - Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2)‖ < ε / 4 := by
    rw [hC_cf]
    simpa [Complex.dist_eq] using hN₁ n hn_N1
  -- Triangle inequality!
  rw [Complex.dist_eq]
  calc ‖charFun (P.map A) t - Complex.exp (-(t : ℂ) ^ 2 / 2)‖
      = ‖(charFun (P.map A) t - charFun (P.map B) t) +
          (charFun (P.map B) t - charFun (P.map C) t) +
          (charFun (P.map C) t - Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2)) +
          (Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2) - Complex.exp (-(t : ℂ) ^ 2 / 2))‖ := by
        congr 1; ring
    _ ≤ ‖charFun (P.map A) t - charFun (P.map B) t‖ +
        ‖charFun (P.map B) t - charFun (P.map C) t‖ +
        ‖charFun (P.map C) t - Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2)‖ +
        ‖Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2) - Complex.exp (-(t : ℂ) ^ 2 / 2)‖ := by
        have h1 := norm_add_le (charFun (P.map A) t - charFun (P.map B) t)
          (charFun (P.map B) t - charFun (P.map C) t)
        have h2 := norm_add_le
          ((charFun (P.map A) t - charFun (P.map B) t) + (charFun (P.map B) t - charFun (P.map C) t))
          (charFun (P.map C) t - Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2))
        have h3 := norm_add_le
          (((charFun (P.map A) t - charFun (P.map B) t) + (charFun (P.map B) t - charFun (P.map C) t)) +
            (charFun (P.map C) t - Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2)))
          (Complex.exp (-((cL * t : ℝ) : ℂ) ^ 2 / 2) - Complex.exp (-(t : ℂ) ^ 2 / 2))
        linarith
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

private lemma tendstoInMeasure_of_integral_abs_tendsto_zero
    {f : ℕ → Ω → ℝ}
    (hf_int : ∀ n, Integrable (f n) P)
    (hlim : Tendsto (fun n => ∫ ω, |f n ω| ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have h1 : ∀ n, P {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} ≤
      ENNReal.ofReal ((∫ ω, |f n ω| ∂P) / ε) := by
    intro n
    have hset : {ω | ε ≤ ‖f n ω - (0 : Ω → ℝ) ω‖} = {ω | ε ≤ |f n ω|} := by
      ext ω; simp [norm_eq_abs]
    rw [hset]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω => abs_nonneg (f n ω))
      (hf_int n).abs ε
    have hle : (P {ω | ε ≤ |f n ω|}).toReal ≤ (∫ ω, |f n ω| ∂P) / ε := by
      rw [le_div_iff₀ hε, mul_comm]
      exact hmarkov
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hle
  have hlim_div : Tendsto (fun n => ENNReal.ofReal ((∫ ω, |f n ω| ∂P) / ε)) atTop (𝓝 0) := by
    have h := (hlim.div_const ε)
    rw [zero_div] at h
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_div (fun _ => zero_le) h1

private lemma numerator_err_tendstoInMeasure
    (hZ_indep : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_int : ∀ i, Integrable (Z i) P)
    (hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P)
    (hZ0 : ∀ i, ∫ ω, Z i ω ∂P = 0)
    (hZ1 : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = 1) :
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
        (√(n : ℝ))⁻¹ * ∑ t ∈ Icc 1 n, (Z t ω - m) * (Z (t - 1) ω - m) -
        (√(n : ℝ))⁻¹ * ∑ t ∈ Icc 1 n, Z t ω * Z (t - 1) ω)
      atTop 0 := by
  let E : ℕ → Ω → ℝ := fun n ω =>
    let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
    (√(n : ℝ))⁻¹ * ∑ t ∈ Icc 1 n, (Z t ω - m) * (Z (t - 1) ω - m) -
    (√(n : ℝ))⁻¹ * ∑ t ∈ Icc 1 n, Z t ω * Z (t - 1) ω
  have hE_eq : ∀ n ω, E n ω =
      let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
      (√(n : ℝ))⁻¹ * ((n : ℝ) * m ^ 2 - m * (∑ t ∈ Icc 1 n, Z t ω) -
        m * (∑ t ∈ Icc 1 n, Z (t - 1) ω)) := by
    intro n ω
    dsimp only [E]
    set m : ℝ := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    have hterm : ∀ t ∈ Icc 1 n,
        (Z t ω - m) * (Z (t - 1) ω - m) - Z t ω * Z (t - 1) ω =
          m ^ 2 - m * Z t ω - m * Z (t - 1) ω := fun t _ => by ring
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_sub_distrib,
      sum_const, card_Icc, ← mul_sum, ← mul_sum, nsmul_eq_mul]
    have : n + 1 - 1 = n := by omega
    rw [this]
  have hbound : ∀ n : ℕ, Integrable (E n) P ∧ ∫ ω, |E n ω| ∂P ≤ 3 / √((n : ℝ) + 1) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : E 0 = 0 := by ext ω; simp [E]
      rw [h0]
      exact ⟨integrable_zero _ _ _, by simp⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let m : Ω → ℝ := fun ω => ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
    let S₁ : Ω → ℝ := fun ω => ∑ t ∈ Icc 1 n, Z t ω
    let S₂ : Ω → ℝ := fun ω => ∑ t ∈ Icc 1 n, Z (t - 1) ω
    have hS₂_eq : S₂ = fun ω => ∑ t ∈ range n, Z t ω := by
      ext ω; dsimp only [S₂]
      refine sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_Icc] at ht; rw [mem_range]; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro r hr; rw [mem_range] at hr; exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _; rfl
    have hm_sq := sum_Z_sq_integral hZ_indep hZ_meas hZ_int hZ_sq hZ0 hZ1 (range (n + 1))
    have hS1_sq := sum_Z_sq_integral hZ_indep hZ_meas hZ_int hZ_sq hZ0 hZ1 (Icc 1 n)
    have hS2_sq := sum_Z_sq_integral hZ_indep hZ_meas hZ_int hZ_sq hZ0 hZ1 (range n)
    have hm_sq_int : Integrable (fun ω => m ω ^ 2) P := by
      have : (fun ω => m ω ^ 2) = fun ω => (((n : ℝ) + 1)⁻¹) ^ 2 * (∑ t ∈ range (n + 1), Z t ω) ^ 2 := by
        ext ω; dsimp only [m]; ring
      rw [this]; exact hm_sq.1.const_mul _
    have hm_sq_val : ∫ ω, m ω ^ 2 ∂P = ((n : ℝ) + 1)⁻¹ := by
      have : (fun ω => m ω ^ 2) = fun ω => (((n : ℝ) + 1)⁻¹) ^ 2 * (∑ t ∈ range (n + 1), Z t ω) ^ 2 := by
        ext ω; dsimp only [m]; ring
      rw [this, integral_const_mul, hm_sq.2, card_range, cast_add, cast_one]
      field_simp [hn1_pos.ne']
    have hS1_sq_val : ∫ ω, S₁ ω ^ 2 ∂P = (n : ℝ) := by
      rw [hS1_sq.2, card_Icc]; simp
    have hS2_sq_val : ∫ ω, S₂ ω ^ 2 ∂P = (n : ℝ) := by
      rw [hS₂_eq, hS2_sq.2, card_range]
    -- AM-GM for |m * S₁| and |m * S₂|
    set c : ℝ := √((n : ℝ) * ((n : ℝ) + 1))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hn_pos hn1_pos)
    have hprod_bound : ∀ (S : Ω → ℝ), AEMeasurable S P → Integrable (fun ω => S ω ^ 2) P →
        (∫ ω, S ω ^ 2 ∂P = (n : ℝ)) →
        Integrable (fun ω => m ω * S ω) P ∧ ∫ ω, |m ω * S ω| ∂P ≤ √((n : ℝ) / ((n : ℝ) + 1)) := by
      intro S hSm hSsq hSval
      have hdom : ∀ ω, ‖m ω * S ω‖ ≤ (c * m ω ^ 2 + c⁻¹ * S ω ^ 2) / 2 := fun ω => by
        rw [norm_eq_abs, abs_mul]
        have h1 : 0 ≤ (√c * |m ω| - (√c)⁻¹ * |S ω|) ^ 2 := sq_nonneg _
        have h2 : (√c * |m ω| - (√c)⁻¹ * |S ω|) ^ 2 = c * m ω ^ 2 + c⁻¹ * S ω ^ 2 - 2 * (|m ω| * |S ω|) := by
          have hsc := mul_inv_cancel₀ (sqrt_pos.mpr hc_pos).ne'
          calc (√c * |m ω| - (√c)⁻¹ * |S ω|) ^ 2
              = (√c) ^ 2 * |m ω| ^ 2 + ((√c)⁻¹) ^ 2 * |S ω| ^ 2 - 2 * (√c * (√c)⁻¹) * (|m ω| * |S ω|) := by ring
            _ = c * m ω ^ 2 + c⁻¹ * S ω ^ 2 - 2 * (|m ω| * |S ω|) := by
                rw [sq_sqrt hc_pos.le, inv_pow, sq_sqrt hc_pos.le, hsc, mul_one,
                  sq_abs, sq_abs]
        linarith
      have hmeas_m : AEMeasurable m P :=
        (aemeasurable_fun_sum _ fun t _ => hZ_meas t).const_mul _
      have hint_dom : Integrable (fun ω => (c * m ω ^ 2 + c⁻¹ * S ω ^ 2) / 2) P :=
        ((hm_sq_int.const_mul c).add (hSsq.const_mul c⁻¹)).div_const 2
      have hint_mS :=
        hint_dom.mono' (hmeas_m.mul hSm).aestronglyMeasurable (Eventually.of_forall hdom)
      refine ⟨hint_mS, ?_⟩
      calc ∫ ω, |m ω * S ω| ∂P
          ≤ ∫ ω, (c * m ω ^ 2 + c⁻¹ * S ω ^ 2) / 2 ∂P :=
            integral_mono hint_mS.abs hint_dom fun ω => by simpa [norm_eq_abs] using hdom ω
        _ = (c * ((n : ℝ) + 1)⁻¹ + c⁻¹ * (n : ℝ)) / 2 := by
            rw [integral_div, integral_add (hm_sq_int.const_mul c) (hSsq.const_mul c⁻¹),
              integral_const_mul, integral_const_mul, hm_sq_val, hSval]
        _ = √((n : ℝ) / ((n : ℝ) + 1)) := by
            have hc2 : c ^ 2 = (n : ℝ) * ((n : ℝ) + 1) := Real.sq_sqrt (mul_pos hn_pos hn1_pos).le
            have hsc : √((n : ℝ) / ((n : ℝ) + 1)) = c / ((n : ℝ) + 1) := by
              rw [sqrt_div hn_pos.le]
              dsimp only [c]
              rw [sqrt_mul hn_pos.le]
              have : √((n : ℝ) + 1) * √((n : ℝ) + 1) = (n : ℝ) + 1 := mul_self_sqrt hn1_pos.le
              field_simp [(sqrt_pos.mpr hn1_pos).ne']
              linarith
            rw [hsc]
            field_simp [hc_pos.ne', hn1_pos.ne']
            linarith [hc2]
    have h1 := hprod_bound S₁ (aemeasurable_fun_sum _ fun t _ => hZ_meas t) hS1_sq.1 hS1_sq_val
    have h2 := hprod_bound S₂ (by rw [hS₂_eq]; exact aemeasurable_fun_sum _ fun t _ => hZ_meas t)
      (by rw [hS₂_eq]; exact hS2_sq.1) hS2_sq_val
    have hE_int : Integrable (E n) P := by
      have : E n = fun ω => (√(n : ℝ))⁻¹ * ((n : ℝ) * m ω ^ 2 - m ω * S₁ ω - m ω * S₂ ω) := by
        ext ω; exact hE_eq n ω
      rw [this]
      exact (((hm_sq_int.const_mul _).sub h1.1).sub h2.1).const_mul _
    refine ⟨hE_int, ?_⟩
    have hpt : ∀ ω, |E n ω| ≤ (√(n : ℝ))⁻¹ * ((n : ℝ) * m ω ^ 2 + |m ω * S₁ ω| + |m ω * S₂ ω|) := by
      intro ω
      rw [hE_eq n ω, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sqrt_nonneg _))
      have htri1 := abs_sub ((n : ℝ) * m ω ^ 2 - m ω * S₁ ω) (m ω * S₂ ω)
      have htri2 := abs_sub ((n : ℝ) * m ω ^ 2) (m ω * S₁ ω)
      have hnn : 0 ≤ (n : ℝ) * m ω ^ 2 := mul_nonneg hn_pos.le (sq_nonneg _)
      rw [abs_of_nonneg hnn] at htri2
      linarith
    have hdom_int : Integrable (fun ω => (√(n : ℝ))⁻¹ * ((n : ℝ) * m ω ^ 2 + |m ω * S₁ ω| + |m ω * S₂ ω|)) P :=
      (((hm_sq_int.const_mul _).add h1.1.abs).add h2.1.abs).const_mul _
    calc ∫ ω, |E n ω| ∂P
        ≤ ∫ ω, (√(n : ℝ))⁻¹ * ((n : ℝ) * m ω ^ 2 + |m ω * S₁ ω| + |m ω * S₂ ω|) ∂P :=
          integral_mono hE_int.abs hdom_int hpt
      _ = (√(n : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) + 1)⁻¹ + ∫ ω, |m ω * S₁ ω| ∂P + ∫ ω, |m ω * S₂ ω| ∂P) := by
          have h12 : Integrable (fun ω => (n : ℝ) * m ω ^ 2 + |m ω * S₁ ω|) P :=
            (hm_sq_int.const_mul _).add h1.1.abs
          rw [integral_const_mul, integral_add h12 h2.1.abs,
            integral_add (hm_sq_int.const_mul _) h1.1.abs, integral_const_mul, hm_sq_val]
      _ ≤ (√(n : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) + 1)⁻¹ + √((n : ℝ) / ((n : ℝ) + 1)) + √((n : ℝ) / ((n : ℝ) + 1))) := by
          refine mul_le_mul_of_nonneg_left (by linarith [h1.2, h2.2]) (inv_nonneg.mpr (sqrt_nonneg _))
      _ ≤ 3 / √((n : ℝ) + 1) := by
          have hsq1 : (√(n : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) + 1)⁻¹) ≤ 1 / √((n : ℝ) + 1) := by
            have hle : √(n : ℝ) ≤ √((n : ℝ) + 1) := sqrt_le_sqrt (by linarith)
            have h1' : (√(n : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) + 1)⁻¹) = √(n : ℝ) / ((n : ℝ) + 1) := by
              have hsqn := mul_self_sqrt hn_pos.le
              field_simp [(sqrt_pos.mpr hn_pos).ne']
              linarith
            rw [h1', div_le_div_iff₀ hn1_pos (sqrt_pos.mpr hn1_pos)]
            have hsqn1 := mul_self_sqrt hn1_pos.le
            nlinarith [sqrt_nonneg (n : ℝ)]
          have hsq2 : (√(n : ℝ))⁻¹ * √((n : ℝ) / ((n : ℝ) + 1)) = 1 / √((n : ℝ) + 1) := by
            rw [sqrt_div hn_pos.le]
            field_simp [(sqrt_pos.mpr hn_pos).ne', (sqrt_pos.mpr hn1_pos).ne']
          rw [mul_add, mul_add, hsq2]
          have h3 : 1 / √((n : ℝ) + 1) + 1 / √((n : ℝ) + 1) + 1 / √((n : ℝ) + 1) =
              3 / √((n : ℝ) + 1) := by ring
          linarith
  refine tendstoInMeasure_of_integral_abs_tendsto_zero (fun n => (hbound n).1) ?_
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => (hbound n).2) ?_
  have h1 : Tendsto (fun n : ℕ => 3 / √((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n : ℕ => √((n : ℝ) + 1)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul 3
  exact h1

private lemma denom_tendstoInMeasure
    (hZ_indep : iIndepFun Z P)
    (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hZ_sq0 : Integrable (fun ω => Z 0 ω ^ 2) P)
    (hZ0 : ∫ ω, Z 0 ω ∂P = 0)
    (hZ1 : ∫ ω, Z 0 ω ^ 2 ∂P = 1) :
    TendstoInMeasure P
      (fun (n : ℕ) ω =>
        let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
        (n : ℝ)⁻¹ * ∑ t ∈ Icc 1 n, (Z (t - 1) ω - m) ^ 2)
      atTop (fun _ => 1) := by
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i => (hZ_ident i).aemeasurable_fst
  have hZ_int0 : Integrable (Z 0) P :=
    (integral_abs_le_sqrt_integral_sq (hZ_meas 0).aestronglyMeasurable hZ_sq0).1
  have hpw : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) Z) := fun i j hij => hZ_indep.indepFun hij
  have hpw_sq : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) fun i ω => Z i ω ^ 2) := fun i j hij =>
    (hZ_indep.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hident_sq : ∀ i, IdentDistrib (fun ω => Z i ω ^ 2) (fun ω => Z 0 ω ^ 2) P P :=
    fun i => (hZ_ident i).comp (measurable_id.pow_const 2)
  have hslln1 := strong_law_ae_real Z hZ_int0 hpw hZ_ident
  have hslln2 := strong_law_ae_real (fun i ω => Z i ω ^ 2) hZ_sq0 hpw_sq hident_sq
  have hmeas_D : ∀ n : ℕ, AEStronglyMeasurable (fun ω =>
      let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
      (n : ℝ)⁻¹ * ∑ t ∈ Icc 1 n, (Z (t - 1) ω - m) ^ 2) P := by
    intro n
    have hm : AEMeasurable (fun ω => ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω) P :=
      (aemeasurable_fun_sum _ fun t _ => hZ_meas t).const_mul _
    exact ((aemeasurable_fun_sum _ fun t _ => ((hZ_meas (t - 1)).sub hm).pow_const 2).const_mul _).aestronglyMeasurable
  refine tendstoInMeasure_of_tendsto_ae hmeas_D ?_
  filter_upwards [hslln1, hslln2] with ω hω1 hω2
  rw [hZ0] at hω1
  rw [hZ1] at hω2
  have hm_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω) atTop (𝓝 0) := by
    have hshift := hω1.comp (tendsto_add_atTop_nat 1)
    convert hshift using 1
    ext n
    simp only [Function.comp_apply, cast_add, cast_one, div_eq_inv_mul]
  have heq : ∀ᶠ n : ℕ in atTop,
      (let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
       (n : ℝ)⁻¹ * ∑ t ∈ Icc 1 n, (Z (t - 1) ω - m) ^ 2) =
      (∑ i ∈ range n, Z i ω ^ 2) / (n : ℝ) -
        2 * (((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω) *
          ((∑ i ∈ range n, Z i ω) / (n : ℝ)) +
        (((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := cast_ne_zero.mpr (by omega)
    set m : ℝ := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
    have hshift_sum : ∀ (g : ℕ → ℝ), (∑ t ∈ Icc 1 n, g (t - 1)) = ∑ i ∈ range n, g i := by
      intro g
      refine sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
      · intro t ht; rw [mem_Icc] at ht; rw [mem_range]; omega
      · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
      · intro r hr; rw [mem_range] at hr; exact ⟨r + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro t _; rfl
    dsimp only
    rw [hshift_sum (fun i => (Z i ω - m) ^ 2)]
    have hexp : (∑ i ∈ range n, (Z i ω - m) ^ 2) =
        (∑ i ∈ range n, Z i ω ^ 2) - 2 * m * (∑ i ∈ range n, Z i ω) + (n : ℝ) * m ^ 2 := by
      have : ∀ i ∈ range n, (Z i ω - m) ^ 2 = Z i ω ^ 2 - 2 * m * Z i ω + m ^ 2 :=
        fun i _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib,
        ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    rw [hexp]
    field_simp [hn_ne]
  rw [tendsto_congr' heq]
  have hlim := (hω2.sub ((hm_lim.const_mul 2).mul hω1)).add (hm_lim.pow 2)
  simpa using hlim

end Standardized

end MO158638

theorem OMA.solution : type_of% @OMA.S_mo_158638.main := by
  intro Ω Ω' _ _ P P' _ _ X Y hY hMemLp hVar hindep hident
  open MeasureTheory ProbabilityTheory Filter in
  have mX0 : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hVar_pos : 0 < Var[X 0; P] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hVar)
  set μ : ℝ := P[X 0]
  set σ : ℝ := √Var[X 0; P]
  have hσ_pos := sqrt_pos.mpr hVar_pos
  let Z : ℕ → Ω → ℝ := fun i ω => (X i ω - μ) / σ
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ x => (x - μ) / σ) (by fun_prop)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P :=
    fun i => (hident i).comp (u := fun x => (x - μ) / σ) (by fun_prop)
  have hZ_meas : ∀ i, AEMeasurable (Z i) P := fun i => (hZ_ident i).aemeasurable_fst
  have hX0_int : Integrable (X 0) P := memLp_one_iff_integrable.mp (hMemLp.mono_exponent (by norm_num))
  have hZ0_sq_int : Integrable (fun ω => Z 0 ω ^ 2) P := by
    have h1 : MemLp (Z 0) 2 P := by
      have heq : Z 0 = fun ω => σ⁻¹ * (X 0 ω - μ) := by ext ω; dsimp only [Z]; ring
      rw [heq]
      exact (hMemLp.sub (memLp_const μ)).const_mul σ⁻¹
    exact h1.integrable_sq
  have hZ0_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    dsimp only [Z, μ]
    rw [integral_div, integral_sub hX0_int (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  have hZ0_var : ∫ ω, Z 0 ω ^ 2 ∂P = 1 := by
    dsimp only [Z, μ, σ]
    simp_rw [div_pow]
    rw [integral_div, ← variance_eq_integral mX0, sq_sqrt (variance_nonneg _ _), div_self hVar]
  have hZ_sq : ∀ i, Integrable (fun ω => Z i ω ^ 2) P := fun i =>
    ((hZ_ident i).comp (measurable_id.pow_const 2)).integrable_iff.mpr hZ0_sq_int
  have hZ_int : ∀ i, Integrable (Z i) P := fun i =>
    (MO158638.integral_abs_le_sqrt_integral_sq (hZ_meas i).aestronglyMeasurable (hZ_sq i)).1
  have hZ0_all : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i => (hZ_ident i).integral_eq.trans hZ0_mean
  have hZ1_all : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = 1 := fun i =>
    ((hZ_ident i).comp (measurable_id.pow_const 2)).integral_eq.trans hZ0_var
  -- Define A_n, E_n, D_n
  let A : ℕ → Ω → ℝ := fun n ω => (√(n : ℝ))⁻¹ * ∑ j ∈ Icc 1 n, Z j ω * Z (j - 1) ω
  let E : ℕ → Ω → ℝ := fun n ω =>
    let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
    (√(n : ℝ))⁻¹ * ∑ t ∈ Icc 1 n, (Z t ω - m) * (Z (t - 1) ω - m) - A n ω
  let D : ℕ → Ω → ℝ := fun n ω =>
    let m := ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω
    (n : ℝ)⁻¹ * ∑ t ∈ Icc 1 n, (Z (t - 1) ω - m) ^ 2
  have hA_meas : ∀ n, AEMeasurable (A n) P := fun n =>
    (aemeasurable_fun_sum _ fun j _ => (hZ_meas _).mul (hZ_meas _)).const_mul _
  have hm_meas : ∀ n : ℕ, AEMeasurable (fun ω => ((n : ℝ) + 1)⁻¹ * ∑ t ∈ range (n + 1), Z t ω) P :=
    fun n => (aemeasurable_fun_sum _ fun t _ => hZ_meas t).const_mul _
  have hE_meas : ∀ n, AEMeasurable (E n) P := fun n =>
    ((aemeasurable_fun_sum _ fun t _ =>
      ((hZ_meas t).sub (hm_meas n)).mul ((hZ_meas (t - 1)).sub (hm_meas n))).const_mul _).sub (hA_meas n)
  have hD_meas : ∀ n, AEMeasurable (D n) P := fun n =>
    (aemeasurable_fun_sum _ fun t _ =>
      ((hZ_meas (t - 1)).sub (hm_meas n)).pow_const 2).const_mul _
  -- Step 1: A_n → Y in distribution
  have hA_dist : TendstoInDistribution A atTop Y (fun _ => P) P' :=
    { forall_aemeasurable := hA_meas
      tendsto := by
        refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
        simp only [ProbabilityMeasure.coe_mk, hY.map_eq, charFun_gaussianReal]
        simpa [neg_div] using
          MO158638.tendsto_charFun_main_term hZ_indep hZ_ident hZ0_sq_int hZ0_mean hZ0_var t }
  -- Step 2: A_n + E_n → Y in distribution
  have hE_prob : TendstoInMeasure P E atTop (fun _ => 0) :=
    MO158638.numerator_err_tendstoInMeasure hZ_indep hZ_meas hZ_int hZ_sq hZ0_all hZ1_all
  have hAE_dist : TendstoInDistribution (fun n ω => A n ω + E n ω) atTop Y (fun _ => P) P' := by
    have h := hA_dist.add_of_tendstoInMeasure_const hE_prob hE_meas
    simp only [add_zero] at h
    exact h
  -- Step 3: Slutsky with continuous g(x, y) = x / max y (1 / 2)
  have hD_prob : TendstoInMeasure P D atTop (fun _ => 1) :=
    MO158638.denom_tendstoInMeasure hZ_indep hZ_ident hZ0_sq_int hZ0_mean hZ0_var
  let g : ℝ × ℝ → ℝ := fun p => p.1 / max p.2 (1 / 2)
  have hg_cont : Continuous g := by
    refine continuous_fst.div (continuous_snd.max continuous_const) fun p => ?_
    have : (1 / 2 : ℝ) ≤ max p.2 (1 / 2) := le_max_right _ _
    linarith
  have hg_dist : TendstoInDistribution (fun n ω => g (A n ω + E n ω, D n ω)) atTop Y (fun _ => P) P' := by
    have h := hAE_dist.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont hD_prob hD_meas
    have hgy : (fun ω => g (Y ω, 1)) = Y := by
      ext ω; dsimp only [g]
      have : max (1 : ℝ) (1 / 2) = 1 := max_eq_left (by norm_num)
      rw [this, div_one]
    rwa [hgy] at h
  -- Step 4: √n * lag1Autocorr X n - g (A n + E n, D n) → 0 in measure
  have htarget_meas : ∀ n : ℕ, AEMeasurable (fun ω => √(n : ℝ) * OMA.S_mo_158638.lag1Autocorr X n ω) P := by
    intro n
    have heq : (fun ω => √(n : ℝ) * OMA.S_mo_158638.lag1Autocorr X n ω) =
        fun ω => √(n : ℝ) * OMA.S_mo_158638.lag1Autocorr Z n ω := by
      ext ω; rw [MO158638.lag1Autocorr_affine X μ σ hσ_pos.ne']
    rw [heq]
    unfold OMA.S_mo_158638.lag1Autocorr
    refine (((aemeasurable_fun_sum _ fun t _ =>
      ((hZ_meas t).sub (hm_meas n)).mul ((hZ_meas (t - 1)).sub (hm_meas n))).div
      (aemeasurable_fun_sum _ fun t _ =>
        ((hZ_meas (t - 1)).sub (hm_meas n)).pow_const 2))).const_mul _
  have hdiff_prob : TendstoInMeasure P
      ((fun (n : ℕ) ω => √(n : ℝ) * OMA.S_mo_158638.lag1Autocorr X n ω) -
        (fun (n : ℕ) ω => g (A n ω + E n ω, D n ω)))
      atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hD_half := (tendstoInMeasure_iff_norm.mp hD_prob) (1 / 2) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hD_half
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_ofPred_eq, Pi.sub_apply, Pi.zero_apply, sub_zero, norm_eq_abs] at hω ⊢
    by_contra hlt
    push Not at hlt
    have hD_ge : 1 / 2 ≤ D n ω := by
      have := abs_sub_lt_iff.mp hlt
      linarith
    have hmax := max_eq_left hD_ge
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hAE_eq : A n ω + E n ω =
        (√(n : ℝ))⁻¹ * ∑ t ∈ Icc 1 n,
          (Z t ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ range (n + 1), Z s ω) *
          (Z (t - 1) ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ range (n + 1), Z s ω) := by
      dsimp only [A, E]; ring
    have heq_val : g (A n ω + E n ω, D n ω) = √(n : ℝ) * OMA.S_mo_158638.lag1Autocorr X n ω := by
      rw [show OMA.S_mo_158638.lag1Autocorr X n ω = OMA.S_mo_158638.lag1Autocorr Z n ω from
        (MO158638.lag1Autocorr_affine X μ σ hσ_pos.ne' n ω).symm]
      dsimp only [g]
      rw [hmax, hAE_eq]
      dsimp only [D, OMA.S_mo_158638.lag1Autocorr]
      set num : ℝ := ∑ t ∈ Icc 1 n,
        (Z t ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ range (n + 1), Z s ω) *
        (Z (t - 1) ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ range (n + 1), Z s ω)
      set den : ℝ := ∑ t ∈ Icc 1 n,
        (Z (t - 1) ω - ((n : ℝ) + 1)⁻¹ * ∑ s ∈ range (n + 1), Z s ω) ^ 2
      have hden_ne : den ≠ 0 := by
        have hD_pos : 0 < (n : ℝ)⁻¹ * den := lt_of_lt_of_le (by norm_num) hD_ge
        intro h0
        rw [h0, mul_zero] at hD_pos
        exact lt_irrefl 0 hD_pos
      field_simp [(sqrt_pos.mpr hn_pos).ne', hn_pos.ne', hden_ne]
      rw [sq_sqrt hn_pos.le]
      ring
    rw [heq_val, sub_self, abs_zero] at hω
    linarith
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (fun (n : ℕ) ω => √(n : ℝ) * OMA.S_mo_158638.lag1Autocorr X n ω) Y
    hg_dist hdiff_prob htarget_meas
