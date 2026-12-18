import OMAStatements.S_mo_381292
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open OMA.S_mo_381292
open MeasureTheory ProbabilityTheory Filter Polynomial
open scoped Topology unitInterval ENNReal

namespace OMA.P_mo_381292

lemma gammaMeasure_ae_nonneg {a r : ℝ} :
    ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by
    ext x
    simp [not_le]
  rw [hset, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (gammaPDFReal_nonneg ha hr))
    (measurable_gammaPDFReal a r).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF a r x).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

lemma integral_exp_neg_mul_gammaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ∫ x, Real.exp (-(k : ℝ) * x) ∂gammaMeasure α β⁻¹ = (1 + β * (k : ℝ)) ^ (-α) := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  have hrk : 0 < β⁻¹ + (k : ℝ) := by positivity
  have hmeas : Measurable (gammaPDF α β⁻¹) :=
    (measurable_gammaPDFReal α β⁻¹).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have hfun : (fun x : ℝ => (gammaPDF α β⁻¹ x).toReal • Real.exp (-(k : ℝ) * x)) =
      (fun x : ℝ => (1 + β * (k : ℝ)) ^ (-α) * gammaPDFReal α (β⁻¹ + (k : ℝ)) x) := by
    ext x
    simp only [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hr x)]
    by_cases hx : 0 ≤ x
    · simp only [gammaPDFReal, if_pos hx]
      have h1 : 0 < 1 + β * (k : ℝ) := by positivity
      have hratio : β⁻¹ = (1 + β * (k : ℝ))⁻¹ * (β⁻¹ + (k : ℝ)) := by
        field_simp [hβ.ne', h1.ne']
      have hpow : (β⁻¹) ^ α = (1 + β * (k : ℝ)) ^ (-α) * (β⁻¹ + (k : ℝ)) ^ α := by
        calc (β⁻¹) ^ α = ((1 + β * (k : ℝ))⁻¹ * (β⁻¹ + (k : ℝ))) ^ α := congrArg (· ^ α) hratio
          _ = (1 + β * (k : ℝ))⁻¹ ^ α * (β⁻¹ + (k : ℝ)) ^ α :=
              Real.mul_rpow (inv_nonneg.mpr h1.le) hrk.le
          _ = (1 + β * (k : ℝ)) ^ (-α) * (β⁻¹ + (k : ℝ)) ^ α := by
              rw [Real.inv_rpow h1.le, ← Real.rpow_neg h1.le]
      have hexp : Real.exp (-(β⁻¹ * x)) * Real.exp (-(k : ℝ) * x) =
          Real.exp (-((β⁻¹ + (k : ℝ)) * x)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hpow]
      calc (1 + β * (k : ℝ)) ^ (-α) * (β⁻¹ + (k : ℝ)) ^ α / Real.Gamma α *
              x ^ (α - 1) * Real.exp (-(β⁻¹ * x)) * Real.exp (-(k : ℝ) * x)
          = (1 + β * (k : ℝ)) ^ (-α) * ((β⁻¹ + (k : ℝ)) ^ α / Real.Gamma α *
              x ^ (α - 1) * (Real.exp (-(β⁻¹ * x)) * Real.exp (-(k : ℝ) * x))) := by ring
        _ = (1 + β * (k : ℝ)) ^ (-α) * ((β⁻¹ + (k : ℝ)) ^ α / Real.Gamma α *
              x ^ (α - 1) * Real.exp (-((β⁻¹ + (k : ℝ)) * x))) := by rw [hexp]
    · simp only [gammaPDFReal, if_neg hx, zero_mul, mul_zero]
  rw [hfun, integral_const_mul, integral_gammaPDFReal_eq_one hα hrk, mul_one]

lemma ae_forall_nonneg_pi {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ x ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹), ∀ i, 0 ≤ x i := by
  haveI : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun i => gammaMeasure (α i) (β i)⁻¹) i).quasiMeasurePreserving.ae
    gammaMeasure_ae_nonneg

lemma integral_exp_neg_sum_pow {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) :
    ∫ x : Fin n → ℝ, (Real.exp (-∑ i, x i)) ^ k
      ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) =
    ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  haveI : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hfun : (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k) =
      (fun x : Fin n → ℝ => ∏ i : Fin n, Real.exp (-(k : ℝ) * x i)) := by
    ext x
    rw [← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    rw [mul_neg, ← Finset.mul_sum]
    simp [neg_mul]
  rw [hfun, integral_fintype_prod_eq_prod (fun (_ : Fin n) (y : ℝ) => Real.exp (-(k : ℝ) * y))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact integral_exp_neg_mul_gammaMeasure (hα i) (hβ i) k

lemma integrable_exp_neg_sum_pow {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) :
    Integrable (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k)
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  haveI : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  refine Integrable.of_bound ?_ 1 ?_
  · exact (((Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).neg.exp).pow_const
      k).aestronglyMeasurable
  · filter_upwards [ae_forall_nonneg_pi α β hα hβ] with x hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    have hexp_le : Real.exp (-∑ i, x i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le k)]
    exact pow_le_one₀ (Real.exp_pos _).le hexp_le

lemma integral_poly_eval_exp_neg_sum {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    ∫ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i))
      ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) =
    p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  have hfun : (fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i))) =
      (fun x : Fin n → ℝ => ∑ k ∈ p.support, p.coeff k * (Real.exp (-∑ i, x i)) ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun, integral_finset_sum]
  · rw [Polynomial.sum_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_exp_neg_sum_pow α β hα hβ k]
  · intro k _
    exact (integrable_exp_neg_sum_pow α β hα hβ k).const_mul (p.coeff k)

lemma integrable_poly_eval_exp_neg_sum {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    Integrable (fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i)))
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  have hfun : (fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i))) =
      (fun x : Fin n → ℝ => ∑ k ∈ p.support, p.coeff k * (Real.exp (-∑ i, x i)) ^ k) := by
    ext x
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  exact integrable_finset_sum _ fun k _ =>
    (integrable_exp_neg_sum_pow α β hα hβ k).const_mul (p.coeff k)

lemma integrable_target {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    Integrable (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j))
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  haveI : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  refine Integrable.of_bound ?_ (∏ j, (b j) ^ (-a j)) ?_
  · refine (Finset.measurable_prod Finset.univ fun j _ => ?_).aestronglyMeasurable
    exact (measurable_const.add (Finset.measurable_sum Finset.univ fun i _ =>
      measurable_pi_apply i)).pow_const (-a j)
  · filter_upwards [ae_forall_nonneg_pi α β hα hβ] with x hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    rw [Real.norm_of_nonneg]
    · refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
      · exact Real.rpow_nonneg (by linarith [hb j]) _
      · exact Real.rpow_le_rpow_of_nonpos (hb j) (by linarith) (by linarith [ha j])
    · exact Finset.prod_nonneg fun j _ => Real.rpow_nonneg (by linarith [hb j]) _

lemma continuousOn_transformed_factor {aj bj : ℝ} (ha : 0 < aj) (hb : 0 < bj) :
    ContinuousOn (fun z : ℝ => if z = 0 then (0 : ℝ) else (bj - Real.log z) ^ (-aj))
      (Set.Icc 0 1) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [ContinuousWithinAt, if_pos rfl, Metric.tendsto_nhdsWithin_nhds]
    have hlim : Tendsto (fun y : ℝ => (bj - Real.log y) ^ (-aj)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun y : ℝ => bj - Real.log y) (𝓝[>] 0) atTop := by
        have hneg : Tendsto (fun y : ℝ => -Real.log y) (𝓝[>] 0) atTop :=
          tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
        have hadd : Tendsto (fun y : ℝ => -Real.log y + bj) (𝓝[>] 0) atTop :=
          tendsto_atTop_add_const_right _ bj hneg
        refine hadd.congr fun y => by ring
      exact (tendsto_rpow_neg_atTop ha).comp h1
    intro ε hε
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim
    obtain ⟨δ, hδ, hclose⟩ := hlim ε hε
    refine ⟨δ, hδ, fun y hy hyd => ?_⟩
    by_cases hy0 : y = 0
    · simp [hy0, hε]
    · rw [if_neg hy0]
      exact hclose (lt_of_le_of_ne hy.1 (Ne.symm hy0)) hyd
  · have hzpos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    have hlog : Real.log z ≤ 0 := Real.log_nonpos hz.1 hz.2
    have hbase : 0 < bj - Real.log z := by linarith
    have hcont : ContinuousAt (fun y : ℝ => (bj - Real.log y) ^ (-aj)) z := by
      refine ContinuousAt.rpow_const ?_ (Or.inl hbase.ne')
      exact continuousAt_const.sub (Real.continuousAt_log hz0)
    refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (if_neg hz0)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hzpos)] with y hy
    exact if_neg (ne_of_gt hy)

lemma continuous_transformed_unitInterval {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    Continuous (fun z : unitInterval => transformed a b z) := by
  have h : ContinuousOn (transformed a b) (Set.Icc 0 1) := by
    unfold transformed
    exact continuousOn_finset_prod Finset.univ fun j _ =>
      continuousOn_transformed_factor (ha j) (hb j)
  exact h.comp_continuous continuous_subtype_val (fun z => z.2)

lemma transformed_mono {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    transformed a b u ≤ transformed a b v := by
  unfold transformed
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
  · by_cases hu0 : u = 0
    · simp [hu0]
    · rw [if_neg hu0]
      have hlog : Real.log u ≤ 0 := Real.log_nonpos hu (huv.trans hv)
      exact Real.rpow_nonneg (by linarith [hb j]) _
  · by_cases hu0 : u = 0
    · rw [if_pos hu0]
      by_cases hv0 : v = 0
      · simp [hv0]
      · rw [if_neg hv0]
        have hlog : Real.log v ≤ 0 := Real.log_nonpos (hu.trans huv) hv
        exact Real.rpow_nonneg (by linarith [hb j]) _
    · have hupos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hvpos : 0 < v := lt_of_lt_of_le hupos huv
      rw [if_neg hu0, if_neg hvpos.ne']
      have hlogv : Real.log v ≤ 0 := Real.log_nonpos hvpos.le hv
      have hlog_le : Real.log u ≤ Real.log v := Real.log_le_log hupos huv
      exact Real.rpow_le_rpow_of_nonpos (by linarith [hb j]) (by linarith) (by linarith [ha j])

lemma approximationPoly_eval_eq_bernstein {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (N : ℕ) (z : unitInterval) :
    (approximationPoly a b N).eval (z : ℝ) =
    bernsteinApproximation N
      ⟨fun t : unitInterval => transformed a b t,
        continuous_transformed_unitInterval a b ha hb⟩ z := by
  rw [approximationPoly, Polynomial.eval_finset_sum, bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul, mul_comm]
  rfl

lemma abs_approximation_sub_le_of_uniform {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (N : ℕ) (e : ℝ)
    (hbound : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |(approximationPoly a b N).eval z - transformed a b z| ≤ e) :
    |approximation a b α β N -
      ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j)
        ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)| ≤ e := by
  let μ := Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
  haveI : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  haveI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have happ : approximation a b α β N =
      ∫ x : Fin n → ℝ, (approximationPoly a b N).eval (Real.exp (-∑ i, x i)) ∂μ :=
    (integral_poly_eval_exp_neg_sum α β hα hβ (approximationPoly a b N)).symm
  rw [happ, ← integral_sub (integrable_poly_eval_exp_neg_sum α β hα hβ _)
    (integrable_target a b α β ha hb hα hβ)]
  calc |∫ x, ((approximationPoly a b N).eval (Real.exp (-∑ i, x i)) -
          ∏ j, (b j + ∑ i, x i) ^ (-a j)) ∂μ|
      ≤ ∫ x, |(approximationPoly a b N).eval (Real.exp (-∑ i, x i)) -
          ∏ j, (b j + ∑ i, x i) ^ (-a j)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : Fin n → ℝ, e ∂μ := by
        refine integral_mono_ae
          ((integrable_poly_eval_exp_neg_sum α β hα hβ _).sub
            (integrable_target a b α β ha hb hα hβ)).abs
          (integrable_const e) ?_
        filter_upwards [ae_forall_nonneg_pi α β hα hβ] with x hx
        have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
        have hz_mem : Real.exp (-∑ i, x i) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
        have htr : transformed a b (Real.exp (-∑ i, x i)) =
            ∏ j, (b j + ∑ i, x i) ^ (-a j) := by
          unfold transformed
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [if_neg (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add]
        rw [← htr]
        exact hbound _ hz_mem
    _ = e := by simp

lemma polyLo_le_eval_le_polyHi (p : Polynomial ℝ) {u z v : ℝ}
    (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    polyLo p u v ≤ p.eval z ∧ p.eval z ≤ polyHi p u v := by
  rw [polyLo, polyHi, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    Polynomial.sum_def]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have huk : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have hzk : z ^ k ≤ v ^ k := pow_le_pow_left₀ (hu.trans huz) hzv k
    rcases le_total 0 (p.coeff k) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left huk hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hzk hc)
  · refine Finset.sum_le_sum fun k _ => ?_
    have huk : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have hzk : z ^ k ≤ v ^ k := pow_le_pow_left₀ (hu.trans huz) hzv k
    rcases le_total 0 (p.coeff k) with hc | hc
    · exact (mul_le_mul_of_nonneg_left hzk hc).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left huk hc).trans (le_max_left _ _)

lemma exists_mesh_cell {K : ℕ} (hK : 0 < K) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : Fin K, (j : ℝ) / K ≤ z ∧ z ≤ ((j : ℝ) + 1) / K := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  by_cases hz1 : z = 1
  · refine ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, ?_, ?_⟩
    · rw [hz1, div_le_one hKpos]
      exact_mod_cast Nat.sub_le K 1
    · rw [hz1, le_div_iff₀ hKpos, one_mul]
      have h1 : (K - 1 : ℕ) + 1 = K := Nat.sub_add_cancel hK
      exact_mod_cast h1.ge
  · have hzlt : z < 1 := lt_of_le_of_ne hz.2 hz1
    have hzk_lt : z * K < K := by nlinarith
    have hfloor_lt : ⌊z * K⌋₊ < K := (Nat.floor_lt (mul_nonneg hz.1 hKpos.le)).mpr hzk_lt
    refine ⟨⟨⌊z * K⌋₊, hfloor_lt⟩, ?_, ?_⟩
    · rw [div_le_iff₀ hKpos]
      exact Nat.floor_le (mul_nonneg hz.1 hKpos.le)
    · rw [le_div_iff₀ hKpos]
      exact (Nat.lt_floor_add_one (z * K)).le

end OMA.P_mo_381292

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ
  dsimp only
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let F : C(unitInterval, ℝ) :=
      ⟨fun z : unitInterval => transformed a b z,
        OMA.P_mo_381292.continuous_transformed_unitInterval a b ha hb⟩
    have hbern := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform F) (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := hbern
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    have hle : |approximation a b α β N -
        ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j)
          ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)| ≤ ε / 2 := by
      refine OMA.P_mo_381292.abs_approximation_sub_le_of_uniform a b α β ha hb hα hβ N (ε / 2) ?_
      intro z hz
      let z' : unitInterval := ⟨z, hz⟩
      have heq := OMA.P_mo_381292.approximationPoly_eval_eq_bernstein a b ha hb N z'
      rw [heq]
      change |bernsteinApproximation N F z' - F z'| ≤ ε / 2
      rw [← Real.dist_eq]
      exact (ContinuousMap.dist_apply_le_dist z').trans (hN₀ N hN).le
    linarith
  · intro N K e hcert
    rcases hcert with ⟨hK, hcells⟩
    refine OMA.P_mo_381292.abs_approximation_sub_le_of_uniform a b α β ha hb hα hβ N e ?_
    intro z hz
    obtain ⟨j, hju, hjv⟩ := OMA.P_mo_381292.exists_mesh_cell hK hz
    have hcell := hcells j
    dsimp only at hcell
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hu0 : 0 ≤ (j : ℝ) / K := div_nonneg (Nat.cast_nonneg _) hKpos.le
    have hv1 : ((j : ℝ) + 1) / K ≤ 1 := by
      rw [div_le_one hKpos]
      exact_mod_cast Nat.succ_le_of_lt j.2
    have hpoly := OMA.P_mo_381292.polyLo_le_eval_le_polyHi (approximationPoly a b N) hu0 hju hjv
    have htr1 := OMA.P_mo_381292.transformed_mono a b ha hb hu0 hju (hjv.trans hv1)
    have htr2 := OMA.P_mo_381292.transformed_mono a b ha hb (hu0.trans hju) hjv hv1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
