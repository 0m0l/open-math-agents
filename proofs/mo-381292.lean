import OMAStatements.S_mo_381292
import Mathlib

namespace OMA.H381292

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_381292
open scoped Topology

lemma measurable_gammaPDF' (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

lemma gamma_laplace {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {k : ℝ} (hk : 0 ≤ k) :
    ∫ x, Real.exp (-(k * x)) ∂(gammaMeasure a r) = (r / (r + k)) ^ a := by
  have hrk : 0 < r + k := by linarith
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDF' a r)
    (ae_of_all _ fun x => by simp [gammaPDF])]
  have key : ∀ x, (gammaPDF a r x).toReal • Real.exp (-(k * x))
      = (r / (r + k)) ^ a * (gammaPDF a (r + k) x).toReal := by
    intro x
    simp only [gammaPDF, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x),
      ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hrk x)]
    unfold gammaPDFReal
    split_ifs with hx
    · rw [Real.div_rpow hr.le hrk.le]
      have h1 : Real.exp (-((r + k) * x)) = Real.exp (-(r * x)) * Real.exp (-(k * x)) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1]
      have h2 : (r + k) ^ a ≠ 0 := (Real.rpow_pos_of_pos hrk a).ne'
      field_simp
    · simp
  simp_rw [key]
  rw [integral_const_mul]
  have h1 : ∫ x, (gammaPDF a (r + k) x).toReal = 1 := by
    rw [integral_toReal (measurable_gammaPDF' a (r + k)).aemeasurable
      (ae_of_all _ fun x => by simp [gammaPDF]), lintegral_gammaPDF_eq_one ha hrk]
    simp
  rw [h1, mul_one]

lemma gamma_ae_nonneg (a r : ℝ) : ∀ᵐ x ∂(gammaMeasure a r), 0 ≤ x := by
  unfold gammaMeasure
  rw [ae_withDensity_iff (measurable_gammaPDF' a r)]
  exact ae_of_all _ fun x hx => by
    by_contra h
    exact hx (gammaPDF_of_neg (not_le.mp h))

section pi

variable {n : ℕ} (α β : Fin n → ℝ)

lemma pi_ae_sum_nonneg (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ x ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹), 0 ≤ ∑ i, x i := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have h : ∀ᵐ x ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹), ∀ i, 0 ≤ x i :=
    eventually_all.2 fun i =>
      Measure.tendsto_eval_ae_ae.eventually (gamma_ae_nonneg (α i) (β i)⁻¹)
  filter_upwards [h] with x hx
  exact Finset.sum_nonneg fun i _ => hx i

lemma moment (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) :
    ∫ x : Fin n → ℝ, Real.exp (-∑ i, x i) ^ k ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
      = ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have h1 : ∀ x : Fin n → ℝ, Real.exp (-∑ i, x i) ^ k = ∏ i, Real.exp (-((k : ℝ) * x i)) := by
    intro x
    rw [← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  simp_rw [h1]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (-((k : ℝ) * x)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gamma_laplace (hα i) (inv_pos.mpr (hβ i)) (Nat.cast_nonneg k)]
  have hβi := hβ i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hpos : 0 < 1 + β i * (k : ℝ) := by positivity
  rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
  congr 1
  field_simp

lemma integrable_pow (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) :
    Integrable (fun x : Fin n → ℝ => Real.exp (-∑ i, x i) ^ k)
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [pi_ae_sum_nonneg α β hα hβ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply pow_le_one₀ (by positivity)
  rw [Real.exp_le_one_iff]
  linarith

lemma integrable_poly (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    Integrable (fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i)))
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact integrable_finsetSum _ fun k _ => (integrable_pow α β hα hβ k).const_mul _

lemma poly_expect (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    ∫ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i))
        ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
      = p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [integral_finsetSum _ fun k _ => (integrable_pow α β hα hβ k).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, moment α β hα hβ]

end pi

section T

variable {m : ℕ} (a b : Fin m → ℝ)

lemma transformed_exp (s : ℝ) :
    transformed a b (Real.exp (-s)) = ∏ j, (b j + s) ^ (-a j) := by
  unfold transformed
  simp [Real.exp_ne_zero, sub_neg_eq_add]

lemma transformed_mono (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) : transformed a b u ≤ transformed a b v := by
  unfold transformed
  have hlv : Real.log v ≤ 0 := Real.log_nonpos (hu.trans huv) hv
  have hlu : Real.log u ≤ 0 := Real.log_nonpos hu (huv.trans hv)
  apply Finset.prod_le_prod
  · intro j _
    split_ifs with h
    · exact le_rfl
    · apply Real.rpow_nonneg
      linarith [hb j]
  · intro j _
    by_cases h : u = 0
    · rw [if_pos h]
      split_ifs
      · exact le_rfl
      · apply Real.rpow_nonneg
        linarith [hb j]
    · have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm h)
      have hv' : 0 < v := lt_of_lt_of_le hu' huv
      rw [if_neg h, if_neg hv'.ne']
      apply Real.rpow_le_rpow_of_nonpos
      · linarith [hb j]
      · linarith [Real.log_le_log hu' huv]
      · linarith [ha j]

lemma transformed_nonneg_zero : 0 ≤ transformed a b 0 := by
  unfold transformed
  exact Finset.prod_nonneg fun j _ => by simp

lemma transformed_continuousOn (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ContinuousOn (transformed a b) (Set.Icc 0 1) := by
  unfold transformed
  apply continuousOn_finsetProd
  intro j _ z hz
  by_cases h : z = 0
  · subst h
    have h1 : ContinuousWithinAt
        (fun z : ℝ => if z = 0 then (0 : ℝ) else (b j - Real.log z) ^ (-a j)) (Set.Ioi 0) 0 := by
      rw [ContinuousWithinAt, if_pos rfl]
      have h4 : Tendsto (fun z : ℝ => b j + -Real.log z) (𝓝[>] 0) atTop :=
        tendsto_atTop_add_const_left _ (b j)
          (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
      have h2 : Tendsto (fun z : ℝ => (b j - Real.log z) ^ (-a j)) (𝓝[>] 0) (𝓝 0) := by
        have h5 := (tendsto_rpow_neg_atTop (ha j)).comp h4
        refine h5.congr fun z => ?_
        simp [sub_eq_add_neg]
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [if_neg (ne_of_gt hz)]
    have h3 := continuousWithinAt_insert_self.mpr h1
    rw [Set.Ioi_insert] at h3
    exact h3.mono Set.Icc_subset_Ici_self
  · apply ContinuousAt.continuousWithinAt
    have hl : Real.log z ≤ 0 := Real.log_nonpos hz.1 hz.2
    have h0 : ContinuousAt (fun z : ℝ => b j - Real.log z) z :=
      continuousAt_const.sub (Real.continuousAt_log h)
    have h1 : ContinuousAt (fun z : ℝ => (b j - Real.log z) ^ (-a j)) z :=
      h0.rpow_const (Or.inl (ne_of_gt (show (0 : ℝ) < b j - Real.log z by linarith [hb j])))
    refine h1.congr ?_
    filter_upwards [eventually_ne_nhds h] with y hy
    rw [if_neg hy]

end T

section encl

lemma poly_enclosure (p : Polynomial ℝ) {u v z : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    polyLo p u v ≤ p.eval z ∧ p.eval z ≤ polyHi p u v := by
  unfold polyLo polyHi
  rw [Polynomial.eval_eq_sum]
  simp only [Polynomial.sum_def]
  constructor
  · apply Finset.sum_le_sum
    intro k _
    have h1 : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have h2 : z ^ k ≤ v ^ k := pow_le_pow_left₀ (hu.trans huz) hzv k
    rcases le_total 0 (p.coeff k) with hc | hc
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc)
  · apply Finset.sum_le_sum
    intro k _
    have h1 : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have h2 : z ^ k ≤ v ^ k := pow_le_pow_left₀ (hu.trans huz) hzv k
    rcases le_total 0 (p.coeff k) with hc | hc
    · exact (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)

lemma cert_bound {m : ℕ} (a b : Fin m → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (N K : ℕ) (e : ℝ) (hc : certified a b N K e) (z : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    |(approximationPoly a b N).eval z - transformed a b z| ≤ e := by
  obtain ⟨hK, h⟩ := hc
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hzK : 0 < z * K := mul_pos hz0 hKr
  have hc1 : 0 < ⌈z * K⌉₊ := Nat.ceil_pos.mpr hzK
  have hc2 : ⌈z * K⌉₊ ≤ K := Nat.ceil_le.mpr (by nlinarith)
  have hj : ⌈z * K⌉₊ - 1 < K := by omega
  have hcert := h ⟨⌈z * K⌉₊ - 1, hj⟩
  simp only at hcert
  have hj1 : (((⌈z * K⌉₊ - 1 : ℕ) : ℝ) + 1) = (⌈z * K⌉₊ : ℝ) := by
    rw [Nat.cast_sub hc1]; simp
  have hu : ((⌈z * K⌉₊ - 1 : ℕ) : ℝ) / K ≤ z := by
    rw [div_le_iff₀ hKr]
    have := Nat.ceil_lt_add_one hzK.le
    linarith
  have hv : z ≤ (((⌈z * K⌉₊ - 1 : ℕ) : ℝ) + 1) / K := by
    rw [le_div_iff₀ hKr, hj1]
    exact Nat.le_ceil _
  have hv1 : (((⌈z * K⌉₊ - 1 : ℕ) : ℝ) + 1) / K ≤ 1 := by
    rw [div_le_one hKr, hj1]
    exact_mod_cast hc2
  have hu0 : (0 : ℝ) ≤ ((⌈z * K⌉₊ - 1 : ℕ) : ℝ) / K := by positivity
  obtain ⟨hlo, hhi⟩ := poly_enclosure (approximationPoly a b N) hu0 hu hv
  have m1 := transformed_mono a b ha hb hu0 hu hz1
  have m2 := transformed_mono a b ha hb hz0.le hv hv1
  rw [abs_le]
  constructor <;> linarith [hcert.1, hcert.2]

end encl

section final

variable {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)

lemma main_bound (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hα : ∀ i, 0 < α i)
    (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) (e : ℝ)
    (h : ∀ z : ℝ, 0 < z → z ≤ 1 → |p.eval z - transformed a b z| ≤ e) :
    |(p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i)) -
      ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j)
        ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)| ≤ e := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hT : Integrable (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j))
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
    have hmeas : Measurable (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j)) :=
      Finset.measurable_prod _ fun j _ =>
        (measurable_const.add
          (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)).pow_const _
    refine Integrable.of_bound hmeas.aestronglyMeasurable (transformed a b 1) ?_
    filter_upwards [pi_ae_sum_nonneg α β hα hβ] with x hx
    rw [← transformed_exp]
    have hz0 : 0 < Real.exp (-∑ i, x i) := Real.exp_pos _
    have hz1 : Real.exp (-∑ i, x i) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    have h1 := transformed_mono a b ha hb le_rfl hz0.le hz1
    have h2 := transformed_mono a b ha hb hz0.le hz1 le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg ((transformed_nonneg_zero a b).trans h1)]
    exact h2
  rw [← poly_expect α β hα hβ p, ← integral_sub (integrable_poly α β hα hβ p) hT]
  have hb' : ∀ᵐ x ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹),
      ‖p.eval (Real.exp (-∑ i, x i)) - ∏ j, (b j + ∑ i, x i) ^ (-a j)‖ ≤ e := by
    filter_upwards [pi_ae_sum_nonneg α β hα hβ] with x hx
    rw [← transformed_exp, Real.norm_eq_abs]
    exact h _ (Real.exp_pos _) (by rw [Real.exp_le_one_iff]; linarith)
  have h3 := norm_integral_le_of_norm_le_const hb'
  simpa using h3

noncomputable def Tmap (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) : C(unitInterval, ℝ) :=
  ⟨fun z => transformed a b z,
    continuousOn_iff_continuous_domRestrict.mp (transformed_continuousOn a b ha hb)⟩

lemma bernstein_eq (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (N : ℕ) (z : unitInterval) :
    bernsteinApproximation N (Tmap a b ha hb) z = (approximationPoly a b N).eval (z : ℝ) := by
  rw [bernsteinApproximation.apply]
  unfold approximationPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : bernstein N k z = Polynomial.eval (z : ℝ) (bernsteinPolynomial ℝ N k) := by
    rw [bernstein_apply]; simp [bernsteinPolynomial]
  have h2 : Tmap a b ha hb (bernstein.z k) = transformed a b ((k : ℝ) / N) := rfl
  rw [h1, h2, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

end final

end OMA.H381292

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_381292 OMA.H381292

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ E
  refine ⟨?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := tendsto_iff_norm_sub_tendsto_zero.mp
      (bernsteinApproximation_uniform (Tmap a b ha hb))
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) h0
    rw [Real.norm_eq_abs]
    refine main_bound a b α β ha hb hα hβ (approximationPoly a b N) _ ?_
    intro z hz0 hz1
    have h1 := ContinuousMap.norm_coe_le_norm
      (bernsteinApproximation N (Tmap a b ha hb) - Tmap a b ha hb) ⟨z, hz0.le, hz1⟩
    rw [ContinuousMap.sub_apply, bernstein_eq, Real.norm_eq_abs] at h1
    exact h1
  · intro N K e hc
    exact main_bound a b α β ha hb hα hβ (approximationPoly a b N) e
      (cert_bound a b ha hb N K e hc)
