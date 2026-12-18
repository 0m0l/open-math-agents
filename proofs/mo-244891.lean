import OMAStatements.S_mo_244891

/-!
# Concentration of exponential likelihood weights under Gaussian samples

Source: https://mathoverflow.net/questions/244891

Given `n` i.i.d. draws from `ν = multivariateGaussian 0 Q` and positive `W := weight P Q`
with mean `m = √(det P) / √(det Q) > 0`, we split `W = min W R + max (W - R) 0`.
Splitting the deviation event `{|avg W - m| ≥ t}` at threshold `t / 2` gives a union
bound by the empirical average of the bounded part `W₁ ∈ [0, R]` and the upper tail
`W₂ = max (W - R) 0`. Chebyshev's inequality with Popoviciu's variance bound
`Var(W₁) ≤ R² / 4` gives `R² / (n t²)`, while Markov's inequality on `|avg W₂ - E W₂|`
gives `4 E[W₂] / t`.
-/

namespace OMA.P_mo_244891

open MeasureTheory ProbabilityTheory Matrix Finset Filter

private lemma continuous_weight {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (OMA.S_mo_244891.weight P Q) := by
  have hofLp : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    continuous_pi fun i => PiLp.continuous_apply 2 (fun _ => ℝ) i
  have hdot : Continuous fun v : Fin d → ℝ => v ⬝ᵥ ((P⁻¹ - Q⁻¹) *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec]
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    refine (continuous_apply i).mul ?_
    exact continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (continuous_apply j)
  exact Real.continuous_exp.comp ((hdot.comp hofLp).neg.div_const 2)

private lemma indepFun_eval_pi {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    IndepFun (Function.eval i : (Fin n → E) → E) (Function.eval j)
      (Measure.pi (fun _ : Fin n => ν)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  let μ : Measure (Fin n → E) := Measure.pi (fun _ : Fin n => ν)
  have hinter : (Function.eval i : (Fin n → E) → E) ⁻¹' s ∩ Function.eval j ⁻¹' t =
      Set.univ.pi (fun k => if k = i then s else if k = j then t else Set.univ) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.eval, Set.mem_univ_pi]
    constructor
    · rintro ⟨hx_i, hx_j⟩ k
      split_ifs with hki hkj
      · exact hki ▸ hx_i
      · exact hkj ▸ hx_j
      · trivial
    · intro h
      refine ⟨?_, ?_⟩
      · simpa [if_pos rfl] using h i
      · have hji : j ≠ i := hij.symm
        simpa [hji, if_pos rfl] using h j
  have hfst : (Function.eval i : (Fin n → E) → E) ⁻¹' s =
      Set.univ.pi (fun k => if k = i then s else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Function.eval, Set.mem_univ_pi]
    constructor
    · intro hx k
      split_ifs with hki
      · exact hki ▸ hx
      · trivial
    · intro h
      simpa using h i
  have hsnd : (Function.eval j : (Fin n → E) → E) ⁻¹' t =
      Set.univ.pi (fun k => if k = j then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Function.eval, Set.mem_univ_pi]
    constructor
    · intro hx k
      split_ifs with hkj
      · exact hkj ▸ hx
      · trivial
    · intro h
      simpa using h j
  change μ ((Function.eval i ⁻¹' s) ∩ (Function.eval j ⁻¹' t)) =
    μ (Function.eval i ⁻¹' s) * μ (Function.eval j ⁻¹' t)
  rw [hinter, hfst, hsnd, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hprod1 : (∏ k : Fin n, ν (if k = i then s else if k = j then t else Set.univ)) =
      ν s * ν t := by
    have hsplit : ∀ f : Fin n → ENNReal,
        (∏ k : Fin n, f k) = f i * f j * ∏ k ∈ (Finset.univ.erase i).erase j, f k := by
      intro f
      have hi_mem : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase Finset.univ f hi_mem,
        ← Finset.mul_prod_erase (Finset.univ.erase i) f hj_mem, mul_assoc]
    rw [hsplit]
    have htail : (∏ k ∈ (Finset.univ.erase i).erase j,
        ν (if k = i then s else if k = j then t else Set.univ)) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    simp [hij.symm, htail]
  have hprod_single : ∀ (a : Fin n) (u : Set E),
      (∏ k : Fin n, ν (if k = a then u else Set.univ)) = ν u := by
    intro a u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    have htail : (∏ k ∈ Finset.univ.erase a, ν (if k = a then u else Set.univ)) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp [(Finset.mem_erase.mp hk).1]
    simp [htail]
  rw [hprod1, hprod_single i s, hprod_single j t]

private lemma integrable_comp_eval {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (i : Fin n) {g : E → ℝ} (hg : Integrable g ν) :
    Integrable (fun samples : Fin n → E => g (samples i)) (Measure.pi fun _ => ν) := by
  let μ : Measure (Fin n → E) := Measure.pi fun _ => ν
  have heval_meas : Measurable (Function.eval i : (Fin n → E) → E) := measurable_pi_apply i
  have hmap : Measure.map (Function.eval i : (Fin n → E) → E) μ = ν :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  have hint : Integrable (g ∘ (Function.eval i : (Fin n → E) → E)) μ :=
    (integrable_map_measure (μ := μ) (g := g) (by rw [hmap]; exact hg.aestronglyMeasurable)
      heval_meas.aemeasurable).mp (by rw [hmap]; exact hg)
  exact hint

private lemma integral_comp_eval {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (i : Fin n) {g : E → ℝ} (hg : AEStronglyMeasurable g ν) :
    (∫ samples : Fin n → E, g (samples i) ∂Measure.pi fun _ => ν) = ∫ x, g x ∂ν := by
  let μ : Measure (Fin n → E) := Measure.pi fun _ => ν
  have heval_meas : Measurable (Function.eval i : (Fin n → E) → E) := measurable_pi_apply i
  have hmap : Measure.map (Function.eval i : (Fin n → E) → E) μ = ν :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  calc (∫ samples : Fin n → E, g (samples i) ∂μ)
      = ∫ x, g x ∂Measure.map (Function.eval i) μ := by
          refine (integral_map heval_meas.aemeasurable ?_).symm
          rw [hmap]
          exact hg
    _ = ∫ x, g x ∂ν := by rw [hmap]

private lemma popoviciu_variance_bound {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (W1 : E → ℝ) (hW1_meas : Measurable W1)
    (hW1_nn : ∀ x, 0 ≤ W1 x) (hW1_le : ∀ x, W1 x ≤ R) (_hR : 0 < R) :
    (∫ x, (W1 x - ∫ y, W1 y ∂ν) ^ 2 ∂ν) ≤ R ^ 2 / 4 := by
  let m1 : ℝ := ∫ y, W1 y ∂ν
  have hW1_int : Integrable W1 ν := by
    refine Integrable.of_bound hW1_meas.aestronglyMeasurable R (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hW1_nn x)]
    exact hW1_le x
  have hmid_le : ∀ x, (W1 x - R / 2) ^ 2 ≤ R ^ 2 / 4 := by
    intro x
    have hmid : |W1 x - R / 2| ≤ R / 2 :=
      abs_le.mpr ⟨by linarith [hW1_nn x], by linarith [hW1_le x]⟩
    calc (W1 x - R / 2) ^ 2 = |W1 x - R / 2| ^ 2 := (sq_abs _).symm
      _ ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmid 2
      _ = R ^ 2 / 4 := by ring
  have hsq1_int : Integrable (fun x => (W1 x - R / 2) ^ 2) ν := by
    refine Integrable.of_bound ((hW1_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
      (R ^ 2 / 4) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hmid_le x
  have hlin_int : Integrable (fun x => 2 * (m1 - R / 2) * (W1 x - R / 2)) ν :=
    (hW1_int.sub (integrable_const (R / 2))).const_mul _
  have hconst_eq : ∀ c : ℝ, (∫ _ : E, c ∂ν) = c := by
    intro c
    simp [integral_const]
  have hlin_mean : (∫ x, 2 * (m1 - R / 2) * (W1 x - R / 2) ∂ν) = 2 * (m1 - R / 2) ^ 2 := by
    rw [integral_const_mul, integral_sub hW1_int (integrable_const (R / 2)), hconst_eq]
    change 2 * (m1 - R / 2) * (m1 - R / 2) = 2 * (m1 - R / 2) ^ 2
    ring
  have hsub_int : Integrable (fun x => (W1 x - R / 2) ^ 2 - 2 * (m1 - R / 2) * (W1 x - R / 2)) ν :=
    hsq1_int.sub hlin_int
  have hvar_id : ∀ x, (W1 x - m1) ^ 2 =
      ((W1 x - R / 2) ^ 2 - 2 * (m1 - R / 2) * (W1 x - R / 2)) + (m1 - R / 2) ^ 2 := by
    intro x
    ring
  have hint_eq : (∫ x, (W1 x - m1) ^ 2 ∂ν) =
      (∫ x, (W1 x - R / 2) ^ 2 ∂ν) - (m1 - R / 2) ^ 2 := by
    simp_rw [hvar_id]
    rw [integral_add hsub_int (integrable_const ((m1 - R / 2) ^ 2)),
      integral_sub hsq1_int hlin_int, hlin_mean, hconst_eq]
    ring
  have hle_const : (∫ x, (W1 x - R / 2) ^ 2 ∂ν) ≤ R ^ 2 / 4 := by
    calc (∫ x, (W1 x - R / 2) ^ 2 ∂ν)
        ≤ ∫ _, (R ^ 2 / 4) ∂ν := integral_mono hsq1_int (integrable_const _) hmid_le
      _ = R ^ 2 / 4 := hconst_eq _
  linarith [sq_nonneg (m1 - R / 2)]

private lemma bounded_tail_bound {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n) (W1 : E → ℝ) (hW1_meas : Measurable W1)
    (hW1_nn : ∀ x, 0 ≤ W1 x) (hW1_le : ∀ x, W1 x ≤ R) (hR : 0 < R) (t : ℝ) (ht : 0 < t) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let m1 := ∫ x, W1 x ∂ν
    μ.real {samples | t / 2 ≤ |(∑ i, W1 (samples i)) / (n : ℝ) - m1|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) := by
  intro μ m1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hconst_eq : ∀ c : ℝ, (∫ _ : E, c ∂ν) = c := by
    intro c
    simp [integral_const]
  have hW1_int : Integrable W1 ν := by
    refine Integrable.of_bound hW1_meas.aestronglyMeasurable R (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hW1_nn x)]
    exact hW1_le x
  have hm1_nn : 0 ≤ m1 := integral_nonneg hW1_nn
  have hm1_le : m1 ≤ R := by
    calc m1 = ∫ x, W1 x ∂ν := rfl
      _ ≤ ∫ _, R ∂ν := integral_mono hW1_int (integrable_const R) hW1_le
      _ = R := hconst_eq R
  let f : E → ℝ := fun x => W1 x - m1
  have hf_meas : Measurable f := hW1_meas.sub measurable_const
  have hf_bound : ∀ x, |f x| ≤ R := fun x =>
    abs_le.mpr ⟨by linarith [hW1_nn x, hm1_le], by linarith [hW1_le x, hm1_nn]⟩
  have hf_mean : (∫ x, f x ∂ν) = 0 := by
    simp only [f]
    rw [integral_sub hW1_int (integrable_const m1), hconst_eq m1]
    exact sub_self m1
  let A1 : (Fin n → E) → ℝ := fun samples => (∑ i, W1 (samples i)) / (n : ℝ)
  have hA1_diff : ∀ samples, A1 samples - m1 = (∑ i, f (samples i)) / (n : ℝ) := by
    intro samples
    simp only [A1, f, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hS1_eq : {samples : Fin n → E | t / 2 ≤ |A1 samples - m1|} =
      {samples : Fin n → E | (t / 2) ^ 2 ≤ (A1 samples - m1) ^ 2} := by
    ext samples
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (A1 samples - m1)]
    exact (sq_le_sq₀ (half_pos ht).le (abs_nonneg _)).symm
  have hA1_sq_meas : Measurable fun samples : Fin n → E => (A1 samples - m1) ^ 2 :=
    (((Finset.measurable_sum Finset.univ fun i _ =>
      hW1_meas.comp (measurable_pi_apply i)).div_const (n : ℝ)).sub measurable_const).pow_const 2
  have hA1_sq_int : Integrable (fun samples => (A1 samples - m1) ^ 2) μ := by
    refine Integrable.of_bound hA1_sq_meas.aestronglyMeasurable (R ^ 2)
      (Eventually.of_forall fun samples => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdiff_bound : |A1 samples - m1| ≤ R := by
      rw [hA1_diff samples, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      calc |∑ i : Fin n, f (samples i)|
          ≤ ∑ i : Fin n, |f (samples i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, R := Finset.sum_le_sum fun i _ => hf_bound (samples i)
        _ = R * (n : ℝ) := by simp [mul_comm]
    rw [← sq_abs (A1 samples - m1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff_bound 2
  have hmarkov1 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun samples => sq_nonneg (A1 samples - m1))
    hA1_sq_int ((t / 2) ^ 2)
  rw [← hS1_eq] at hmarkov1
  have hterm_int : ∀ i j : Fin n,
      Integrable (fun samples : Fin n → E => f (samples i) * f (samples j)) μ := by
    intro i j
    have hmeas_ij : Measurable fun samples : Fin n → E => f (samples i) * f (samples j) :=
      (hf_meas.comp (measurable_pi_apply i)).mul (hf_meas.comp (measurable_pi_apply j))
    refine Integrable.of_bound hmeas_ij.aestronglyMeasurable (R ^ 2)
      (Eventually.of_forall fun samples => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg (f (samples i)), abs_nonneg (f (samples j)),
      hf_bound (samples i), hf_bound (samples j)]
  have hsum_expand : (∫ samples, (A1 samples - m1) ^ 2 ∂μ) =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        ∫ samples, f (samples i) * f (samples j) ∂μ := by
    have hfun : (fun samples => (A1 samples - m1) ^ 2) =
        fun samples => ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          f (samples i) * f (samples j) := by
      ext samples
      rw [hA1_diff samples, div_eq_inv_mul, mul_pow, inv_pow,
        sq (∑ i : Fin n, f (samples i)), Finset.sum_mul_sum]
    rw [hfun, integral_const_mul, integral_finsetSum Finset.univ]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact integral_finsetSum Finset.univ fun j _ => hterm_int i j
    · intro i _
      exact integrable_finsetSum Finset.univ fun j _ => hterm_int i j
  have hoff_diag : ∀ i j : Fin n, i ≠ j →
      (∫ samples, f (samples i) * f (samples j) ∂μ) = 0 := by
    intro i j hij
    have hind := indepFun_eval_pi ν n hij
    have heval_meas_i : Measurable (Function.eval i : (Fin n → E) → E) := measurable_pi_apply i
    have heval_meas_j : Measurable (Function.eval j : (Fin n → E) → E) := measurable_pi_apply j
    have hmap_i : Measure.map (Function.eval i : (Fin n → E) → E) μ = ν :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
    have hmap_j : Measure.map (Function.eval j : (Fin n → E) → E) μ = ν :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n => ν) j).map_eq
    have hmul := hind.integral_fun_comp_mul_comp
      heval_meas_i.aemeasurable heval_meas_j.aemeasurable
      (by rw [hmap_i]; exact hf_meas.aestronglyMeasurable)
      (by rw [hmap_j]; exact hf_meas.aestronglyMeasurable)
    have hmean_i : (∫ samples, f (samples i) ∂μ) = 0 := by
      rw [integral_comp_eval ν n i hf_meas.aestronglyMeasurable, hf_mean]
    rw [hmul, hmean_i, zero_mul]
  have hdiag_bound : ∀ i : Fin n,
      (∫ samples, f (samples i) * f (samples i) ∂μ) ≤ R ^ 2 / 4 := by
    intro i
    have hsq : (fun samples : Fin n → E => f (samples i) * f (samples i)) =
        fun samples => (f (samples i)) ^ 2 := by
      ext samples
      simp [sq]
    rw [hsq, integral_comp_eval ν n i ((hf_meas.pow_const 2).aestronglyMeasurable)]
    exact popoviciu_variance_bound ν W1 hW1_meas hW1_nn hW1_le hR
  have hdiag_sum : (∫ samples, (A1 samples - m1) ^ 2 ∂μ) ≤ R ^ 2 / (4 * (n : ℝ)) := by
    rw [hsum_expand]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, ∫ samples, f (samples i) * f (samples j) ∂μ) ≤ R ^ 2 / 4 := by
      intro i
      rw [Finset.sum_eq_single i]
      · exact hdiag_bound i
      · intro j _ hji
        exact hoff_diag i j hji.symm
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have houter : (∑ i : Fin n, ∑ j : Fin n, ∫ samples, f (samples i) * f (samples j) ∂μ) ≤
        (n : ℝ) * (R ^ 2 / 4) := by
      calc (∑ i : Fin n, ∑ j : Fin n, ∫ samples, f (samples i) * f (samples j) ∂μ)
          ≤ ∑ _i : Fin n, (R ^ 2 / 4) := Finset.sum_le_sum fun i _ => hinner i
        _ = (n : ℝ) * (R ^ 2 / 4) := by simp
    calc ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∫ samples, f (samples i) * f (samples j) ∂μ
        ≤ ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * (R ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr (sq_nonneg _))
      _ = R ^ 2 / (4 * (n : ℝ)) := by field_simp [hn_ne]
  have hmul1 : (t / 2) ^ 2 * μ.real {samples | t / 2 ≤ |A1 samples - m1|} ≤
      R ^ 2 / (4 * (n : ℝ)) :=
    hmarkov1.trans hdiag_sum
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos ht))]
  have hmul1' : (t / 2) ^ 2 * μ.real {samples | t / 2 ≤ |A1 samples - m1|} * (4 * (n : ℝ)) ≤
      R ^ 2 := by
    calc (t / 2) ^ 2 * μ.real {samples | t / 2 ≤ |A1 samples - m1|} * (4 * (n : ℝ))
        ≤ (R ^ 2 / (4 * (n : ℝ))) * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmul1 (by positivity)
      _ = R ^ 2 := by field_simp [hn_ne]
  change μ.real {samples | t / 2 ≤ |A1 samples - m1|} * ((n : ℝ) * t ^ 2) ≤ R ^ 2
  linarith

private lemma tail_markov_bound {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n) (W2 : E → ℝ) (hW2_meas : Measurable W2)
    (hW2_nn : ∀ x, 0 ≤ W2 x) (hW2_int : Integrable W2 ν) (t : ℝ) (ht : 0 < t) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let m2 := ∫ x, W2 x ∂ν
    μ.real {samples | t / 2 ≤ |(∑ i, W2 (samples i)) / (n : ℝ) - m2|} ≤ 4 * m2 / t := by
  intro μ m2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hconst_eq : ∀ c : ℝ, (∫ _ : Fin n → E, c ∂μ) = c := by
    intro c
    simp [integral_const]
  let A2 : (Fin n → E) → ℝ := fun samples => (∑ i, W2 (samples i)) / (n : ℝ)
  have hA2_coord : ∀ i : Fin n, Integrable (fun samples => W2 (samples i)) μ :=
    fun i => integrable_comp_eval ν n i hW2_int
  have hA2_int : Integrable A2 μ :=
    (integrable_finsetSum Finset.univ fun i _ => hA2_coord i).div_const (n : ℝ)
  have hA2_mean : (∫ samples, A2 samples ∂μ) = m2 := by
    simp only [A2]
    rw [integral_div, integral_finsetSum Finset.univ fun i _ => hA2_coord i]
    have hterm : ∀ i : Fin n, (∫ samples, W2 (samples i) ∂μ) = m2 :=
      fun i => integral_comp_eval ν n i hW2_meas.aestronglyMeasurable
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_ne]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun samples => abs_nonneg (A2 samples - m2))
    (hA2_int.sub (integrable_const m2)).abs (t / 2)
  have hm2_nn : 0 ≤ m2 := integral_nonneg hW2_nn
  have habs_le : ∀ samples, |A2 samples - m2| ≤ A2 samples + m2 := by
    intro samples
    have hA2_nn : 0 ≤ A2 samples :=
      div_nonneg (Finset.sum_nonneg fun i _ => hW2_nn _) hn_pos.le
    rw [abs_le]
    constructor <;> linarith
  have hint_le : (∫ samples, |A2 samples - m2| ∂μ) ≤ 2 * m2 := by
    calc (∫ samples, |A2 samples - m2| ∂μ)
        ≤ ∫ samples, (A2 samples + m2) ∂μ :=
          integral_mono (hA2_int.sub (integrable_const m2)).abs
            (hA2_int.add (integrable_const m2)) habs_le
      _ = (∫ samples, A2 samples ∂μ) + (∫ _, m2 ∂μ) :=
          integral_add hA2_int (integrable_const m2)
      _ = m2 + m2 := by rw [hA2_mean, hconst_eq m2]
      _ = 2 * m2 := by ring
  have hmul : (t / 2) * μ.real {samples | t / 2 ≤ |A2 samples - m2|} ≤ 2 * m2 :=
    hmarkov.trans hint_le
  rw [le_div_iff₀ ht]
  linarith

private lemma empirical_truncation_bound {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (n : ℕ) (hn : 0 < n) (W : E → ℝ) (hW_meas : Measurable W)
    (hW_nn : ∀ x, 0 ≤ W x) (hW_int : Integrable W ν) (R t : ℝ) (hR : 0 < R) (ht : 0 < t) :
    let μ := Measure.pi (fun _ : Fin n => ν)
    let m := ∫ x, W x ∂ν
    μ.real {samples | t ≤ |(∑ i, W (samples i)) / (n : ℝ) - m|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) + 4 * (∫ x, max (W x - R) 0 ∂ν) / t := by
  intro μ m
  let W1 : E → ℝ := fun x => min (W x) R
  let W2 : E → ℝ := fun x => max (W x - R) 0
  have hW1_meas : Measurable W1 := hW_meas.min measurable_const
  have hW2_meas : Measurable W2 := (hW_meas.sub measurable_const).max measurable_const
  have hW1_nn : ∀ x, 0 ≤ W1 x := fun x => le_min (hW_nn x) hR.le
  have hW1_le : ∀ x, W1 x ≤ R := fun x => min_le_right _ _
  have hW2_nn : ∀ x, 0 ≤ W2 x := fun x => le_max_right _ _
  have hW_split : ∀ x, W x = W1 x + W2 x := by
    intro x
    simp only [W1, W2]
    by_cases hx : W x ≤ R
    · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), add_zero]
    · have hx' : R ≤ W x := le_of_not_ge hx
      rw [min_eq_right hx', max_eq_left (sub_nonneg.mpr hx'), add_sub_cancel]
  have hW1_int : Integrable W1 ν := by
    refine Integrable.of_bound hW1_meas.aestronglyMeasurable R (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hW1_nn x)]
    exact hW1_le x
  have hW2_int : Integrable W2 ν := by
    have heq : W2 = fun x => W x - W1 x := by
      ext x
      linarith [hW_split x]
    rw [heq]
    exact hW_int.sub hW1_int
  let m1 : ℝ := ∫ x, W1 x ∂ν
  let m2 : ℝ := ∫ x, W2 x ∂ν
  have hm_split : m = m1 + m2 := by
    change (∫ x, W x ∂ν) = m1 + m2
    simp_rw [hW_split]
    exact integral_add hW1_int hW2_int
  let S1 : Set (Fin n → E) := {samples | t / 2 ≤ |(∑ i, W1 (samples i)) / (n : ℝ) - m1|}
  let S2 : Set (Fin n → E) := {samples | t / 2 ≤ |(∑ i, W2 (samples i)) / (n : ℝ) - m2|}
  have hsubset : {samples : Fin n → E | t ≤ |(∑ i, W (samples i)) / (n : ℝ) - m|} ⊆ S1 ∪ S2 := by
    intro samples hsamples
    simp only [Set.mem_ofPred_eq, Set.mem_union, S1, S2] at hsamples ⊢
    have hdiff : (∑ i, W (samples i)) / (n : ℝ) - m =
        ((∑ i, W1 (samples i)) / (n : ℝ) - m1) +
          ((∑ i, W2 (samples i)) / (n : ℝ) - m2) := by
      have hsum : (∑ i : Fin n, W (samples i)) =
          (∑ i : Fin n, W1 (samples i)) + (∑ i : Fin n, W2 (samples i)) := by
        simp_rw [hW_split, Finset.sum_add_distrib]
      rw [hsum, hm_split]
      ring
    rw [hdiff] at hsamples
    by_contra hnot
    push Not at hnot
    have htri := abs_add_le ((∑ i, W1 (samples i)) / (n : ℝ) - m1)
      ((∑ i, W2 (samples i)) / (n : ℝ) - m2)
    linarith
  have hunion : μ.real {samples | t ≤ |(∑ i, W (samples i)) / (n : ℝ) - m|} ≤
      μ.real S1 + μ.real S2 :=
    (measureReal_mono hsubset).trans (measureReal_union_le S1 S2)
  have hS1 := bounded_tail_bound ν n hn W1 hW1_meas hW1_nn hW1_le hR t ht
  have hS2 := tail_markov_bound ν n hn W2 hW2_meas hW2_nn hW2_int t ht
  exact hunion.trans (add_le_add hS1 hS2)

private lemma prove_main : ∀ (d n : ℕ) (P Q : Matrix (Fin d) (Fin d) ℝ),
    P.PosDef → Q.PosDef → 0 < n →
    let ν := multivariateGaussian 0 Q
    let μ := Measure.pi (fun _ : Fin n ↦ ν)
    let m := Real.sqrt P.det / Real.sqrt Q.det
    (∫ x, OMA.S_mo_244891.weight P Q x ∂ν) = m →
    ∀ (R t : ℝ), 0 < R → 0 < t →
    μ.real {samples | t ≤ |(∑ i, OMA.S_mo_244891.weight P Q (samples i)) / (n : ℝ) - m|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) +
        4 * (∫ x, max (OMA.S_mo_244891.weight P Q x - R) 0 ∂ν) / t := by
  intro d n P Q hP hQ hn ν μ m hm R t hR ht
  let W := OMA.S_mo_244891.weight P Q
  have hW_meas : Measurable W := (continuous_weight P Q).measurable
  have hW_nn : ∀ x, 0 ≤ W x := fun x => (Real.exp_pos _).le
  have hm_pos : 0 < m :=
    div_pos (Real.sqrt_pos.mpr hP.det_pos) (Real.sqrt_pos.mpr hQ.det_pos)
  have hW_int : Integrable W ν := by
    by_contra hnot
    have hzero : (∫ x, W x ∂ν) = 0 := integral_undef hnot
    rw [hm] at hzero
    linarith
  have hbound := empirical_truncation_bound ν n hn W hW_meas hW_nn hW_int R t hR ht
  simpa only [W, μ, m, hm] using hbound

end OMA.P_mo_244891

/-- Proves the truncated concentration inequality for sample averages of Gaussian likelihood
ratios `weight P Q` via Chebyshev's inequality with Popoviciu's variance bound `R² / 4`
on `min (weight P Q) R` and Markov's inequality on the upper tail `max (weight P Q - R) 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_244891.main :=
  OMA.P_mo_244891.prove_main
