import OMAStatements.S_mo_266396

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace OMA.S_mo_266396

private noncomputable def weighted (a : Sample) (x : Sample) : ℝ :=
  ∑ i, a i * x i

private noncomputable def proxy (a : Sample) : ℝ≥0 :=
  ∑ i : Fin 3, NNReal.mk ((a i) ^ 2) (sq_nonneg _)

private theorem coe_proxy (a : Sample) : (proxy a : ℝ) = ∑ i, (a i) ^ 2 := by
  rw [proxy, NNReal.coe_sum]
  rfl

private noncomputable def coefficients (flip : Bool) (w : Array₂) : Sample :=
  let a := w 0 0 - w 0 1 - w 1 0 + w 1 1
  let b := w 0 0 + w 0 1 - w 1 0 - w 1 1
  if flip then ![5 * b, 3 * a, 4 * a] else ![5 * a, 3 * b, 4 * b]

private theorem project_process (flip : Bool) (w : Array₂) :
    (fun x => project w (process flip x)) = weighted (coefficients flip w) := by
  funext x
  cases flip <;> simp [project, process, matrix, weighted, coefficients, Fin.sum_univ_succ] <;>
    ring

private theorem minmax_matrix (a b : ℝ) : minmax (matrix a b) = |a| - |b| := by
  simp only [minmax, matrix, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

private theorem coordinate (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (i : Fin 3) :
    MeasurePreserving (fun x : Sample => x i) (cube ρ) ρ :=
  measurePreserving_eval (fun _ : Fin 3 => ρ) i

private theorem independent (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : Sample) :
    iIndepFun (fun i (x : Sample) => a i * x i) (cube ρ) :=
  iIndepFun_pi (X := fun i (t : ℝ) => a i * t) (by intro i; fun_prop)

private theorem sign_expect (f : ℝ → ℝ) :
    (∫ t, f t ∂signLaw) = (f (-1) + f 1) / 2 := by
  rw [signLaw, integral_bernoulliMeasure]
  change (1 / 2 : ℝ) * f (-1) + (1 - 1 / 2) * f 1 = _
  ring

private theorem sign_values : ∀ᵐ t ∂signLaw, t = -1 ∨ t = 1 := by
  rw [ae_iff]
  apply bernoulliMeasure_apply_of_notMem_of_notMem
  · exact ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton 1)).compl
  · simp
  · simp

private theorem sign_mgf : HasSubgaussianMGF id 1 signLaw := by
  have hb : ∀ᵐ t ∂signLaw, id t ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [sign_values] with t ht
    rcases ht with rfl | rfl <;> norm_num
  have hz : (∫ t, id t ∂signLaw) = 0 := by rw [sign_expect]; norm_num
  convert hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero measurable_id.aemeasurable hb hz using 1
  norm_num [← NNReal.coe_inj]

private theorem scaled_sign_mgf (a : ℝ) :
    HasSubgaussianMGF (fun t : ℝ => a * t) (NNReal.mk (a ^ 2) (sq_nonneg _)) signLaw := by
  convert sign_mgf.const_mul a using 1
  · rfl
  · exact (mul_one (NNReal.mk (a ^ 2) (sq_nonneg _))).symm

private theorem variance_sign : Var[id; signLaw] = 1 := by
  rw [variance_of_integral_eq_zero measurable_id.aemeasurable (by rw [sign_expect]; norm_num),
    sign_expect]
  norm_num

private theorem weighted_sign_mgf (a : Sample) :
    HasSubgaussianMGF (weighted a) (proxy a) (cube signLaw) := by
  classical
  apply HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) (independent signLaw a)
  intro i _
  have hm : Measurable (fun t : ℝ => a i * t) := by fun_prop
  exact (scaled_sign_mgf (a i)).congr_identDistrib
    ⟨hm.aemeasurable, (hm.comp (coordinate signLaw i).measurable).aemeasurable,
    by
      calc
        _ = Measure.map (fun t : ℝ => a i * t)
            (Measure.map (fun x : Sample => x i) (cube signLaw)) :=
          congrArg _ (coordinate signLaw i).map_eq.symm
        _ = _ := Measure.map_map hm (coordinate signLaw i).measurable⟩

private theorem weighted_sign_mean (a : Sample) : (∫ x, weighted a x ∂cube signLaw) = 0 := by
  have h (i : Fin 3) :
      (∫ x : Sample, a i * x i ∂cube signLaw) = 0 := by
    have hm : Measurable (fun t : ℝ => a i * t) := by fun_prop
    calc
      _ = ∫ t, a i * t ∂Measure.map (fun x : Sample => x i) (cube signLaw) :=
        (integral_map (coordinate signLaw i).measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [(coordinate signLaw i).map_eq, sign_expect]; ring
  change (∫ x : Sample, ∑ i, a i * x i ∂cube signLaw) = 0
  rw [integral_finsetSum]
  · simp [h]
  · intro i _
    exact (coordinate signLaw i).integrable_comp_of_integrable
      (integrable_bernoulliMeasure _ _ _ _)

private theorem weighted_sign_variance (a : Sample) :
    Var[weighted a; cube signLaw] = (proxy a : ℝ) := by
  have h := variance_sum_pi (μ := fun _ : Fin 3 => signLaw)
    (X := fun i (t : ℝ) => a i * t) (fun i => (sign_mgf.memLp 2).const_mul (a i))
  have hfun : weighted a = ∑ i, (fun x : Sample => a i * x i) := by
    funext x
    simp [weighted, Finset.sum_apply]
  rw [hfun, cube, h, coe_proxy]
  apply Finset.sum_congr rfl
  intro i _
  change Var[(fun t : ℝ => a i * id t); signLaw] = _
  rw [variance_const_mul, variance_sign, mul_one]

private theorem add_gaussian {f g : Sample → ℝ} {v w : ℝ≥0}
    (hind : IndepFun f g (cube (gaussianReal 0 1)))
    (hf : HasLaw f (gaussianReal 0 v) (cube (gaussianReal 0 1)))
    (hg : HasLaw g (gaussianReal 0 w) (cube (gaussianReal 0 1))) :
    HasLaw (f + g) (gaussianReal 0 (v + w)) (cube (gaussianReal 0 1)) :=
  ⟨hf.aemeasurable.add hg.aemeasurable,
    by simpa using gaussianReal_add_gaussianReal_of_indepFun hind hf.map_eq hg.map_eq⟩

private theorem weighted_gaussian (a : Sample) :
    HasLaw (weighted a) (gaussianReal 0 (proxy a)) (cube (gaussianReal 0 1)) := by
  let f (i : Fin 3) (x : Sample) := a i * x i
  have hf (i : Fin 3) :
      HasLaw (f i) (gaussianReal 0 (NNReal.mk ((a i) ^ 2) (sq_nonneg _)))
        (cube (gaussianReal 0 1)) := by
    have hi : HasLaw (fun x : Sample => x i) (gaussianReal 0 1) (cube (gaussianReal 0 1)) :=
      ⟨(coordinate (gaussianReal 0 1) i).measurable.aemeasurable,
        (coordinate (gaussianReal 0 1) i).map_eq⟩
    simpa only [f, mul_zero, mul_one] using gaussianReal_const_mul hi (a i)
  have hi : iIndepFun f (cube (gaussianReal 0 1)) := independent _ a
  have h12 := add_gaussian (hi.indepFun (i := 1) (j := 2) (by decide)) (hf 1) (hf 2)
  have h0 := add_gaussian
    (hi.indepFun_add_right (by intro i; dsimp [f]; fun_prop) 0 1 2 (by decide) (by decide))
    (hf 0) h12
  convert h0 using 1
  · ext x
    simp [weighted, f, Fin.sum_univ_succ, Pi.add_def]
  · congr 1
    rw [proxy, Fin.sum_univ_three]
    ac_rfl

private theorem evaluate_gaussian (flip : Bool) :
    (∫ x, minmax (process flip x) ∂cube (gaussianReal 0 1)) = 0 := by
  have ha : HasLaw (fun x : Sample => 5 * x 0) (gaussianReal 0 25) (cube (gaussianReal 0 1)) := by
    convert weighted_gaussian (![5, 0, 0] : Sample) using 1
    · ext x
      norm_num [weighted, Fin.sum_univ_succ]
    · congr 1
      apply NNReal.eq
      norm_num [coe_proxy, Fin.sum_univ_succ]
  have hb : HasLaw (fun x : Sample => 3 * x 1 + 4 * x 2) (gaussianReal 0 25)
      (cube (gaussianReal 0 1)) := by
    convert weighted_gaussian (![0, 3, 4] : Sample) using 1
    · ext x
      norm_num [weighted, Fin.sum_univ_succ]
    · congr 1
      apply NNReal.eq
      norm_num [coe_proxy, Fin.sum_univ_succ]
  have habs : Integrable (fun t : ℝ => |t|) (gaussianReal 0 25) :=
    ((memLp_id_gaussianReal 1).integrable (by norm_num)).abs
  have hma : Measurable (fun x : Sample => 5 * x 0) :=
    measurable_const.mul (measurable_pi_apply _)
  have hmb : Measurable (fun x : Sample => 3 * x 1 + 4 * x 2) :=
    (measurable_const.mul (measurable_pi_apply _)).add
      (measurable_const.mul (measurable_pi_apply _))
  have hpa : MeasurePreserving _ _ _ := ⟨hma, ha.map_eq⟩
  have hpb : MeasurePreserving _ _ _ := ⟨hmb, hb.map_eq⟩
  have hia := hpa.integrable_comp_of_integrable habs
  have hib := hpb.integrable_comp_of_integrable habs
  have hsame : (∫ x : Sample, |5 * x 0| ∂cube (gaussianReal 0 1)) =
      ∫ x : Sample, |3 * x 1 + 4 * x 2| ∂cube (gaussianReal 0 1) :=
    calc
      _ = ∫ t : ℝ, |t| ∂gaussianReal 0 25 := by
        rw [← ha.map_eq, integral_map hma.aemeasurable continuous_abs.aestronglyMeasurable]
      _ = _ := by
        rw [← hb.map_eq, integral_map hmb.aemeasurable continuous_abs.aestronglyMeasurable]
  cases flip <;>
    simp only [process, Bool.false_eq_true, ↓reduceIte, minmax_matrix] <;>
    rw [integral_sub (by first | exact hia | exact hib) (by first | exact hib | exact hia), hsame,
      sub_self]

private theorem evaluate_sign (flip : Bool) :
    (∫ x, minmax (process flip x) ∂cube signLaw) = if flip then -1 else 1 := by
  have hs (i : Fin 3) : ∀ᵐ x ∂cube signLaw, x i = -1 ∨ x i = 1 :=
    (coordinate signLaw i).quasiMeasurePreserving.ae sign_values
  have he :
      (fun x => minmax (process flip x)) =ᵐ[cube signLaw]
        (fun x => (if flip then -1 else 1) * (1 - 3 * (x 1 * x 2))) := by
    filter_upwards [hs 0, hs 1, hs 2] with x h0 h1 h2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      cases flip <;> norm_num [process, minmax_matrix, h0, h1, h2]
  have hi : IndepFun (fun x : Sample => x 1) (fun x : Sample => x 2) (cube signLaw) := by
    simpa using (independent signLaw (fun _ => 1)).indepFun (i := 1) (j := 2) (by decide)
  have hmean : (∫ x : Sample, x 1 ∂cube signLaw) = 0 := by
    calc
      _ = ∫ t, id t ∂Measure.map (fun x : Sample => x 1) (cube signLaw) :=
        (integral_map (coordinate signLaw 1).measurable.aemeasurable aestronglyMeasurable_id).symm
      _ = 0 := by rw [(coordinate signLaw 1).map_eq, sign_expect]; norm_num
  have hmul : (∫ x : Sample, x 1 * x 2 ∂cube signLaw) = 0 := by
    change (∫ x : Sample, ((fun y : Sample => y 1) * (fun y : Sample => y 2)) x ∂cube signLaw) = 0
    rw [hi.integral_mul_eq_mul_integral (coordinate signLaw 1).measurable.aestronglyMeasurable
      (coordinate signLaw 2).measurable.aestronglyMeasurable, hmean]
    norm_num
  have hint : Integrable (fun x : Sample => x 1 * x 2) (cube signLaw) :=
    hi.integrable_mul
      ((coordinate signLaw 1).integrable_comp_of_integrable (integrable_bernoulliMeasure _ _ _ id))
      ((coordinate signLaw 2).integrable_comp_of_integrable (integrable_bernoulliMeasure _ _ _ id))
  rw [integral_congr_ae he, integral_const_mul, integral_sub (integrable_const _) (hint.const_mul _),
    integral_const_mul, hmul]
  simp

private theorem rowEvent_eq (l u : ℝ) : rowEvent (thresholds l u) = Set.Icc l u := by
  ext t
  simp only [rowEvent, Set.mem_ofPred_eq, Set.mem_Icc, Fin.forall_fin_two, Fin.exists_fin_two,
    intervalProcess, thresholds, matrix, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h₁ | h₁, h₂ | h₂⟩ <;> constructor <;> linarith
  · rintro ⟨hl, hu⟩
    exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩

private theorem interval_project (w : Array₂) :
    let p := fun t => project w (intervalProcess t)
    (∫ t, p t ∂signLaw) = 0 ∧
    HasSubgaussianMGF p (Var[p; signLaw]).toNNReal signLaw ∧
    HasLaw p (gaussianReal 0 (Var[p; signLaw]).toNNReal) (gaussianReal 0 1) := by
  let a := project w (intervalProcess 1)
  have he : (fun t => project w (intervalProcess t)) = fun t => a * t := by
    funext t
    simp [a, project, intervalProcess, matrix, Fin.sum_univ_succ]
    ring
  have hv : Var[(fun t : ℝ => a * t); signLaw] = a ^ 2 := by
    change Var[(fun t : ℝ => a * id t); signLaw] = _
    rw [variance_const_mul, variance_sign, mul_one]
  have hnn : (a ^ 2).toNNReal = NNReal.mk (a ^ 2) (sq_nonneg _) := by
    apply NNReal.eq
    exact Real.coe_toNNReal _ (sq_nonneg _)
  dsimp only
  rw [he, hv, hnn]
  refine ⟨by rw [sign_expect]; ring, scaled_sign_mgf a, ?_⟩
  have hid : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  simpa only [id_eq, mul_zero, mul_one] using gaussianReal_const_mul hid a

private theorem interval_probability (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ l u : ℝ, l < 1 ∧ 1 < u ∧
      C * (gaussianReal 0 1).real (rowEvent (thresholds (c * l) (c * u))) <
        signLaw.real (rowEvent (thresholds l u)) := by
  let γ := gaussianReal 0 1
  let r : ℝ := 1 / (2 * C)
  have hr : 0 < r := by dsimp [r]; positivity
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : γ ({c} : Set ℝ) < ENNReal.ofReal r := by
    rw [measure_singleton]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨U, hs, hU, hsmall⟩ := ({c} : Set ℝ).exists_isOpen_lt_of_lt _ hnull
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c (hs (Set.mem_singleton c))
  let δ := min (ε / (2 * c)) (1 / 2)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 1 / 2 := min_le_right _ _
  have hrad : c * δ ≤ ε / 2 := calc
    _ ≤ c * (ε / (2 * c)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
    _ = _ := by field_simp
  refine ⟨1 - δ, 1 + δ, by linarith, by linarith, ?_⟩
  rw [rowEvent_eq, rowEvent_eq]
  have hsubset : Set.Icc (c * (1 - δ)) (c * (1 + δ)) ⊆ U := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hlt : γ (Set.Icc (c * (1 - δ)) (c * (1 + δ))) < ENNReal.ofReal r :=
    (measure_mono hsubset).trans_lt hsmall
  have hreal : γ.real (Set.Icc (c * (1 - δ)) (c * (1 + δ))) < r := by
    rw [Measure.real, ← ENNReal.toReal_ofReal hr.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hlt
  have hsreal : signLaw.real (Set.Icc (1 - δ) (1 + δ)) = 1 / 2 := by
    unfold signLaw
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ measurableSet_Icc
      (by intro h; have := h.1; linarith) ⟨by linarith, by linarith⟩]
    norm_num
  have hprod := mul_lt_mul_of_pos_left hreal hC
  have hCr : C * r = 1 / 2 := by dsimp [r]; field_simp
  rwa [hCr, ← hsreal] at hprod

end OMA.S_mo_266396

open OMA.S_mo_266396

theorem OMA.solution : type_of% @OMA.S_mo_266396.main := by
  intro flip
  refine ⟨?_, evaluate_sign flip, evaluate_gaussian flip, interval_project, interval_probability⟩
  intro w
  dsimp only
  rw [project_process, weighted_sign_variance, Real.toNNReal_coe]
  exact ⟨weighted_sign_mean _, weighted_sign_mgf _, weighted_gaussian _⟩
