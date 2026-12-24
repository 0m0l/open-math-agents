import OMAStatements.S_mo_266396

open OMA.S_mo_266396 MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace OMA.P_mo_266396

lemma sign_int (f : ℝ → ℝ) : (∫ t, f t ∂signLaw) = (f (-1) + f 1) / 2 := by
  rw [signLaw, integral_bernoulliMeasure]
  simp
  ring

lemma sign_ae : ∀ᵐ t ∂signLaw, t = -1 ∨ t = 1 := by
  rw [signLaw, bernoulliMeasure_def, ae_add_measure_iff]
  constructor <;> apply Measure.ae_smul_measure <;> simp [ae_dirac_eq]

lemma sign_sub : HasSubgaussianMGF id 1 signLaw := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := signLaw) (X := id) (a := -1) (b := 1) (by fun_prop)
    (sign_ae.mono fun t h => by rcases h with h|h <;> simp [h]) (by rw [sign_int]; norm_num)
  convert h using 1
  norm_num

lemma sign_var : Var[id; signLaw] = 1 := by
  rw [variance_eq_integral (by fun_prop), sign_int id, sign_int]
  norm_num

lemma eval_law (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (i : Fin 3) :
    HasLaw (fun x : Sample => x i) ρ (cube ρ) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval (fun _ : Fin 3 => ρ) i).map_eq⟩

lemma coord_ind (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : Fin 3 → ℝ) :
    iIndepFun (fun i (x : Sample) => a i * x i) (cube ρ) :=
  iIndepFun_pi (fun _ => by fun_prop)

lemma lin_mom (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (a : Fin 3 → ℝ)
    (hm : MemLp id 2 ρ) (he : (∫ t, t ∂ρ) = 0) (hv : Var[id; ρ] = 1) :
    (∫ x : Sample, ∑ i, a i * x i ∂cube ρ) = 0 ∧
    Var[fun x : Sample => ∑ i, a i * x i; cube ρ] = ∑ i, (a i)^2 := by
  constructor
  · rw [integral_finsetSum]
    · simp_rw [integral_const_mul, (eval_law ρ _).integral_eq, he, mul_zero, Finset.sum_const_zero]
    · intro i hi
      exact ((hm.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => ρ) i)).const_mul (a i)).integrable (by norm_num)
  · have h := variance_sum_pi (μ := fun _ : Fin 3 => ρ) (X := fun i t => a i * id t)
      (fun i => hm.const_mul (a i))
    have hf : (∑ i, fun x : Sample => a i * x i) = fun x => ∑ i, a i * x i := by
      funext x
      rw [Finset.sum_apply]
    simp only [id_eq] at h
    rw [hf] at h
    rw [cube,h]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      Var[fun t : ℝ => a i * t; ρ] = (a i)^2 * Var[id;ρ] := variance_const_mul (a i) id ρ
      _ = _ := by rw [hv,mul_one]

lemma sig_lin (a : Fin 3 → ℝ) :
    (∫ x : Sample, ∑ i, a i * x i ∂cube signLaw) = 0 ∧
    Var[fun x : Sample => ∑ i, a i * x i; cube signLaw] = ∑ i, (a i)^2 ∧
    HasSubgaussianMGF (fun x : Sample => ∑ i, a i * x i) (∑ i, NNReal.mk ((a i)^2) (sq_nonneg _)) (cube signLaw) := by
  obtain ⟨h₁,h₂⟩ := lin_mom signLaw a (sign_sub.memLp 2) (by rw [sign_int]; norm_num) sign_var
  refine ⟨h₁,h₂,?_⟩
  apply HasSubgaussianMGF.sum_of_iIndepFun (coord_ind signLaw a) (s := Finset.univ)
  intro i hi
  have h := (HasSubgaussianMGF.id_map_iff (eval_law signLaw i).aemeasurable).mp
    (by rw [(eval_law signLaw i).map_eq]; exact sign_sub)
  have hh := h.const_mul (a i)
  change HasSubgaussianMGF (fun x : Sample => a i * x i) (NNReal.mk ((a i)^2) (sq_nonneg _) * 1) (cube signLaw) at hh
  rwa [mul_one] at hh

lemma gau_lin (a : Fin 3 → ℝ) :
    HasLaw (fun x : Sample => ∑ i, a i * x i) (gaussianReal 0 (∑ i, NNReal.mk ((a i)^2) (sq_nonneg _))) (cube (gaussianReal 0 1)) := by
  obtain ⟨h₁,h₂⟩ := lin_mom (gaussianReal 0 1) a (memLp_id_gaussianReal 2)
    (by simp [integral_id_gaussianReal]) (by simp [variance_id_gaussianReal])
  have hg := (coord_ind (gaussianReal 0 1) a).hasGaussianLaw_fun_sum
    (fun i => (gaussianReal_const_mul (eval_law (gaussianReal 0 1) i) (a i)).hasGaussianLaw)
  refine ⟨hg.aemeasurable, ?_⟩
  rw [hg.map_eq_gaussianReal, h₁, h₂]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (a i))]
  norm_cast

lemma proj_cube (flip : Bool) (w : Array₂) :
    ∃ a : Fin 3 → ℝ, ∀ x, project w (process flip x) = ∑ i, a i * x i := by
  let A := w 0 0 - w 0 1 - w 1 0 + w 1 1
  let B := w 0 0 + w 0 1 - w 1 0 - w 1 1
  cases flip
  · refine ⟨![5*A,3*B,4*B], fun x => ?_⟩
    simp [project, process, matrix, Fin.sum_univ_succ, A, B] <;> ring
  · refine ⟨![5*B,3*A,4*A], fun x => ?_⟩
    simp [project, process, matrix, Fin.sum_univ_succ, A, B] <;> ring

lemma minmax_matrix (a b : ℝ) : minmax (matrix a b) = |a| - |b| := by
  simp [minmax, matrix]
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

lemma sign_abs (i : Fin 3) : ∀ᵐ x : Sample ∂cube signLaw, x i = -1 ∨ x i = 1 := by
  apply ae_of_ae_map (p := fun t : ℝ => t = -1 ∨ t = 1) (eval_law signLaw i).aemeasurable
  rw [(eval_law signLaw i).map_eq]
  exact sign_ae

lemma sig_abs1 : (∫ x : Sample, |5*x 0| ∂cube signLaw) = 5 := by
  calc
    _ = ∫ _ : Sample, (5:ℝ) ∂cube signLaw := by
      apply integral_congr_ae
      filter_upwards [sign_abs 0] with x hx
      rcases hx with h|h <;> norm_num [h]
    _ = 5 := by simp

lemma sig_abs2 : (∫ x : Sample, |3*x 1+4*x 2| ∂cube signLaw) = 4 := by
  calc
    _ = ∫ x : Sample, 4 + 3*(x 1*x 2) ∂cube signLaw := by
      apply integral_congr_ae
      filter_upwards [sign_abs 1, sign_abs 2] with x hx hy
      rcases hx with h|h <;> rcases hy with k|k <;> norm_num [h,k]
    _ = 4 := by
      have hi := (coord_ind signLaw (fun _ => 1)).indepFun (i := 1) (j := 2) (by decide)
      simp only [one_mul] at hi
      rw [integral_add, integral_const_mul, hi.integral_fun_mul_eq_mul_integral (eval_law signLaw 1).aemeasurable.aestronglyMeasurable (eval_law signLaw 2).aemeasurable.aestronglyMeasurable]
      simp [(eval_law signLaw 1).integral_eq, sign_int]
      · exact integrable_const _
      · apply Integrable.const_mul
        apply Integrable.bdd_mul (c := 1)
        · exact ((sign_sub.memLp 2).comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => signLaw) 2)).integrable (by norm_num)
        · exact (eval_law signLaw 1).aemeasurable.aestronglyMeasurable
        · filter_upwards [sign_abs 1] with x hx
          rcases hx with h|h <;> norm_num [h]

lemma abs_integrable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hm : MemLp id 2 ρ) (a : Fin 3 → ℝ) :
    Integrable (fun x : Sample => |∑ i, a i * x i|) (cube ρ) := by
  apply Integrable.abs
  apply integrable_finsetSum
  intro i hi
  exact ((hm.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => ρ) i)).const_mul (a i)).integrable (by norm_num)

lemma gau_abs : (∫ x : Sample, |5*x 0| ∂cube (gaussianReal 0 1)) =
    (∫ x : Sample, |3*x 1+4*x 2| ∂cube (gaussianReal 0 1)) := by
  have h := (gau_lin ![5,0,0]).integral_comp (f := abs) (by fun_prop)
  have k := (gau_lin ![0,3,4]).integral_comp (f := abs) (by fun_prop)
  simp [Function.comp_def, Fin.sum_univ_succ] at h k
  simp only [abs_mul, show |(5:ℝ)| = 5 by norm_num]
  rw [h,k]
  congr 2
  apply NNReal.eq
  norm_num [Fin.sum_univ_succ]

lemma evt (l u : ℝ) : rowEvent (thresholds l u) = Set.Icc l u := by
  ext t
  simp [rowEvent, thresholds, intervalProcess, matrix, Fin.forall_fin_two, Fin.exists_fin_two]
  constructor <;> intro h
  · rcases h with ⟨h|h,k|k⟩ <;> constructor <;> linarith
  · exact ⟨Or.inl (by linarith [h.1]), Or.inl (by linarith [h.2])⟩

lemma tail (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ l u : ℝ, l < 1 ∧ 1 < u ∧
      C * (gaussianReal 0 1).real (rowEvent (thresholds (c*l) (c*u))) <
      signLaw.real (rowEvent (thresholds l u)) := by
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) (by norm_num)
  have h := tendsto_measure_cthickening_of_isClosed (μ := gaussianReal 0 1) (s := {c})
    ⟨1, zero_lt_one, measure_ne_top _ _⟩ isClosed_singleton
  rw [measure_singleton] at h
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, (gaussianReal 0 1).real (Metric.cthickening r {c}) < 1/(2*C) :=
    (ht.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by positivity))
  obtain ⟨r, hr⟩ := (he.and (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).exists
  let d := min (r/c) 1
  have hd : 0 < d := lt_min (div_pos hr.2 hc) zero_lt_one
  have hdc : c*d ≤ r := by
    dsimp [d]
    calc
      _ ≤ c*(r/c) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc.le
      _ = r := by field_simp
  refine ⟨1-d,1+d,by linarith,by linarith,?_⟩
  rw [evt, evt, signLaw, bernoulliMeasure_real_apply_of_notMem_of_mem]
  · have hm : (gaussianReal 0 1).real (Set.Icc (c*(1-d)) (c*(1+d))) ≤
        (gaussianReal 0 1).real (Metric.cthickening r {c}) := by
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      rw [Metric.cthickening_singleton _ hr.2.le]
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> nlinarith [hx.1,hx.2]
    have := mul_lt_mul_of_pos_left (hm.trans_lt hr.1) hC
    change _ < 1 - (1/2 : ℝ)
    calc
      _ < C*(1/(2*C)) := this
      _ = 1 - (1/2 : ℝ) := by field_simp <;> ring
  · exact measurableSet_Icc
  · have : d ≤ 1 := min_le_right _ _
    intro hx
    have hh := hx.1
    linarith
  · exact ⟨by linarith, by linarith⟩

end OMA.P_mo_266396

open OMA.P_mo_266396

theorem OMA.solution : type_of% @OMA.S_mo_266396.main := by
  intro flip
  refine ⟨?_,?_,?_,?_,tail⟩
  · intro w
    obtain ⟨a,ha⟩ := proj_cube flip w
    simp_rw [ha]
    obtain ⟨he,hv,hs⟩ := sig_lin a
    have hv' : (∑ i : Fin 3, (a i)^2).toNNReal = ∑ i, NNReal.mk ((a i)^2) (sq_nonneg _) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (a i))]
      norm_cast
    rw [hv,hv']
    exact ⟨he,hs,gau_lin a⟩
  · cases flip <;> simp only [process, Bool.false_eq_true, ↓reduceIte, minmax_matrix] <;>
      rw [integral_sub, sig_abs1, sig_abs2] <;> try norm_num <;>
      first | simpa [Fin.sum_univ_succ] using abs_integrable signLaw (sign_sub.memLp 2) ![5,0,0] |
        simpa [Fin.sum_univ_succ] using abs_integrable signLaw (sign_sub.memLp 2) ![0,3,4]
  · cases flip <;> simp only [process, Bool.false_eq_true, ↓reduceIte, minmax_matrix] <;>
      rw [integral_sub, gau_abs, sub_self] <;>
      first | simpa [Fin.sum_univ_succ] using abs_integrable (gaussianReal 0 1) (memLp_id_gaussianReal 2) ![5,0,0] |
        simpa [Fin.sum_univ_succ] using abs_integrable (gaussianReal 0 1) (memLp_id_gaussianReal 2) ![0,3,4]
  · intro w
    let a := 3*w 0 0 + w 0 1 - 3*w 1 0 - w 1 1
    have h : (fun t => project w (intervalProcess t)) = fun t => a*t := by
      funext t
      simp [project, intervalProcess, matrix, Fin.sum_univ_succ, a] <;> ring
    change _ ∧ _ ∧ _
    simp_rw [show ∀ t, project w (intervalProcess t) = a*t from congrFun h]
    rw [variance_const_mul, show Var[fun t : ℝ => t; signLaw] = 1 from sign_var, mul_one]
    have he : (∫ t, a*t ∂signLaw) = 0 := by rw [sign_int]; ring
    have hv : (a^2).toNNReal = NNReal.mk (a^2) (sq_nonneg _) := by exact NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
    rw [hv]
    refine ⟨he,?_,?_⟩
    · have hh := sign_sub.const_mul a
      change HasSubgaussianMGF (fun t : ℝ => a*t) (NNReal.mk (a^2) (sq_nonneg _) * 1) signLaw at hh
      rwa [mul_one] at hh
    · simpa only [mul_one, mul_zero, id_eq] using gaussianReal_const_mul (show HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) from ⟨by fun_prop,by simp⟩) a
