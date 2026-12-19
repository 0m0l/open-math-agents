import OMAStatements.S_mo_444091

/-!
The determinant converts the product to scalar multipliers. For Gaussian updates,
the quadratic weights `(1 - h i)⁻¹` make the second moment invariant at scale `1`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology Matrix.Norms.Elementwise

namespace OMA.P_mo_444091

open OMA.S_mo_444091

private theorem det_update {d : ℕ} (s : ℝ) (x : Fin d → ℝ) :
    (1 - s • Matrix.vecMulVec x x).det = multiplier s x := by
  have he : -(s • Matrix.vecMulVec x x) =
      Matrix.replicateCol Unit (fun i => -s * x i) * Matrix.replicateRow Unit x := by
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec]
    ring
  rw [sub_eq_add_neg, he, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [multiplier, dotProduct, sub_eq_add_neg]
  congr 1
  rw [← neg_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem log_det {d : ℕ} {Ω : Type*} (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ) (ω : Ω)
    (hnz : ∀ i, multiplier s (Z i ω) ≠ 0) : ∀ n,
    (product s Z n ω).det ≠ 0 ∧ Real.log |(product s Z n ω).det| =
      ∑ i ∈ Finset.range n, Real.log |multiplier s (Z i ω)| := by
  intro n
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product, Matrix.det_mul, det_update]
    refine ⟨mul_ne_zero (hnz n) ih.1, ?_⟩
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr (hnz n)) (abs_ne_zero.mpr ih.1),
      ih.2, Finset.sum_range_succ, add_comm]

private theorem necessary {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin d → ℝ)) (s : ℝ)
    (Z : ℕ → Ω → Fin d → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z μ)
    (hl : ∀ n, μ.map (Z n) = ν)
    (ht : TendstoInMeasure μ (product s Z) atTop (fun _ => 0)) :
    (∀ u : Fin d → ℝ, (∀ᵐ x ∂ν, dotProduct x u = 0) → u = 0) ∧
    (Integrable (fun x => Real.log |multiplier s x|) ν →
      (∀ᵐ x ∂ν, multiplier s x ≠ 0) → (∫ x, Real.log |multiplier s x| ∂ν) ≤ 0) := by
  obtain ⟨sub, hsub, hlim⟩ := ht.exists_seq_tendsto_ae
  constructor
  · intro u hu
    have hae : ∀ᵐ ω ∂μ, ∀ n, dotProduct (Z n ω) u = 0 := by
      rw [ae_all_iff]
      intro n
      have hf : Measurable fun x => dotProduct x u := by fun_prop
      apply (ae_map_iff (hm n).aemeasurable (hf (measurableSet_singleton 0))).mp
      rwa [hl n]
    obtain ⟨ω, hω, hfix⟩ := (hlim.and hae).exists
    have hu' : ∀ n, (product s Z n ω).mulVec u = u := by
      intro n
      induction n with
      | zero => simp [product]
      | succ n ih =>
        simp [product, ← Matrix.mulVec_mulVec, ih, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hfix n]
    have hc : Continuous fun A : Matrix (Fin d) (Fin d) ℝ => A.mulVec u := by fun_prop
    have hh := (hc.tendsto 0).comp hω
    simp only [Function.comp_def, hu', Matrix.zero_mulVec] at hh
    exact tendsto_nhds_unique tendsto_const_nhds hh
  · intro hint hnz
    cases d with
    | zero => simp [multiplier]
    | succ d =>
      let X : ℕ → Ω → ℝ := fun n ω => Real.log |multiplier s (Z n ω)|
      have hg : Measurable fun x : Fin (d + 1) → ℝ => Real.log |multiplier s x| := by
        unfold multiplier
        fun_prop
      have hmX : ∀ i, Measurable (X i) := fun i => hg.comp (hm i)
      have hiX : iIndepFun X μ := hi.comp _ (fun _ => hg)
      have hit : ∀ i, IdentDistrib (X i) (X 0) μ μ := by
        intro i
        refine ⟨(hmX i).aemeasurable, (hmX 0).aemeasurable, ?_⟩
        change μ.map ((fun x => Real.log |multiplier s x|) ∘ Z i) =
          μ.map ((fun x => Real.log |multiplier s x|) ∘ Z 0)
        rw [← Measure.map_map hg (hm i), ← Measure.map_map hg (hm 0), hl i, hl 0]
      have hintX : Integrable (X 0) μ := by
        rw [← hl 0] at hint
        exact hint.comp_measurable (hm 0)
      have hEX : (∫ ω, X 0 ω ∂μ) = ∫ x, Real.log |multiplier s x| ∂ν := by
        rw [← hl 0, integral_map (hm 0).aemeasurable hg.aestronglyMeasurable]
      have hS := strong_law_ae_real X hintX (fun _ _ hij => hiX.indepFun hij) hit
      have hne : ∀ᵐ ω ∂μ, ∀ i, multiplier s (Z i ω) ≠ 0 := by
        rw [ae_all_iff]
        intro i
        have hf : Measurable (multiplier (d := d + 1) s) := by
          unfold multiplier
          fun_prop
        have hs : MeasurableSet {x : Fin (d + 1) → ℝ | multiplier s x ≠ 0} :=
          hf (measurableSet_singleton 0).compl
        apply (ae_map_iff (hm i).aemeasurable hs).mp
        rwa [hl i]
      by_contra! hpos
      obtain ⟨ω, hω, hSω, hneω⟩ := (hlim.and (hS.and hne)).exists
      have hpos' : ∀ᶠ n in atTop, 0 < (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) :=
        hSω.eventually (lt_mem_nhds (hEX.symm ▸ hpos))
      have hposSub := hsub.tendsto_atTop.eventually hpos'
      have hc : Continuous fun A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ => A.det := by fun_prop
      have hdet := (hc.tendsto 0).comp hω
      rw [Matrix.det_zero] at hdet
      have hsmall : ∀ᶠ n in atTop, |(product s Z (sub n) ω).det| < 1 := by
        simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hdet) 1 zero_lt_one
      obtain ⟨n, hn, hn'⟩ := (hposSub.and hsmall).exists
      have hlog := (log_det s Z ω hneω (sub n)).2
      change 0 < (∑ i ∈ Finset.range (sub n), Real.log |multiplier s (Z i ω)|) / (sub n : ℝ) at hn
      rw [← hlog] at hn
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
        (Real.log_nonpos (abs_nonneg _) hn'.le) (Nat.cast_nonneg _))) hn

private theorem gaussian_second (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

private theorem gaussian_fourth (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have hm := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  simp only [Pi.pow_apply] at hm
  rw [← hm, mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  let a : ℝ := v
  let E : ℝ → ℝ := fun t => Real.exp (a * t ^ 2 / 2)
  change iteratedDeriv 4 E 0 = 3 * a ^ 2
  have hE (t : ℝ) : HasDerivAt E (a * t * E t) t := by
    have H := ((((hasDerivAt_id t).pow 2).const_mul a).div_const 2).exp
    change HasDerivAt E _ t at H
    convert H using 1
    dsimp [id]
    ring
  have d1 : deriv E = fun t => a * t * E t := funext fun t => (hE t).deriv
  have d2 : deriv (fun t => a * t * E t) = fun t => (a + a^2*t^2) * E t := by
    ext t
    have H := ((hasDerivAt_id t).const_mul a).mul (hE t)
    change HasDerivAt (fun t => a * t * E t) _ t at H
    rw [H.deriv]
    dsimp [id]
    ring
  have d3 : deriv (fun t => (a + a^2*t^2) * E t) =
      fun t => (3*a^2*t + a^3*t^3) * E t := by
    ext t
    have H := ((((hasDerivAt_id t).pow 2).const_mul (a^2)).const_add a).mul (hE t)
    change HasDerivAt (fun t => (a + a^2*t^2) * E t) _ t at H
    rw [H.deriv]
    simp only [Pi.pow_apply, id_eq]
    norm_num
    ring
  have d4 : deriv (fun t => (3*a^2*t + a^3*t^3) * E t) =
      fun t => (3*a^2 + 6*a^3*t^2 + a^4*t^4) * E t := by
    ext t
    have H := (((hasDerivAt_id t).const_mul (3*a^2)).add
      (((hasDerivAt_id t).pow 3).const_mul (a^3))).mul (hE t)
    change HasDerivAt (fun t => (3*a^2*t + a^3*t^3) * E t) _ t at H
    rw [H.deriv]
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    norm_num
    ring
  change iteratedDeriv (1+1+1+1) E 0 = 3 * a^2
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2, d3, d4]
  simp [E]

private noncomputable def gauss {d : ℕ} (h : Fin d → ℝ≥0) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i => gaussianReal 0 (h i))

private instance gauss_prob {d : ℕ} (h : Fin d → ℝ≥0) : IsProbabilityMeasure (gauss h) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => gaussianReal 0 (h i))))

private theorem coord_mp {d : ℕ} (h : Fin d → ℝ≥0) (i : Fin d) :
    MeasurePreserving (fun x : Fin d → ℝ => x i) (gauss h) (gaussianReal 0 (h i)) :=
  measurePreserving_eval _ i

private theorem coord_lp {d : ℕ} (h : Fin d → ℝ≥0) (i : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x => x i) p (gauss h) :=
  (memLp_id_gaussianReal' p hp).comp_measurePreserving (coord_mp h i)

private theorem coord_pow_integrable {d : ℕ} (h : Fin d → ℝ≥0) (i : Fin d) (k : ℕ) :
    Integrable (fun x => x i ^ k) (gauss h) := by
  have hnorm := (coord_lp h i (p := k) (ENNReal.natCast_ne_top k)).integrable_norm_pow'
  apply hnorm.mono ((measurable_pi_apply i).pow_const k).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [Real.norm_eq_abs]

private theorem coord_integral {d : ℕ} (h : Fin d → ℝ≥0) (i : Fin d) (f : ℝ → ℝ)
    (hf : Measurable f) :
    (∫ x, f (x i) ∂gauss h) = ∫ y, f y ∂gaussianReal 0 (h i) := by
  rw [← (coord_mp h i).map_eq, integral_map (coord_mp h i).measurable.aemeasurable
    hf.aestronglyMeasurable]

private theorem gauss_coord_indep {d : ℕ} (h : Fin d → ℝ≥0) (u : Fin d → ℝ) :
    iIndepFun (fun j (x : Fin d → ℝ) => x j * u j) (gauss h) :=
  iIndepFun_pi (X := fun j y => y * u j) (fun _ => by fun_prop)

/-- Split the dot product into the selected Gaussian coordinate and its independent remainder. -/
private theorem coord_mul_dot_moments {d : ℕ} (h : Fin d → ℝ≥0) (u : Fin d → ℝ) (i : Fin d) :
    (∫ x, x i * dotProduct x u ∂gauss h) = (h i : ℝ) * u i ∧
    (∫ x, (x i * dotProduct x u)^2 ∂gauss h) =
      (h i : ℝ) * (∑ j, (h j : ℝ) * (u j)^2) + 2 * (h i : ℝ)^2 * (u i)^2 := by
  let S := (Finset.univ : Finset (Fin d)).erase i
  let Y : Fin d → (Fin d → ℝ) → ℝ := fun j x => x j * u j
  let R : (Fin d → ℝ) → ℝ := fun x => ∑ j ∈ S, Y j x
  have hYlp (j : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (Y j) p (gauss h) :=
    (coord_lp h j hp).mul_const (u j)
  have hY (j : Fin d) : Measurable (Y j) := by unfold Y; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  have hRlp : MemLp R 2 (gauss h) := memLp_finsetSum S fun j _ => hYlp j (by simp)
  have hYmean (j : Fin d) : ∫ x, Y j x ∂gauss h = 0 := by
    unfold Y
    rw [integral_mul_const, coord_integral h j (fun y => y) measurable_id', integral_id_gaussianReal,
      zero_mul]
  have hRmean : ∫ x, R x ∂gauss h = 0 := by
    unfold R
    rw [integral_finsetSum _ (fun j _ => (hYlp j (p := 1) (by simp)).integrable le_rfl)]
    simp [hYmean]
  have hi2 : (∫ x, x i ^ 2 ∂gauss h) = h i := by
    rw [coord_integral h i (fun t => t^2) (by fun_prop), gaussian_second]
  have hi4 : (∫ x, x i ^ 4 ∂gauss h) = 3 * (h i : ℝ)^2 := by
    rw [coord_integral h i (fun t => t^4) (by fun_prop), gaussian_fourth]
  have hR2 : ∫ x, (R x)^2 ∂gauss h = ∑ j ∈ S, (h j : ℝ) * (u j)^2 := by
    have hv := IndepFun.variance_sum (μ := gauss h) (s := S)
      (fun j _ => hYlp j (by simp)) (fun j _ k _ hjk => (gauss_coord_indep h u).indepFun hjk)
    rw [show (∑ j ∈ S, Y j) = R from funext (fun x => by simp [R])] at hv
    rw [variance_eq_integral hR.aemeasurable, hRmean] at hv
    simp only [sub_zero] at hv
    rw [hv]
    apply Finset.sum_congr rfl
    intro j _
    rw [variance_eq_integral (hY j).aemeasurable, hYmean, show
      (fun x => (Y j x - 0)^2) = (fun x => (x j)^2 * (u j)^2) by ext x; simp [Y, mul_pow]]
    rw [integral_mul_const, coord_integral h j (fun t => t^2) (by fun_prop), gaussian_second]
  have hind : IndepFun (fun x : Fin d → ℝ => x i) R (gauss h) := by
    let v : Fin d → ℝ := fun j => if j = i then 1 else u j
    have hv := (gauss_coord_indep h v).indepFun_finsetSum_of_notMem
      (fun j => by fun_prop) (s := S) (i := i) (by simp [S])
    have heq : (∑ j ∈ S, (fun x : Fin d → ℝ => x j * v j)) = R := by
      ext x
      simp only [Finset.sum_apply, R, Y]
      apply Finset.sum_congr rfl
      intro j hj
      simp [v, (Finset.mem_erase.mp hj).1]
    rw [heq] at hv
    simpa [v] using hv.symm
  have hip (k l : ℕ) : IndepFun (fun x => x i ^ k) (fun x => R x ^ l) (gauss h) :=
    hind.comp (show Measurable (fun t : ℝ => t^k) by fun_prop)
      (show Measurable (fun t : ℝ => t^l) by fun_prop)
  have hcross (k : ℕ) : (∫ x, x i ^ k * R x ∂gauss h) = 0 := by
    have H := (hip k 1).integral_mul_eq_mul_integral
      ((measurable_pi_apply i).pow_const k).aestronglyMeasurable (hR.pow_const 1).aestronglyMeasurable
    simpa only [Pi.mul_apply, pow_one, hRmean, mul_zero] using H
  have hdot (x : Fin d → ℝ) : dotProduct x u = R x + x i * u i :=
    (Finset.sum_erase_add _ (fun j => x j * u j) (Finset.mem_univ i)).symm
  have hRint : Integrable R (gauss h) := hRlp.integrable (by norm_num)
  have hcrossInt (k : ℕ) : Integrable (fun x => x i ^ k * R x) (gauss h) := by
    have H := (hip k 1).integrable_mul (coord_pow_integrable h i k)
      (by simpa only [pow_one] using hRint)
    change Integrable (fun x => x i ^ k * R x ^ 1) (gauss h) at H
    simpa only [pow_one] using H
  have h22 : Integrable (fun x => x i^2 * R x^2) (gauss h) :=
    (hip 2 2).integrable_mul (coord_pow_integrable h i 2) hRlp.integrable_sq
  constructor
  · simp_rw [hdot, show ∀ (x : Fin d → ℝ), x i * (R x + x i * u i) =
        x i ^ 1 * R x + x i^2 * u i by intro x; ring]
    rw [integral_add (hcrossInt 1) ((coord_pow_integrable h i 2).mul_const _),
      hcross, integral_mul_const, hi2, zero_add]
  · simp_rw [hdot, show ∀ (x : Fin d → ℝ), (x i * (R x + x i * u i))^2 =
        x i^2 * R x^2 + x i^3 * R x * (2 * u i) + x i^4 * (u i)^2 by intro x; ring]
    have h23 : Integrable (fun x => x i^2 * R x^2 + x i^3 * R x * (2 * u i)) (gauss h) :=
      h22.add ((hcrossInt 3).mul_const _)
    rw [integral_add h23 ((coord_pow_integrable h i 4).mul_const ((u i)^2)),
      integral_add h22 ((hcrossInt 3).mul_const (2 * u i)), integral_mul_const, hcross, zero_mul, add_zero,
      integral_mul_const, hi4]
    have H := (hip 2 2).integral_mul_eq_mul_integral
      ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable (hR.pow_const 2).aestronglyMeasurable
    rw [show (∫ x, x i^2 * R x^2 ∂gauss h) =
      (∫ x, x i^2 ∂gauss h) * (∫ x, R x^2 ∂gauss h) from H, hi2, hR2]
    rw [← Finset.sum_erase_add Finset.univ (fun j => (h j : ℝ) * (u j)^2) (Finset.mem_univ i)]
    change (h i : ℝ) * (∑ j ∈ S, (h j : ℝ) * (u j)^2) + 3 * (h i : ℝ)^2 * (u i)^2 = _
    ring

private def advance {d : ℕ} (s : ℝ) (x u : Fin d → ℝ) : Fin d → ℝ :=
  fun i => u i - s * (x i * dotProduct x u)

private theorem advance_eq {d : ℕ} (s : ℝ) (x u : Fin d → ℝ) :
    advance s x u = (1 - s • Matrix.vecMulVec x x).mulVec u := by
  ext i
  simp only [advance, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]

private theorem continuous_advance {d : ℕ} (s : ℝ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => advance s p.1 p.2) := by
  unfold advance
  fun_prop

private def quadratic {d : ℕ} (w u : Fin d → ℝ) : ℝ := ∑ i, w i * (u i)^2

private theorem continuous_quadratic {d : ℕ} (w : Fin d → ℝ) : Continuous (quadratic w) := by
  unfold quadratic
  fun_prop

private theorem quadratic_nonneg {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : Fin d → ℝ) : 0 ≤ quadratic w u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

private theorem mul_dot_lp {d : ℕ} (h : Fin d → ℝ≥0) (u : Fin d → ℝ) (i : Fin d) :
    MemLp (fun x => x i * dotProduct x u) 2 (gauss h) := by
  have hd : MemLp (fun x => dotProduct x u) 4 (gauss h) := by
    unfold dotProduct
    exact memLp_finsetSum _ fun j _ => (coord_lp h j (by simp)).mul_const (u j)
  have hh : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num⟩
  exact hd.mul (coord_lp h i (p := 4) (by simp))

private theorem quadratic_integrable {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ) (s : ℝ)
    (u : Fin d → ℝ) : Integrable (fun x => quadratic w (advance s x u)) (gauss h) := by
  apply integrable_finsetSum
  intro i _
  have hf : MemLp (fun x => advance s x u i) 2 (gauss h) :=
    (memLp_const (u i)).sub ((mul_dot_lp h u i).const_mul s)
  exact hf.integrable_sq.const_mul (w i)

private theorem advance_coord_second {d : ℕ} (h : Fin d → ℝ≥0) (s : ℝ) (u : Fin d → ℝ)
    (i : Fin d) : (∫ x, (advance s x u i)^2 ∂gauss h) =
      (1 - 2*s*(h i : ℝ) + 2*s^2*(h i : ℝ)^2) * (u i)^2 +
        (h i : ℝ) * (s^2 * ∑ j, (h j : ℝ) * (u j)^2) := by
  let f : (Fin d → ℝ) → ℝ := fun x => x i * dotProduct x u
  have hf := mul_dot_lp h u i
  have hlin : Integrable (fun x => (2 * s * u i) * f x) (gauss h) :=
    (hf.integrable (by norm_num)).const_mul _
  have hquad : Integrable (fun x => s^2 * (f x)^2) (gauss h) := hf.integrable_sq.const_mul _
  have hconst : Integrable (fun _ : Fin d → ℝ => (u i)^2) (gauss h) := integrable_const _
  have he (x : Fin d → ℝ) : (advance s x u i)^2 = (u i)^2 - (2*s*u i) * f x + s^2 * (f x)^2 := by
    unfold advance f
    ring
  simp_rw [he]
  have hsub : Integrable (fun x => (u i)^2 - (2*s*u i) * f x) (gauss h) := hconst.sub hlin
  rw [integral_add hsub hquad, integral_sub hconst hlin, integral_const_mul, integral_const_mul]
  obtain ⟨hM1, hM2⟩ := coord_mul_dot_moments h u i
  change (∫ x, f x ∂gauss h) = _ at hM1
  change (∫ x, f x ^ 2 ∂gauss h) = _ at hM2
  rw [hM1, hM2]
  simp
  ring

private theorem advance_second {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (hw : ∀ i, w i * (1 - (h i : ℝ)) = 1) (hsum : (∑ i, w i * (h i : ℝ)) = 2)
    (s : ℝ) (u : Fin d → ℝ) :
    (∫ x, quadratic w (advance s x u) ∂gauss h) =
      quadratic w u + 2*s*(s-1) * quadratic (fun i => (h i : ℝ) * w i) u := by
  let H : ℝ := ∑ j, (h j : ℝ) * (u j)^2
  have hInt (i : Fin d) : Integrable (fun x => w i * (advance s x u i)^2) (gauss h) := by
    have hf : MemLp (fun x => advance s x u i) 2 (gauss h) :=
      (memLp_const (u i)).sub ((mul_dot_lp h u i).const_mul s)
    exact hf.integrable_sq.const_mul (w i)
  unfold quadratic
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp_rw [integral_const_mul, advance_coord_second]
  change (∑ i, w i * ((1 - 2*s*(h i : ℝ) + 2*s^2*(h i : ℝ)^2) * (u i)^2 +
      (h i : ℝ) * (s^2 * H))) = _
  simp_rw [mul_add, ← mul_assoc (w _) ((h _ : ℝ)) (s^2 * H)]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
  have hH : 2 * (s^2 * H) = ∑ i, 2 * (s^2 * ((h i : ℝ) * (u i)^2)) := by
    simp only [H, Finset.mul_sum]
  rw [hH, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (-2*s^2*(h i : ℝ)*(u i)^2) * hw i

private noncomputable def weightMap {d : ℕ} (w : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := fun u => WithLp.toLp 2 (fun i => Real.sqrt (w i) * u i)
  map_add' u v := by
    rw [← WithLp.toLp_add]
    congr 1
    ext i
    simp [mul_add]
  map_smul' c u := by
    rw [RingHom.id_apply, ← WithLp.toLp_smul]
    congr 1
    ext i
    simp [mul_left_comm]

private noncomputable def magnitude {d : ℕ} (w u : Fin d → ℝ) : ℝ := ‖weightMap w u‖

private theorem continuous_magnitude {d : ℕ} (w : Fin d → ℝ) : Continuous (magnitude w) := by
  change Continuous fun u : Fin d → ℝ => ‖WithLp.toLp 2 (fun i => Real.sqrt (w i) * u i)‖
  exact continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => continuous_const.mul (continuous_apply i)))

private theorem magnitude_nonneg {d : ℕ} (w u : Fin d → ℝ) : 0 ≤ magnitude w u :=
  norm_nonneg _

private theorem magnitude_zero {d : ℕ} (w : Fin d → ℝ) : magnitude w 0 = 0 := by
  simp [magnitude]

private theorem magnitude_sq {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : Fin d → ℝ) : (magnitude w u)^2 = quadratic w u := by
  rw [magnitude, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change (Real.sqrt (w i) * u i)^2 = w i * (u i)^2
  rw [mul_pow, Real.sq_sqrt (hw i)]

private theorem norm_le_magnitude {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 1 ≤ w i)
    (u : Fin d → ℝ) : ‖u‖ ≤ magnitude w u := by
  apply (pi_norm_le_iff_of_nonneg (magnitude_nonneg w u)).2
  intro i
  apply (sq_le_sq₀ (norm_nonneg _) (magnitude_nonneg w u)).mp
  rw [Real.norm_eq_abs, sq_abs, magnitude_sq (fun i => by linarith [hw i])]
  calc
    (u i)^2 = 1 * (u i)^2 := (one_mul _).symm
    _ ≤ w i * (u i)^2 := mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
    _ ≤ quadratic w u := Finset.single_le_sum (fun j _ => mul_nonneg (by linarith [hw j]) (sq_nonneg _))
      (Finset.mem_univ _)

private theorem magnitude_pos {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 1 ≤ w i)
    {u : Fin d → ℝ} (hu : u ≠ 0) : 0 < magnitude w u :=
  lt_of_lt_of_le (norm_pos_iff.mpr hu) (norm_le_magnitude hw u)

private theorem magnitude_smul {d : ℕ} (w u : Fin d → ℝ) (c : ℝ) :
    magnitude w (c • u) = |c| * magnitude w u := by
  rw [magnitude, map_smul, norm_smul, Real.norm_eq_abs]
  rfl

private theorem magnitude_advance_lp {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : ℝ) (u : Fin d → ℝ) : MemLp (fun x => magnitude w (advance s x u)) 2 (gauss h) := by
  have hc : Continuous (fun x => magnitude w (advance s x u)) :=
    (continuous_magnitude w).comp ((continuous_advance s).comp
      (continuous_id.prodMk continuous_const))
  refine (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).2 ?_
  simpa only [magnitude_sq hw] using quadratic_integrable h w s u

private theorem magnitude_advance_integrable {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (s : ℝ) (u : Fin d → ℝ) :
    Integrable (fun x => magnitude w (advance s x u)) (gauss h) :=
  (magnitude_advance_lp h w hw s u).integrable (by norm_num)

private noncomputable def meanMagnitude {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (s : ℝ) (u : Fin d → ℝ) : ℝ := ∫ x, magnitude w (advance s x u) ∂gauss h

private theorem meanMagnitude_nonneg {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (s : ℝ) (u : Fin d → ℝ) : 0 ≤ meanMagnitude h w s u :=
  integral_nonneg fun _ => magnitude_nonneg _ _

private theorem meanMagnitude_smul {d : ℕ} (h : Fin d → ℝ≥0) (w u : Fin d → ℝ)
    (s c : ℝ) : meanMagnitude h w s (c • u) = |c| * meanMagnitude h w s u := by
  unfold meanMagnitude
  simp_rw [advance_eq, Matrix.mulVec_smul, magnitude_smul]
  rw [integral_const_mul]

private theorem magnitude_drops {d : ℕ} {w u : Fin d → ℝ} (hw : ∀ i, 1 ≤ w i)
    (hu : u ≠ 0) : ∃ x, magnitude w (advance 1 x u) < magnitude w u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let x : Fin d → ℝ := Pi.single i 1
  refine ⟨x, (sq_lt_sq₀ (magnitude_nonneg w _) (magnitude_nonneg w _)).mp ?_⟩
  have hw' : ∀ i, 0 ≤ w i := fun i => by linarith [hw i]
  simp only [magnitude_sq hw']
  have hd : dotProduct x u = u i := by simp [x, single_dotProduct]
  have he (j : Fin d) : advance 1 x u j = if j = i then 0 else u j := by
    by_cases hj : j = i
    · subst j
      simp [advance, hd, x]
    · simp [advance, hd, x, hj]
  unfold quadratic
  rw [← Finset.sum_erase_add Finset.univ (fun j => w j * (advance 1 x u j)^2) (Finset.mem_univ i),
    ← Finset.sum_erase_add Finset.univ (fun j => w j * (u j)^2) (Finset.mem_univ i)]
  have hs : (∑ j ∈ Finset.univ.erase i, w j * (advance 1 x u j)^2) =
      ∑ j ∈ Finset.univ.erase i, w j * (u j)^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [he, if_neg (Finset.mem_erase.mp hj).1]
  rw [hs, he, if_pos rfl]
  have hp : 0 < w i * (u i)^2 := mul_pos (by linarith [hw i]) (sq_pos_of_ne_zero hi)
  linarith

/-- A rank-one projection lowers the norm on a nonempty open set of updates. -/
private theorem strict_meanMagnitude {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (hh : ∀ i, 0 < h i) (hw : ∀ i, 1 ≤ w i)
    (hb : ∀ u, (∫ x, quadratic w (advance 1 x u) ∂gauss h) = quadratic w u)
    (u : Fin d → ℝ) (hu : u ≠ 0) : meanMagnitude h w 1 u < magnitude w u := by
  have : ∀ i, (gaussianReal 0 (h i)).IsOpenPosMeasure := fun i =>
    (gaussianReal_absolutelyContinuous' 0 (hh i).ne').isOpenPosMeasure
  have : (gauss h).IsOpenPosMeasure := inferInstanceAs
    ((Measure.pi (fun i => gaussianReal 0 (h i))).IsOpenPosMeasure)
  let f : (Fin d → ℝ) → ℝ := fun x => magnitude w (advance 1 x u)
  let b := magnitude w u
  have hbp : 0 < b := magnitude_pos hw hu
  have hw' : ∀ i, 0 ≤ w i := fun i => by linarith [hw i]
  have hlp : MemLp f 2 (gauss h) := magnitude_advance_lp h w hw' 1 u
  have hf : Integrable f (gauss h) := hlp.integrable (by norm_num)
  have hf2 : (∫ x, (f x)^2 ∂gauss h) = b^2 := by
    simpa only [f, b, magnitude_sq hw'] using hb u
  have hg : Continuous fun x => (f x - b)^2 := by
    have hc : Continuous f := (continuous_magnitude w).comp ((continuous_advance 1).comp
      (continuous_id.prodMk continuous_const))
    fun_prop
  have hgInt : Integrable (fun x => (f x - b)^2) (gauss h) :=
    (hlp.sub (memLp_const b)).integrable_sq
  have hgPos : 0 < ∫ x, (f x - b)^2 ∂gauss h := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hgInt).2
    have ho : IsOpen (Function.support (fun x => (f x - b)^2)) := isOpen_ne.preimage hg
    obtain ⟨x, hx⟩ := magnitude_drops hw hu
    exact ho.measure_pos (gauss h) ⟨x, pow_ne_zero 2 (sub_ne_zero.mpr hx.ne)⟩
  have hcalc : (∫ x, (f x - b)^2 ∂gauss h) =
      b^2 - (2*b)*(∫ x, f x ∂gauss h) + b^2 := calc
    _ = ∫ x, f x^2 - (2*b)*f x + b^2 ∂gauss h := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring
    _ = _ := by
      have hlin := hf.const_mul (2*b)
      have hs : Integrable (fun x => f x^2 - (2*b)*f x) (gauss h) := hlp.integrable_sq.sub hlin
      rw [integral_add hs (integrable_const (b^2)), integral_sub hlp.integrable_sq hlin,
        integral_const_mul, hf2]
      simp
  rw [hcalc] at hgPos
  change (∫ x, f x ∂gauss h) < b
  by_contra! hle
  have h := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2*b by positivity)
  linarith

private theorem meanMagnitude_le_at_one {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (hh : ∀ i, 0 < h i) (hw : ∀ i, 1 ≤ w i)
    (hb : ∀ u, (∫ x, quadratic w (advance 1 x u) ∂gauss h) = quadratic w u)
    (u : Fin d → ℝ) : meanMagnitude h w 1 u ≤ magnitude w u := by
  by_cases hu : u = 0
  · subst u
    simp [meanMagnitude, advance_eq, magnitude_zero]
  · exact (strict_meanMagnitude h w hh hw hb u hu).le

private theorem continuous_meanMagnitude_one {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ u, meanMagnitude h w 1 u ≤ magnitude w u) :
    Continuous (meanMagnitude h w 1) := by
  have hi := magnitude_advance_integrable h w hw 1
  have hdiff (u v : Fin d → ℝ) :
      |meanMagnitude h w 1 u - meanMagnitude h w 1 v| ≤ magnitude w (u-v) := calc
    _ = |∫ x, magnitude w (advance 1 x u) - magnitude w (advance 1 x v) ∂gauss h| := by
      rw [integral_sub (hi u) (hi v)]
      rfl
    _ ≤ ∫ x, |magnitude w (advance 1 x u) - magnitude w (advance 1 x v)| ∂gauss h :=
      abs_integral_le_integral_abs
    _ ≤ meanMagnitude h w 1 (u-v) := by
      apply integral_mono ((hi u).sub (hi v)).abs (hi (u-v))
      intro x
      simp only [magnitude, advance_eq, Matrix.mulVec_sub, map_sub]
      exact abs_norm_sub_norm_le _ _
    _ ≤ _ := hb _
  refine continuous_iff_continuousAt.2 fun u => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => by simpa [Real.norm_eq_abs] using hdiff v u) ?_
  have hc : Continuous (fun v => magnitude w (v-u)) :=
    (continuous_magnitude w).comp (continuous_id.sub (continuous_const (y := u)))
  simpa only [sub_self, magnitude_zero] using hc.tendsto u

/-- Compactness of the weighted unit sphere makes the strict contraction uniform. -/
private theorem uniform_meanMagnitude {d : ℕ} (h : Fin d → ℝ≥0) (w : Fin d → ℝ)
    (i : Fin d) (hh : ∀ i, 0 < h i) (hw : ∀ i, 1 ≤ w i)
    (hb : ∀ u, (∫ x, quadratic w (advance 1 x u) ∂gauss h) = quadratic w u) :
    ∃ (δ q : ℝ), 0 < δ ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ s : ℝ, 1 < s → s < 1+δ → ∀ u, meanMagnitude h w s u ≤ q * magnitude w u := by
  let S : Set (Fin d → ℝ) := {u | magnitude w u = 1}
  have hw' : ∀ i, 0 ≤ w i := fun i => by linarith [hw i]
  have hc : IsClosed S := isClosed_eq (continuous_magnitude w) continuous_const
  have hs : IsCompact S := (isCompact_closedBall (0 : Fin d → ℝ) 1).of_isClosed_subset hc (by
    intro u hu
    change magnitude w u = 1 at hu
    rw [Metric.mem_closedBall, dist_zero_right, ← hu]
    exact norm_le_magnitude hw u)
  have hn (u : Fin d → ℝ) (hu : u ≠ 0) : (magnitude w u)⁻¹ • u ∈ S := by
    have hp := magnitude_pos hw hu
    change magnitude w ((magnitude w u)⁻¹ • u) = 1
    rw [magnitude_smul, abs_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  have hne : S.Nonempty := ⟨_, hn (Pi.single i 1) (by
    intro H
    have hnot := congrFun H i
    simp at hnot)⟩
  have hm := continuous_meanMagnitude_one h w hw' (meanMagnitude_le_at_one h w hh hw hb)
  obtain ⟨u0, hu0, hmax⟩ := hs.exists_isMaxOn hne hm.continuousOn
  change magnitude w u0 = 1 at hu0
  have hu0' : u0 ≠ 0 := by
    intro H
    simp [H, magnitude_zero] at hu0
  let ρ := meanMagnitude h w 1 u0
  have hρ0 : 0 ≤ ρ := meanMagnitude_nonneg h w 1 u0
  have hρ1 : ρ < 1 := hu0 ▸ strict_meanMagnitude h w hh hw hb u0 hu0'
  have hbound (u : Fin d → ℝ) : meanMagnitude h w 1 u ≤ ρ * magnitude w u := by
    by_cases hu : u = 0
    · subst u
      simp [meanMagnitude, advance_eq, magnitude_zero]
    · have hp := magnitude_pos hw hu
      have hle := hmax (hn u hu)
      change meanMagnitude h w 1 ((magnitude w u)⁻¹ • u) ≤ ρ at hle
      rw [meanMagnitude_smul, abs_of_nonneg (inv_nonneg.mpr hp.le), ← div_eq_inv_mul] at hle
      exact (div_le_iff₀ hp).mp hle
  refine ⟨(1-ρ)/4, (1+ρ)/2, by linarith, by linarith, by linarith, ?_⟩
  intro s hs₁ hs₂ u
  have hs0 : 0 ≤ s := by linarith
  have hsc : 0 ≤ s-1 := by linarith
  have hstep (x : Fin d → ℝ) : advance s x u = s • advance 1 x u + (1-s) • u := by
    ext j
    simp [advance]
    ring
  have htri (x : Fin d → ℝ) : magnitude w (advance s x u) ≤
      s * magnitude w (advance 1 x u) + (s-1) * magnitude w u := by
    rw [hstep, magnitude, map_add]
    calc
      _ ≤ ‖weightMap w (s • advance 1 x u)‖ + ‖weightMap w ((1-s) • u)‖ := norm_add_le _ _
      _ = _ := by
        change magnitude w (s • advance 1 x u) + magnitude w ((1-s) • u) = _
        rw [magnitude_smul, magnitude_smul, abs_of_nonneg hs0, abs_of_nonpos (by linarith : 1-s ≤ 0)]
        ring
  calc
    meanMagnitude h w s u ≤ ∫ x, s * magnitude w (advance 1 x u) + (s-1) * magnitude w u ∂gauss h :=
      integral_mono (magnitude_advance_integrable h w hw' s u)
        (((magnitude_advance_integrable h w hw' 1 u).const_mul s).add (integrable_const _)) htri
    _ = s * meanMagnitude h w 1 u + (s-1) * magnitude w u := by
      rw [integral_add ((magnitude_advance_integrable h w hw' 1 u).const_mul s) (integrable_const _),
        integral_const_mul]
      simp [meanMagnitude]
    _ ≤ (s*ρ + (s-1)) * magnitude w u := by
      rw [add_mul, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (hbound u) hs0) le_rfl
    _ ≤ ((1+ρ)/2) * magnitude w u := by
      apply mul_le_mul_of_nonneg_right _ (magnitude_nonneg w u)
      have H := mul_le_mul_of_nonneg_left (show ρ+1 ≤ 2 by linarith) hsc
      linarith

private theorem measurable_product {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ) (hm : ∀ n, Measurable (Z n)) :
    ∀ n, Measurable (fun (ω : Ω) (i j : Fin d) => product s Z n ω i j) := by
  intro n
  induction n with
  | zero =>
    simp only [product]
    exact measurable_const
  | succ n ih =>
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    simp only [product, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.measurable_fun_sum _ fun k _ => ?_
    have hZ (i : Fin d) : Measurable fun ω => Z n ω i := (measurable_pi_apply i).comp (hm n)
    have hP : Measurable fun ω => product s Z n ω k j :=
      (measurable_pi_apply j).comp ((measurable_pi_apply k).comp ih)
    exact (measurable_const.sub (measurable_const.mul ((hZ i).mul (hZ k)))).mul hP

private noncomputable def motion {d : ℕ} {Ω : Type*} (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ)
    (u : Fin d → ℝ) (n : ℕ) (ω : Ω) : Fin d → ℝ := (product s Z n ω).mulVec u

private theorem motion_zero {d : ℕ} {Ω : Type*} (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ)
    (u : Fin d → ℝ) (ω : Ω) : motion s Z u 0 ω = u := by
  simp [motion, product]

private theorem motion_succ {d : ℕ} {Ω : Type*} (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ)
    (u : Fin d → ℝ) (n : ℕ) (ω : Ω) :
    motion s Z u (n+1) ω = advance s (Z n ω) (motion s Z u n ω) := by
  rw [advance_eq, motion, motion, product, Matrix.mulVec_mulVec]

private theorem measurable_motion {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ) (hm : ∀ n, Measurable (Z n))
    (u : Fin d → ℝ) (n : ℕ) : Measurable (motion s Z u n) := by
  have hc : Continuous (fun A : Fin d → Fin d → ℝ => (show Matrix _ _ _ from A).mulVec u) := by
    change Continuous (fun A : Fin d → Fin d → ℝ => fun i => ∑ j, A i j * u j)
    fun_prop
  exact hc.measurable.comp (measurable_product s Z hm n)

/-- The state before update `n` depends on the coordinates indexed by `range n`. -/
private theorem motion_indep {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : ℝ) (Z : ℕ → Ω → Fin d → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z μ)
    (u : Fin d → ℝ) (n : ℕ) : IndepFun (motion s Z u n) (Z n) μ := by
  let S := Finset.range n
  let T : Finset ℕ := {n}
  have hd : Disjoint S T := by simp [S, T]
  have hp := iIndepFun.indepFun_finset S T hd hi hm
  let J : ℕ → (S → Fin d → ℝ) → Fin d → ℝ := fun j y => if hj : j ∈ S then y ⟨j, hj⟩ else 0
  have hJ (j : ℕ) : Measurable (J j) := by
    by_cases hj : j ∈ S
    · simpa only [J, dif_pos hj] using (measurable_pi_apply (⟨j, hj⟩ : S) :
        Measurable fun y : S → Fin d → ℝ => y ⟨j, hj⟩)
    · simpa only [J, dif_neg hj] using (measurable_const : Measurable fun _ : S → Fin d → ℝ => (0 : Fin d → ℝ))
  have hF := measurable_motion s J hJ u n
  have hEq (ω : Ω) : motion s J u n (fun j : S => Z j ω) = motion s Z u n ω := by
    have H (k : ℕ) (hk : k ≤ n) :
        motion s J u k (fun j : S => Z j ω) = motion s Z u k ω := by
      induction k with
      | zero => simp only [motion_zero]
      | succ k ih =>
        have hmem : k ∈ S := Finset.mem_range.mpr hk
        simp only [motion_succ, ih (Nat.le_of_succ_le hk), J, dif_pos hmem]
    exact H n le_rfl
  have he : motion s J u n ∘ (fun ω (j : S) => Z j ω) = motion s Z u n := funext hEq
  rw [← he]
  exact hp.comp hF (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : T))

private noncomputable def meanStep {d : ℕ} (h : Fin d → ℝ≥0) (s : ℝ)
    (g : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : ℝ := ∫ x, g (advance s x u) ∂gauss h

private theorem integrate_step {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Fin d → ℝ≥0) (s : ℝ)
    (V X : Ω → Fin d → ℝ) (hmV : Measurable V) (hmX : Measurable X)
    (hind : IndepFun V X μ) (hl : μ.map X = gauss h)
    (g : (Fin d → ℝ) → ℝ) (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u)
    (hSection : ∀ u, Integrable (fun x => g (advance s x u)) (gauss h))
    (b : ℝ) (hupper : ∀ u, meanStep h s g u ≤ b * g u)
    (hPrev : Integrable (g ∘ V) μ) :
    Integrable (meanStep h s g ∘ V) μ ∧
      Integrable (fun ω => g (advance s (X ω) (V ω))) μ ∧
      (∫ ω, g (advance s (X ω) (V ω)) ∂μ) = ∫ ω, meanStep h s g (V ω) ∂μ := by
  let F : ((Fin d → ℝ) × (Fin d → ℝ)) → ℝ := fun p => g (advance s p.2 p.1)
  have hF : Continuous F := hg.comp ((continuous_advance s).comp
    (continuous_snd.prodMk continuous_fst))
  have hmean : StronglyMeasurable (meanStep h s g) :=
    hF.measurable.stronglyMeasurable.integral_prod_right' (ν := gauss h)
  have hI : Integrable (meanStep h s g ∘ V) μ := by
    apply (hPrev.const_mul b).mono' (hmean.measurable.comp hmV).aestronglyMeasurable
    refine Eventually.of_forall fun ω => ?_
    have hh : 0 ≤ meanStep h s g (V ω) := integral_nonneg fun _ => hg0 _
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg hh] using hupper (V ω)
  have hIm : Integrable (meanStep h s g) (μ.map V) :=
    (integrable_map_measure hmean.aestronglyMeasurable hmV.aemeasurable).2 hI
  have hFI : Integrable F ((μ.map V).prod (gauss h)) := by
    apply (integrable_prod_iff hF.measurable.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hSection, ?_⟩
    have hnorm (p : (Fin d → ℝ) × (Fin d → ℝ)) : ‖F p‖ = F p :=
      Real.norm_of_nonneg (hg0 _)
    simp_rw [hnorm]
    exact hIm
  have hJoint : μ.map (fun ω => (V ω, X ω)) = (μ.map V).prod (gauss h) := by
    rw [hind.map_prod_eq_prod_map_map hmV.aemeasurable hmX.aemeasurable, hl]
  have hmPair := hmV.prodMk hmX
  have hFI' : Integrable F (μ.map (fun ω => (V ω, X ω))) := hJoint ▸ hFI
  refine ⟨hI, hFI'.comp_measurable hmPair, ?_⟩
  calc
    (∫ ω, g (advance s (X ω) (V ω)) ∂μ) = ∫ y, F y ∂μ.map (fun ω => (V ω, X ω)) :=
      (integral_map hmPair.aemeasurable hF.measurable.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(μ.map V).prod (gauss h) := by rw [hJoint]
    _ = ∫ y, meanStep h s g y ∂μ.map V := integral_prod F hFI
    _ = ∫ ω, meanStep h s g (V ω) ∂μ := integral_map hmV.aemeasurable hmean.aestronglyMeasurable

/-- One-step moment bounds multiply along the independent updates. -/
private theorem iterate_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Fin d → ℝ≥0) (s : ℝ)
    (Z : ℕ → Ω → Fin d → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z μ)
    (hl : ∀ n, μ.map (Z n) = gauss h) (g : (Fin d → ℝ) → ℝ) (hg : Continuous g)
    (hg0 : ∀ u, 0 ≤ g u) (hSection : ∀ u, Integrable (fun x => g (advance s x u)) (gauss h))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hLower : ∀ u, a * g u ≤ meanStep h s g u) (hUpper : ∀ u, meanStep h s g u ≤ b * g u)
    (u : Fin d → ℝ) : ∀ n,
    Integrable (g ∘ motion s Z u n) μ ∧
      a^n * g u ≤ (∫ ω, g (motion s Z u n ω) ∂μ) ∧
      (∫ ω, g (motion s Z u n ω) ∂μ) ≤ b^n * g u := by
  intro n
  induction n with
  | zero => simpa only [Function.comp_def, motion_zero, pow_zero, one_mul, integral_const,
      probReal_univ, smul_eq_mul, le_refl, and_self, and_true] using
        (integrable_const (g u) : Integrable (fun _ : Ω => g u) μ)
  | succ n ih =>
    let V := motion s Z u n
    obtain ⟨hI, hNew, hEq⟩ := integrate_step μ h s V (Z n)
      (measurable_motion s Z hm u n) (hm n) (motion_indep s Z hm hi u n) (hl n) g hg hg0
      hSection b hUpper ih.1
    simp only [Function.comp_def, motion_succ]
    refine ⟨hNew, ?_, ?_⟩
    · rw [hEq, pow_succ' a, mul_assoc]
      refine (mul_le_mul_of_nonneg_left ih.2.1 ha).trans ?_
      rw [← integral_const_mul]
      exact integral_mono (ih.1.const_mul a) hI (fun ω => hLower (V ω))
    · rw [hEq, pow_succ' b, mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2.2 hb)
      rw [← integral_const_mul]
      exact integral_mono hI (ih.1.const_mul b) (fun ω => hUpper (V ω))

private theorem ae_tendsto_of_summable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) μ)
    (h0 : ∀ n ω, 0 ≤ f n ω) (hs : Summable (fun n => ∫ ω, f n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  have hmf (n : ℕ) : Measurable fun ω => ENNReal.ofReal (f n ω) := (hm n).ennreal_ofReal
  have hfinite : (∫⁻ ω, ∑' n, ENNReal.ofReal (f n ω) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum (fun n => (hmf n).aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (Eventually.of_forall (h0 _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (h0 n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum hmf) hfinite] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal (h0 _ _)] using hh

private theorem quadratic_mono {d : ℕ} {w v : Fin d → ℝ} (h : ∀ i, w i ≤ v i)
    (u : Fin d → ℝ) : quadratic w u ≤ quadratic v u := by
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

private theorem quadratic_const_mul {d : ℕ} (a : ℝ) (w u : Fin d → ℝ) :
    quadratic (fun i => a * w i) u = a * quadratic w u := by
  simp only [quadratic, Finset.mul_sum, mul_assoc]

private theorem gaussian_behavior (d : ℕ) (h : Fin d → ℝ≥0) (hh : ∀ i, 0 < h i)
    (hlt : ∀ i, (h i : ℝ) < 1) (hsum : (∑ i, (h i : ℝ)/(1-h i)) = 2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 1 < s → s < 1+δ →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Z : ℕ → Ω → Fin d → ℝ), (∀ n, Measurable (Z n)) → iIndepFun Z μ →
        (∀ n, μ.map (Z n) = Measure.pi (fun i => gaussianReal 0 (h i))) →
        (∀ᵐ ω ∂μ, Tendsto (fun n => product s Z n ω) atTop (𝓝 0)) ∧
        ∀ u : Fin d → ℝ, u ≠ 0 → Tendsto
          (fun n => ∫ ω, ∑ i, ((product s Z n ω).mulVec u i)^2 ∂μ) atTop atTop := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at hsum
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
  let w : Fin d → ℝ := fun i => (1 - (h i : ℝ))⁻¹
  have hw (i : Fin d) : 1 ≤ w i := by
    change 1 ≤ (1 - (h i : ℝ))⁻¹
    rw [← one_div]
    exact (le_div_iff₀ (sub_pos.mpr (hlt i))).2 (by linarith [NNReal.coe_nonneg (h i)])
  have hw0 (i : Fin d) : 0 ≤ w i := by linarith [hw i]
  have hwEq (i : Fin d) : w i * (1 - (h i : ℝ)) = 1 :=
    inv_mul_cancel₀ (sub_pos.mpr (hlt i)).ne'
  have hsum' : (∑ i, w i * (h i : ℝ)) = 2 := by
    simpa only [w, div_eq_mul_inv, mul_comm] using hsum
  have hboundary (u : Fin d → ℝ) : (∫ x, quadratic w (advance 1 x u) ∂gauss h) = quadratic w u := by
    simpa using advance_second h w hwEq hsum' 1 u
  obtain ⟨δ, q, hδ, hq0, hq1, hq⟩ := uniform_meanMagnitude h w i₀ hh hw hboundary
  refine ⟨δ, hδ, ?_⟩
  intro s hs₁ hs₂ Ω _ μ _ Z hm hi hl
  have hl' : ∀ n, μ.map (Z n) = gauss h := hl
  constructor
  · have hDecay (u : Fin d → ℝ) :
        ∀ᵐ ω ∂μ, Tendsto (fun n => magnitude w (motion s Z u n ω)) atTop (𝓝 0) := by
      have H := iterate_moment μ h s Z hm hi hl' (magnitude w) (continuous_magnitude w)
        (magnitude_nonneg w) (magnitude_advance_integrable h w hw0 s) 0 q le_rfl hq0
        (fun v => by rw [zero_mul]; exact meanMagnitude_nonneg h w s v) (hq s hs₁ hs₂) u
      refine ae_tendsto_of_summable _ (fun n => (continuous_magnitude w).measurable.comp
        (measurable_motion s Z hm u n)) (fun n => (H n).1) (fun n ω => magnitude_nonneg w _) ?_
      exact (summable_geometric_of_lt_one hq0 hq1).mul_right (magnitude w u) |>.of_nonneg_of_le
        (fun n => integral_nonneg fun _ => magnitude_nonneg w _) (fun n => (H n).2.2)
    have hColumns : ∀ᵐ ω ∂μ, ∀ j : Fin d,
        Tendsto (fun n => magnitude w (motion s Z (Pi.single j 1) n ω)) atTop (𝓝 0) :=
      ae_all_iff.2 fun j => hDecay (Pi.single j 1)
    filter_upwards [hColumns] with ω hω
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine squeeze_zero_norm (fun n => ?_) (hω j)
    simpa [motion, Matrix.mulVec_single] using
      (norm_le_pi_norm (motion s Z (Pi.single j 1) n ω) i).trans (norm_le_magnitude hw _)
  · intro u hu
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d))
      (fun i => (h i : ℝ)) ⟨i₀, Finset.mem_univ _⟩
    let m : ℝ := h j
    have hmpos : 0 < m := by exact_mod_cast hh j
    have hmin (i : Fin d) : m ≤ (h i : ℝ) := hj i (Finset.mem_univ i)
    let c : ℝ := 2*s*(s-1)
    have hc : 0 < c := by dsimp [c]; positivity
    have hL (v : Fin d → ℝ) : (1+c*m) * quadratic w v ≤ meanStep h s (quadratic w) v := by
      have H : m * quadratic w v ≤ quadratic (fun i => (h i : ℝ) * w i) v := by
        rw [← quadratic_const_mul]
        exact quadratic_mono (fun i => mul_le_mul_of_nonneg_right (hmin i) (hw0 i)) v
      unfold meanStep
      rw [advance_second h w hwEq hsum', add_mul, one_mul, mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H hc.le)
    have hU (v : Fin d → ℝ) : meanStep h s (quadratic w) v ≤ (1+c) * quadratic w v := by
      have H : quadratic (fun i => (h i : ℝ) * w i) v ≤ quadratic w v :=
        quadratic_mono (fun i => mul_le_of_le_one_left (hw0 i) (hlt i).le) v
      unfold meanStep
      rw [advance_second h w hwEq hsum', add_mul, one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H hc.le)
    have h0 := quadratic_nonneg hw0
    have H := iterate_moment μ h s Z hm hi hl' (quadratic w) (continuous_quadratic w) h0
      (quadratic_integrable h w s) (1+c*m) (1+c) (by positivity) (by positivity) hL hU u
    let K : ℝ := ∑ i, w i
    have hK : 0 < K := Finset.sum_pos (fun i _ => by linarith [hw i]) ⟨i₀, Finset.mem_univ _⟩
    let g : (Fin d → ℝ) → ℝ := quadratic (fun _ => 1)
    have hg0 (v : Fin d → ℝ) : 0 ≤ g v := quadratic_nonneg (fun _ => zero_le_one) v
    have hIg (n : ℕ) : Integrable (fun ω => g (motion s Z u n ω)) μ := by
      apply (H n).1.mono' ((continuous_quadratic _).measurable.comp
        (measurable_motion s Z hm u n)).aestronglyMeasurable
      refine Eventually.of_forall fun ω => ?_
      change ‖g (motion s Z u n ω)‖ ≤ quadratic w (motion s Z u n ω)
      rw [Real.norm_of_nonneg (hg0 _)]
      exact quadratic_mono hw _
    have hE (n : ℕ) : (∫ ω, quadratic w (motion s Z u n ω) ∂μ) ≤
        K * ∫ ω, g (motion s Z u n ω) ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (H n).1 ((hIg n).const_mul K) fun ω => ?_
      change quadratic w (motion s Z u n ω) ≤ K * quadratic (fun _ => 1) (motion s Z u n ω)
      rw [← quadratic_const_mul]
      refine quadratic_mono (fun i => ?_) _
      rw [mul_one]
      exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    have huQ : 0 < quadratic w u := by rw [← magnitude_sq hw0]; exact sq_pos_of_pos (magnitude_pos hw hu)
    have hp : 1 < 1+c*m := lt_add_of_pos_right _ (mul_pos hc hmpos)
    have hgrow : Tendsto (fun n : ℕ => (1+c*m)^n * quadratic w u / K) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const huQ).atTop_div_const hK
    apply tendsto_atTop_mono _ hgrow
    intro n
    have hb := (H n).2.1.trans (hE n)
    rw [mul_comm K] at hb
    simpa only [g, quadratic, one_mul, motion] using (div_le_iff₀ hK).2 hb

end OMA.P_mo_444091

open OMA.P_mo_444091 in
theorem OMA.solution : type_of% @OMA.S_mo_444091.main := by
  constructor
  · intro d Ω _ μ _ ν s Z hm hi hl ht
    exact necessary μ ν s Z hm hi hl ht
  · exact gaussian_behavior
