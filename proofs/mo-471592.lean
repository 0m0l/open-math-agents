import OMAStatements.S_mo_471592

open OMA.S_mo_471592
open MeasureTheory Filter Polynomial
open scoped Topology

namespace OMA.P_mo_471592

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
noncomputable def H (t : ℝ) := (-2 * t^2) * bump t
lemma hSmooth : ContDiff ℝ 2 H := by
  unfold H
  exact (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => -2 * t^2)).mul bump.contDiff
lemma hSupp : HasCompactSupport H := bump.hasCompactSupport.mul_left
lemma hSupp_le : tsupport H ⊆ Metric.closedBall (0 : ℝ) 2 := by
  exact tsupport_mul_subset_right.trans (by rw [bump.tsupport_eq]; rfl)
lemma hZero : H =ᶠ[𝓝 (0 : ℝ)] fun t => -2 * t^2 := by
  filter_upwards [bump.eventuallyEq_one_of_mem_ball (by simp [bump])] with t ht
  simp [H, ht]
lemma hDeriv : deriv H 0 = 0 := by
  rw [hZero.deriv_eq, deriv_const_mul_field, deriv_pow_field]
  norm_num
lemma hDeriv2 : deriv (deriv H) 0 = -4 := by
  rw [hZero.deriv.deriv_eq]
  have he : deriv (fun t : ℝ => -2 * t^2) = fun t => -4 * t := by
    funext t
    rw [deriv_const_mul_field, deriv_pow_field]
    ring
  rw [he, deriv_const_mul_id]
noncomputable def Q (n : ℕ) (t : ℝ) := ((n : ℝ)+1)⁻¹ ^ 2 * H (((n : ℝ)+1)*t)
lemma qSmooth (n : ℕ) : ContDiff ℝ 2 (Q n) := by
  unfold Q
  exact contDiff_const.mul (hSmooth.comp (by fun_prop))
lemma qDeriv (n : ℕ) : deriv (Q n) = fun t => ((n : ℝ)+1)⁻¹ * deriv H (((n : ℝ)+1)*t) := by
  funext t
  unfold Q
  rw [deriv_const_mul_field, deriv_comp_mul_left]
  simp only [smul_eq_mul]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
lemma qDeriv2 (n : ℕ) : deriv (deriv (Q n)) = fun t => deriv (deriv H) (((n : ℝ)+1)*t) := by
  rw [qDeriv]
  funext t
  rw [deriv_const_mul_field, deriv_comp_mul_left]
  simp only [smul_eq_mul]
  have hn : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp
noncomputable def sep {d : ℕ} (p : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :=
  ∑ i, p i (x i - 1/2)
lemma sepSmooth {d : ℕ} {p : Fin d → ℝ → ℝ} (hp : ∀ i, ContDiff ℝ 2 (p i)) :
    ContDiff ℝ 2 (sep p) := by
  unfold sep
  exact ContDiff.sum fun i _ => (hp i).comp (by fun_prop)
lemma pdSep {d : ℕ} {p : Fin d → ℝ → ℝ} (hp : ∀ i, Differentiable ℝ (p i))
    (i : Fin d) (x : Fin d → ℝ) : pd (sep p) i x = deriv (p i) (x i - 1/2) := by
  classical
  have ha (j : Fin d) : HasFDerivAt (fun y : Fin d → ℝ => p j (y j - 1/2))
      (deriv (p j) (x j - 1/2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
    simpa only [Function.comp_def] using (hp j (x j - 1/2)).hasDerivAt.comp_hasFDerivAt x
      ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (1/2))
  unfold pd sep
  rw [fderiv_fun_sum (fun j _ => (ha j).differentiableAt), ContinuousLinearMap.sum_apply]
  simp_rw [(ha _).fderiv]
  simp [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
lemma hessSep {d : ℕ} {p : Fin d → ℝ → ℝ} (hp : ∀ i, ContDiff ℝ 2 (p i)) (x : Fin d → ℝ) :
    hess (sep p) x = Matrix.diagonal (fun i => deriv (deriv (p i)) (x i - 1/2)) := by
  classical
  ext i j
  have hj : pd (sep p) j = fun y => deriv (p j) (y j - 1/2) := funext (pdSep (fun i => (hp i).differentiable (by norm_num)) j)
  have hd : Differentiable ℝ (deriv (p j)) := ((hp j).deriv' : ContDiff ℝ 1 (deriv (p j))).differentiable (by norm_num)
  unfold hess
  rw [Matrix.of_apply, hj]
  unfold pd
  have ha : HasFDerivAt (fun y : Fin d → ℝ => deriv (p j) (y j - 1/2))
      (deriv (deriv (p j)) (x j - 1/2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) x := by
    simpa only [Function.comp_def] using (hd (x j - 1/2)).hasDerivAt.comp_hasFDerivAt x
      ((hasFDerivAt_apply (𝕜 := ℝ) j x).sub_const (1/2))
  rw [ha.fderiv]
  by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Pi.single_apply, hij, eq_comm]
lemma indexDiag {d : ℕ} {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} {a : Fin d → ℝ}
    (h : hess f x = Matrix.diagonal a) :
    index f x = ∑ i : Fin d, if a i < 0 then 1 else 0 := by
  classical
  unfold index
  rw [h, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ (by
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (a i))]
  simp only [Polynomial.roots_X_sub_C, Multiset.filter_bind, Multiset.card_bind, Function.comp_def]
  change (∑ i : Fin d, (Multiset.filter (fun t : ℝ => t < 0) {a i}).card) = _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : a i < 0 <;> simp [Multiset.filter_singleton, hi]
lemma sobQ {d : ℕ} (a : Fin d) :
    Tendsto (fun n => sobSq (sep (fun i => if i = a then Q n else fun _ => 0))) atTop (𝓝 0) := by
  classical
  let p (n : ℕ) (i : Fin d) := if i = a then Q n else fun _ => 0
  have hp n i : ContDiff ℝ 2 (p n i) := by
    unfold p
    split <;> first | exact qSmooth n | exact contDiff_const
  have hform n x : (sep (p n) x)^2 + ∑ i, (pd (sep (p n)) i x)^2 +
      ∑ i, ∑ j, (hess (sep (p n)) x i j)^2 =
      (Q n (x a - 1/2))^2 + (deriv (Q n) (x a - 1/2))^2 + (deriv (deriv (Q n)) (x a - 1/2))^2 := by
    simp only [pdSep (fun i => (hp n i).differentiable (by norm_num)), hessSep (hp n)]
    simp [sep, p, Matrix.diagonal_apply, ite_apply, apply_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  have hfun : ∀ n, sobSq (sep (p n)) = ∫ x in cube d,
      (Q n (x a - 1/2))^2 + (deriv (Q n) (x a - 1/2))^2 + (deriv (deriv (Q n)) (x a - 1/2))^2 := by
    intro n
    unfold sobSq
    congr 1
    funext x
    exact hform n x
  change Tendsto (fun n => sobSq (sep (p n))) atTop (𝓝 0)
  simp_rw [hfun]
  obtain ⟨C, hC⟩ := hSupp.exists_bound_of_continuous hSmooth.continuous
  obtain ⟨D, hD⟩ := hSupp.deriv.exists_bound_of_continuous (hSmooth.continuous_deriv (by norm_num))
  obtain ⟨E, hE⟩ := hSupp.deriv.deriv.exists_bound_of_continuous
    ((hSmooth.deriv' : ContDiff ℝ 1 (deriv H)).continuous_deriv (by norm_num))
  have hC0 := (norm_nonneg (H 0)).trans (hC 0)
  have hD0 := (norm_nonneg (deriv H 0)).trans (hD 0)
  have hE0 := (norm_nonneg (deriv (deriv H) 0)).trans (hE 0)
  have hcub : cube d = Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) := by ext x; simp [cube, Pi.le_def, Set.mem_Icc, forall_and]
  haveI : IsFiniteMeasure (volume.restrict (cube d)) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hcub]; exact isCompact_Icc.measure_lt_top⟩
  have hz : (∫ _ : Fin d → ℝ, (0 : ℝ) ∂volume.restrict (cube d)) = 0 := integral_zero _ _
  rw [← hz]
  apply tendsto_integral_of_dominated_convergence (fun _ => C^2 + D^2 + E^2)
  · intro n
    have h1 := (qSmooth n).continuous
    have h2 := (qSmooth n).continuous_deriv (by norm_num)
    have h3 := ((qSmooth n).deriv' : ContDiff ℝ 1 _).continuous_deriv (by norm_num)
    exact (by fun_prop : Continuous (fun x : Fin d → ℝ => (Q n (x a - 1/2))^2 +
      (deriv (Q n) (x a - 1/2))^2 + (deriv (deriv (Q n)) (x a - 1/2))^2)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_of_nonneg (by positivity), qDeriv2, qDeriv]
    unfold Q
    dsimp only
    have hi : 0 ≤ ((n : ℝ)+1)⁻¹ := by positivity
    have hl : ((n : ℝ)+1)⁻¹ ≤ 1 := by
      apply (inv_le_one₀ (by positivity)).2
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hb : ((n : ℝ)+1)⁻¹ ^ 2 ≤ 1 := by nlinarith
    specialize hC (((n : ℝ)+1)*(x a - 1/2))
    specialize hD (((n : ℝ)+1)*(x a - 1/2))
    specialize hE (((n : ℝ)+1)*(x a - 1/2))
    rw [Real.norm_eq_abs] at hC hD hE
    have h1 := mul_le_mul_of_nonneg_right hb (abs_nonneg (H (((n : ℝ)+1)*(x a - 1/2))))
    have h2 := mul_le_mul_of_nonneg_right hl (abs_nonneg (deriv H (((n : ℝ)+1)*(x a - 1/2))))
    have h1' : |((n : ℝ)+1)⁻¹ ^ 2 * H (((n : ℝ)+1)*(x a - 1/2))| ≤ C := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (by simpa using h1 : _ ≤ _).trans hC
    have h2' : |((n : ℝ)+1)⁻¹ * deriv H (((n : ℝ)+1)*(x a - 1/2))| ≤ D := by
      rw [abs_mul, abs_of_nonneg hi]
      exact (by simpa using h2 : _ ≤ _).trans hD
    have hs1 := sq_le_sq.mpr (show _ ≤ |C| by simpa only [abs_of_nonneg hC0] using h1')
    have hs2 := sq_le_sq.mpr (show _ ≤ |D| by simpa only [abs_of_nonneg hD0] using h2')
    have hs3 := sq_le_sq.mpr (show _ ≤ |E| by simpa only [abs_of_nonneg hE0] using hE)
    linarith
  · have hae : ∀ᵐ x : Fin d → ℝ ∂volume, x a ≠ 1/2 := Measure.ae_eval_ne (fun _ => volume) a _
    filter_upwards [ae_restrict_of_ae hae] with x hx
    have ht : 0 < |x a - 1/2| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have he : ∀ᶠ n : ℕ in atTop, 2 < |((n : ℝ)+1)*(x a - 1/2)| := by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x a - 1/2|)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [abs_mul, abs_of_pos (by positivity)]
      have := (div_lt_iff₀ ht).mp hN
      nlinarith
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    have hs : ((n : ℝ)+1)*(x a - 1/2) ∉ tsupport H := by
      intro hm
      have hb : |((n : ℝ)+1)*(x a - 1/2)| ≤ 2 := by
        simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hSupp_le hm
      exact (not_le_of_gt hn) hb
    have hs' := fun h => hs (tsupport_deriv_subset h)
    have hs'' := fun h => hs' (tsupport_deriv_subset h)
    rw [qDeriv2, qDeriv]
    unfold Q
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport hs, deriv_of_notMem_tsupport hs, deriv_of_notMem_tsupport hs']
    ring

end OMA.P_mo_471592

open OMA.P_mo_471592

theorem OMA.solution : type_of% @OMA.S_mo_471592.main := by
  classical
  intro d hd
  let a : Fin d := ⟨0, by omega⟩
  let p : Fin d → ℝ → ℝ := fun _ t => t^2
  let r (n : ℕ) (i : Fin d) := fun t : ℝ => t^2 + (if i = a then Q n t else 0)
  have hp i : ContDiff ℝ 2 (p i) := by unfold p; fun_prop
  have hr n i : ContDiff ℝ 2 (r n i) := by
    unfold r
    by_cases h : i = a <;> simp [h]
    · exact (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t^2)).add (qSmooth n)
    · fun_prop
  have pdp i : deriv (p i) = fun t => 2*t := by funext t; simp [p, deriv_pow_field]
  have hdp x : hess (sep p) x = Matrix.diagonal (fun _ => 2) := by
    rw [hessSep hp]
    simp [pdp, deriv_const_mul_id]
  have hp1 x i : pd (sep p) i x = 2*(x i-1/2) := by rw [pdSep (fun i => (hp i).differentiable (by norm_num)), pdp i]
  have hdr n i : deriv (r n i) = fun t => 2*t + (if i = a then deriv (Q n) t else 0) := by
    funext t
    unfold r
    by_cases h : i = a
    · simp only [h, if_true]
      rw [deriv_fun_add (by fun_prop) ((qSmooth n).differentiable (by norm_num) t)]
      simp [deriv_pow_field]
    · simp [h, deriv_pow_field]
  have hdr2 n i : deriv (deriv (r n i)) = fun t => 2 + (if i = a then deriv (deriv (Q n)) t else 0) := by
    rw [hdr]
    funext t
    have hq : Differentiable ℝ (deriv (Q n)) := ((qSmooth n).deriv' : ContDiff ℝ 1 _).differentiable (by norm_num)
    by_cases h : i = a
    · simp only [h, if_true]
      rw [deriv_fun_add (by fun_prop) (hq t), deriv_const_mul_id]
    · simp [h, deriv_const_mul_id]
  refine ⟨sep p, fun n => sep (r n), sepSmooth hp, fun n => sepSmooth (hr n), ?_, ?_, ?_, ?_⟩
  · intro x _ hx
    refine ⟨?_, fun i => ?_⟩
    · rw [hdp, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.mpr (by norm_num)
    · specialize hx i
      rw [hp1] at hx
      constructor <;> linarith
  · have he n : (fun x => sep (r n) x - sep p x) = sep (fun i => if i = a then Q n else fun _ => 0) := by
      funext x
      simp only [sep, r, p, Finset.sum_add_distrib, add_sub_cancel_left, ite_apply]
    simp_rw [he]
    exact sobQ a
  · ext x
    simp only [Y, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ _ hi
    rw [indexDiag (hdp x)] at hi
    norm_num at hi
  · intro n
    let x : Fin d → ℝ := fun _ => 1/2
    refine ⟨x, ?_, ?_, ?_⟩
    · norm_num [cube, x, Pi.le_def]
    · intro i
      rw [pdSep (fun i => (hr n i).differentiable (by norm_num)), hdr, qDeriv]
      simp [x, hDeriv]
    · rw [indexDiag (hessSep (hr n) x)]
      simp only [hdr2, qDeriv2, x, sub_self, mul_zero, hDeriv2]
      have he : ∀ i : Fin d, (if 2 + (if i = a then (-4 : ℝ) else 0) < 0 then (1 : ℕ) else 0) =
          (if i = a then 1 else 0) := by
        intro i
        by_cases h : i = a <;> norm_num [h]
      simp_rw [he]
      simp
