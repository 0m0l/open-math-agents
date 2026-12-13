import OMAStatements.S_mo_209606

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA.S_mo_209606

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (Sphere n)}

private theorem analytic_eval (P : MvPolynomial (Fin n) ℝ) (x : Ambient n) :
    AnalyticAt ℝ (evalAt P) x := by
  change AnalyticAt ℝ (fun y : Ambient n => MvPolynomial.eval (fun i => y i) P) x
  simpa only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id,
    EuclideanSpace.coe_proj] using
    (AnalyticAt.aeval_mvPolynomial
      (fun i => (EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ).analyticAt x) P)

private theorem continuous_eval (P : MvPolynomial (Fin n) ℝ) :
    Continuous (evalAt P) :=
  continuous_iff_continuousAt.mpr fun x => (analytic_eval P x).continuousAt

private theorem normalize_mem (x : Ambient n) (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Ambient n) 1 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp [norm_smul, hn.ne']

private theorem analytic_normalized_eval (P : MvPolynomial (Fin n) ℝ) :
    AnalyticOnNhd ℝ (fun x : Ambient n => evalAt P (‖x‖⁻¹ • x)) ({0}ᶜ : Set (Ambient n)) := by
  intro x hx
  have hx0 : x ≠ 0 := by simpa using hx
  have hsq : AnalyticAt ℝ (fun y : Ambient n => ‖y‖ ^ 2) x := by
    have he : (fun y : Ambient n => ‖y‖ ^ 2) =
        ∑ i : Fin n, fun y : Ambient n => y i ^ 2 := by
      funext y
      simp [Finset.sum_apply, EuclideanSpace.real_norm_sq_eq]
    rw [he]
    exact Finset.analyticAt_sum Finset.univ fun i _ =>
      ((EuclideanSpace.proj i : Ambient n →L[ℝ] ℝ).analyticAt x).pow 2
  have hpositive : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx0) _
  have hscalarLog : AnalyticAt ℝ Real.log (‖x‖ ^ 2) := by
    change AnalyticAt ℝ (fun z : ℝ => Real.log (id z)) (‖x‖ ^ 2)
    exact AnalyticAt.log analyticAt_id hpositive
  have hlog : AnalyticAt ℝ (fun y : Ambient n => Real.log (‖y‖ ^ 2)) x := by
    change AnalyticAt ℝ (Real.log ∘ fun y : Ambient n => ‖y‖ ^ 2) x
    exact hscalarLog.comp (f := fun y : Ambient n => ‖y‖ ^ 2) hsq
  have hdiv : AnalyticAt ℝ (fun y : Ambient n => -(Real.log (‖y‖ ^ 2)) / 2) x :=
    hlog.neg.div_const
  have hexp : AnalyticAt ℝ Real.exp (-(Real.log (‖x‖ ^ 2)) / 2) := by fun_prop
  have hr : AnalyticAt ℝ (fun y : Ambient n => Real.exp (-(Real.log (‖y‖ ^ 2)) / 2)) x := by
    change AnalyticAt ℝ (Real.exp ∘ fun y : Ambient n => -(Real.log (‖y‖ ^ 2)) / 2) x
    exact hexp.comp (f := fun y : Ambient n => -(Real.log (‖y‖ ^ 2)) / 2) hdiv
  have hr_eq : (fun y : Ambient n => Real.exp (-(Real.log (‖y‖ ^ 2)) / 2))
      =ᶠ[𝓝 x] (fun y => ‖y‖⁻¹) := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with y hy
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show -((2 : ℝ) * Real.log ‖y‖) / 2 = -Real.log ‖y‖ by ring,
      Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hy)]
  exact (analytic_eval P _).comp ((hr.congr hr_eq).smul (analyticAt_id : AnalyticAt ℝ id x))

private theorem unique_on_sphere (hn : 2 ≤ n) (P : MvPolynomial (Fin n) ℝ)
    (x : Sphere n) (a : ℝ)
    (h : (fun y : Ambient n => evalAt P (‖y‖⁻¹ • y)) =ᶠ[𝓝 (x : Ambient n)]
      fun _ => a) :
    ∀ y : Sphere n, evalAt P y = a := by
  have hrank : 1 < Module.rank ℝ (Ambient n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  have hu := (isConnected_compl_singleton_of_one_lt_rank hrank (0 : Ambient n)).isPreconnected
  have hnorm (y : Sphere n) : ‖(y : Ambient n)‖ = 1 := by
    simpa using y.property
  have hmem (y : Sphere n) : (y : Ambient n) ∈ ({0}ᶜ : Set (Ambient n)) := by
    intro hy
    have hzero : (y : Ambient n) = 0 := hy
    have hyone := hnorm y
    simp [hzero] at hyone
  have heq := (analytic_normalized_eval P).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hu (hmem x) h
  intro y
  simpa [hnorm y] using heq (hmem y)

private theorem integrate_cont [IsFiniteMeasure μ] {f : Sphere n → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem continuous_restriction (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Sphere n => evalAt P x) :=
  (continuous_eval P).comp continuous_subtype_val

private theorem strict_integral [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hn : 2 ≤ n) (Q P : MvPolynomial (Fin n) ℝ) (M : ℝ) (hM : 0 < M)
    (hQ : ∀ x : Sphere n, 0 ≤ evalAt Q x)
    (hnorm : ∫ x : Sphere n, evalAt Q x ∂μ = 1)
    (hP : ∀ x : Sphere n, evalAt P x ≤ M)
    (hmean : ∫ x : Sphere n, evalAt P x ∂μ = 0) :
    (∫ x : Sphere n, evalAt Q x * evalAt P x ∂μ) < M := by
  let gap (x : Sphere n) : ℝ := evalAt Q x * (M - evalAt P x)
  have hcont : Continuous gap :=
    (continuous_restriction Q).mul (continuous_const.sub (continuous_restriction P))
  have hnonneg : ∀ x, 0 ≤ gap x := fun x => mul_nonneg (hQ x) (sub_nonneg.mpr (hP x))
  have hgap : ∃ x, gap x ≠ 0 := by
    by_contra! hz
    have hnonzero : ∃ x : Sphere n, 0 < evalAt Q x := by
      by_contra! h
      have hzero : (fun x : Sphere n => evalAt Q x) = 0 :=
        funext fun x => le_antisymm (h x) (hQ x)
      rw [hzero] at hnorm
      simp at hnorm
    obtain ⟨x, hx⟩ := hnonzero
    have hxn : ‖(x : Ambient n)‖ = 1 := by
      simpa using x.property
    have hx0 : (x : Ambient n) ≠ 0 := by
      intro he
      simp [he] at hxn
    have hr : ContinuousAt (fun y : Ambient n => ‖y‖⁻¹ • y) (x : Ambient n) :=
      (continuous_norm.continuousAt.inv₀ (by simp [hxn])).smul continuousAt_id
    have hrad : ContinuousAt (fun y : Ambient n => evalAt Q (‖y‖⁻¹ • y)) (x : Ambient n) :=
      (continuous_eval Q).continuousAt.comp hr
    have hp : ∀ᶠ y in 𝓝 (x : Ambient n), 0 < evalAt Q (‖y‖⁻¹ • y) :=
      hrad (isOpen_Ioi.mem_nhds (by simpa [hxn] using hx))
    have he : (fun y : Ambient n => evalAt P (‖y‖⁻¹ • y)) =ᶠ[𝓝 (x : Ambient n)]
        fun _ => M := by
      filter_upwards [hp, isOpen_ne.mem_nhds hx0] with y hy hy0
      let z : Sphere n := ⟨‖y‖⁻¹ • y, normalize_mem y hy0⟩
      have hzero : evalAt Q z * (M - evalAt P z) = 0 := hz z
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hy.ne') |>.symm
    have heq := unique_on_sphere hn P x M he
    simp_rw [heq] at hmean
    simp at hmean
    linarith
  obtain ⟨x, hx⟩ := hgap
  have hpos : 0 < ∫ x, gap x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg hnonneg (integrate_cont hcont)).2
    exact IsOpen.measure_pos μ hcont.isOpen_support ⟨x, hx⟩
  have heq : gap = fun x : Sphere n => M * evalAt Q x - evalAt Q x * evalAt P x := by
    funext x
    unfold gap
    ring
  have hsub :
      (∫ y : Sphere n, M * evalAt Q y - evalAt Q y * evalAt P y ∂μ) =
        (∫ y : Sphere n, M * evalAt Q y ∂μ) - ∫ y : Sphere n, evalAt Q y * evalAt P y ∂μ :=
    integral_sub (integrate_cont (continuous_const.mul (continuous_restriction Q)))
      (integrate_cont ((continuous_restriction Q).mul (continuous_restriction P)))
  rw [heq, hsub, integral_const_mul, hnorm, mul_one] at hpos
  linarith

private noncomputable def polynomial (H : Harmonics n ι μ) (c : ι → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i, MvPolynomial.C (c i) * H.poly i

private theorem eval_polynomial (H : Harmonics n ι μ) (c : ι → ℝ) (x : Sphere n) :
    evalAt (polynomial H c) x = expansion H c x := by
  simp [evalAt, polynomial, expansion]

private theorem projection [IsProbabilityMeasure μ] (H : Harmonics n ι μ)
    (c : ι → ℝ) (i : ι) :
    (∫ x, expansion H c x * evalAt (H.poly i) x ∂μ) = c i := by
  simp only [expansion, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum (μ := μ) Finset.univ
    (f := fun j (x : Sphere n) => c j * (evalAt (H.poly j) x * evalAt (H.poly i) x))
    (fun j _ => integrate_cont (continuous_const.mul
      ((continuous_restriction (H.poly j)).mul (continuous_restriction (H.poly i)))))]
  simp_rw [integral_const_mul, H.orthonormal, mul_ite, mul_one, mul_zero]
  simp

private theorem mean_zero [IsProbabilityMeasure μ] (H : Harmonics n ι μ)
    {i : ι} (hi : i ≠ H.constant) :
    (∫ x : Sphere n, evalAt (H.poly i) x ∂μ) = 0 := by
  have h := H.orthonormal i H.constant
  simpa only [H.constant_value, mul_one, if_neg hi] using h

private theorem integral_expansion [IsProbabilityMeasure μ] (H : Harmonics n ι μ)
    (c : ι → ℝ) : (∫ x, expansion H c x ∂μ) = c H.constant := by
  simpa only [H.constant_value, mul_one] using projection H c H.constant

private theorem abs_projection_le [IsProbabilityMeasure μ] (H : Harmonics n ι μ)
    {c : ι → ℝ} (hc : Admissible H c) (i : ι) (M : ℝ)
    (hM : ∀ x : Sphere n, |evalAt (H.poly i) x| ≤ M) : |c i| ≤ M := by
  have hpc : Continuous (expansion H c) := by
    simpa only [eval_polynomial] using continuous_restriction (polynomial H c)
  calc
    |c i| = |∫ x, expansion H c x * evalAt (H.poly i) x ∂μ| := by rw [projection]
    _ ≤ ∫ x, |expansion H c x * evalAt (H.poly i) x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * expansion H c x ∂μ := by
      refine integral_mono (integrate_cont ((hpc.mul (continuous_restriction _)).abs))
        (integrate_cont (continuous_const.mul hpc)) fun x => ?_
      rw [abs_mul, abs_of_nonneg (hc.1 x), mul_comm (M : ℝ)]
      exact mul_le_mul_of_nonneg_left (hM x) (hc.1 x)
    _ = M := by rw [integral_const_mul, hc.2, mul_one]

private theorem isCompact_admissible [IsProbabilityMeasure μ] (H : Harmonics n ι μ) :
    IsCompact {c | Admissible H c} := by
  let M (i : ι) := ‖(⟨fun x : Sphere n => evalAt (H.poly i) x,
    continuous_restriction (H.poly i)⟩ : C(Sphere n, ℝ))‖
  have hM (i : ι) (x : Sphere n) : |evalAt (H.poly i) x| ≤ M i :=
    ContinuousMap.norm_coe_le_norm ⟨_, continuous_restriction (H.poly i)⟩ x
  have hclosed : IsClosed {c | Admissible H c} := by
    have heq : {c | Admissible H c} =
        (⋂ x : Sphere n, {c | 0 ≤ expansion H c x}) ∩ {c | c H.constant = 1} := by
      ext c
      simp [Admissible, integral_expansion]
    rw [heq]
    refine (isClosed_iInter fun x => isClosed_le continuous_const ?_).inter
      (isClosed_eq (continuous_apply H.constant) continuous_const)
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have hbox : IsCompact (Set.pi (Set.univ : Set ι) fun i => Icc (-M i) (M i)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset hclosed ?_
  intro c hc
  exact fun i _ => abs_le.mp (abs_projection_le H hc i (M i) (hM i))

private theorem admissible_nonempty [IsProbabilityMeasure μ] (H : Harmonics n ι μ) :
    {c | Admissible H c}.Nonempty := by
  classical
  let c : ι → ℝ := fun i => if i = H.constant then 1 else 0
  have he (x : Sphere n) : expansion H c x = 1 := by
    simp [expansion, c, ite_mul, H.constant_value]
  exact ⟨c, fun x => by simp [he], by simp [integral_expansion, c]⟩

private theorem abs_strict_integral [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hn : 2 ≤ n) (Q P : MvPolynomial (Fin n) ℝ) (M : ℝ) (hM : 0 < M)
    (hQ : ∀ x : Sphere n, 0 ≤ evalAt Q x)
    (hnorm : ∫ x : Sphere n, evalAt Q x ∂μ = 1)
    (hP : ∀ x : Sphere n, |evalAt P x| ≤ M)
    (hmean : ∫ x : Sphere n, evalAt P x ∂μ = 0) :
    |∫ x : Sphere n, evalAt Q x * evalAt P x ∂μ| < M := by
  apply abs_lt.mpr
  refine ⟨?_, strict_integral hn Q P M hM hQ hnorm (fun x => (abs_le.mp (hP x)).2) hmean⟩
  have hneg (x : Ambient n) : evalAt (-P) x = -evalAt P x := by simp [evalAt]
  have h := strict_integral (μ := μ) hn Q (-P) M hM hQ hnorm
    (fun x => by rw [hneg, neg_le]; exact (abs_le.mp (hP x)).1)
    (by simp_rw [hneg, integral_neg, hmean, neg_zero])
  simp_rw [hneg, mul_neg, integral_neg] at h
  linarith

private noncomputable def kernelPoly (H : Harmonics n ι μ) (j : ℕ) (x : Sphere n) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => H.degree i = j),
    MvPolynomial.C (evalAt (H.poly i) x) * H.poly i

private theorem eval_kernelPoly (H : Harmonics n ι μ) (j : ℕ) (x y : Sphere n) :
    evalAt (kernelPoly H j x) y = kernel H j x y := by
  simp [kernelPoly, kernel, evalAt]

private theorem kernel_integral [IsProbabilityMeasure μ] (H : Harmonics n ι μ) (j : ℕ)
    (hj : j ≠ 0) (x : Sphere n) : (∫ y, kernel H j x y ∂μ) = 0 := by
  unfold kernel
  rw [integral_finsetSum (μ := μ) _
    (f := fun i (y : Sphere n) => evalAt (H.poly i) x * evalAt (H.poly i) y)
    (fun i _ => integrate_cont (continuous_const.mul (continuous_restriction (H.poly i))))]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : i ≠ H.constant := by
    intro he
    subst i
    exact hj ((Finset.mem_filter.mp hi).2.symm.trans H.constant_degree)
  rw [integral_const_mul, mean_zero H hne, mul_zero]

private theorem component_integral [IsProbabilityMeasure μ] (H : Harmonics n ι μ) (j : ℕ)
    (c : ι → ℝ) (x : Sphere n) :
    (∫ y, expansion H c y * kernel H j x y ∂μ) = component H j c x := by
  have hp : Continuous (expansion H c) := by
    simpa only [eval_polynomial] using continuous_restriction (polynomial H c)
  simp only [kernel, Finset.mul_sum]
  simp_rw [show ∀ y i, expansion H c y * (evalAt (H.poly i) x * evalAt (H.poly i) y) =
      evalAt (H.poly i) x * (expansion H c y * evalAt (H.poly i) y) by intros; ring]
  rw [integral_finsetSum (μ := μ) _
    (f := fun i (y : Sphere n) => evalAt (H.poly i) x * (expansion H c y * evalAt (H.poly i) y))
    (fun i _ => integrate_cont (continuous_const.mul (hp.mul (continuous_restriction (H.poly i)))))]
  simp [integral_const_mul, projection, component, mul_comm]

end OMA.S_mo_209606

open OMA.S_mo_209606

theorem OMA.solution : type_of% @OMA.S_mo_209606.main := by
  intro n ι instFintype instDecidableEq μ hn hprob hfull H
  constructor
  · intro i hi M hM hbound
    obtain ⟨c, hc, hmax⟩ := (isCompact_admissible H).exists_isMaxOn
      (admissible_nonempty H) ((continuous_apply i).abs.continuousOn)
    have h := abs_strict_integral hn (polynomial H c) (H.poly i) M hM
      (fun x => by simpa only [eval_polynomial] using hc.1 x)
      (by simpa only [eval_polynomial] using hc.2) hbound (mean_zero H hi)
    simp_rw [eval_polynomial, projection] at h
    exact ⟨|c i|, h, fun d hd => hmax hd⟩
  constructor
  · intro j hj M hM hbound
    let g (d : (ι → ℝ) × Sphere n) := |component H j d.1 d.2|
    have hg : Continuous g := by
      apply Continuous.abs
      exact continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).mul
          ((continuous_restriction (H.poly i)).comp continuous_snd)
    have hS : (Set.univ : Set (Sphere n)).Nonempty := by
      obtain ⟨y⟩ := nonempty_of_isProbabilityMeasure μ
      exact ⟨y, Set.mem_univ y⟩
    obtain ⟨⟨c, x⟩, hcx, hmax⟩ :=
      ((isCompact_admissible H).prod isCompact_univ).exists_isMaxOn
        ((admissible_nonempty H).prod hS) hg.continuousOn
    have hc : Admissible H c := hcx.1
    have h := abs_strict_integral hn (polynomial H c) (kernelPoly H j x) M hM
      (fun y => by simpa only [eval_polynomial] using hc.1 y)
      (by simpa only [eval_polynomial] using hc.2)
      (fun y => by simpa only [eval_kernelPoly] using hbound x y)
      (by simpa only [eval_kernelPoly] using kernel_integral H j hj x)
    simp_rw [eval_polynomial, eval_kernelPoly, component_integral] at h
    refine ⟨|component H j c x|, h, ?_⟩
    intro d hd y
    have hdy : (d, y) ∈ {c | Admissible H c} ×ˢ (Set.univ : Set (Sphere n)) :=
      ⟨hd, Set.mem_univ y⟩
    exact hmax hdy
  · intro c hc
    simpa only [integral_expansion] using hc.2
