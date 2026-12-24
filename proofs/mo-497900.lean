import OMAStatements.S_mo_497900

open OMA.S_mo_497900
open Filter ContinuousLinearMap
open scoped ContDiff Topology Asymptotics

namespace OMA.P_mo_497900

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

lemma secant_test {c q : ℝ → E} {t : ℝ} (hq : WeakPlot q)
    (he : ∀ s : ℝ, c (t + s) = c t + s • q s) (ℓ : E →L[ℝ] ℝ) :
    HasDerivAt (fun s => ℓ (c s)) (ℓ (q 0)) t := by
  have hs : ContDiff ℝ ∞ (fun s : ℝ => ℓ (q (s - t))) :=
    (hq ℓ).comp (by fun_prop)
  have hd : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have heq : ∀ s, ℓ (c s) = ℓ (c t) + (s - t) * ℓ (q (s - t)) := by
    intro s
    simpa [smul_eq_mul] using congrArg ℓ (he (s - t))
  have h := (hd.mul (hs.differentiable (by simp) t).hasDerivAt).const_add (ℓ (c t))
  simp only [sub_self, zero_mul, one_mul, add_zero] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall heq)

lemma diagonal {F : ℝ × ℝ → ℝ} (h : DifferentiableAt ℝ F (0, 0)) :
    HasDerivAt (fun s : ℝ => F (s, s))
      (deriv (fun s : ℝ => F (s, 0)) 0 + deriv (fun s : ℝ => F (0, s)) 0) 0 := by
  have hi := hasDerivAt_id (0 : ℝ)
  have hz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  have h₁ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hi.prodMk hz) rfl
  have h₂ := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hz.prodMk hi) rfl
  change HasDerivAt (fun s : ℝ => F (s, 0)) _ 0 at h₁
  change HasDerivAt (fun s : ℝ => F (0, s)) _ 0 at h₂
  rw [h₁.deriv, h₂.deriv, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hi.prodMk hi) rfl

lemma along {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ)
    {c q : ℝ → E} {t : ℝ} (hp : c t ∈ U) (hq : WeakPlot q)
    (he : ∀ s : ℝ, c (t + s) = c t + s • q s) :
    HasDerivAt (fun s => φ (c s)) (differential φ (c t) (q 0)) t := by
  let P : ℝ × ℝ → E := fun z => c t + z.1 • q z.2
  have hP : WeakPlot P := by
    intro ℓ
    simpa [P, smul_eq_mul] using
      (contDiff_const (c := ℓ (c t))).add (contDiff_fst.mul ((hq ℓ).comp contDiff_snd))
  have hF := (hφ P hP (0, 0) (by simpa [P] using hp)).differentiableAt (by simp)
  have h := diagonal hF
  change HasDerivAt (fun s : ℝ => φ (c t + s • q s))
    (differential φ (c t) (q 0) + deriv (fun s : ℝ => φ (c t + (0 : ℝ) • q s)) 0) 0 at h
  simp only [zero_smul, add_zero, deriv_const] at h
  have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have eqc (s : ℝ) : c t + (s - t) • q (s - t) = c s := by
    simpa using (he (s - t)).symm
  simpa [Function.comp_def, eqc] using h.comp_of_eq t hs (sub_self t).symm

lemma differential_add {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ)
    {p : E} (hp : p ∈ U) (v w : E) :
    differential φ p (v + w) = differential φ p v + differential φ p w := by
  let P : ℝ × ℝ → E := fun z => p + z.1 • v + z.2 • w
  have hP : WeakPlot P := by
    intro ℓ
    simp only [P, map_add, map_smul, smul_eq_mul]
    fun_prop
  have hF := (hφ P hP (0, 0) (by simpa [P] using hp)).differentiableAt (by simp)
  simpa [P, differential, smul_add, add_assoc] using (diagonal hF).deriv

lemma plot_pair {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {c d : P → E} (hc : WeakPlot c) (hd : WeakPlot d) :
    WeakPlot (fun s => (c s, d s)) := by
  intro ℓ
  have he : (fun s => ℓ (c s, d s)) =
      fun s => ℓ.comp (inl ℝ E E) (c s) + ℓ.comp (inr ℝ E E) (d s) :=
    funext fun s => (comp_inl_add_comp_inr ℓ (c s, d s)).symm
  rw [he]
  exact (hc (ℓ.comp (inl ℝ E E))).add (hd (ℓ.comp (inr ℝ E E)))

lemma smooth_differential {U : Set E} {φ : E → ℝ} (hφ : PlotSmooth U φ) :
    PlotSmooth (Prod.fst ⁻¹' U) (fun z : E × E => differential φ z.1 z.2) := by
  intro P _ _ _ c hc t ht
  let F (z : P × ℝ) := φ ((c z.1).1 + z.2 • (c z.1).2)
  have hw : WeakPlot (fun z : P × ℝ => (c z.1).1 + z.2 • (c z.1).2) := by
    intro ℓ
    simpa [smul_eq_mul] using ((hc (ℓ.comp (fst ℝ E E))).comp contDiff_fst).add
      (contDiff_snd.mul ((hc (ℓ.comp (snd ℝ E E))).comp contDiff_fst))
  have hF : ContDiffAt ℝ ∞ F (t, 0) := hφ _ hw _ (by simpa using ht)
  have hd := hF.fderiv (f := fun s r => φ ((c s).1 + r • (c s).2))
    (g := fun _ => (0 : ℝ)) contDiffAt_const (m := ∞) (by rfl)
  exact hd.clm_apply (g := fun _ => (1 : ℝ)) contDiffAt_const

lemma unique_curve [SeparatingDual ℝ E] {c v : ℝ → E} (hv : IsCurveDerivative c v) :
    ∀ w, IsCurveDerivative c w ↔ w = v := by
  intro w
  refine ⟨fun hw => funext fun t => (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr ?_, ?_⟩
  · intro ℓ
    exact (hw t ℓ).unique (hv t ℓ)
  · rintro rfl
    exact hv

end OMA.P_mo_497900

open OMA.P_mo_497900

theorem OMA.solution : type_of% @OMA.S_mo_497900.main := by
  classical
  intro E _ _ _ _ hE U hU φ hφ Γ c hc hp
  choose q hq eq using hE c hc
  let v (t : ℝ) := q t 0
  have hv : IsCurveDerivative c v := fun t ℓ => secant_test (hq t) (eq t) ℓ
  have hvp : WeakPlot v := by
    intro ℓ
    simpa only [funext (fun t => (hv t ℓ).deriv)] using (contDiff_infty_iff_deriv.mp (hc ℓ)).2
  choose k hk ek using hE v hvp
  let b (t : ℝ) := k t 0
  have hb : IsCurveDerivative v b := fun t ℓ => secant_test (hk t) (ek t) ℓ
  let f (t : ℝ) := φ (c t)
  have hO : IsOpen (c ⁻¹' U) := hU c hc
  have hn : c ⁻¹' U ∈ 𝓝 (0 : ℝ) := hO.mem_nhds hp
  have h₁ : ∀ t, c t ∈ U → HasDerivAt f (differential φ (c t) (v t)) t :=
    fun t ht => along hφ ht (hq t) (eq t)
  let D (z : E × E) := differential φ z.1 z.2
  have hD : PlotSmooth (Prod.fst ⁻¹' U) D := smooth_differential hφ
  have h₂ := along (c := fun t => (c t, v t)) (q := fun s => (q 0 s, k 0 s))
    hD (t := 0) (show (c 0, v 0) ∈ Prod.fst ⁻¹' U from hp)
    (plot_pair (hq 0) (hk 0)) (fun s => Prod.ext (eq 0 s) (ek 0 s))
  have hsplit : differential D (c 0, v 0) (v 0, b 0) =
      differential (fun x => differential φ x (v 0)) (c 0) (v 0) +
        differential φ (c 0) (b 0) := by
    have hs (s : ℝ) : differential φ (c 0) (s • b 0) =
        s * differential φ (c 0) (b 0) := by
      simpa [differential, smul_smul, mul_comm, smul_eq_mul] using
        (deriv_comp_mul_left s (fun u : ℝ => φ (c 0 + u • b 0)) 0)
    have hl : deriv (fun s : ℝ => differential φ (c 0) (v 0 + s • b 0)) 0 =
        differential φ (c 0) (b 0) := by
      simp only [differential_add hφ hp, hs]
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (differential φ (c 0) (b 0))).const_add
        (differential φ (c 0) (v 0))).deriv
    have hadd := differential_add hD (p := (c 0, v 0)) hp (v 0, 0) (0, b 0)
    simp only [differential, D, Prod.mk_add_mk, Prod.smul_mk, smul_zero,
      zero_add, add_zero] at hadd ⊢
    simp only [differential] at hl
    rwa [hl] at hadd
  have hnear : deriv f =ᶠ[𝓝 0] fun t => D (c t, v t) :=
    Filter.Eventually.mono (show ∀ᶠ t in 𝓝 0, c t ∈ U from hn) (fun t ht => (h₁ t ht).deriv)
  have hd₂ : deriv (deriv f) 0 = differential D (c 0, v 0) (v 0, b 0) :=
    (h₂.congr_of_eventuallyEq hnear).deriv
  rw [hsplit] at hd₂
  have hcoef : covariantHessian Γ φ (c 0) (v 0) (v 0) +
      differential φ (c 0) (covariantAcceleration Γ (c 0) (v 0) (b 0)) = deriv (deriv f) 0 := by
    rw [covariantHessian, covariantAcceleration, differential_add hφ hp, hd₂]
    ring
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hzero : (0 : ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hdiff : ContDiffOn ℝ 2 f (Metric.ball 0 ε) :=
    fun t ht => ((hφ c hc t (hball ht)).of_le (by decide)).contDiffWithinAt
  have htay := taylor_isLittleO (convex_ball (0 : ℝ) ε) hzero hdiff
  rw [nhdsWithin_eq_nhds.2 (Metric.isOpen_ball.mem_nhds hzero)] at htay
  refine ⟨v, b, unique_curve hv, unique_curve hb, ?_⟩
  rw [hcoef]
  have hpoly : taylorWithinEval f 2 (Metric.ball 0 ε) 0 =
      fun t => f 0 + t * differential φ (c 0) (v 0) + t ^ 2 / 2 * deriv (deriv f) 0 := by
    funext t
    simp only [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball hzero, iteratedDeriv_succ,
      iteratedDeriv_zero, (h₁ 0 hp).deriv, sub_zero]
    norm_num [smul_eq_mul] <;> simp [div_eq_mul_inv, mul_comm (2 : ℝ)⁻¹]
  simpa only [hpoly, sub_zero, f] using htay
