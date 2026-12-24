import OMAStatements.S_mo_209606

open OMA.S_mo_209606
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace OMA.P_mo_209606

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {μ : Measure (Sphere n)} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
variable (H : Harmonics n ι μ)

lemma eval_cont (P : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Sphere n => evalAt P x) :=
  P.continuous_eval.comp (continuous_pi fun k =>
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => ℝ) k).comp
      (continuous_subtype_val : Continuous (fun x : Sphere n => (x : Ambient n))))

lemma int_cont {f : Sphere n → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma exp_cont : Continuous (fun p : (ι → ℝ) × Sphere n => expansion H p.1 p.2) := by
  unfold expansion
  exact continuous_finset_sum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    ((eval_cont (H.poly i)).comp continuous_snd)

lemma exp_cont' (c : ι → ℝ) : Continuous (expansion H c) :=
  (exp_cont H).comp (continuous_const.prodMk continuous_id)

lemma integral_exp (c : ι → ℝ) : (∫ x, expansion H c x ∂μ) = c H.constant := by
  have h (i : ι) : (∫ x : Sphere n, evalAt (H.poly i) x ∂μ) = if i = H.constant then 1 else 0 := by
    simpa only [H.constant_value, mul_one] using H.orthonormal i H.constant
  unfold expansion
  have hi (i : ι) : Integrable (fun x : Sphere n => c i * evalAt (H.poly i) x) μ := by
    apply int_cont
    exact (continuous_const : Continuous (fun _ : Sphere n => c i)).mul (eval_cont (H.poly i))
  rw [integral_finsetSum (f := fun i (x : Sphere n) => c i * evalAt (H.poly i) x) _ (fun i _ => hi i)]
  simp [integral_const_mul, h, Finset.sum_ite_eq']

lemma integral_pair (c d : ι → ℝ) :
    (∫ x, expansion H c x * expansion H d x ∂μ) = ∑ i, c i * d i := by
  unfold expansion
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum _]
    · simp_rw [show ∀ j (x : Sphere n),
        c i * evalAt (H.poly i) x * (d j * evalAt (H.poly j) x) =
        (c i * d j) * (evalAt (H.poly i) x * evalAt (H.poly j) x) by intros; ring,
        integral_const_mul, H.orthonormal]
      simp
    · intro j hj
      apply int_cont
      exact ((continuous_const.mul (eval_cont (H.poly i))).mul
        (continuous_const.mul (eval_cont (H.poly j))))
  · intro i hi
    apply int_cont
    exact continuous_finset_sum _ fun j hj => ((continuous_const.mul (eval_cont (H.poly i))).mul
      (continuous_const.mul (eval_cont (H.poly j))))

noncomputable def rad (x : Ambient n) : Ambient n := ‖x‖⁻¹ • x

lemma unit_rad (x : Ambient n) (hx : x ≠ 0) : rad x ∈ Metric.sphere (0 : Ambient n) 1 := by
  simp [rad, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma norm_sphere (x : Sphere n) : ‖(x : Ambient n)‖ = 1 := by
  simpa [Metric.mem_sphere, dist_zero_right] using x.property

noncomputable def extExp (c : ι → ℝ) (x : Ambient n) : ℝ :=
  ∑ i, c i * evalAt (H.poly i) (rad x)

lemma ext_sphere (c : ι → ℝ) (x : Sphere n) :
    extExp H c x = expansion H c x := by
  simp [extExp, expansion, rad, norm_sphere x]

lemma eval_analytic (P : MvPolynomial (Fin n) ℝ) (x : Ambient n)
    (hx : x ≠ 0) : AnalyticAt ℝ (fun z => evalAt P (rad z)) x := by
  have hr : AnalyticAt ℝ rad x := by
    have hn : AnalyticAt ℝ (norm : Ambient n → ℝ) x :=
      (contDiffAt_norm (𝕜 := ℝ) (n := ⊤) hx).analyticAt
    exact (hn.inv (norm_ne_zero_iff.mpr hx)).smul analyticAt_id
  have hc (i : Fin n) : AnalyticAt ℝ (fun z => rad z i) x :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin n => ℝ) i).analyticAt (rad x) |>.comp hr
  induction P using MvPolynomial.induction_on with
  | C a => simpa [evalAt] using (analyticAt_const : AnalyticAt ℝ (fun _ : Ambient n => a) x)
  | add p q hp hq => simpa [evalAt] using hp.fun_add hq
  | mul_X p i hp => simpa [evalAt] using hp.fun_mul (hc i)

lemma ext_analytic (c : ι → ℝ) :
    AnalyticOnNhd ℝ (extExp H c) ({0}ᶜ : Set (Ambient n)) := by
  intro x hx
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (eval_analytic (H.poly i) x (by simpa using hx))

lemma upper_strict (hn : 2 ≤ n) (c d : ι → ℝ) (hc : Admissible H c)
    (hd : d H.constant = 0) (M : ℝ) (hM : 0 < M)
    (hb : ∀ x, expansion H d x ≤ M) : ∑ i, c i * d i < M := by
  let f := expansion H c
  let g := expansion H d
  have hf : Continuous f := exp_cont' H c
  have hg : Continuous g := exp_cont' H d
  have hgap : Continuous (fun x => f x * (M - g x)) := hf.mul (continuous_const.sub hg)
  have hnn : 0 ≤ (fun x => f x * (M - g x)) :=
    fun x => mul_nonneg (hc.1 x) (sub_nonneg.mpr (hb x))
  have hcalc : (∫ x, f x * (M - g x) ∂μ) = M - ∑ i, c i * d i := by
    simp_rw [mul_sub]
    rw [integral_sub (f := fun x => f x * M) (g := fun x => f x * g x)
      (int_cont (hf.mul continuous_const)) (int_cont (hf.mul hg)),
      integral_mul_const, hc.2, one_mul, integral_pair]
  by_contra! hfail
  have hz : (∫ x, f x * (M - g x) ∂μ) = 0 := by
    have hn' := integral_nonneg (μ := μ) hnn
    rw [hcalc] at hn' ⊢
    linarith
  have hzall : (fun x => f x * (M - g x)) = 0 :=
    Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg hnn (int_cont hgap)).mp hz) hgap continuous_const
  have hpoint : ∃ x : Sphere n, f x ≠ 0 := by
    by_contra! he
    have heq : f = 0 := funext he
    have h := hc.2
    change (∫ x, f x ∂μ) = 1 at h
    simp [heq] at h
  obtain ⟨x, hx⟩ := hpoint
  have hx0 : (x : Ambient n) ≠ 0 := by
    intro h
    have := norm_sphere x
    simp [h] at this
  let U : Set (Ambient n) := {0}ᶜ
  have hU : IsPreconnected U := by
    apply (isConnected_compl_singleton_of_one_lt_rank (E := Ambient n) _ 0).isPreconnected
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < n by omega)
  have hax := ext_analytic H c
  have hay := ext_analytic H d
  have hxu : (x : Ambient n) ∈ U := by simpa [U] using hx0
  have hne : extExp H c x ≠ 0 := by simpa [ext_sphere] using hx
  have hev : extExp H d =ᶠ[𝓝 (x : Ambient n)] fun _ => M := by
    filter_upwards [(hax _ hxu).continuousAt.eventually_ne hne,
      isOpen_compl_singleton.mem_nhds hxu] with y hy hyu
    have hy0 : y ≠ 0 := by simpa [U] using hyu
    let z : Sphere n := ⟨rad y, unit_rad y hy0⟩
    have he := congrFun hzall z
    change extExp H c y * (M - extExp H d y) = 0 at he
    rcases mul_eq_zero.mp he with h | h
    · exact (hy h).elim
    · linarith
  have hall := hay.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := M)) hU hxu hev
  have hgall : g = fun _ => M := by
    funext y
    have hy0 : (y : Ambient n) ≠ 0 := by
      intro h
      have := norm_sphere y
      simp [h] at this
    simpa [ext_sphere] using hall (show (y : Ambient n) ∈ U by simpa [U] using hy0)
  have h := integral_exp H d
  change (∫ x, g x ∂μ) = d H.constant at h
  simp [hgall, hd] at h
  linarith

lemma coeff_bound (c : ι → ℝ) (hc : Admissible H c) (i : ι) (M : ℝ)
    (hb : ∀ x : Sphere n, |evalAt (H.poly i) x| ≤ M) : |c i| ≤ M := by
  let d : ι → ℝ := fun j => if j = i then 1 else 0
  have he (x : Sphere n) : expansion H d x = evalAt (H.poly i) x := by simp [expansion, d]
  have hi := integral_pair H c d
  simp only [he] at hi
  have hs : (∑ j, c j * d j) = c i := by simp [d]
  rw [hs] at hi
  rw [← hi]
  calc
    _ ≤ ∫ x, |expansion H c x * evalAt (H.poly i) x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, expansion H c x * M ∂μ := by
      apply integral_mono (int_cont (((exp_cont' H c).mul (eval_cont (H.poly i))).abs))
        (int_cont ((exp_cont' H c).mul continuous_const))
      intro x
      change |expansion H c x * evalAt (H.poly i) x| ≤ expansion H c x * M
      rw [abs_mul, abs_of_nonneg (hc.1 x)]
      exact mul_le_mul_of_nonneg_left (hb x) (hc.1 x)
    _ = M := by rw [integral_mul_const, hc.2, one_mul]

lemma admiss_compact : IsCompact {c : ι → ℝ | Admissible H c} := by
  letI : Nonempty (Sphere n) := nonempty_of_isProbabilityMeasure μ
  have hb (i : ι) : ∃ M : ℝ, ∀ x : Sphere n, |evalAt (H.poly i) x| ≤ M := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set (Sphere n)).Nonempty)
      (eval_cont (H.poly i)).abs.continuousOn
    exact ⟨_, fun y => hx (mem_univ y)⟩
  choose M hM using hb
  apply (isCompact_univ_pi (fun i => isCompact_Icc (a := -M i) (b := M i))).of_isClosed_subset
  · have he : {c : ι → ℝ | Admissible H c} =
        {c : ι → ℝ | c H.constant = 1} ∩ ⋂ x : Sphere n, {c : ι → ℝ | 0 ≤ expansion H c x} := by
      ext c
      simp [Admissible, integral_exp, and_comm]
    rw [he]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_iInter fun x => isClosed_le continuous_const
        ((exp_cont H).comp (continuous_id.prodMk continuous_const)))
  · intro c hc i hi
    exact abs_le.mp (coeff_bound H c hc i (M i) (hM i))

lemma admiss_nonempty : {c : ι → ℝ | Admissible H c}.Nonempty := by
  refine ⟨fun i => if i = H.constant then 1 else 0, ?_⟩
  constructor
  · intro x
    simp [expansion, H.constant_value]
  · rw [integral_exp]
    simp

lemma uniform {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (hn : 2 ≤ n) (d : T → ι → ℝ) (hcont : Continuous d)
    (hd : ∀ t, d t H.constant = 0) (M : ℝ) (hM : 0 < M)
    (hb : ∀ t x, |expansion H (d t) x| ≤ M) :
    ∃ B < M, ∀ c, Admissible H c → ∀ t, |∑ i, c i * d t i| ≤ B := by
  have hstrict (c : ι → ℝ) (hc : Admissible H c) (t : T) : |∑ i, c i * d t i| < M := by
    apply abs_lt.mpr
    constructor
    · have h := upper_strict H hn c (fun i => -d t i) hc (by simp [hd]) M hM (fun x => by
        have hh := (abs_le.mp (hb t x)).1
        simp [expansion, neg_mul, Finset.sum_neg_distrib] at hh ⊢
        linarith)
      simp [mul_neg, Finset.sum_neg_distrib] at h
      linarith
    · exact upper_strict H hn c (d t) hc (hd t) M hM fun x => (abs_le.mp (hb t x)).2
  let F : (ι → ℝ) × T → ℝ := fun p => |∑ i, p.1 i * d p.2 i|
  have hF : Continuous F := (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp (hcont.comp continuous_snd))).abs
  obtain ⟨p, hp, hmax⟩ := ((admiss_compact H).prod (isCompact_univ : IsCompact (univ : Set T))).exists_isMaxOn
    ((admiss_nonempty H).prod univ_nonempty) hF.continuousOn
  exact ⟨F p, hstrict p.1 hp.1 p.2, fun c hc t => hmax (a := (c,t)) ⟨hc, mem_univ t⟩⟩

end OMA.P_mo_209606

open OMA.P_mo_209606

theorem OMA.solution : type_of% @OMA.S_mo_209606.main := by
  intro n ι _ _ μ hn _ _ H
  letI : Nonempty (Sphere n) := nonempty_of_isProbabilityMeasure μ
  refine ⟨?_, ?_, ?_⟩
  · intro i hi M hM hb
    let d : Unit → ι → ℝ := fun _ j => if j = i then 1 else 0
    obtain ⟨B, hB, h⟩ := uniform H hn d continuous_const (by simp [d, Ne.symm hi]) M hM
      (by intro t x; simpa [d, expansion] using hb x)
    exact ⟨B, hB, fun c hc => by simpa [d] using h c hc ()⟩
  · intro j hj M hM hb
    let d : Sphere n → ι → ℝ := fun x i => if H.degree i = j then evalAt (H.poly i) x else 0
    have hd : Continuous d := continuous_pi fun i => by
      by_cases h : H.degree i = j
      · simpa [d, h] using eval_cont (H.poly i)
      · simpa [d, h] using (continuous_const : Continuous (fun _ : Sphere n => (0 : ℝ)))
    obtain ⟨B, hB, h⟩ := uniform H hn d hd (by simp [d, H.constant_degree, Ne.symm hj]) M hM
      (by intro x y; simpa [d, expansion, kernel, Finset.sum_filter, ite_mul] using hb x y)
    exact ⟨B, hB, fun c hc x => by simpa [d, component, Finset.sum_filter, mul_ite] using h c hc x⟩
  · intro c hc
    exact (integral_exp H c).symm.trans hc.2
