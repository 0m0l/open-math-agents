import OMAStatements.S_mo_302814

open Set MeasureTheory OMA.S_mo_302814 InnerProductSpace Filter Topology
namespace HeatExample
abbrev J := Ioo (0:ℝ) 4
abbrev U := (univ : Set (Space 1))
noncomputable abbrev e := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
lemma lap (f : Space 1 → ℝ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Laplacian.laplacian f (e x) = deriv (deriv (f ∘ e)) x := by
  let g : ℝ →L[ℝ] Space 1 := e.toContinuousLinearEquiv.toContinuousLinearMap
  have h := g.iteratedFDeriv_comp_right hf x (i := 2) le_rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 1) ℝ)]
  have h' : deriv (deriv (f ∘ e)) x = iteratedDeriv 2 (f ∘ g) x := by rw [iteratedDeriv_eq_iterate]; rfl
  rw [h', iteratedDeriv_eq_iteratedFDeriv, h]
  simp [Finset.univ_unique, ContinuousMultilinearMap.compContinuousLinearMap_apply, g]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e]

structure SmoothHeat (F : ℝ → ℝ → ℝ) : Prop where
  joint : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ J)
  spatial : ∀ t ∈ J, ContDiff ℝ 2 (fun x => F x t)
  pde : ∀ x t, t ∈ J → deriv (F x) t = - deriv (deriv (fun y => F y t)) x

lemma dtcont {F} (h : SmoothHeat F) : ContinuousOn (fun p : ℝ × ℝ => deriv (F p.1) p.2) (univ ×ˢ J) := by
  have ho : IsOpen ((univ : Set ℝ) ×ˢ J) := isOpen_univ.prod isOpen_Ioo
  apply ((h.joint.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply (continuousOn_const (c := ((0,1):ℝ × ℝ)))).congr
  intro p hp
  have hf := h.joint.differentiableOn_one.differentiableAt (ho.mem_nhds hp)
  have hg : HasDerivAt (fun t : ℝ => (p.1,t)) ((0,1):ℝ × ℝ) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp_hasDerivAt p.2 hg).deriv

lemma twice {k f : ℝ → ℝ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) (hf : ContDiff ℝ 2 f) :
    (∫ x, k x * deriv (deriv f) x) = ∫ x, deriv (deriv k) x * f x := by
  have ib {a b : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hs : HasCompactSupport a) :
      (∫ x, a x * deriv b x) = -∫ x, deriv a x * b x := by
    apply integral_mul_deriv_eq_deriv_mul_of_integrable
    · intro x _; exact (ha.differentiable_one x).hasDerivAt
    · intro x _; exact (hb.differentiable_one x).hasDerivAt
    · exact (ha.continuous.mul (hb.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hs.mul_right
    · exact ((ha.continuous_deriv le_rfl).mul hb.continuous).integrable_of_hasCompactSupport hs.deriv.mul_right
    · exact (ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hs.mul_right
  rw [ib (hk.of_le (by norm_num)) hf.deriv' hc, ib hk.deriv' (hf.of_le (by norm_num)) hc.deriv, neg_neg]

lemma cutIdentity {F} (h : SmoothHeat F) {k : ℝ → ℝ} (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) :
    (∫ x, k x * F x b) - (∫ x, k x * F x a) = -(∫ t in Icc a b, ∫ x, deriv (deriv k) x * F x t) := by
  let K := tsupport k
  let L := Icc a b
  have hj : L ⊆ J := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  let G := fun (x t : ℝ) => k x * deriv (F x) t
  have hg : ContinuousOn G.uncurry (K ×ˢ L) :=
    (hk.continuous.comp continuous_fst).continuousOn.mul ((dtcont h).mono (prod_mono (subset_univ _) hj))
  have hint := hg.integrableOn_compact (hc.prod isCompact_Icc) (μ := (volume : Measure ℝ).prod volume)
  have split (s) (hs : s ∈ J) : Integrable (fun x => k x * F x s) :=
    (hk.continuous.mul (h.spatial s hs).continuous).integrable_of_hasCompactSupport hc.mul_right
  have reduceK (f : ℝ → ℝ) : (∫ x in K, k x * f x) = ∫ x, k x * f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← integral_sub (split b hb) (split a ha)]
  simp_rw [← mul_sub, ← reduceK]
  calc
    _ = ∫ x in K, ∫ t in L, G x t := by
      apply setIntegral_congr_fun hc.measurableSet
      intro x _
      change k x * _ = ∫ t in L, G x t
      rw [show (∫ t in L, G x t) = ∫ t in a..b, G x t by rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]]
      simp only [G, intervalIntegral.integral_const_mul]
      congr 1
      symm
      apply intervalIntegral.integral_deriv_eq_sub
      · intro t ht
        rw [uIcc_of_le hab] at ht
        have hf := h.joint.differentiableOn_one.differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (show (x,t) ∈ univ ×ˢ J from ⟨trivial,hj ht⟩))
        exact hf.comp t ((differentiableAt_const x).prodMk differentiableAt_id)
      · apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le hab]
        exact (dtcont h).comp (by fun_prop : ContinuousOn (fun t : ℝ => (x,t)) _) (fun t ht => ⟨trivial,hj ht⟩)
    _ = ∫ t in L, ∫ x in K, G x t := by
      apply integral_integral_swap
      simpa [IntegrableOn, Measure.prod_restrict] using hint
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      simp only [G]
      rw [reduceK]
      simp_rw [h.pde _ _ (hj ht), mul_neg, integral_neg, twice hk hc (h.spatial t (hj ht))]

structure Cutoffs where
  k : ℕ → ℝ → ℝ
  smooth : ∀ n, ContDiff ℝ 2 (k n)
  compact : ∀ n, HasCompactSupport (k n)
  bdd : ∀ n x, ‖k n x‖ ≤ 1
  lim : ∀ x, Tendsto (fun n => k n x) atTop (𝓝 1)
  B : ℝ
  bdd2 : ∀ n x, ‖deriv (deriv (k n)) x‖ ≤ B
  lim2 : ∀ x, Tendsto (fun n => deriv (deriv (k n)) x) atTop (𝓝 0)

lemma exists_cutoffs : Nonempty Cutoffs := by
  let f : ContDiffBump (0:ℝ) := default
  let r (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hr1 n : r n ≤ 1 := by simp [r, inv_le_one₀ (by positivity : 0 < (n:ℝ)+1)]
  have hr0 : Tendsto r atTop (𝓝 0) := by simpa [r,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hf : ContDiff ℝ 2 (⇑f) := f.contDiff
  let k (n : ℕ) (x : ℝ) := f (r n * x)
  have d1 (n : ℕ) : deriv (k n) = fun x => r n * deriv (⇑f) (r n*x) := by
    ext x
    simpa [k, Function.comp_def, mul_comm] using (((hf.differentiable (by norm_num) _).hasDerivAt).comp x ((hasDerivAt_id x).const_mul (r n))).deriv
  have d2 (n : ℕ) (x : ℝ) : deriv (deriv (k n)) x = r n * (deriv (deriv (⇑f)) (r n*x) * r n) := by
    rw [d1]
    simpa using (((hf.deriv'.differentiable_one _).hasDerivAt.comp x ((hasDerivAt_id x).const_mul (r n))).const_mul (r n)).deriv
  have h2 := hf.deriv'.continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := h2.bounded_above_of_compact_support f.hasCompactSupport.deriv.deriv
  refine ⟨⟨k, fun n => hf.comp (by fun_prop), fun n => ?_, fun n x => ?_, fun x => ?_, C, fun n x => ?_, fun x => ?_⟩⟩
  · exact f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (r n) (hr n).ne')
  · simp only [k,Real.norm_eq_abs,abs_of_nonneg f.nonneg]; exact f.le_one
  · have h := hf.continuous.continuousAt.tendsto.comp (hr0.mul_const x)
    have h0 : f 0 = 1 := f.eventuallyEq_one.eq_of_nhds
    simpa [k,h0,Function.comp_def] using h
  · rw [d2, norm_mul, norm_mul, Real.norm_of_nonneg (hr n).le]
    calc
      _ ≤ 1 * (C * 1) := by gcongr <;> first | exact hr1 n | exact hC _ | exact (norm_nonneg _).trans (hC 0)
      _ = _ := by ring
  · simp_rw [d2]
    have H := h2.continuousAt.tendsto.comp (hr0.mul_const x)
    simpa using hr0.mul (H.mul hr0)

lemma mul_lim {α : Type*} [MeasurableSpace α] {m : Measure α} {f : α → ℝ} (hf : Integrable f m)
    {k : ℕ → α → ℝ} (hk : ∀ n, Measurable (k n)) {B c : ℝ} (hb : ∀ n x, ‖k n x‖ ≤ B) (hl : ∀ x, Tendsto (fun n => k n x) atTop (𝓝 c)) :
    Tendsto (fun n => ∫ x, k n x * f x ∂m) atTop (𝓝 (∫ x, c * f x ∂m)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => B * ‖f x‖)
  · exact fun n => (hk n).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact (hf.norm.const_mul B)
  · intro n; filter_upwards with x; rw [norm_mul]; gcongr; exact hb n x
  · filter_upwards with x; exact (hl x).mul_const _

noncomputable abbrev μ (s : Set ℝ) := (volume : Measure ℝ).prod (volume.restrict s)
lemma μmono {s t : Set ℝ} (hst : s ⊆ t) : μ s ≤ μ t :=
  Measure.prod_mono le_rfl (Measure.restrict_mono hst le_rfl)

lemma goodEq (K : Cutoffs) {F : ℝ → ℝ → ℝ} (h : SmoothHeat F) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a ≤ b) (ia : Integrable (F · a)) (ib : Integrable (F · b)) (hi : Integrable F.uncurry (μ (Icc a b))) : (∫ x, F x a) = ∫ x, F x b := by
  have hid n := cutIdentity h (K.smooth n) (K.compact n) ha hb hab
  have A := mul_lim ia (fun n => (K.smooth n).continuous.measurable) K.bdd K.lim
  have B := mul_lim ib (fun n => (K.smooth n).continuous.measurable) K.bdd K.lim
  let w n := deriv (deriv (K.k n))
  have hw n : Measurable (w n) := ((K.smooth n).deriv'.continuous_deriv le_rfl).measurable
  have C := mul_lim hi (fun n => (hw n).comp measurable_fst) (fun n p => K.bdd2 n p.1) (fun p => K.lim2 p.1)
  simp only [zero_mul, integral_zero] at C
  have hol (n : ℕ) : Integrable (fun p : ℝ × ℝ => w n p.1 * F p.1 p.2) (μ (Icc a b)) := by
    apply (hi.norm.const_mul K.B).mono' (((hw n).comp measurable_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with p
    change ‖w n p.1 * F p.1 p.2‖ ≤ K.B * ‖F p.1 p.2‖
    rw [norm_mul]; gcongr; exact K.bdd2 _ _
  have hn (n : ℕ) := integral_prod_symm _ (hol n)
  have E := B.sub A
  simp only [one_mul] at E
  have Q := C.neg
  simp only [neg_zero] at Q
  have H := tendsto_nhds_unique E (Q.congr (fun n => (congrArg Neg.neg (hn n)).trans (hid n).symm))
  linarith

lemma aeMass {F : ℝ → ℝ → ℝ} (hi : Integrable F.uncurry (μ (Icc 0 4))) (h : SmoothHeat F) :
    ∃ m : ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 4), (∫ x, F x t) = m := by
  obtain ⟨K⟩ := exists_cutoffs
  have eqn (a) (ha : a ∈ J) (b) (hb : b ∈ J) (hab : a ≤ b) (ia : Integrable (F · a)) (ib : Integrable (F · b)) := goodEq K h ha hb hab ia ib (hi.mono_measure (μmono (Icc_subset_Icc ha.1.le hb.2.le)))
  let ν := (volume : Measure ℝ).restrict (Icc 0 4)
  have ht : ∀ᵐ t ∂ν, t ∈ J := by
    change ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 4), t ∈ Ioo 0 4
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have good := ht.and hi.prod_left_ae
  have : NeZero ν := ⟨by simp [ν, Measure.restrict_eq_zero, Real.volume_Icc]⟩
  obtain ⟨a,ha,ia⟩ := good.exists
  refine ⟨∫ x, F x a, ?_⟩
  filter_upwards [good] with b hb
  rcases le_total a b with H|H
  · exact (eqn a ha b hb.1 H ia hb.2).symm
  · exact eqn b hb.1 a ha H hb.2 ia

lemma translate {v u} (h : BackwardSolution U U 4 v u) : SmoothHeat (fun x => u (e x)) := by
  constructor
  · change ContDiffOn ℝ 1 (u.uncurry ∘ fun p : ℝ × ℝ => (e p.1,p.2)) _
    apply h.2.1.comp
    · exact ((e.toContinuousLinearEquiv.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    · exact fun p hp => ⟨trivial,hp.2⟩
  · intro t ht
    exact (contDiffOn_univ.mp (h.2.2.1 t ht)).comp e.toContinuousLinearEquiv.contDiff
  · intro x t ht
    have hp := h.2.2.2.1 (e x) trivial t ht
    rw [lap _ (contDiffOn_univ.mp (h.2.2.1 t ht))] at hp
    exact eq_neg_of_add_eq_zero_left hp

lemma transf {v u} (h : BackwardSolution U U 4 v u) : Integrable (fun p : ℝ × ℝ => u (e p.1) p.2) (μ (Icc 0 4)) := by
  have hi := h.2.2.2.2.2.2.2.2
  have he := e.measurePreserving.prod (MeasurePreserving.id (volume.restrict (Icc (0:ℝ) 4)))
  apply he.integrable_comp_of_integrable (g := u.uncurry)
  simpa [U, IntegrableOn, ← Measure.prod_restrict] using hi

lemma obs {u : Space 1 → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hi : Integrable (fun p : ℝ × ℝ => u (e p.1) p.2) (μ (Icc a b))) : observation U u a b = ∫ t in Icc a b, ∫ x : ℝ, u (e x) t := by
  simp only [observation, U, Measure.restrict_univ, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  exact integral_integral_swap hi

lemma mass {v u} (h : BackwardSolution U U 4 v u) : observation U u 1 3 = (1/2)*observation U u 0 4 := by
  have hi := transf h
  obtain ⟨m,hm⟩ := aeMass (F := fun x => u (e x)) hi (translate h)
  have hh : Icc (1:ℝ) 3 ⊆ Icc 0 4 := Icc_subset_Icc (by norm_num) (by norm_num)
  rw [obs (by norm_num) (hi.mono_measure (μmono hh)), obs (by norm_num) hi, integral_congr_ae hm, integral_congr_ae (ae_mono (Measure.restrict_mono hh le_rfl) hm)]
  norm_num [Measure.real,Real.volume_Icc]; ring

open Real
noncomputable def P (t : ℝ) := 20 - 4*t
noncomputable def gauss (x t : ℝ) := - exp (-(x^2) / P t) / sqrt (P t)
lemma gdiff {x t : ℝ} (ht : 0 < P t) {n : WithTop ℕ∞} : ContDiffAt ℝ n gauss.uncurry (x,t) := by
  change ContDiffAt ℝ n (fun p : ℝ × ℝ => -exp (-(p.1 ^ 2) / P p.2) / sqrt (P p.2)) (x,t)
  have hP : ContDiff ℝ n (fun p : ℝ × ℝ => P p.2) := by unfold P; fun_prop
  exact (((contDiffAt_fst.pow 2).neg.div hP.contDiffAt ht.ne').exp.neg).div (hP.contDiffAt.sqrt ht.ne') (sqrt_pos.2 ht).ne'
lemma pdeG {t : ℝ} (ht : 0 < P t) (x : ℝ) : deriv (gauss x) t + deriv (deriv (fun y => gauss y t)) x = 0 := by
  let p := P t
  have hp : p ≠ 0 := ht.ne'
  have hs : sqrt p ≠ 0 := (sqrt_pos.2 ht).ne'
  have ds (y : ℝ) : HasDerivAt (fun z => exp (-(z^2)/p)) (exp (-(y^2)/p) * (-(2*y)/p)) y := by
    convert ((((hasDerivAt_id y).pow 2).neg.div_const p).exp) using 1 <;> simp <;> ring
  have d1 : deriv (fun y => gauss y t) = fun y => -(exp (-(y^2)/p) * (-(2*y)/p)) / sqrt p := by
    funext y
    exact ((ds y).neg.div_const _).deriv
  have d2 := ((((ds x).mul (((hasDerivAt_id x).const_mul 2).neg.div_const p)).neg).div_const (sqrt p)).deriv
  have dp : HasDerivAt P (-4) t := by
    change HasDerivAt (fun x : ℝ => 20 - 4 * id x) (-4) t
    have h : HasDerivAt (fun x : ℝ => 20 - 4 * id x) (-(4 * (1:ℝ))) t := ((hasDerivAt_id t).const_mul (4:ℝ)).const_sub (20:ℝ)
    simpa only [mul_one] using h
  have dt := ((((hasDerivAt_const t (-(x^2))).div dp hp).exp.neg).div (dp.sqrt hp) hs).deriv
  change deriv (gauss x) t = _ at dt
  rw [dt,d1]
  rw [show deriv (fun y => -(exp (-(y^2)/p) * (-(2*y)/p)) / sqrt p) x = _ from d2]
  dsimp only [Pi.div_apply, Pi.neg_apply, id_eq,p]
  have hq := Real.sq_sqrt ht.le
  dsimp only [p] at hp hs
  generalize exp (-(x^2)/P t) = z
  generalize sqrt (P t) = s at hs hq ⊢
  rw [← hq] at hp ⊢
  field_simp <;> ring

lemma envelope {t : ℝ} (ht : t ∈ Icc 0 4) (x : ℝ) : ‖gauss x t‖ ≤ exp (-(1/20:ℝ)*x^2) := by
  have hl : 1 ≤ P t := by dsimp [P]; linarith [ht.2]
  have hu : P t ≤ 20 := by dsimp [P]; linarith [ht.1]
  have hp : 0 < P t := by linarith
  rw [gauss, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (exp_pos _), abs_of_nonneg (sqrt_nonneg _)]
  calc
    _ ≤ exp (-(x^2)/P t) := div_le_self (exp_pos _).le (by simpa using (Real.sqrt_le_sqrt hl))
    _ ≤ _ := Real.exp_le_exp.mpr ((div_le_iff₀ hp).2 (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hu)]))

noncomputable def uG (x : Space 1) (t : ℝ) := gauss (e.symm x) t
lemma Ppos {t : ℝ} (ht : t ≤ 4) : 0 < P t := by dsimp [P]; linarith
lemma sdiff {t : ℝ} (ht : t ≤ 4) : ContDiff ℝ 2 (uG · t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (gdiff (x := e.symm x) (Ppos ht)).comp x (e.symm.toContinuousLinearEquiv.contDiff.contDiffAt.prodMk contDiffAt_const)
lemma Gmeas : Measurable uG.uncurry := by
  change Measurable (fun p : Space 1 × ℝ => -exp (-((e.symm p.1)^2)/P p.2) / sqrt (P p.2))
  unfold P
  have he := e.symm.continuous.measurable
  fun_prop
lemma sqintegr {t : ℝ} (ht : t ∈ Icc 0 4) : Integrable (fun x => uG x t ^ 2) := by
  have hi := e.symm.measurePreserving.integrable_comp_of_integrable (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/20:ℝ)))
  apply hi.mono' (((sdiff ht.2).continuous.pow 2).aestronglyMeasurable)
  filter_upwards with x
  change ‖uG x t ^ 2‖ ≤ exp (-(1/20:ℝ)*(e.symm x)^2)
  rw [norm_pow, pow_two]
  have h := envelope ht (e.symm x)
  have h1 := h.trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)))
  exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans h
lemma GI : IntegrableOn uG.uncurry (U ×ˢ Icc 0 4) ((volume : Measure (Space 1)).prod volume) := by
  have hi := e.symm.measurePreserving.integrable_comp_of_integrable (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/20:ℝ)))
  have ht : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Icc 0 4)) := integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have h := hi.mul_prod ht
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
  apply h.mono' Gmeas.aestronglyMeasurable
  have ht' : ∀ᵐ p : Space 1 × ℝ ∂(volume : Measure (Space 1)).prod (volume.restrict (Icc 0 4)), p.2 ∈ Icc 0 4 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [ht'] with p hp
  change ‖gauss _ _‖ ≤ _ * 1
  rw [mul_one]
  exact envelope hp _

lemma Gsol : BackwardSolution U U 4 (uG · 4) uG := by
  have hj (p : Space 1 × ℝ) (hp : p.2 ≤ 4) {n : WithTop ℕ∞} : ContDiffAt ℝ n uG.uncurry p :=
    (gdiff (x := e.symm p.1) (Ppos hp)).comp p ((e.symm.toContinuousLinearEquiv.contDiff.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd)
  refine ⟨fun p hp => (hj p hp.2.2 (n := 1)).continuousAt.continuousWithinAt, fun p hp => (hj p hp.2.2.le).contDiffWithinAt, fun t ht => (sdiff ht.2.le).contDiffOn, ?_, by simp [U], fun _ _ => rfl, ?_, ?_, GI⟩
  · intro x _ t ht
    obtain ⟨y,rfl⟩ := e.surjective x
    rw [lap _ (sdiff ht.2.le)]
    have hE (z : ℝ) : uG (e z) = gauss z := by unfold uG; rw [e.symm_apply_apply]
    simpa [Function.comp_def,hE] using pdeG (Ppos ht.2.le) y
  · simpa [U] using sqintegr (t := 0) (by constructor <;> norm_num)
  · simpa [U] using sqintegr (t := 4) (by constructor <;> norm_num)

lemma bad : ¬ HasEstimate U U 4 (fun u => ∫ x in U, (u x 4)^2) := by
  rintro ⟨c,hc,h⟩
  have hh := h _ _ Gsol
  have hn : observation U uG 0 4 ≤ 0 := by
    apply integral_nonpos
    intro x
    change (∫ t in 0..4, uG x t) ≤ 0
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 4)]
    apply integral_nonpos
    intro t
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (sqrt_nonneg _)
  have hp : 0 < ∫ x, uG x 4 ^ 2 := by
    apply integral_pos_of_integrable_nonneg_nonzero (f := fun x => uG x 4 ^ 2) (x := (0:Space 1)) ((sdiff (by norm_num : (4:ℝ) ≤ 4)).continuous.pow 2) (sqintegr (by constructor <;> norm_num)) (fun x => sq_nonneg _)
    norm_num [uG, gauss, P]
  simp only [U, Measure.restrict_univ] at hh
  exact hp.not_ge (hh.trans (mul_nonpos_of_nonneg_of_nonpos hc.le hn))
end HeatExample

open HeatExample

theorem OMA.solution : type_of% @OMA.S_mo_302814.main := by
  intro h
  apply bad
  apply (h 1 U U 4 (by decide) isOpen_univ isConnected_univ isOpen_univ univ_nonempty (by rfl) (by norm_num)).2.mpr
  refine ⟨1/2, by norm_num, ?_⟩
  intro v u hu
  change observation U u (4/4) (3*4/4) ≤ (1/2)*observation U u 0 4
  rw [show (4:ℝ)/4 = 1 by norm_num, show (3:ℝ)*4/4 = 3 by norm_num, mass hu]