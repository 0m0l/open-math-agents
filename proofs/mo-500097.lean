import OMAStatements.S_mo_500097

open OMA.S_mo_500097

namespace OMA.P_mo_500097

open MeasureTheory

lemma smoothBd : HasSmoothBoundary (Metric.ball (0 : Space 1) 1) := by
  intro x hx
  have hx' : x ∈ Metric.sphere (0 : Space 1) 1 := by
    rw [← frontier_ball (0 : Space 1) (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact hx
  have hn : ‖x‖ = 1 := by simpa using hx'
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y => 1 - ‖y‖ ^ 2, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  · have hd : HasFDerivAt (fun y : Space 1 => 1 - ‖y‖ ^ 2) _ x :=
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_sub 1
    rw [hd.fderiv]
    intro h0
    have h1 := DFunLike.congr_fun h0 x
    norm_num [real_inner_self_eq_norm_sq, hn] at h1
  · intro y _
    rw [Metric.mem_ball, dist_zero_right]
    constructor
    · intro hy
      nlinarith [norm_nonneg y]
    · intro hy
      nlinarith [norm_nonneg y]

lemma phi_zero (φ : Space 1 → ℂ) (h1 : ContDiff ℝ ⊤ φ)
    (h3 : tsupport φ ⊆ Metric.ball (0 : Space 1) 1) : φ = 0 := by
  have ha : AnalyticOnNhd ℝ φ Set.univ := h1.analyticOnNhd
  have hz : (EuclideanSpace.single (0 : Fin 1) (2 : ℝ) : Space 1) ∉ tsupport φ := by
    intro hmem
    have h4 := h3 hmem
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_single] at h4
    norm_num at h4
  have he := notMem_tsupport_iff_eventuallyEq.mp hz
  have h5 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) he
  funext x
  exact h5 (Set.mem_univ x)

lemma isMono (M : State (Metric.ball (0 : Space 1) 1) →L[ℂ] State (Metric.ball (0 : Space 1) 1)) :
    IsMonodromy (Metric.ball (0 : Space 1) 1) (fun _ => 1) (fun _ => 0) M := by
  intro v φ h1 _ h3 hv
  have hφ := phi_zero φ h1 h3
  subst hφ
  have hv0 : v = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr hv
  subst hv0
  have hs : ∀ j : Fin 1, spatialDeriv j (fun _ : Space 1 => (0 : ℂ)) = fun _ => 0 := by
    intro j
    funext x
    first
      | simp [spatialDeriv]
      | (unfold spatialDeriv; rw [(hasFDerivAt_const (0 : ℂ) x).fderiv]; rfl)
  refine ⟨fun _ => 0, continuousOn_const, contDiffOn_const, fun x _ => rfl,
    fun t _ x _ => rfl, ?_, ?_⟩
  · intro t _ x _
    simp [hs]
  · rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 _

lemma exists_mul : ∃ M : State (Metric.ball (0 : Space 1) 1) →L[ℂ]
    State (Metric.ball (0 : Space 1) 1), ∀ w : State (Metric.ball (0 : Space 1) 1),
      ⇑(M w) =ᵐ[volume.restrict (Metric.ball (0 : Space 1) 1)]
        fun x => ((x 0 : ℝ) : ℂ) * w x := by
  have hc : Continuous (fun x : Space 1 => ((x 0 : ℝ) : ℂ)) := by
    first
      | fun_prop
      | exact Complex.continuous_ofReal.comp (EuclideanSpace.proj (0 : Fin 1)).continuous
  have gmem : MemLp (fun x : Space 1 => ((x 0 : ℝ) : ℂ)) ⊤
      (volume.restrict (Metric.ball (0 : Space 1) 1)) := by
    refine memLp_top_of_bound hc.aestronglyMeasurable 1 ?_
    refine ae_restrict_of_forall_mem measurableSet_ball (fun x hx => ?_)
    have h1 : ‖x‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hx
    have h2 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    rw [Complex.norm_real]
    linarith
  refine ⟨(ContinuousLinearMap.mul ℂ ℂ).holderL
    (volume.restrict (Metric.ball (0 : Space 1) 1)) ⊤ 2 2 (gmem.toLp _), fun w => ?_⟩
  rw [ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (gmem.toLp _) w,
    gmem.coeFn_toLp] with x h1 h2
  rw [h1, h2, ContinuousLinearMap.mul_apply']

lemma inj_step (M : State (Metric.ball (0 : Space 1) 1) →L[ℂ] State (Metric.ball (0 : Space 1) 1))
    (hM : ∀ w : State (Metric.ball (0 : Space 1) 1),
      ⇑(M w) =ᵐ[volume.restrict (Metric.ball (0 : Space 1) 1)]
        fun x => ((x 0 : ℝ) : ℂ) * w x)
    (eig : ℂ) (w : State (Metric.ball (0 : Space 1) 1))
    (hw : (M - eig • 1) w = 0) : w = 0 := by
  have hw' : M w = eig • w := by
    have h := hw
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply] at h
    exact sub_eq_zero.mp h
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have : Nontrivial (Space 1) :=
    ⟨⟨EuclideanSpace.single 0 1, 0, fun h => by
      have h' := congrArg (fun v : Space 1 => v 0) h
      simp at h'⟩⟩
  have hS : ∀ᵐ x ∂(volume : Measure (Space 1)),
      x ∉ {y : Space 1 | ((y 0 : ℝ) : ℂ) = eig} := by
    refine measure_eq_zero_iff_ae_notMem.mp (Set.Subsingleton.measure_zero ?_ _)
    intro a ha b hb
    have hab : a 0 = b 0 := Complex.ofReal_injective (ha.trans hb.symm)
    refine PiLp.ext (fun i => ?_)
    rw [Fin.fin_one_eq_zero i]
    exact hab
  have h1 := hM w
  rw [hw'] at h1
  filter_upwards [h1, Lp.coeFn_smul eig w, ae_restrict_of_ae hS] with x hx1 hx2 hx3
  have hx4 : ((x 0 : ℝ) : ℂ) ≠ eig := hx3
  have hx5 : eig * w x = ((x 0 : ℝ) : ℂ) * w x := hx2.symm.trans hx1
  have hx6 : (((x 0 : ℝ) : ℂ) - eig) * w x = 0 := by
    linear_combination (-1 : ℂ) * hx5
  rcases mul_eq_zero.mp hx6 with h | h
  · exact absurd (sub_eq_zero.mp h) hx4
  · exact h

lemma ellip : ∃ c > (0 : ℝ), ∀ x ∈ Metric.ball (0 : Space 1) 1, ∀ ξ : Space 1,
    c * ‖ξ‖ ^ 2 ≤ ∑ i : Fin 1, ∑ j : Fin 1,
      (1 : Matrix (Fin 1) (Fin 1) ℝ) i j * ξ i * ξ j := by
  refine ⟨1, one_pos, fun x _ ξ => ?_⟩
  have h1 : ‖ξ‖ ^ 2 = ξ 0 * ξ 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    ring
  simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]
  exact h1.le

end OMA.P_mo_500097

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500097.main) := by
  intro h
  obtain ⟨M, hM⟩ := OMA.P_mo_500097.exists_mul
  have hd := h 1 one_pos (Metric.ball (0 : Space 1) 1) Metric.isOpen_ball
    ((convex_ball (0 : Space 1) 1).isConnected (Metric.nonempty_ball.mpr one_pos))
    Metric.isBounded_ball OMA.P_mo_500097.smoothBd (fun _ => 1) (fun _ => 0)
    (fun i j => contDiff_const) contDiff_const (fun t x => rfl)
    OMA.P_mo_500097.ellip M (OMA.P_mo_500097.isMono M)
  have hS : {v : State (Metric.ball (0 : Space 1) 1) | ∃ (eig : ℂ) (k : ℕ), 0 < k ∧
      ((M - eig • 1) ^ k) v = 0} ⊆ {0} := by
    rintro v ⟨eig, k, _, hk⟩
    have hpow : ∀ n : ℕ, ∀ u : State (Metric.ball (0 : Space 1) 1),
        ((M - eig • 1) ^ n) u = 0 → u = 0 := by
      intro n
      induction n with
      | zero =>
        intro u hu
        rw [pow_zero] at hu
        exact hu
      | succ n ih =>
        intro u hu
        rw [pow_succ] at hu
        exact OMA.P_mo_500097.inj_step M hM eig u (ih _ hu)
    exact hpow k v hk
  have hS' : {v : State (Metric.ball (0 : Space 1) 1) | ∃ (eig : ℂ) (k : ℕ), 0 < k ∧
      ((M - eig • 1) ^ k) v = 0} ⊆
      ((⊥ : Submodule ℂ (State (Metric.ball (0 : Space 1) 1))) :
        Set (State (Metric.ball (0 : Space 1) 1))) := by
    rw [Submodule.bot_coe]
    exact hS
  have hle := Submodule.span_le.mpr hS'
  have hfin : (MeasureTheory.volume.restrict (Metric.ball (0 : Space 1) 1))
      (Metric.ball (0 : Space 1) 1) ≠ ⊤ := by
    rw [MeasureTheory.Measure.restrict_apply_self]
    exact MeasureTheory.measure_ball_lt_top.ne
  have he : (MeasureTheory.indicatorConstLp 2 measurableSet_ball hfin (1 : ℂ) :
      State (Metric.ball (0 : Space 1) 1)) = 0 := by
    have hcl := closure_minimal (fun v hv => (Submodule.mem_bot ℂ).mp (hle hv) :
      ((Submodule.span ℂ {v : State (Metric.ball (0 : Space 1) 1) | ∃ (eig : ℂ) (k : ℕ),
        0 < k ∧ ((M - eig • 1) ^ k) v = 0} : Submodule ℂ _) :
          Set (State (Metric.ball (0 : Space 1) 1))) ⊆ {0}) isClosed_singleton
    exact hcl (hd _)
  have h1 := MeasureTheory.indicatorConstLp_coeFn (p := 2)
    (hs := (measurableSet_ball : MeasurableSet (Metric.ball (0 : Space 1) 1)))
    (hμs := hfin) (c := (1 : ℂ))
  rw [he] at h1
  have h2 := MeasureTheory.Lp.coeFn_zero ℂ 2
    (MeasureTheory.volume.restrict (Metric.ball (0 : Space 1) 1))
  have h0 : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Metric.ball (0 : Space 1) 1)),
      (Metric.ball (0 : Space 1) 1).indicator (fun _ => (1 : ℂ)) x = 0 := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [← hx1, hx2]
    rfl
  rw [MeasureTheory.ae_restrict_iff' measurableSet_ball] at h0
  have h3 : (MeasureTheory.volume : MeasureTheory.Measure (Space 1))
      (Metric.ball (0 : Space 1) 1) = 0 := by
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with x hx hmem
    have h4 := hx hmem
    rw [Set.indicator_of_mem hmem] at h4
    exact one_ne_zero h4
  exact (Metric.measure_ball_pos MeasureTheory.volume (0 : Space 1) one_pos).ne' h3
