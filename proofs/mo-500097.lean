import OMAStatements.S_mo_500097
import Mathlib

-- Credit: @minilozio

/-!
# MathOverflow 500097: the formal statement is false

The predicate `IsMonodromy` tests against functions `φ` with `ContDiff ℝ ⊤ φ` and compact support. In this
Mathlib the smoothness exponent lives in `WithTop ℕ∞`, whose top element means real-analytic, so the only
such `φ` is zero and every bounded operator satisfies the predicate. Multiplication by the coordinate on the
`L²` space of the unit ball has no generalized eigenvectors, so their span is not dense.

This refutes the formalization only (the test functions should be smooth, not analytic); it says nothing
about the question asked in the source.
-/

open MeasureTheory
open scoped ENNReal

/-- A real-analytic function with compact support on the line is identically zero. -/
theorem M500097_zero (φ : EuclideanSpace ℝ (Fin 1) → ℂ) (h1 : ContDiff ℝ ⊤ φ)
    (h2 : HasCompactSupport φ) : φ = 0 := by
  have hne : tsupport φ ≠ Set.univ := h2.isCompact.ne_univ
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 hne
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  have han : AnalyticOnNhd ℝ φ Set.univ := h1.analyticOnNhd
  have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ x) hx
  funext y
  exact h0 (Set.mem_univ y)

/-- Hence every bounded operator satisfies the monodromy predicate. -/
theorem M500097_mon (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    (a : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
    (b : ℝ × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (M : OMA.S_mo_500097.State Ω →L[ℂ] OMA.S_mo_500097.State Ω) :
    OMA.S_mo_500097.IsMonodromy Ω a b M := by
  intro v φ h1 h2 _ hv
  have hφ : φ = 0 := M500097_zero φ h1 h2
  subst hφ
  have hv0 : v = 0 := Lp.eq_zero_iff_ae_eq_zero.2 hv
  subst hv0
  have hsd : ∀ j : Fin 1, OMA.S_mo_500097.spatialDeriv j
      (fun _ : EuclideanSpace ℝ (Fin 1) => (0 : ℂ)) = fun _ => 0 := by
    intro j
    funext x
    simp [OMA.S_mo_500097.spatialDeriv]
  refine ⟨fun _ => 0, continuousOn_const, contDiffOn_const, fun x _ => rfl,
    fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro t _ x _
    simp [hsd]
  · rw [map_zero]
    exact Lp.coeFn_zero _ _ _

/-- The unit ball has a smooth boundary in the sense of the statement. -/
theorem M500097_boundary :
    OMA.S_mo_500097.HasSmoothBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro x hx
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero] at hx
  have hx1 : ‖x‖ = 1 := by simpa using hx
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y => 1 - ‖y‖ ^ 2, ?_, ?_, ?_⟩
  · exact (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
  · intro h0
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) => 1 - ‖y‖ ^ 2)
        (-(2 • innerSL ℝ x)) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
    rw [hd.fderiv] at h0
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L x) h0
    simp [hx1] at h2
  · intro y _
    rw [mem_ball_zero_iff]
    constructor
    · intro hy
      nlinarith [norm_nonneg y]
    · intro hy
      nlinarith [norm_nonneg y]

theorem M500097_memLp :
    MemLp (fun y : EuclideanSpace ℝ (Fin 1) => ((y 0 : ℝ) : ℂ)) ∞
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  refine memLp_top_of_bound ?_ 1 ?_
  · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => ((y 0 : ℝ) : ℂ)) := by fun_prop
    exact hc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [mem_ball_zero_iff] at hy
    have h1 := PiLp.norm_apply_le y 0
    have h2 : ‖((y 0 : ℝ) : ℂ)‖ = ‖y 0‖ := by simp
    rw [h2]
    linarith

/-- The coordinate function as an element of `L∞` of the ball. -/
noncomputable def M500097_g :
    Lp ℂ ∞ (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
  MemLp.toLp (fun y : EuclideanSpace ℝ (Fin 1) => ((y 0 : ℝ) : ℂ)) M500097_memLp

/-- Multiplication by the coordinate function on `L²` of the ball. -/
noncomputable def M500097_M :
    OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) →L[ℂ]
      OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL
    (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) ∞ 2 2 M500097_g

theorem M500097_ae (v : OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :
    ⇑(M500097_M v) =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)]
      fun y => ((y 0 : ℝ) : ℂ) * v y := by
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) M500097_g v
  have h2 := MemLp.coeFn_toLp M500097_memLp
  have h3 : M500097_M v = (ContinuousLinearMap.mul ℂ ℂ).holder 2 M500097_g v := rfl
  rw [h3]
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1]
  simp only [ContinuousLinearMap.mul_apply']
  rw [show M500097_g y = ((y 0 : ℝ) : ℂ) from hy2]

/-- The multiplication operator has no eigenvector. -/
theorem M500097_inj (eig : ℂ)
    (v : OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (h : (M500097_M - eig • 1) v = 0) : v = 0 := by
  have h' : M500097_M v = eig • v := by
    have h0 : M500097_M v - eig • v = 0 := by simpa using h
    exact sub_eq_zero.1 h0
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have h1 := M500097_ae v
  have h2 := Lp.coeFn_smul eig v
  have h3 : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)),
      ((y 0 : ℝ) : ℂ) ≠ eig := by
    apply ae_restrict_of_ae
    have hs : Set.Subsingleton {y : EuclideanSpace ℝ (Fin 1) | ((y 0 : ℝ) : ℂ) = eig} := by
      intro y hy z hz
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact Complex.ofReal_injective (hy.trans hz.symm)
    exact hs.countable.ae_notMem volume
  rw [h'] at h1
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have h4 : eig * v y = ((y 0 : ℝ) : ℂ) * v y := by
    rw [← hy1, hy2]
    simp
  have h5 : (((y 0 : ℝ) : ℂ) - eig) * v y = 0 := by
    rw [sub_mul, h4, sub_self]
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact absurd (sub_eq_zero.1 h6) hy3
  · simpa using h6

/-- Nor any generalized eigenvector. -/
theorem M500097_pow (eig : ℂ) (k : ℕ)
    (v : OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (h : ((M500097_M - eig • 1) ^ k) v = 0) : v = 0 := by
  induction k generalizing v with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ] at h
    exact M500097_inj eig v (ih _ h)

/-- The state space is not trivial. -/
theorem M500097_nontrivial :
    ∃ w : OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1), w ≠ 0 := by
  have hfin : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) Set.univ ≠ ∞ := by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  refine ⟨indicatorConstLp 2 MeasurableSet.univ hfin (1 : ℂ), ?_⟩
  intro h0
  have h1 := indicatorConstLp_coeFn (p := 2)
    (μ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
    (hs := MeasurableSet.univ) (hμs := hfin) (c := (1 : ℂ))
  rw [h0] at h1
  have h2 := Lp.coeFn_zero ℂ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
  have h3 : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)), False := by
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy2] at hy1
    simp at hy1
  have h4 : volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 := by
    simpa using h3
  have h5 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 0 := by
    simpa using h4
  exact (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne' h5

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500097.main) := by
  intro h
  have hd := h 1 one_pos (Metric.ball 0 1) Metric.isOpen_ball
    ((convex_ball _ _).isConnected (Metric.nonempty_ball.2 one_pos)) Metric.isBounded_ball
    M500097_boundary (fun _ => 1) (fun _ => 0) (fun i j => contDiff_const) contDiff_const
    (fun t x => rfl)
    ⟨1, one_pos, by
      intro x _ ξ
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [pow_two]⟩
    M500097_M (M500097_mon _ _ _ _)
  have hspan : Submodule.span ℂ
      {v : OMA.S_mo_500097.State (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) |
        ∃ (eig : ℂ) (k : ℕ), 0 < k ∧ ((M500097_M - eig • 1) ^ k) v = 0} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro v ⟨eig, k, _, hv⟩
    exact M500097_pow eig k v hv
  rw [hspan] at hd
  obtain ⟨w, hw⟩ := M500097_nontrivial
  have hw' := hd w
  rw [Submodule.bot_coe, closure_singleton] at hw'
  exact hw hw'
