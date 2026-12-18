import OMAStatements.S_mo_191383
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter

theorem OMA.x212w7_part1 (μ : ℝ) (u u' : ℝ → ℝ) (hμ : 0 < μ)
    (hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt u (u' t) t)
    (hc : ContinuousOn u' (Set.Ici (0 : ℝ)))
    (ht : Tendsto u atTop (nhds 0))
    (hi : IntegrableOn (fun t => u' t ^ 2 + μ ^ 2 * u t ^ 2) (Set.Ioi (0 : ℝ))) :
    μ * u 0 ^ 2 ≤ ∫ t in Set.Ioi (0 : ℝ), (u' t ^ 2 + μ ^ 2 * u t ^ 2) := by
  have hcu : ContinuousOn u (Set.Ici (0 : ℝ)) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hint : IntegrableOn (fun t => -(2 * μ * u t * u' t)) (Set.Ioi (0 : ℝ)) := by
    refine Integrable.mono' hi ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((((continuousOn_const.mul (hcu.mono Set.Ioi_subset_Ici_self)).mul
        (hc.mono Set.Ioi_subset_Ici_self))).neg)
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · nlinarith [sq_nonneg (u' t - μ * u t)]
      · nlinarith [sq_nonneg (u' t + μ * u t)]
  have heq : ∫ t in Set.Ioi (0 : ℝ), -(2 * μ * u t * u' t) = μ * u 0 ^ 2 := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t => -(μ * u t ^ 2))
      (f' := fun t => -(2 * μ * u t * u' t)) (m := 0) (a := 0)
      (fun t ht => by
        have := (((hd t ht).mul (hd t ht)).const_mul μ).neg
        convert this using 1
        · funext y; simp only [Pi.neg_apply, Pi.mul_apply]; ring
        · ring)
      hint
      (by
        have := (ht.pow 2).const_mul μ
        simpa using this.neg)
    rw [this]; ring
  rw [← heq]
  refine integral_mono hint hi fun t => ?_
  nlinarith [sq_nonneg (u' t + μ * u t)]

theorem OMA.x212w7_part2 (μ g : ℝ) (hμ : 0 < μ) :
    OMA.S_mo_191383.poissonMode μ g 0 = g ∧
      (∫ t in Set.Ioi (0 : ℝ),
        (deriv (OMA.S_mo_191383.poissonMode μ g) t ^ 2 +
          μ ^ 2 * OMA.S_mo_191383.poissonMode μ g t ^ 2)) = μ * g ^ 2 := by
  refine ⟨by simp [OMA.S_mo_191383.poissonMode], ?_⟩
  have hder : ∀ t, deriv (OMA.S_mo_191383.poissonMode μ g) t = g * (Real.exp (-μ * t) * (-μ)) := by
    intro t
    have h1 : HasDerivAt (fun t => -μ * t) (-μ) t := by
      simpa using (hasDerivAt_id t).const_mul (-μ)
    exact (h1.exp.const_mul g).deriv
  have hfun : ∀ t, deriv (OMA.S_mo_191383.poissonMode μ g) t ^ 2 +
      μ ^ 2 * OMA.S_mo_191383.poissonMode μ g t ^ 2 = (2 * μ ^ 2 * g ^ 2) * Real.exp ((-2 * μ) * t) := by
    intro t
    rw [hder]
    unfold OMA.S_mo_191383.poissonMode
    have : Real.exp ((-2 * μ) * t) = Real.exp (-μ * t) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [this]; ring
  simp_rw [hfun]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp
  field_simp

theorem OMA.x212w7_part3 (R : ℝ) (hR : 0 < R) :
    OMA.S_mo_191383.dirichletMode R 0 = 0 ∧
      OMA.S_mo_191383.dirichletMode R R = 0 ∧
      (∫ t in (0 : ℝ)..R, (OMA.S_mo_191383.dirichletMode R t) ^ 2) = R / 2 ∧
      (∫ t in (0 : ℝ)..R, (deriv (OMA.S_mo_191383.dirichletMode R) t) ^ 2) =
        Real.pi ^ 2 / (2 * R) := by
  have hc : Real.pi / R ≠ 0 := div_ne_zero Real.pi_ne_zero hR.ne'
  have hform : ∀ t, OMA.S_mo_191383.dirichletMode R t = Real.sin (Real.pi / R * t) := by
    intro t; unfold OMA.S_mo_191383.dirichletMode; congr 1; ring
  have hder : ∀ t, deriv (OMA.S_mo_191383.dirichletMode R) t =
      Real.pi / R * Real.cos (Real.pi / R * t) := by
    intro t
    have h1 : HasDerivAt (fun t => Real.pi / R * t) (Real.pi / R) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi / R)
    have h2 := h1.sin
    have he : OMA.S_mo_191383.dirichletMode R = fun t => Real.sin (Real.pi / R * t) :=
      funext hform
    rw [he, h2.deriv]; ring
  have hend : Real.pi / R * R = Real.pi := by field_simp
  refine ⟨by simp [OMA.S_mo_191383.dirichletMode], by
    simp [OMA.S_mo_191383.dirichletMode, hR.ne'], ?_, ?_⟩
  · simp_rw [hform]
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) hc, integral_sin_sq]
    rw [mul_zero, hend]
    simp
    field_simp
  · simp_rw [hder, mul_pow]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) hc, integral_cos_sq]
    rw [mul_zero, hend]
    simp
    field_simp

theorem OMA.solution : type_of% @OMA.S_mo_191383.main := by
  refine ⟨fun μ u u' hμ hd hc ht hi => OMA.x212w7_part1 μ u u' hμ hd hc ht hi,
    fun μ g hμ => OMA.x212w7_part2 μ g hμ, fun R hR => OMA.x212w7_part3 R hR, ?_⟩
  intro C hC
  refine ⟨Real.pi ^ 2 / C + 1, by positivity, ?_⟩
  have hR : (0 : ℝ) < Real.pi ^ 2 / C + 1 := by positivity
  obtain ⟨-, -, h1, h2⟩ := OMA.x212w7_part3 _ hR
  rw [h1, h2]
  set R := Real.pi ^ 2 / C + 1 with hRdef
  have hR1 : 1 ≤ R := by have : 0 ≤ Real.pi ^ 2 / C := by positivity
                         linarith
  have hCR : Real.pi ^ 2 < C * R := by
    rw [hRdef, mul_add, mul_div_cancel₀ _ hC.ne']; linarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith
