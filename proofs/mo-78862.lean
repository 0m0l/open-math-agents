import OMAStatements.S_mo_78862

namespace OMA.S_mo_78862

noncomputable section

open Complex Filter MeasureTheory
open scoped Topology

/-- The chain rule that converts each Euler jet equation to a loop equation. -/
theorem euler_pullback {q : ℝ → ℂ} {f : ℂ → ℂ} {t : ℝ} {dq df : ℂ}
    (hq : HasDerivAt q dq t) (hf : HasDerivAt f df (q t)) (hn : q t ≠ 0) :
    HasDerivAt (fun s => f (q s)) (dq / q t * euler f (q t)) t := by
  apply ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hq).congr_deriv
  rw [show euler f (q t) = q t * df by simp [euler, hf.deriv]]
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem local_euler_jets_solve_companion {n : ℕ} {q dq : ℝ → ℂ}
    {coeff : ℝ → Fin (n + 1) → ℂ} {v : ℝ → Fin (n + 1) → ℂ}
    (hq : ∀ t, HasDerivAt q (dq t) t) (hn : ∀ t, q t ≠ 0)
    (hv : LocalEulerJets q coeff v) :
    Solves (fun t w => (dq t / q t) • companion coeff t w) v := by
  intro t
  obtain ⟨f, hd, he, hlast⟩ := hv t
  apply hasDerivAt_pi.mpr
  intro i
  have hi : eulerIter (i.val + 1) f (q t) = companion coeff t (v t) i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [companion] using hlast
    · simpa [companion] using (he j.succ).eq_of_nhds.symm
  change HasDerivAt (fun s => v s i) ((dq t / q t) * companion coeff t (v t) i) t
  rw [← hi]
  exact (euler_pullback (hq t) (hd i).hasDerivAt (hn t)).congr_of_eventuallyEq (he i)

private theorem primitive_derivative {g : ℝ → ℂ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, g s) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

private theorem endpoint_difference {u v : ℝ → ℂ} {g : ℝ → ℂ}
    (hu : ∀ t, HasDerivAt u (g t) t) (hv : ∀ t, HasDerivAt v (g t) t) :
    u 1 - v 1 = u 0 - v 0 := by
  have h (t : ℝ) : HasDerivAt (fun s => u s - v s) 0 t := by
    simpa only [sub_self] using (hu t).fun_sub (hv t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) 1 0

theorem transport_period (α : ℝ → ℂ) (hα : Continuous α)
    (read : E → ℂ) (hr : Continuous read) (A : ℝ → E → E) (x y : ℂ × E) :
    LiftedTransport α read A x y ↔
      ∃ v, Solves A v ∧ v 0 = x.2 ∧ v 1 = y.2 ∧
        y.1 = x.1 + ∫ t in (0 : ℝ)..1, α t * read (v t) := by
  have derivative (v : ℝ → E) (hv : Solves A v) (t : ℝ) :
      HasDerivAt (fun x => ∫ s in (0 : ℝ)..x, α s * read (v s)) (α t * read (v t)) t :=
    primitive_derivative (hα.mul (hr.comp (continuous_iff_continuousAt.mpr
      fun s => (hv s).continuousAt))) t
  constructor
  · rintro ⟨u, v, hu, hv, h0, h1⟩
    have hu0 : u 0 = x.1 := congrArg Prod.fst h0
    have hu1 : u 1 = y.1 := congrArg Prod.fst h1
    refine ⟨v, hv, congrArg Prod.snd h0, congrArg Prod.snd h1, ?_⟩
    have h := endpoint_difference hu (derivative v hv)
    simp only [intervalIntegral.integral_same, sub_zero] at h
    rw [hu0, hu1] at h
    exact sub_eq_iff_eq_add.mp h
  · rintro ⟨v, hv, h0, h1, hperiod⟩
    refine ⟨fun t => x.1 + ∫ s in (0 : ℝ)..t, α s * read (v s), v, ?_, hv, ?_, ?_⟩
    · intro t
      exact (derivative v hv t).const_add x.1
    · exact Prod.ext (by simp) h0
    · exact Prod.ext hperiod.symm h1

theorem quotient_transport (α : ℝ → ℂ) (hα : Continuous α)
    (read : E → ℂ) (hr : Continuous read) (A : ℝ → E → E) (c : ℂ) (x y : E) :
    (∃ d : ℂ, LiftedTransport α read A (c, x) (d, y)) ↔ Transport A x y := by
  constructor
  · rintro ⟨d, u, v, hu, hv, h0, h1⟩
    exact ⟨v, hv, congrArg Prod.snd h0, congrArg Prod.snd h1⟩
  · rintro ⟨v, hv, h0, h1⟩
    refine ⟨c + (∫ t in (0 : ℝ)..1, α t * read (v t)), ?_⟩
    exact (transport_period α hα read hr A _ _).mpr ⟨v, hv, h0, h1, rfl⟩

/-- The period formula for local representatives of the analytically continued
solutions of the factor and composite equations along the same loop. -/
theorem continuation_period {n : ℕ} {q dq u : ℝ → ℂ}
    {coeff : ℝ → Fin (n + 1) → ℂ} {v : ℝ → Fin (n + 1) → ℂ}
    (hq : ∀ t, HasDerivAt q (dq t) t) (hn : ∀ t, q t ≠ 0)
    (hdq : Continuous dq) (hv : LocalEulerJets q coeff v)
    (hu : ∀ t, ∃ f : ℂ → ℂ, DifferentiableAt ℂ f (q t) ∧
      u =ᶠ[𝓝 t] (fun s => f (q s)) ∧ euler f (q t) = v t 0) :
    Transport (fun t w => (dq t / q t) • companion coeff t w) (v 0) (v 1) ∧
      u 1 = u 0 + ∫ t in (0 : ℝ)..1, (dq t / q t) * v t 0 := by
  have hsolve := local_euler_jets_solve_companion hq hn hv
  have hcq : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have hcv : Continuous v := continuous_iff_continuousAt.mpr fun t => (hsolve t).continuousAt
  have hg : Continuous (fun t => (dq t / q t) * v t 0) :=
    (hdq.div hcq hn).mul ((continuous_apply 0).comp hcv)
  have hderiv (t : ℝ) : HasDerivAt u ((dq t / q t) * v t 0) t := by
    obtain ⟨f, hf, he, hEuler⟩ := hu t
    rw [← hEuler]
    exact (euler_pullback (hq t) hf.hasDerivAt (hn t)).congr_of_eventuallyEq he
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hderiv t) (hg.intervalIntegrable 0 1)
  exact ⟨⟨v, hsolve, rfl, rfl⟩, (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)⟩

theorem expPath_deriv (a : ℂ) (t : ℝ) :
    HasDerivAt (expPath a) (a * expPath a t) t := by
  have hlin : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).const_mul a)
  have h := (hasDerivAt_exp (a * (t : ℂ))).hasFDerivAt.restrictScalars ℝ
  apply (h.comp_hasDerivAt t hlin).congr_deriv
  rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  rfl

@[simp] theorem expPath_zero (a : ℂ) : expPath a 0 = 1 := by simp [expPath]

theorem expPath_period_one : expPath period 1 = 1 := by
  simp [expPath, period, Complex.exp_two_pi_mul_I]

theorem circle_properties :
    expPath period 0 = expPath period 1 ∧ (∀ t, expPath period t ≠ 0) ∧
      (∀ t, deriv (expPath period) t / expPath period t = period) := by
  refine ⟨by simp [expPath_period_one], fun t => exp_ne_zero _, ?_⟩
  intro t
  rw [(expPath_deriv period t).deriv]
  exact mul_div_cancel_right₀ period (show expPath period t ≠ 0 from exp_ne_zero _)

/-- The exponent in an Euler factor is multiplied by the logarithmic
derivative of the loop when the equation is pulled back to its parameter. -/
theorem scalar_euler_pullback {a dq : ℂ} {q : ℝ → ℂ} {f : ℂ → ℂ} {t : ℝ}
    (hq : HasDerivAt q dq t) (hn : q t ≠ 0)
    (hf : DifferentiableAt ℂ f (q t)) (h : eulerFactor a f (q t) = 0) :
    HasDerivAt (fun s => f (q s)) (scalar (dq / q t * a) t (f (q t))) t := by
  have he : euler f (q t) = a * f (q t) := sub_eq_zero.mp h
  exact (euler_pullback hq hf.hasDerivAt hn).congr_deriv (by rw [he, scalar, mul_assoc])

private theorem scalar_solution (a : ℂ) {v : ℝ → ℂ} (hv : Solves (scalar a) v) (t : ℝ) :
    v t = v 0 * expPath a t := by
  have hz (s : ℝ) : HasDerivAt (fun u => v u * expPath (-a) u) 0 s := by
    exact ((hv s).mul (expPath_deriv (-a) s)).congr_deriv (by dsimp [scalar]; ring)
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simp only [expPath_zero, mul_one] at h
  have he : expPath (-a) t * expPath a t = 1 := by
    rw [expPath, expPath, ← exp_add]
    simp
  calc
    v t = (v t * expPath (-a) t) * expPath a t := by rw [mul_assoc, he, mul_one]
    _ = v 0 * expPath a t := by rw [h]

theorem scalar_transport (a x y : ℂ) :
    Transport (scalar a) x y ↔ y = x * expPath a 1 := by
  constructor
  · rintro ⟨v, hv, h0, h1⟩
    simpa only [h0, h1] using scalar_solution a hv 1
  · intro h
    refine ⟨fun t => x * expPath a t, ?_, by simp, h.symm⟩
    intro t
    exact ((expPath_deriv a t).const_mul x).congr_deriv (by dsimp [scalar]; ring)

theorem shear_transport (x y : ℂ × ℂ) :
    LiftedTransport (fun _ => period) id (scalar 0) x y ↔
      y = (x.1 + period * x.2, x.2) := by
  rw [transport_period _ continuous_const _ continuous_id]
  constructor
  · rintro ⟨v, hv, h0, h1, h⟩
    have he (t : ℝ) : v t = x.2 := by simpa [expPath, h0] using scalar_solution 0 hv t
    simp only [id_eq, he, intervalIntegral.integral_const, sub_zero, one_smul] at h
    exact Prod.ext h (h1.symm.trans (he 1))
  · intro h
    have hy := congrArg Prod.snd h.symm
    refine ⟨fun _ => x.2, ?_, rfl, hy, ?_⟩
    · intro t
      simpa [scalar] using (hasDerivAt_const t x.2)
    · simpa using congrArg Prod.fst h

theorem identity_transport (x y : ℂ × ℂ) :
    LiftedTransport (fun _ => period) id (scalar period) x y ↔ y = x := by
  constructor
  · rintro ⟨u, v, hu, hv, h0, h1⟩
    have hv0 := congrArg Prod.snd h0
    have hv1 := congrArg Prod.snd h1
    have he : v 1 = v 0 := by
      simpa only [expPath_period_one, mul_one] using scalar_solution period hv 1
    have h := endpoint_difference hu hv
    rw [he] at h
    exact Prod.ext ((congrArg Prod.fst h1).symm.trans
      ((sub_left_inj.mp h).trans (congrArg Prod.fst h0))) (hv1.symm.trans (he.trans hv0))
  · intro h
    subst y
    let v : ℝ → ℂ := fun t => x.2 * expPath period t
    have hv : Solves (scalar period) v := by
      intro t
      exact ((expPath_deriv period t).const_mul x.2).congr_deriv (by dsimp [scalar, v]; ring)
    refine ⟨fun t => x.1 + (v t - x.2), v, ?_, hv, ?_, ?_⟩
    · intro t
      simpa only [scalar, sub_zero, zero_add, id_eq] using
        (hasDerivAt_const t x.1).fun_add ((hv t).fun_sub (hasDerivAt_const t x.2))
    · simp [v]
    · simp [v, expPath_period_one]

/-- In ordinary derivative coordinates the composite is an Euler equation
with a regular singularity: after division by q squared, the first-derivative
coefficient has at most a simple pole, and the constant coefficient is zero.
The reciprocal coordinate has the same form with the exponent negated. -/
theorem euler_composite_formula (a z : ℂ) (f : ℂ → ℂ)
    (hf : DifferentiableAt ℂ (deriv f) z) :
    eulerFactor a (euler f) z =
      z ^ 2 * deriv (deriv f) z + (1 - a) * z * deriv f z := by
  have h : deriv (euler f) z = _ := ((hasDerivAt_id' z).mul hf.hasDerivAt).deriv
  change z * deriv (euler f) z - a * (z * deriv f z) = _
  rw [h]
  ring

end

end OMA.S_mo_78862

open Complex MeasureTheory OMA.S_mo_78862

theorem OMA.solution : type_of% @OMA.S_mo_78862.main := by
  refine ⟨?_, ?_, shear_transport, identity_transport, ?_⟩
  · intro n α hα coeff x y
    exact transport_period α hα _ (continuous_apply 0) _ x y
  · intro x y
    rw [scalar_transport, scalar_transport, expPath_period_one]
    simp [expPath]
  · refine ⟨(0, 1), (period, 1), (shear_transport _ _).mpr (by simp), ?_⟩
    intro h
    have hz : period = 0 := congrArg Prod.fst ((identity_transport _ _).mp h)
    exact (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hz
