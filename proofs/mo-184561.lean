import OMAStatements.S_mo_184561

namespace OMA.S_mo_184561.Sol6

open Filter MeasureTheory

theorem part1 (u : ℝ → ℝ) (a b p : ℝ) (hu : ContDiff ℝ 1 u) (hab : a ≤ b) (hp : 1 < p) :
    |u b - u a| ≤ (b - a) ^ (1 - 1 / p) * (∫ s in a..b, |deriv u s| ^ p) ^ (1 / p) := by
  have hd : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hc : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hFTC : ∫ s in a..b, deriv u s = u b - u a :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hd x) (hc.intervalIntegrable _ _)
  rw [← hFTC]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hqp : q.HolderConjugate p := hpq.symm
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := by
    constructor; rw [Measure.restrict_apply_univ]; simp
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hc.abs.continuousOn)
  have hmem1 : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal q) (volume.restrict (Set.Ioc a b)) :=
    memLp_const 1
  have hmem2 : MemLp (fun s => |deriv u s|) (ENNReal.ofReal p) (volume.restrict (Set.Ioc a b)) := by
    refine MemLp.of_bound hc.abs.aestronglyMeasurable C ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall (fun x hx => hC x (Set.Ioc_subset_Icc_self hx))
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg hqp (Eventually.of_forall (fun _ => zero_le_one))
    (Eventually.of_forall (fun s => abs_nonneg (deriv u s))) hmem1 hmem2
  simp only [one_mul, Real.one_rpow] at H
  have h1 : (∫ _ in Set.Ioc a b, (1 : ℝ)) = b - a := by
    simp [hab]
  rw [h1] at H
  have h2 : 1 / q = 1 - 1 / p := by
    rw [one_div, one_div, hpq.one_sub_inv]
  rw [h2] at H
  exact H

theorem tanh_hasDerivAt (k x : ℝ) :
    HasDerivAt (fun s => Real.tanh (k * s)) (k / Real.cosh (k * x) ^ 2) x := by
  have hc : Real.cosh (k * x) ≠ 0 := (Real.cosh_pos _).ne'
  have e : (fun s => Real.tanh (k * s)) = fun s => Real.sinh (k * s) / Real.cosh (k * s) := by
    funext s; rw [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  have h1 : HasDerivAt (fun s => k * s) k x := by simpa using (hasDerivAt_id x).const_mul k
  have hs := (Real.hasDerivAt_sinh (k * x)).comp x h1
  have hco := (Real.hasDerivAt_cosh (k * x)).comp x h1
  have hh := Real.cosh_sq_sub_sinh_sq (k * x)
  refine (hs.div hco hc).congr_deriv ?_
  simp only [Function.comp]
  rw [div_left_inj' (pow_ne_zero 2 hc)]
  linear_combination k * hh

theorem part4 (p : ℝ) : (0 < p → (1 < p ↔ 0 < 1 - 1 / p)) ∧ (1 - 1 / (1 : ℝ) = 0) ∧ (∀ k : ℝ, 0 < k → ∫ x in (0 : ℝ)..1, deriv (fun s => Real.tanh (k * s)) x = Real.tanh k ∧ Real.tanh k < 1 ∧ deriv (fun s => Real.tanh (k * s)) 0 = k) := by
  refine ⟨fun hp => ?_, by norm_num, fun k hk => ?_⟩
  · rw [sub_pos, div_lt_one hp]
  · have hd : ∀ x, deriv (fun s => Real.tanh (k * s)) x = k / Real.cosh (k * x) ^ 2 :=
      fun x => (tanh_hasDerivAt k x).deriv
    refine ⟨?_, Real.tanh_lt_one k, ?_⟩
    · rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (tanh_hasDerivAt k x).differentiableAt)]
      · simp
      · rw [funext hd]
        apply Continuous.intervalIntegrable
        apply Continuous.div continuous_const
        · fun_prop
        · intro x; exact pow_ne_zero _ (Real.cosh_pos _).ne'
    · rw [hd]; simp

end OMA.S_mo_184561.Sol6

open OMA.S_mo_184561.Sol6

theorem OMA.solution : type_of% @OMA.S_mo_184561.main := by
  refine ⟨part1, fun m p lam hlam => ⟨?_, ?_, ?_⟩, fun u a b p hp => ⟨?_, ?_, ?_⟩, part4⟩
  · rw [← Real.rpow_add hlam]; ring_nf
  · exact sub_pos.symm
  · intro h; subst h; simp
  · ring
  · nlinarith [sq_nonneg (a - b)]
  · intro x hu
    have : deriv u = fun _ => b := by
      have e : u = fun s => a + b * s := funext hu
      subst e
      funext s
      simpa using ((hasDerivAt_id s).const_mul b).const_add a |>.deriv
    rw [this]; simp
