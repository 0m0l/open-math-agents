import OMAStatements.S_mo_342363

open OMA.S_mo_342363

private theorem cast_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
  simpa using! (hasDerivAt_id x).ofReal_comp

private theorem star_deriv {f : ℝ → ℂ} {x : ℝ} {d : ℂ}
    (h : HasDerivAt f d x) : HasDerivAt (fun t => star (f t)) (star d) x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h

private theorem right_formula (f : ℝ → ℂ) (x : ℝ) (h : DifferentiableAt ℝ f x) :
    qRight f x = Complex.I * (2 * (x : ℂ) * f x + (x : ℂ) ^ 2 * deriv f x) := by
  unfold qRight momOp
  have hd := (((cast_deriv x).pow 2).mul h.hasDerivAt).deriv
  change deriv (fun t : ℝ => (t : ℂ) ^ 2 * f t) x = _ at hd
  rw [hd]
  simp only [Pi.pow_apply]
  ring

private theorem weyl_formula (f : ℝ → ℂ) (x : ℝ) (h : DifferentiableAt ℝ f x) :
    qWeyl f x = Complex.I * ((x : ℂ) ^ 2 * deriv f x + (x : ℂ) * f x) := by
  rw [qWeyl, right_formula f x h]
  unfold qLeft momOp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_342363.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f x h
    unfold momOp posOp
    have hd := ((cast_deriv x).mul h.hasDerivAt).deriv
    change deriv (fun t : ℝ => (t : ℂ) * f t) x = _ at hd
    rw [hd]
    constructor <;> ring
  · intro f x h
    refine ⟨?_, weyl_formula f x h⟩
    rw [right_formula f x h]
    unfold qLeft momOp
    ring
  · intro f g a b hab hf hg hfa hfb hga hgb
    have df := hf.differentiable (by norm_num)
    have dg := hg.differentiable (by norm_num)
    let L := fun x : ℝ => star (f x) * qWeyl g x
    let R := fun x : ℝ => star (qWeyl f x) * g x
    have cw (u : ℝ → ℂ) (hu : ContDiff ℝ 1 u) : Continuous (qWeyl u) := by
      have eq : qWeyl u = fun x : ℝ => Complex.I * ((x : ℂ) ^ 2 * deriv u x + (x : ℂ) * u x) :=
        funext fun x => weyl_formula u x ((hu.differentiable (by norm_num)) x)
      rw [eq]
      exact continuous_const.mul
        (((Complex.continuous_ofReal.pow 2).mul (hu.continuous_deriv (by norm_num))).add
          (Complex.continuous_ofReal.mul hu.continuous))
    have hL : Continuous L := hf.continuous.star.mul (cw g hg)
    have hR : Continuous R := (cw f hf).star.mul hg.continuous
    have hd (x : ℝ) : HasDerivAt
        (fun t : ℝ => Complex.I * ((t : ℂ) ^ 2 * star (f t) * g t)) (L x - R x) x := by
      refine (((((cast_deriv x).pow 2).mul (star_deriv (df x).hasDerivAt)).mul
        (dg x).hasDerivAt).const_mul Complex.I).congr_deriv ?_
      simp only [L, R, weyl_formula g x (dg x), weyl_formula f x (df x), star_mul,
        star_add, star_pow, Complex.star_def, map_add, map_mul, map_pow,
        Complex.conj_I, Complex.conj_ofReal, Pi.pow_apply, Pi.mul_apply]
      ring
    change (∫ x in a..b, L x) = ∫ x in a..b, R x
    apply sub_eq_zero.mp
    rw [← intervalIntegral.integral_sub (hL.intervalIntegrable a b)
      (hR.intervalIntegrable a b)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hL.sub hR).intervalIntegrable a b)]
    simp [hfa, hfb]
  · dsimp only
    let f : ℝ → ℂ := fun x => ((x * (1 - x) : ℝ) : ℂ)
    let L := fun x : ℝ => star (f x) * qLeft f x
    let R := fun x : ℝ => star (qLeft f x) * f x
    change (∫ x in (0 : ℝ)..1, L x) ≠ ∫ x in (0 : ℝ)..1, R x
    have fval (x : ℝ) : f x = (x : ℂ) * (1 - (x : ℂ)) := by
      simp [f]
    have fd (x : ℝ) : deriv f x = 1 - 2 * (x : ℂ) := by
      rw [show f = (fun t : ℝ => (t : ℂ) * (1 - (t : ℂ))) from funext fval]
      have hd := ((cast_deriv x).mul ((cast_deriv x).const_sub 1)).deriv
      change deriv (fun t : ℝ => (t : ℂ) * (1 - (t : ℂ))) x = _ at hd
      rw [hd]
      ring
    have fc : Continuous f := Complex.continuous_ofReal.comp
      (continuous_id.mul (continuous_const.sub continuous_id))
    have qc : Continuous (qLeft f) := by
      unfold qLeft momOp
      simp_rw [fd]
      exact (Complex.continuous_ofReal.pow 2).mul
        (continuous_const.mul (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)))
    have hL : Continuous L := fc.star.mul qc
    have hR : Continuous R := qc.star.mul fc
    let F := fun t : ℝ => 2 * Complex.I *
      ((t : ℂ) ^ 4 / 4 - 3 * (t : ℂ) ^ 5 / 5 + (t : ℂ) ^ 6 / 3)
    have hd (x : ℝ) : HasDerivAt F (L x - R x) x := by
      refine ((((((cast_deriv x).pow 4).div_const 4).sub
        ((((cast_deriv x).pow 5).const_mul 3).div_const 5)).add
        (((cast_deriv x).pow 6).div_const 3)).const_mul (2 * Complex.I)).congr_deriv ?_
      simp only [L, R, qLeft, momOp, fd, fval, star_mul, star_sub, star_pow, star_one,
        Complex.star_def, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      ring
    intro he
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((hL.sub hR).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_sub (hL.intervalIntegrable 0 1)
      (hR.intervalIntegrable 0 1), he, sub_self] at hi
    have hF : F 1 - F 0 = -(Complex.I / 30) := by
      norm_num [F] <;> ring
    rw [hF] at hi
    exact (neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (by norm_num))) hi.symm
