import OMAStatements.S_mo_342363
import Mathlib

open OMA.S_mo_342363

private lemma hasDerivAt_ofReal_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
  have h := (Complex.ofRealCLM.hasDerivAt (x := x)).fun_pow 2
  have hv : (2 : ℕ) * (x : ℂ) ^ (2 - 1) * (1 : ℂ) = 2 * (x : ℂ) := by norm_num
  simpa [hv] using h

private lemma hasDerivAt_qWeyl_int (f g : ℝ → ℂ) (x : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t : ℝ => Complex.I * ((t : ℂ) ^ 2 * star (f t) * g t))
      (star (f x) * qWeyl g x - star (qWeyl f x) * g x) x := by
  have hsf : HasDerivAt (fun t : ℝ => star (f t)) (star (deriv f x)) x := by
    have hc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
    simpa [Function.comp_def, Complex.star_def] using hc
  have hqW : ∀ (h : ℝ → ℂ), DifferentiableAt ℝ h x →
      qWeyl h x = Complex.I * ((x : ℂ) ^ 2 * deriv h x + (x : ℂ) * h x) := fun h hh => by
    unfold qWeyl qLeft qRight momOp
    have hd : deriv (fun t : ℝ => (t : ℂ) ^ 2 * h t) x =
        2 * (x : ℂ) * h x + (x : ℂ) ^ 2 * deriv h x :=
      ((hasDerivAt_ofReal_sq x).fun_mul hh.hasDerivAt).deriv
    rw [hd]; ring
  have hprod := (((hasDerivAt_ofReal_sq x).fun_mul hsf).fun_mul hg.hasDerivAt).const_mul Complex.I
  rw [hqW g hg, hqW f hf]
  have hval : Complex.I * ((2 * (x : ℂ) * star (f x) + (x : ℂ) ^ 2 * star (deriv f x)) * g x +
      (x : ℂ) ^ 2 * star (f x) * deriv g x) =
      star (f x) * (Complex.I * ((x : ℂ) ^ 2 * deriv g x + (x : ℂ) * g x)) -
      star (Complex.I * ((x : ℂ) ^ 2 * deriv f x + (x : ℂ) * f x)) * g x := by
    simp only [star_mul, star_add, star_pow, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rwa [hval] at hprod

theorem OMA.solution : type_of% @OMA.S_mo_342363.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Dirac canonical commutation relation [P, X] = i I
    intro f x hf
    unfold momOp posOp
    have hd : deriv (fun t : ℝ => (t : ℂ) * f t) x = f x + (x : ℂ) * deriv f x := by
      have h := (Complex.ofRealCLM.hasDerivAt (x := x)).fun_mul hf.hasDerivAt
      simpa using h.deriv
    rw [hd]
    exact ⟨by ring, by ring⟩
  · -- (2) Exact p x² ordering ambiguity Q_R - Q_L = 2 i X and Weyl form
    intro f x hf
    unfold qWeyl qRight qLeft momOp
    have hd : deriv (fun t : ℝ => (t : ℂ) ^ 2 * f t) x =
        2 * (x : ℂ) * f x + (x : ℂ) ^ 2 * deriv f x :=
      ((hasDerivAt_ofReal_sq x).fun_mul hf.hasDerivAt).deriv
    rw [hd]
    exact ⟨by ring, by ring⟩
  · -- (3) Formal L² self-adjointness of Weyl ordering Q_W
    intro f g a b hab hf hg hfa hfb hga hgb
    have hf_d : Differentiable ℝ f := hf.differentiable (by norm_num)
    have hg_d : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hdfc : Continuous (deriv f) := ((contDiff_succ_iff_deriv (n := 0)).mp hf).2.2.continuous
    have hdgc : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg).2.2.continuous
    have hqW_eq : ∀ (h : ℝ → ℂ), Differentiable ℝ h →
        qWeyl h = fun (x : ℝ) => Complex.I * ((x : ℂ) ^ 2 * deriv h x + (x : ℂ) * h x) :=
      fun h hh => funext fun x => by
        unfold qWeyl qLeft qRight momOp
        have hd : deriv (fun t : ℝ => (t : ℂ) ^ 2 * h t) x =
            2 * (x : ℂ) * h x + (x : ℂ) ^ 2 * deriv h x :=
          ((hasDerivAt_ofReal_sq x).fun_mul (hh x).hasDerivAt).deriv
        rw [hd]; ring
    have hc1 : Continuous (fun x : ℝ => star (f x) * qWeyl g x) := by
      rw [hqW_eq g hg_d]
      exact (continuous_star.comp hf.continuous).mul
        (continuous_const.mul
          (((Complex.continuous_ofReal.pow 2).mul hdgc).add (Complex.continuous_ofReal.mul hg.continuous)))
    have hc2 : Continuous (fun x : ℝ => star (qWeyl f x) * g x) := by
      rw [hqW_eq f hf_d]
      exact (continuous_star.comp
        (continuous_const.mul
          (((Complex.continuous_ofReal.pow 2).mul hdfc).add (Complex.continuous_ofReal.mul hf.continuous)))).mul
        hg.continuous
    have hftc : (∫ x in a..b, (star (f x) * qWeyl g x - star (qWeyl f x) * g x)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_qWeyl_int f g x (hf_d x) (hg_d x))
        ((hc1.sub hc2).intervalIntegrable a b)]
      simp [hfa, hfb, hga, hgb]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b)] at hftc
    exact sub_eq_zero.mp hftc
  · -- (4) Non-symmetry of left ordering Q_L on [0, 1]
    dsimp only
    set f : ℝ → ℂ := fun x => ((x * (1 - x) : ℝ) : ℂ)
    have hderiv : ∀ x : ℝ, deriv f x = ((1 - 2 * x : ℝ) : ℂ) := fun x => by
      have hr : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * x) x := by
        have h := (hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_sub 1)
        have hv : 1 * (1 - x) + x * (-1) = 1 - 2 * x := by ring
        rwa [hv] at h
      have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr
      simpa [f, Function.comp_def] using hc.deriv
    have hdiff_eq : (fun x : ℝ => star (f x) * qLeft f x - star (qLeft f x) * f x) =
        fun x : ℝ => 2 * Complex.I * ((x ^ 3 * (1 - x) * (1 - 2 * x) : ℝ) : ℂ) := funext fun x => by
      unfold qLeft momOp
      rw [hderiv x]
      simp only [f, star_mul, star_pow, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    have hc_r : Continuous (fun x : ℝ => x ^ 3 * (1 - x) * (1 - 2 * x)) := by fun_prop
    have hint_r : (∫ x in (0 : ℝ)..1, x ^ 3 * (1 - x) * (1 - 2 * x)) = -1 / 60 := by
      let F : ℝ → ℝ := fun x => x ^ 4 / 4 - 3 * x ^ 5 / 5 + x ^ 6 / 3
      have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x ^ 3 * (1 - x) * (1 - 2 * x)) x :=
        fun x _ => by
          have h := (((hasDerivAt_pow 4 x).div_const 4).sub
            (((hasDerivAt_pow 5 x).const_mul 3).div_const 5)).add
            ((hasDerivAt_pow 6 x).div_const 3)
          have hv : (4 : ℕ) * x ^ (4 - 1) / 4 - 3 * ((5 : ℕ) * x ^ (5 - 1)) / 5 +
              (6 : ℕ) * x ^ (6 - 1) / 3 = x ^ 3 * (1 - x) * (1 - 2 * x) := by norm_num; ring
          rwa [hv] at h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc_r.intervalIntegrable 0 1)]
      dsimp only [F]; norm_num
    intro heq
    have hzero : (∫ x in (0 : ℝ)..1, (star (f x) * qLeft f x - star (qLeft f x) * f x)) = 0 := by
      have hc1 : Continuous (fun x : ℝ => star (f x) * qLeft f x) := by
        unfold qLeft momOp; simp_rw [hderiv]; dsimp only [f]; fun_prop
      have hc2 : Continuous (fun x : ℝ => star (qLeft f x) * f x) := by
        unfold qLeft momOp; simp_rw [hderiv]; dsimp only [f]; fun_prop
      rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        heq, sub_self]
    rw [hdiff_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, hint_r] at hzero
    have him := congr_arg Complex.im hzero
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_im] at him
    norm_num at him
