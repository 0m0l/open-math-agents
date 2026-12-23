import OMAReductions.R_mo_109443_R1
import Mathlib

/-!
# The complex Poisson kernel in positive dimension

Source: https://mathoverflow.net/questions/109443. Statement by
@samuelmichelich; reduction by @bigdegenenergy (including the use of polar
integration to control a Fourier multiplier).

On the real positive axis, change variables by s ↦ s-c/s and s ↦ c/s
to subordinate the Laplace kernel to Gaussians. Fubini and the Gaussian
Fourier transform reduce the computation to an ordinary Gamma moment.
The identity extends to the right half-plane by holomorphic uniqueness;
a radial exponential majorant controls differentiation under the integral.
-/
open Real Set MeasureTheory Filter
open scoped Real Topology

private theorem gaussCauchy (c : ℝ) (hc : 0 < c) :
    (∫ s in Ioi (0:ℝ), Real.exp (-(s-c/s)^2)) = Real.sqrt Real.pi / 2 := by
  let p := fun s : ℝ => c/s
  let g := fun s : ℝ => Real.exp (-(s-c/s)^2)
  have dp (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt p (-(c/s^2)) (Ioi 0) s := by
    have h := ((hasDerivAt_const s c).div (hasDerivAt_id s) (ne_of_gt hs)).hasDerivWithinAt (s := Ioi 0)
    simpa [p,Pi.div_def,neg_div] using h
  have dq (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun s : ℝ => s-c/s) (1+c/s^2) (Ioi 0) s := by
    simpa [p,Pi.sub_def] using (hasDerivWithinAt_id (s := Ioi 0) s).sub (dp s hs)
  have pinv (s : ℝ) : p (p s) = s := by dsimp [p]; field_simp
  have pim : p '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩; exact div_pos hc hs
    · intro hx; exact ⟨p x,div_pos hc hx,pinv x⟩
  have pi : InjOn p (Ioi 0) := (Function.LeftInverse.injective pinv).injOn
  have pg (s : ℝ) : g (p s) = g s := by
    change Real.exp (-(p s - p (p s))^2) = Real.exp (-(s-p s)^2)
    rw [pinv]; congr 2; ring
  have qinc : StrictMonoOn (fun s : ℝ => s-c/s) (Ioi 0) := by
    intro a ha b hb hab
    have hh := div_le_div_of_nonneg_left hc.le ha hab.le
    linarith
  have qim : (fun s : ℝ => s-c/s) '' Ioi (0:ℝ) = univ := by
    apply eq_univ_of_forall
    intro y
    let w := Real.sqrt (y^2 + 4*c)
    have h : -y < w := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hw : w^2 = y^2 + 4*c := Real.sq_sqrt (by positivity)
    let s := (y+w)/2
    have hs : 0 < s := by dsimp [s]; linarith
    refine ⟨s,hs,?_⟩
    change s-c/s = y
    field_simp
    dsimp [s]
    nlinarith
  let B := fun s : ℝ => (1+c/s^2) * g s
  have jac (s : ℝ) : |1+c/s^2| • Real.exp (-(s-c/s)^2) = B s := by
    rw [abs_of_nonneg (by positivity)]; rfl
  have hi : IntegrableOn B (Ioi 0) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi dq qinc.injOn
      (fun s : ℝ => Real.exp (-s^2))
    rw [qim,integrableOn_univ] at h
    simpa only [jac] using h.mp (by simpa using integrable_exp_neg_mul_sq (b:=1) zero_lt_one)
  have he : (∫ s in Ioi 0, B s) = Real.sqrt Real.pi := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dq qinc.injOn
      (fun s : ℝ => Real.exp (-s^2))
    rw [qim,setIntegral_univ] at h
    simpa only [jac, (show (∫ s : ℝ, Real.exp (-s^2)) = Real.sqrt Real.pi by
      simpa using integral_gaussian (1 : ℝ))] using h.symm
  have hig : IntegrableOn g (Ioi 0) := by
    apply hi.mono' (by dsimp [g]; fun_prop)
    filter_upwards [] with s
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    dsimp [B]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [div_nonneg hc.le (sq_nonneg s)])
  have hdiff : ∀ s, B s - g s = (c/s^2)*g s := by intro s; dsimp [B]; ring
  have he' := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi dp pi g
  rw [pim] at he'
  simp only [abs_neg,abs_of_nonneg (div_nonneg hc.le (sq_nonneg _)), smul_eq_mul,pg, ← hdiff] at he'
  rw [integral_sub hi hig, he] at he'
  change (∫ s in Ioi 0, g s) = _
  linarith

private theorem subord (a ρ : ℝ) (ha : 0 < a) (hρ : 0 ≤ ρ) :
    Real.exp (-a*ρ) = (2/Real.sqrt Real.pi) * ∫ s in Ioi (0:ℝ),
      Real.exp (-s^2) * Real.exp (-(a^2/(4*s^2)) * ρ^2) := by
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  by_cases hr : ρ = 0
  · subst ρ
    have h := integral_gaussian_Ioi (1:ℝ)
    simp at h ⊢
    rw [h]
    field_simp
  let c := a*ρ/2
  have hc : 0 < c := by dsimp [c]; positivity
  have hi := gaussCauchy c hc
  have hprod : (∫ s in Ioi (0:ℝ), Real.exp (-s^2)*Real.exp (-(a^2/(4*s^2))*ρ^2)) =
      Real.exp (-a*ρ) * ∫ s in Ioi (0:ℝ), Real.exp (-(s-c/s)^2) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c]
    field_simp [ne_of_gt (show 0 < s from hs)]
    ring
  rw [hprod,hi]
  field_simp
open OMA.S_mo_109443
open scoped InnerProductSpace

private theorem g_un (n : ℕ) (b : ℝ) (hb : 0 < b) (x : Space n) :
    (∫ ξ : Space n, (Real.exp (-b*‖ξ‖^2) : ℂ) * inversePhase x ξ) =
      ((Real.pi/b)^((n:ℝ)/2) * Real.exp (-‖x‖^2/(4*b)) : ℝ) := by
  have hbc : 0 < (b:ℂ).re := hb
  calc
    _ = ∫ ξ : Space n, Complex.exp (-(b:ℂ) * (‖ξ‖:ℂ)^2 + Complex.I * (⟪x,ξ⟫_ℝ : ℂ)) := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      simp [inversePhase,Complex.exp_add,Complex.ofReal_exp]
    _ = _ := by
      rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hbc]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (div_pos Real.pi_pos hb).le]
      push_cast
      simp [Complex.I_sq]

private theorem radial_coeff (n : ℕ) (a s : ℝ) (ha : 0 < a) (hs : 0 < s) :
    (Real.pi / (a^2/(4*s^2))) ^ ((n:ℝ)/2) = (2*Real.sqrt Real.pi/a)^n * s^n := by
  have h : Real.pi / (a^2/(4*s^2)) = ((2*Real.sqrt Real.pi/a)*s)^2 := by
    field_simp
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [h, ← Real.rpow_natCast_mul (by positivity),show (2:ℕ)*(↑n/2 : ℝ) = (n:ℝ) by ring,
    Real.rpow_natCast,mul_pow]

private theorem gauss_pow_moment (n : ℕ) (b : ℝ) (hb : 0 < b) :
    (∫ s in Ioi (0:ℝ), s^n * Real.exp (-b*s^2)) =
      b ^ (-((n:ℝ)+1)/2) * (1/2) * Real.Gamma (((n:ℝ)+1)/2) := by
  simpa [Real.rpow_two] using integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=(n:ℝ)) two_pos
    (show -1 < (n:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n]) hb

private theorem laplace_radial_real (n : ℕ) (a : ℝ) (ha : 0 < a) (x : Space n) :
    (∫ ξ : Space n, (Real.exp (-a*‖ξ‖) : ℂ) * inversePhase x ξ) =
      ((2/Real.sqrt Real.pi) * (2*Real.sqrt Real.pi/a)^n *
        ((1+‖x‖^2/a^2) ^ (-((n:ℝ)+1)/2) * (1/2) * Real.Gamma (((n:ℝ)+1)/2)) : ℝ) := by
  let b (s : ℝ) := a^2/(4*s^2)
  let C := (2*Real.sqrt Real.pi/a)^n
  let F (s : ℝ) (ξ : Space n) : ℂ :=
    (Real.exp (-s^2)*Real.exp (-b s*‖ξ‖^2) : ℝ) * inversePhase x ξ
  have hbs (s : ℝ) (hs : 0 < s) : 0 < b s := by dsimp [b]; positivity
  have hnorm (s : ℝ) (ξ : Space n) :
      ‖F s ξ‖ = Real.exp (-s^2) * Real.exp (-b s * ‖ξ‖^2) := by
    rw [show ‖F s ξ‖ = ‖((Real.exp (-s^2)*Real.exp (-b s*‖ξ‖^2) : ℝ):ℂ)‖ * ‖inversePhase x ξ‖ from norm_mul _ _]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    simp [inversePhase,Complex.norm_exp,Complex.mul_re]
  have hnint (s : ℝ) (hs : 0 < s) :
      (∫ ξ, ‖F s ξ‖) = C*(s^n*Real.exp (-s^2)) := by
    simp_rw [hnorm]
    rw [integral_const_mul,GaussianFourier.integral_rexp_neg_mul_sq_norm (hbs s hs)]
    rw [finrank_euclideanSpace_fin]
    rw [show (Real.pi/b s)^((n:ℝ)/2) = C*s^n from radial_coeff n a s ha hs]
    ring
  have hmeas : Measurable (Function.uncurry F) := by
    dsimp [F,b,Function.uncurry,inversePhase]
    fun_prop
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
      apply (integrable_norm_iff (hmeas.comp measurable_prodMk_left).aestronglyMeasurable).mp
      change Integrable (fun ξ : Space n => ‖F s ξ‖)
      simp_rw [hnorm]
      apply Integrable.const_mul
      apply Integrable.of_integral_ne_zero
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (hbs s hs)]
      exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos (hbs s hs)) _).ne'
    · have hscalar : IntegrableOn (fun s : ℝ => s^n*Real.exp (-s^2)) (Ioi 0) := by
        apply Integrable.of_integral_ne_zero
        have h := gauss_pow_moment n 1 one_pos
        simp only [neg_one_mul,Real.one_rpow,one_mul] at h
        rw [h]
        positivity
      apply (hscalar.const_mul C).congr
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hs
      exact (hnint s hs).symm
  have hlocal (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) :
      (∫ ξ, F s ξ) = (C * (s^n * Real.exp (-(1+‖x‖^2/a^2)*s^2)) : ℝ) := by
    have he (u : Space n) : F s u =
        (Real.exp (-s^2) : ℂ) * ((Real.exp (-b s*‖u‖^2):ℂ) * inversePhase x u) := by
      unfold F; push_cast; ring
    simp_rw [he]
    rw [integral_const_mul,g_un n (b s) (hbs _ hs) x,←Complex.ofReal_mul]
    congr 1
    rw [show (Real.pi/b s)^((n:ℝ)/2)=C*s^n from radial_coeff n a s ha hs]
    have ee : -s^2 + -(‖x‖^2)/(4*b s) = -(1+‖x‖^2/a^2)*s^2 := by
      dsimp [b]; field_simp [ne_of_gt (show 0 < s from hs),ha.ne']; ring
    rw [←ee,Real.exp_add]; ring
  calc
    _ = (2/Real.sqrt Real.pi : ℝ) * ∫ ξ : Space n, ∫ s in Ioi (0:ℝ), F s ξ := by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [show (∫ s in Ioi 0, F s ξ) =
        (∫ s in Ioi (0:ℝ), Real.exp (-s^2)*Real.exp (-b s*‖ξ‖^2) : ℝ) * inversePhase x ξ by
          simp only [F, integral_mul_const, integral_complex_ofReal]]
      rw [subord a ‖ξ‖ ha (norm_nonneg _)]
      push_cast
      ring
    _ = _ := by
      rw [← integral_integral_swap hF, setIntegral_congr_fun measurableSet_Ioi hlocal,integral_complex_ofReal,
        integral_const_mul, gauss_pow_moment n (1+‖x‖^2/a^2) (by positivity)]
      dsimp only [C]
      push_cast
      ring

private theorem poiss_norm (n : ℕ) (a r : ℝ) (ha : 0 < a) :
    1/(2*Real.pi)^n * ((2/Real.sqrt Real.pi) * (2*Real.sqrt Real.pi/a)^n *
        ((1+r^2/a^2)^(-((n:ℝ)+1)/2) * (1/2) * Real.Gamma (((n:ℝ)+1)/2))) =
      Real.Gamma (((n:ℝ)+1)/2) / Real.pi^(((n:ℝ)+1)/2) * a /
        (a^2+r^2)^(((n:ℝ)+1)/2) := by
  let v := ((n:ℝ)+1)/2
  have hpow (y : ℝ) (hy : 0 < y) : (y^2)^v = y^(n+1) := by
    rw [← Real.rpow_natCast_mul hy.le]
    have h : (2:ℕ) * v = (↑(n+1:ℕ):ℝ) := by dsimp [v]; push_cast; ring
    rw [h, Real.rpow_natCast]
  have hsp := Real.sq_sqrt Real.pi_pos.le
  have hp : Real.pi ^ v = (Real.sqrt Real.pi)^(n+1) := by
    simpa only [hsp] using hpow (Real.sqrt Real.pi) (Real.sqrt_pos.mpr Real.pi_pos)
  have hsum : 0 < a^2 + r^2 := by positivity
  have hbase : 1+r^2/a^2 = (a^2+r^2)/a^2 := by field_simp
  have hfac : (1+r^2/a^2)^(-((n:ℝ)+1)/2) = a^(n+1)/(a^2+r^2)^v := by
    rw [hbase,neg_div,Real.rpow_neg (div_pos hsum (sq_pos_of_pos ha)).le,
      Real.div_rpow hsum.le (sq_nonneg _), inv_div, hpow a ha]
  rw [hfac,hp]
  have hden := (Real.rpow_pos_of_pos hsum v).ne'
  have h : Real.pi ^ n = ((Real.sqrt Real.pi)^n)^2 := calc
    Real.pi^n = ((Real.sqrt Real.pi)^2)^n := congrArg (fun y : ℝ => y^n) hsp.symm
    _ = ((Real.sqrt Real.pi)^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [div_pow, mul_pow, mul_pow, h]
  field_simp [Real.pi_ne_zero,(Real.sqrt_pos.mpr Real.pi_pos).ne',ha.ne',hden]
  ring

private theorem real_axis (n : ℕ) (a : ℝ) (ha : 0 < a) (x : Space n) :
    OMA.S_mo_109443.poissonKernel n (a:ℂ) ‖x‖ =
      (1/(2*Real.pi)^n : ℝ) * ∫ ξ : Space n, inversePhase x ξ*dampedMultiplier 1 (a:ℂ) ξ := by
  have h : (∫ ξ : Space n, inversePhase x ξ*dampedMultiplier 1 (a:ℂ) ξ) =
      ∫ ξ : Space n, (Real.exp (-a*‖ξ‖):ℂ)*inversePhase x ξ := by
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [dampedMultiplier,Real.rpow_one,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
    rw [mul_comm]
  rw [h,laplace_radial_real n a ha x,←Complex.ofReal_mul,poiss_norm n a ‖x‖ ha]
  unfold OMA.S_mo_109443.poissonKernel
  push_cast
  rw [Complex.ofReal_cpow (show 0 ≤ a^2+‖x‖^2 by positivity)]
  push_cast
  rfl

private theorem radial_major (n j : ℕ) [Nontrivial (Space n)] (a : ℝ) (ha : 0 < a) :
    Integrable (fun ξ : Space n => ‖ξ‖^j * Real.exp (-a*‖ξ‖)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure (Space n))
    (f := fun y : ℝ => y^j * Real.exp (-a*y))).mpr
  let m := Module.finrank ℝ (Space n)-1
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (s:=((m+j:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) (m+j)]) one_pos ha
  simpa only [Real.rpow_natCast,pow_add,Real.rpow_one,smul_eq_mul,mul_assoc,m] using h

private theorem right_holo (n : ℕ) [Nontrivial (Space n)] (x : Space n) (z : ℂ)
    (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w => ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 w ξ) z := by
  let F := fun (w : ℂ) (ξ : Space n) => inversePhase x ξ * Complex.exp (-w * (‖ξ‖:ℂ))
  let F' := fun (w : ℂ) (ξ : Space n) => F w ξ * (-(‖ξ‖:ℂ))
  let s := {w : ℂ | z.re / 2 < w.re}
  have hs : s ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
    change z.re/2 < z.re; linarith)
  have hm (w : ℂ) : Continuous (F w) := by dsimp [F,inversePhase]; fun_prop
  have hnorm (w : ℂ) (ξ : Space n) : ‖F w ξ‖ = Real.exp (-w.re*‖ξ‖) := by
    simp [F,inversePhase,Complex.norm_exp,Complex.mul_re]
  have hF : Integrable (F z) := by
    apply (integrable_norm_iff (hm z).aestronglyMeasurable).mp
    simpa only [hnorm,pow_zero,one_mul] using radial_major n 0 z.re hz
  have hF' : AEStronglyMeasurable (F' z) volume := by dsimp [F']; fun_prop
  have hd (ξ : Space n) (w : ℂ) : HasDerivAt (fun w => F w ξ) (F' w ξ) w := by
    have hk := (((hasDerivAt_id w).neg.mul_const (‖ξ‖:ℂ)).cexp).const_mul (inversePhase x ξ)
    simpa [F,F',mul_assoc] using hk
  have hb : ∀ᵐ ξ : Space n ∂volume, ∀ w ∈ s,
      ‖F' w ξ‖ ≤ ‖ξ‖^1 * Real.exp (-(z.re/2)*‖ξ‖) := by
    filter_upwards [] with ξ w hw
    simp only [F',norm_mul,hnorm,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,pow_one]
    rw [mul_comm]
    gcongr
    exact le_of_lt hw
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable) hF hF' hb
    (radial_major n 1 (z.re/2) (by positivity)) (ae_of_all _ fun ξ w _ => hd ξ w)
  simpa [F,dampedMultiplier] using h.2.differentiableAt

private theorem slit_sq {z : ℂ} (hz : 0 < z.re) (r : ℝ) :
    z^2+(r^2:ℝ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    simp only [Complex.add_re,pow_two,Complex.mul_re,him,zero_mul,sub_zero,Complex.ofReal_re]
    nlinarith [sq_pos_of_pos hz,sq_nonneg r]
  · right
    simp only [Complex.add_im,pow_two,Complex.mul_im,Complex.ofReal_im,add_zero]
    rw [mul_comm z.im z.re,←two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hz.ne' him)

private theorem extension (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : 0 < z.re) (x : Space n) :
    OMA.S_mo_109443.poissonKernel n z ‖x‖ = (1/(2*Real.pi)^n : ℝ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 1 z ξ := by
  let : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let U := {w : ℂ | 0 < w.re}
  let P := fun w : ℂ => OMA.S_mo_109443.poissonKernel n w ‖x‖
  let Q := fun w : ℂ => (1/(2*Real.pi)^n : ℝ) * ∫ ξ : Space n,
    inversePhase x ξ * dampedMultiplier 1 w ξ
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hP : AnalyticOnNhd ℂ P U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro w hw
    have hs := slit_sq hw ‖x‖
    have h0 := Complex.slitPlane_ne_zero hs
    have hpow : DifferentiableAt ℂ (fun v : ℂ => (v^2+(‖x‖^2:ℝ))^((((n:ℝ)+1)/2:ℝ):ℂ)) w :=
      (by fun_prop : DifferentiableAt ℂ (fun v : ℂ => v^2+(‖x‖^2:ℝ)) w).cpow_const hs
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun v : ℂ => _ * v / (v^2+(‖x‖^2:ℝ))^((((n:ℝ)+1)/2:ℝ):ℂ)) w
    exact (differentiableAt_const _ |>.mul differentiableAt_id).div hpow
      (Complex.cpow_ne_zero_iff.mpr (Or.inl h0))
  have hQ : AnalyticOnNhd ℂ Q U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro w hw
    exact ((right_holo n x w hw).const_mul _).differentiableWithinAt
  have hcl : (1:ℂ) ∈ closure ({w | P w = Q w} \ {(1:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a := 1+ε/2
    have ha : 1 < a := by dsimp [a]; linarith
    refine ⟨(a:ℂ),⟨real_axis n a (by linarith) x,?_⟩,?_⟩
    · intro hc
      have he : (a:ℂ) = 1 := hc
      have he' : a = 1 := by exact_mod_cast he
      linarith
    · rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num, dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : 1-a<0)]
      dsimp [a]; linarith
  exact hP.eqOn_of_preconnected_of_mem_closure hQ (convex_halfSpace_re_gt 0).isPreconnected
    (by change 0 < (1:ℂ).re; norm_num) hcl hz

theorem OMA.solution : OMA.R_mo_109443_R1.H3 := extension
