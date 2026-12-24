import OMAStatements.S_arxiv_1805_06860
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1805_06860
open scoped FourierTransform
open MeasureTheory

lemma sumdec (F : SchwartzMap ℝ ℂ) (k : ℕ) (α : ℝ) :
    Summable (fun m : ℤ => |(m:ℝ)+α|^k * ‖F ((m:ℝ)+α)‖) := by
  set C := 2^(k+2) * ((Finset.Iic (k+2, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)) F with hC
  have h2 : Summable (fun m : ℤ => (C * (1+|α|)^2) * (1/(m:ℝ)^2)) :=
    (Real.summable_one_div_int_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually h2 ?_
  rw [Filter.eventually_cofinite]
  refine Set.Finite.subset (Set.finite_singleton (0:ℤ)) ?_
  intro m hm
  by_contra h0
  apply hm
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k+2, 0)) (k := k+2) (n := 0) le_rfl le_rfl F ((m:ℝ)+α)
  rw [norm_iteratedFDeriv_zero, ← hC, Real.norm_eq_abs] at h
  have hm0 : (m:ℝ) ≠ 0 := by
    have : m ≠ 0 := by simpa using h0
    exact_mod_cast this
  have hC0 : 0 ≤ C := le_trans (by positivity) h
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, le_div_iff₀ (by positivity)]
  set t := |(m:ℝ)+α| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have h1 : |(m:ℝ)| ≤ (1+|α|) * (1+t) := by
    have : |(m:ℝ)| ≤ t + |α| := by
      have := abs_sub ((m:ℝ)+α) α
      simpa using this
    nlinarith [abs_nonneg α]
  have h3 : (m:ℝ)^2 ≤ (1+|α|)^2 * (1+t)^2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc t^k * ‖F ((m:ℝ)+α)‖ * (m:ℝ)^2
      ≤ (1+t)^k * ‖F ((m:ℝ)+α)‖ * ((1+|α|)^2 * (1+t)^2) := by
        gcongr
        linarith
    _ = ((1+t)^(k+2) * ‖F ((m:ℝ)+α)‖) * (1+|α|)^2 := by ring
    _ ≤ C * (1+|α|)^2 := by gcongr

lemma eq_exp (t : ℝ) : eChar t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold eChar
  congr 1
  push_cast
  ring

lemma ne1 (t : ℝ) : ‖eChar t‖ = 1 := by
  rw [eq_exp, Complex.norm_exp_ofReal_mul_I]

lemma eadd (a b : ℝ) : eChar (a+b) = eChar a * eChar b := by
  unfold eChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma econj (a : ℝ) : star (eChar a) = eChar (-a) := by
  unfold eChar
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

lemma eint (n : ℤ) : eChar n = 1 := by
  unfold eChar
  rw [← Complex.exp_int_mul_two_pi_mul_I n]
  congr 1
  push_cast
  ring

lemma econt : Continuous eChar := by
  unfold eChar
  fun_prop

lemma quasi (α : ℝ) (f : SchwartzMap ℝ ℂ) : Quasiperiodic α (blochProj α f) := by
  intro x k
  unfold blochProj
  rw [← tsum_mul_left]
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr (fun m => ?_)
  simp only [Equiv.coe_addRight]
  rw [← mul_assoc, ← eadd]
  congr 2
  · push_cast
    ring
  · push_cast
    ring

lemma fcoe (f : SchwartzMap ℝ ℂ) : ((𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕 (f : ℝ → ℂ) :=
  SchwartzMap.fourier_coe f

lemma fint (g : ℝ → ℂ) (y : ℝ) : 𝓕 g y = ∫ x : ℝ, eChar (-(x*y)) * g x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
  simp only [smul_eq_mul]
  rw [eq_exp]
  congr 3
  push_cast
  ring

lemma poisson (α : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    blochProj α f x = ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * eChar ((m + α) * x) := by
  let g : C(ℝ, ℂ) := ⟨fun y => eChar (-(α*y)) * f y, (econt.comp (by fun_prop)).mul f.continuous⟩
  have hg : ∀ y, 𝓕 (g : ℝ → ℂ) y = 𝓕 (f : ℝ → ℂ) (y+α) := by
    intro y
    rw [fint, fint]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun v => ?_))
    change eChar (-(v*y)) * (eChar (-(α*v)) * f v) = eChar (-(v*(y+α))) * f v
    rw [← mul_assoc, ← eadd]
    congr 2
    ring
  have h1 : (g : ℝ → ℂ) =O[Filter.cocompact ℝ] (fun x => |x| ^ (-(2:ℝ))) := by
    refine Asymptotics.IsBigO.trans ?_ (f.isBigO_cocompact_rpow (-2))
    refine Asymptotics.isBigO_of_le _ (fun y => ?_)
    change ‖eChar (-(α*y)) * f y‖ ≤ ‖f y‖
    rw [norm_mul, ne1, one_mul]
  have h2 : (𝓕 (g : ℝ → ℂ)) =O[Filter.cocompact ℝ] (fun x => |x| ^ (-(2:ℝ))) := by
    have e : 𝓕 (g : ℝ → ℂ) = (SchwartzMap.compSubConstCLM ℂ (-α) (𝓕 f : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
      funext y
      rw [hg, SchwartzMap.compSubConstCLM_apply, fcoe, sub_neg_eq_add]
    rw [e]
    exact SchwartzMap.isBigO_cocompact_rpow _ (-2)
  have P := Real.tsum_eq_tsum_fourier_of_rpow_decay g.continuous one_lt_two h1 h2 x
  have L : ∑' n : ℤ, g (x + n) = eChar (-(α*x)) * blochProj α f x := by
    unfold blochProj
    rw [← tsum_mul_left]
    refine tsum_congr (fun m => ?_)
    change eChar (-(α*(x+m))) * f (x+m) = _
    rw [← mul_assoc, ← eadd]
    congr 2
    ring
  rw [L] at P
  have : blochProj α f x = eChar (α*x) * (eChar (-(α*x)) * blochProj α f x) := by
    rw [← mul_assoc, ← eadd, add_neg_cancel]
    have := eint 0
    rw [Int.cast_zero] at this
    rw [this, one_mul]
  rw [this, P, ← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  rw [hg, fourier_coe_apply]
  have : Complex.exp (2 * Real.pi * Complex.I * m * x / (1:ℝ)) = eChar (m*x) := by
    unfold eChar
    congr 1
    push_cast
    ring
  rw [this, mul_left_comm, ← eadd]
  congr 2
  ring

lemma sF (α : ℝ) (f : SchwartzMap ℝ ℂ) : Summable (fun m : ℤ => ‖𝓕 (f : ℝ → ℂ) (m + α)‖) := by
  have := sumdec (𝓕 f : SchwartzMap ℝ ℂ) 0 α
  simpa [fcoe] using this

lemma smooth (α : ℝ) (f : SchwartzMap ℝ ℂ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (blochProj α f) := by
  rw [funext (poisson α f)]
  refine contDiff_tsum (𝕜 := ℝ) (f := fun (m : ℤ) (x : ℝ) => 𝓕 (f : ℝ → ℂ) (m + α) * eChar ((m + α) * x)) (v := fun k m => |2*Real.pi|^k * (|(m:ℝ)+α|^k * ‖𝓕 (f : ℝ → ℂ) (m + α)‖)) ?_ ?_ ?_
  · intro m
    unfold eChar
    have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((((m:ℝ)+α)*x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    exact contDiff_const.mul ((contDiff_const.mul this).cexp)
  · intro k _
    refine Summable.mul_left _ ?_
    have := sumdec (𝓕 f : SchwartzMap ℝ ℂ) k α
    simpa [fcoe] using this
  · intro k m x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have e : (fun x : ℝ => 𝓕 (f : ℝ → ℂ) (m + α) * eChar ((m + α) * x)) =
        fun x : ℝ => 𝓕 (f : ℝ → ℂ) (m + α) * Complex.exp ((2 * Real.pi * Complex.I * ((m:ℝ)+α : ℝ)) * x) := by
      funext y
      unfold eChar
      congr 2
      push_cast
      ring
    rw [e]
    have d : ∀ (c a : ℂ) (n : ℕ), iteratedDeriv n (fun x : ℝ => a * Complex.exp (c * x))
        = fun x : ℝ => a * c^n * Complex.exp (c * x) := by
      intro c a n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ, ih]
        funext y
        have h : HasDerivAt (fun x : ℝ => c * (x:ℂ)) c y := by
          simpa using (hasDerivAt_id y).ofReal_comp.const_mul c
        rw [(h.cexp.const_mul (a * c^n)).deriv]
        ring
    rw [d]
    have n1 : ‖Complex.exp ((2 * Real.pi * Complex.I * ((m:ℝ)+α : ℝ)) * x)‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    have n2 : ‖(2 * Real.pi * Complex.I * ((m:ℝ)+α : ℝ) : ℂ)‖ = |2*Real.pi| * |(m:ℝ)+α| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, abs_mul]
      simp
    rw [norm_mul, norm_mul, norm_pow, n1, n2, mul_pow]
    apply le_of_eq
    ring

lemma bdd (α : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ‖blochProj α f x‖ ≤ ∑' m : ℤ, ‖𝓕 (f : ℝ → ℂ) (m + α)‖ := by
  rw [poisson]
  have e : ∀ m : ℤ, ‖𝓕 (f : ℝ → ℂ) (m + α) * eChar ((m + α) * x)‖ = ‖𝓕 (f : ℝ → ℂ) (m + α)‖ := by
    intro m
    rw [norm_mul, ne1, mul_one]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr e)
  simp only [e]
  exact sF α f

lemma recover (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ β in Set.Ico (0 : ℝ) 1, blochProj β f x = f x := by
  unfold blochProj
  have hs : Summable (fun m : ℤ => ‖f (x+m)‖) := by
    have := sumdec f 0 x
    simpa [add_comm] using this
  rw [← integral_tsum_of_summable_integral_norm]
  · rw [tsum_eq_single 0]
    · have e0 : eChar 0 = 1 := by simpa using eint 0
      simp [e0]
    · intro m hm
      rw [integral_mul_const]
      have : ∫ β in Set.Ico (0 : ℝ) 1, eChar (-(m:ℝ) * β) = 0 := by
        rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        set c : ℂ := 2 * Real.pi * Complex.I * ((-m : ℤ) : ℂ) with hc
        have e : (fun β : ℝ => eChar (-(m:ℝ) * β)) = fun β : ℝ => Complex.exp (c * β) := by
          funext β
          unfold eChar
          rw [hc]
          congr 1
          push_cast
          ring
        have c0 : c ≠ 0 := by
          rw [hc]
          exact mul_ne_zero Complex.two_pi_I_ne_zero (by exact_mod_cast neg_ne_zero.2 hm)
        rw [e, integral_exp_mul_complex c0]
        have : Complex.exp (c * ((1:ℝ):ℂ)) = 1 := by
          rw [Complex.ofReal_one, mul_one, hc, mul_comm]
          exact Complex.exp_int_mul_two_pi_mul_I _
        rw [this]
        simp
      rw [this, zero_mul]
  · intro m
    refine Continuous.integrableOn_Icc ?_ |>.mono_set Set.Ico_subset_Icc_self
    exact (econt.comp (by fun_prop)).mul continuous_const
  · simpa [ne1] using hs

lemma hint (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    Integrable (fun x => blochProj α f x * star (g x)) := by
  have hg : Integrable (fun x => star (g x)) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp g.integrable)
  exact hg.bdd_mul (smooth α f).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (bdd α f))

lemma unfold1 (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    innerR (blochProj α f) g = innerAlpha (blochProj α f) (blochProj α g) := by
  unfold innerR innerAlpha
  set h := fun x => blochProj α f x * star (g x) with hh
  have hi : Integrable h := hint α f g
  have A := hi.hasSum_intervalIntegral_comp_add_int
  have B := hi.norm.hasSum_intervalIntegral_comp_add_int
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at A B
  rw [← A.tsum_eq, integral_tsum_of_summable_integral_norm
    (fun n : ℤ => (hi.comp_add_right (n:ℝ)).integrableOn) B.summable]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  have e : ∀ n : ℤ, h (x+n) = blochProj α f x * star (eChar (-(n:ℝ)*α) * g (x+n)) := by
    intro n
    simp only [hh]
    rw [quasi α f x n, star_mul', econj, neg_mul, neg_neg]
    ring
  simp only [e]
  rw [tsum_mul_left, ← tsum_star]
  rfl

lemma sym (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    innerR (blochProj α f) g = innerR f (blochProj α g) := by
  have c : ∀ a b : ℝ → ℂ, innerR a b = star (innerR b a) := by
    intro a b
    unfold innerR
    rw [Complex.star_def, ← integral_conj]
    congr 1
    funext x
    simp [mul_comm]
  have d : ∀ a b : ℝ → ℂ, innerAlpha a b = star (innerAlpha b a) := by
    intro a b
    unfold innerAlpha
    rw [Complex.star_def, ← integral_conj]
    congr 1
    funext x
    simp [mul_comm]
  rw [c f, unfold1, unfold1, d]

lemma parse (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    innerR (blochProj α f) g =
        ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * star (𝓕 (g : ℝ → ℂ) (m + α)) := by
  unfold innerR
  have hg : Integrable (fun x => star (g x)) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp g.integrable)
  simp only [poisson α f, ← tsum_mul_right]
  rw [← integral_tsum_of_summable_integral_norm]
  · refine tsum_congr (fun m => ?_)
    simp only [mul_assoc]
    rw [integral_const_mul]
    congr 1
    rw [fint, Complex.star_def, ← integral_conj]
    congr 1
    funext x
    rw [map_mul, starRingEnd_apply (eChar _), econj, neg_neg, mul_comm x]
  · intro m
    refine hg.bdd_mul (c := ‖𝓕 (f : ℝ → ℂ) (m + α)‖) ?_ (Filter.Eventually.of_forall (fun x => ?_))
    · exact (continuous_const.mul (econt.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, ne1, mul_one]
  · simp only [norm_mul, ne1, mul_one, integral_const_mul]
    exact (sF α f).mul_right _

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06860.main := by
  intro α f g
  refine ⟨OMA_H_S.quasi α f, OMA_H_S.smooth α f, ?_, OMA_H_S.poisson α f, OMA_H_S.recover f,
    OMA_H_S.sym α f g, OMA_H_S.unfold1 α f g, OMA_H_S.parse α f g⟩
  exact ((OMA_H_S.smooth α f).continuous.norm.pow 2).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
