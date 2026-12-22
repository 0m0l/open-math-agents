import OMAStatements.S_mo_439218

open OMA.S_mo_439218
open MeasureTheory Set Filter Finset
open scoped BigOperators

namespace OMA.P_mo_439218

lemma expand (m n : ℕ) (x : ℝ) :
    (2 * Real.cos x)^m * Real.cos (n*x) =
      ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ) *
        Real.cos (((2*(j : ℤ) - m + n : ℤ) : ℝ)*x) := by
  have h : ((2 * Real.cos x : ℝ) : ℂ)^m * Complex.exp ((n : ℂ)*x*Complex.I) =
      ∑ j ∈ Finset.range (m+1), (m.choose j : ℂ) *
        Complex.exp (((2*(j : ℤ) - m + n : ℤ) : ℂ)*x*Complex.I) := by
    push_cast
    rw [Complex.two_cos, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ m := by simpa using hj
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    calc
      _ = (m.choose j : ℂ) * (Complex.exp ((j : ℂ)*(x*Complex.I)) *
           Complex.exp ((m-j : ℕ)* (-(x:ℂ)*Complex.I)) * Complex.exp ((n:ℂ)*x*Complex.I)) := by ring
      _ = _ := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 2
        push_cast [Nat.cast_sub hj']
        ring
  have hh := congrArg Complex.re h
  rw [← Complex.ofReal_pow] at hh
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, Complex.exp_re, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.sub_re,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add, add_zero, mul_one,
    Real.exp_zero, one_mul, sub_self] using hh

lemma intcos (z : ℤ) :
    (∫ x in (0:ℝ)..2*Real.pi, Real.cos ((z:ℝ)*x)) =
    if z = 0 then 2*Real.pi else 0 := by
  by_cases hz : z = 0
  · simp [hz]
  simp only [if_neg hz]
  rw [intervalIntegral.integral_comp_mul_left _ (Int.cast_ne_zero.mpr hz), integral_cos]
  have hh : Real.sin ((z:ℝ)*(2*Real.pi)) = 0 := by
    rw [show (z:ℝ)*(2*Real.pi) = ((2*z : ℤ):ℝ)*Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (2*z)
  simp [hh]

lemma intpow (m n : ℕ) :
    (∫ x in (0:ℝ)..2*Real.pi, (2*Real.cos x)^m * Real.cos (n*x)) =
      if m = n+2*((m-n)/2) then 2*Real.pi*(m.choose ((m-n)/2) : ℝ) else 0 := by
  classical
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, intcos]
    split_ifs with h
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m = n+2*k := ⟨(m-n)/2, h⟩
      subst m
      rw [Finset.sum_eq_single k]
      · have he : (2*(k:ℤ) - (n+2*k:ℕ) + n) = 0 := by push_cast; ring
        simp [he, show (n+2*k-n)/2 = k by omega, mul_comm]
      · intro j hj hne
        have he : (2*(j:ℤ) - (n+2*k:ℕ) + n) ≠ 0 := by omega
        simp only [if_neg he, mul_zero]
      · intro hk
        exact (hk (Finset.mem_range.mpr (by omega))).elim
    · apply Finset.sum_eq_zero
      intro j hj
      have he : (2*(j:ℤ) - m + n) ≠ 0 := by
        intro hz
        apply h
        omega
      simp [he]
  · intro j hj
    exact Continuous.intervalIntegrable (by fun_prop) _ _

end OMA.P_mo_439218

open OMA.P_mo_439218

theorem OMA.solution : type_of% @OMA.S_mo_439218.main := by
  classical
  intro f p hp a n
  have hs : ∀ x : ℝ, HasSum (fun m : ℕ => p.coeff m * x^m) (f x) := by
    intro x
    simpa [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm] using
      hp.hasSum_sub (y := x) (by simp)
  have hcoeff (m : ℕ) : iteratedDeriv m f 0 = (m.factorial : ℝ) * p.coeff m := by
    simpa [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.apply_eq_prod_smul_coeff] using
      (hp.factorial_smul (y := (1:ℝ)) m).symm
  let F (m : ℕ) (x : ℝ) := p.coeff m * (a * Real.cos x)^m * Real.cos (n*x)
  let μ := volume.restrict (Set.Ioc (0:ℝ) (2*Real.pi))
  have hpos : (0:ℝ) ≤ 2*Real.pi := by positivity
  have hi : ∀ m : ℕ, Integrable (F m) μ := by
    intro m
    exact (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) 0 (2*Real.pi)).1
  have hb : Summable (fun m : ℕ => ‖p.coeff m * a^m‖) := by
    have hh := p.summable_norm_apply (x := a) (by rw [top_unique hp.r_le]; exact ENNReal.coe_lt_top)
    simpa [FormalMultilinearSeries.apply_eq_prod_smul_coeff, mul_comm] using hh
  have bound (m : ℕ) (x : ℝ) : ‖F m x‖ ≤ ‖p.coeff m * a^m‖ := by
    simp only [F, norm_mul, mul_pow, norm_pow]
    have h1 : ‖Real.cos x‖^m ≤ 1 := pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
    have h2 : ‖Real.cos (n*x)‖ ≤ 1 := by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (n*x)
    calc
      _ = (‖p.coeff m‖ * ‖a‖^m) * (‖Real.cos x‖^m * ‖Real.cos (n*x)‖) := by ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right (by positivity)
        exact mul_le_one₀ h1 (norm_nonneg _) h2
  have hb' : Summable (fun m : ℕ => ∫ x, ‖F m x‖ ∂μ) := by
    apply (hb.mul_right (μ.real Set.univ)).of_nonneg_of_le
    · intro m; exact integral_nonneg (fun _ => norm_nonneg _)
    · intro m
      calc
        _ ≤ ∫ _ : ℝ, ‖p.coeff m * a^m‖ ∂μ :=
          integral_mono (hi m).norm (integrable_const _) (bound m)
        _ = _ := by simp [integral_const, smul_eq_mul, mul_comm]
  have hsum := hasSum_integral_of_summable_integral_norm hi hb'
  have hpoint (x : ℝ) : (∑' m, F m x) = f (a * Real.cos x) * Real.cos (n*x) :=
    ((hs (a*Real.cos x)).mul_right _).tsum_eq
  simp_rw [hpoint] at hsum
  simp only [μ, ← intervalIntegral.integral_of_le hpos] at hsum
  let g (m : ℕ) := ∫ x in (0:ℝ)..2*Real.pi, F m x
  change HasSum g _ at hsum
  have hg (m : ℕ) : g m = (p.coeff m * (a/2)^m) *
      (if m = n+2*((m-n)/2) then 2*Real.pi*(m.choose ((m-n)/2):ℝ) else 0) := by
    dsimp only [g]
    rw [show F m = fun x => (p.coeff m * (a/2)^m) * ((2*Real.cos x)^m * Real.cos (n*x)) by
      funext x
      dsimp [F]
      rw [show a * Real.cos x = (a/2)*(2*Real.cos x) by ring, mul_pow]
      ring]
    -- integral factors
    rw [intervalIntegral.integral_const_mul, intpow]
  have hinj : Function.Injective (fun k : ℕ => n+2*k) := by intro i j h; dsimp at h; omega
  have supp : Function.support g ⊆ Set.range (fun k : ℕ => n+2*k) := by
    intro m hm
    by_contra hn
    have h : m ≠ n+2*((m-n)/2) := by
      intro hh; apply hn; exact ⟨(m-n)/2, hh.symm⟩
    exact hm (by simp [hg, h])
  have hr := hinj.hasSum_range_iff.mp ((hasSum_subtype_iff_of_support_subset supp).mpr hsum)
  apply hr.congr_fun
  intro k
  simp only [Function.comp_apply, hg, hcoeff, show (n+2*k-n)/2 = k by omega, if_pos rfl, if_true]
  have hh := Nat.choose_mul_factorial_mul_factorial (show k ≤ n+2*k by omega)
  rw [show n+2*k-k = n+k by omega] at hh
  have hh' : ((n+2*k).choose k:ℝ) * (k.factorial:ℝ) * ((n+k).factorial:ℝ) = ((n+2*k).factorial:ℝ) := by exact_mod_cast hh
  rw [← hh']
  field_simp
  <;> ring
