import OMAStatements.S_mo_481881

open OMA.S_mo_481881 Complex

namespace MO481881

noncomputable def qq (ε : ℝ) (ζ : ℂ) : ℂ :=
  (ε : ℂ) ^ 2 * (Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ) ^ 2 + 2 * Complex.I

noncomputable def ss (ε : ℝ) (ζ : ℂ) : ℂ := (qq ε ζ) ^ ((2 : ℕ)⁻¹ : ℂ)

lemma qq_sub (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖qq ε ζ - 2 * Complex.I‖ ≤ 25 * ε ^ 2 := by
  have h : qq ε ζ - 2 * Complex.I = (ε : ℂ) ^ 2 * (Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ) ^ 2 := by
    unfold qq; ring
  rw [h, norm_mul, norm_pow, norm_pow]
  have hε' : ‖(ε : ℂ)‖ = ε := by simp [abs_of_pos hε]
  rw [hε']
  have hw : ‖Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖ ≤ 5 := by
    calc ‖Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖
        ≤ ‖Complex.I * (Real.pi : ℂ)‖ + ‖(ε : ℂ) * ζ‖ := norm_add_le _ _
      _ = Real.pi + ε * ‖ζ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, hε']
          simp [abs_of_pos Real.pi_pos]
      _ ≤ 5 := by
          have := Real.pi_lt_four
          nlinarith
  have hw0 : 0 ≤ ‖Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖ := norm_nonneg _
  have : ‖Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖ ^ 2 ≤ 25 := by nlinarith
  nlinarith [sq_nonneg ε]

lemma ss_sq (ε : ℝ) (ζ : ℂ) : (ss ε ζ) ^ 2 = qq ε ζ := by
  unfold ss
  simp

lemma cpow_half_re_nonneg (q : ℂ) (hq : 0 < q.im) : 0 ≤ (q ^ ((2 : ℕ)⁻¹ : ℂ)).re := by
  have hq0 : q ≠ 0 := by
    intro h; rw [h] at hq; simp at hq
  rw [Complex.cpow_def_of_ne_zero hq0, Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  have hy : ((2 : ℕ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [hy]
  have him : (Complex.log q * ((1 / 2 : ℝ) : ℂ)).im = Complex.arg q / 2 := by
    rw [Complex.mul_im]; simp [Complex.log_im]; ring
  rw [him]
  apply Real.cos_nonneg_of_mem_Icc
  have h1 : 0 ≤ Complex.arg q := Complex.arg_nonneg_iff.mpr hq.le
  have h2 := Complex.arg_le_pi q
  constructor <;> linarith [Real.pi_pos]

lemma ss_re_nonneg (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    0 ≤ (ss ε ζ).re := by
  apply cpow_half_re_nonneg
  have h := qq_sub ε ζ hε hε1 hζ
  have h2 : |(qq ε ζ - 2 * Complex.I).im| ≤ ‖qq ε ζ - 2 * Complex.I‖ := Complex.abs_im_le_norm _
  have h3 : (qq ε ζ - 2 * Complex.I).im = (qq ε ζ).im - 2 := by simp
  have h4 : 25 * ε ^ 2 ≤ 1 := by nlinarith
  have := (abs_le.mp (h2.trans h)).1
  linarith

lemma ss_close (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖ss ε ζ - (1 + Complex.I)‖ ≤ 25 * ε ^ 2 := by
  have hre := ss_re_nonneg ε ζ hε hε1 hζ
  have hq := qq_sub ε ζ hε hε1 hζ
  have hfac : (ss ε ζ - (1 + Complex.I)) * (ss ε ζ + (1 + Complex.I)) = qq ε ζ - 2 * Complex.I := by
    have := ss_sq ε ζ
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination this - hI
  have hlow : 1 ≤ ‖ss ε ζ + (1 + Complex.I)‖ := by
    have h1 : |(ss ε ζ + (1 + Complex.I)).re| ≤ ‖ss ε ζ + (1 + Complex.I)‖ := Complex.abs_re_le_norm _
    have h2 : (ss ε ζ + (1 + Complex.I)).re = (ss ε ζ).re + 1 := by simp
    rw [h2, abs_of_nonneg (by linarith)] at h1
    linarith
  have h5 : ‖ss ε ζ - (1 + Complex.I)‖ * ‖ss ε ζ + (1 + Complex.I)‖ ≤ 25 * ε ^ 2 := by
    rw [← norm_mul, hfac]; exact hq
  have h6 := norm_nonneg (ss ε ζ - (1 + Complex.I))
  nlinarith

lemma tanh_sub_one (z : ℂ) (hu : ‖Complex.exp (-2 * z)‖ ≤ 1 / 2) :
    ‖Complex.tanh z - 1‖ ≤ 4 * ‖Complex.exp (-2 * z)‖ := by
  set u := Complex.exp (-2 * z) with hu_def
  have e1 : Complex.exp (-z) = Complex.exp z * u := by
    rw [hu_def, ← Complex.exp_add]; congr 1; ring
  have h1u : (1 + u) ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    rw [this] at hu
    simp at hu
    linarith
  have hez : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
  have hcos : Complex.cosh z = Complex.exp z * (1 + u) / 2 := by
    rw [Complex.cosh, e1]; ring
  have hsin : Complex.sinh z = Complex.exp z * (1 - u) / 2 := by
    rw [Complex.sinh, e1]; ring
  have hc0 : Complex.cosh z ≠ 0 := by
    rw [hcos]; exact div_ne_zero (mul_ne_zero hez h1u) two_ne_zero
  have ht : Complex.tanh z - 1 = -2 * u / (1 + u) := by
    rw [Complex.tanh_eq_sinh_div_cosh, hsin, hcos]
    field_simp
    ring
  rw [ht, norm_div, norm_mul]
  have hn1 : ‖(1 : ℂ) + u‖ ≥ 1 / 2 := by
    have := norm_sub_norm_le (1 : ℂ) (-u)
    have h2 : (1 : ℂ) - -u = 1 + u := by ring
    rw [h2, norm_neg] at this
    simp at this
    linarith
  have hn2 : ‖(-2 : ℂ)‖ = 2 := by simp
  rw [hn2, div_le_iff₀ (by linarith)]
  have := norm_nonneg u
  nlinarith

lemma exp_small (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : 1 / 2 ≤ x) : Real.exp (-x / ε) ≤ 2 * ε := by
  have h1 : 1 / (2 * ε) ≤ x / ε := by
    rw [div_le_div_iff₀ (by positivity) hε]; nlinarith
  have h2 : Real.exp (-x / ε) ≤ Real.exp (-(1 / (2 * ε))) := by
    apply Real.exp_le_exp.mpr
    have : -x / ε = -(x / ε) := by ring
    rw [this]; linarith
  have h3 : 1 / (2 * ε) + 1 ≤ Real.exp (1 / (2 * ε)) := Real.add_one_le_exp _
  have h4 : Real.exp (-(1 / (2 * ε))) = (Real.exp (1 / (2 * ε)))⁻¹ := by
    rw [Real.exp_neg]
  have hpos : 0 < 1 / (2 * ε) := by positivity
  have h5 : (Real.exp (1 / (2 * ε)))⁻¹ ≤ 2 * ε := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (2 * ε)⁻¹ = 1 / (2 * ε) := by rw [one_div]
      _ ≤ Real.exp (1 / (2 * ε)) := by linarith
  linarith

lemma tau_close (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖ss ε ζ * Complex.tanh (ss ε ζ / (2 * ε)) - (1 + Complex.I)‖ ≤ 17 * ε := by
  have hcl := ss_close ε ζ hε hε1 hζ
  have hre : 1 / 2 ≤ (ss ε ζ).re := by
    have h1 : |(ss ε ζ - (1 + Complex.I)).re| ≤ ‖ss ε ζ - (1 + Complex.I)‖ := Complex.abs_re_le_norm _
    have h2 : (ss ε ζ - (1 + Complex.I)).re = (ss ε ζ).re - 1 := by simp
    rw [h2] at h1
    have := (abs_le.mp h1).1
    nlinarith
  have hex : ‖Complex.exp (-2 * (ss ε ζ / (2 * ε)))‖ ≤ 2 * ε := by
    have : -2 * (ss ε ζ / (2 * (ε : ℂ))) = -(ss ε ζ) / (ε : ℂ) := by
      field_simp
    rw [this, Complex.norm_exp]
    have h3 : (-(ss ε ζ) / (ε : ℂ)).re = -(ss ε ζ).re / ε := by
      rw [Complex.div_ofReal_re]; simp
    rw [h3]
    exact exp_small ε hε _ hre
  have ht := tanh_sub_one (ss ε ζ / (2 * ε)) (by linarith)
  have hss : ‖ss ε ζ‖ ≤ 2 := by
    have h1 : ‖ss ε ζ‖ ≤ ‖ss ε ζ - (1 + Complex.I)‖ + ‖(1 + Complex.I)‖ := by
      have := norm_add_le (ss ε ζ - (1 + Complex.I)) (1 + Complex.I)
      simpa using this
    have h2 : ‖(1 + Complex.I)‖ ≤ 3 / 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith
  have hdec : ss ε ζ * Complex.tanh (ss ε ζ / (2 * ε)) - (1 + Complex.I)
      = ss ε ζ * (Complex.tanh (ss ε ζ / (2 * ε)) - 1) + (ss ε ζ - (1 + Complex.I)) := by ring
  rw [hdec]
  calc _ ≤ ‖ss ε ζ * (Complex.tanh (ss ε ζ / (2 * ε)) - 1)‖ + ‖ss ε ζ - (1 + Complex.I)‖ := norm_add_le _ _
    _ ≤ 2 * (4 * (2 * ε)) + 25 * ε ^ 2 := by
        rw [norm_mul]
        have := norm_nonneg (Complex.tanh (ss ε ζ / (2 * ε)) - 1)
        have := norm_nonneg (ss ε ζ)
        nlinarith
    _ ≤ 17 * ε := by nlinarith

noncomputable def PP (ε : ℝ) (ζ : ℂ) : ℂ :=
  (Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ) * Complex.cosh ((ε : ℂ) * ζ / 2) +
    (ss ε ζ / (ε : ℂ) * Complex.tanh (ss ε ζ / (2 * (ε : ℂ)))) * Complex.sinh ((ε : ℂ) * ζ / 2)

noncomputable def gg (ζ : ℂ) : ℂ := Complex.I * (Real.pi : ℂ) + (1 + Complex.I) / 2 * ζ

lemma cosh_sub_one (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖Complex.cosh u - 1‖ ≤ 2 * ‖u‖ := by
  have h1 := Complex.norm_exp_sub_one_le hu
  have h2 := Complex.norm_exp_sub_one_le (x := -u) (by simpa using hu)
  rw [norm_neg] at h2
  have : Complex.cosh u - 1 = ((Complex.exp u - 1) + (Complex.exp (-u) - 1)) / 2 := by
    rw [Complex.cosh]; ring
  rw [this, norm_div]
  have h3 := norm_add_le (Complex.exp u - 1) (Complex.exp (-u) - 1)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ (by norm_num)]
  linarith

lemma sinh_sub_self (u : ℂ) (hu : ‖u‖ ≤ 1) : ‖Complex.sinh u - u‖ ≤ ‖u‖ ^ 2 := by
  have h1 := Complex.norm_exp_sub_one_sub_id_le hu
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := -u) (by simpa using hu)
  rw [norm_neg] at h2
  have : Complex.sinh u - u = ((Complex.exp u - 1 - u) - (Complex.exp (-u) - 1 - -u)) / 2 := by
    rw [Complex.sinh]; ring
  rw [this, norm_div]
  have h3 := norm_sub_le (Complex.exp u - 1 - u) (Complex.exp (-u) - 1 - -u)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this, div_le_iff₀ (by norm_num)]
  linarith

lemma PP_close (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖PP ε ζ - gg ζ‖ ≤ 200 * ε := by
  set u : ℂ := (ε : ℂ) * ζ / 2 with hu
  have hε' : ‖(ε : ℂ)‖ = ε := by simp [abs_of_pos hε]
  have hεne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hun : ‖u‖ ≤ 3 * ε := by
    rw [hu, norm_div, norm_mul, hε']
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [this, div_le_iff₀ (by norm_num)]
    nlinarith
  have hu1 : ‖u‖ ≤ 1 := by linarith
  have hc := cosh_sub_one u hu1
  have hs := sinh_sub_self u hu1
  have hA := tau_close ε ζ hε hε1 hζ
  set A : ℂ := ss ε ζ * Complex.tanh (ss ε ζ / (2 * ε)) - (1 + Complex.I) with hAdef
  set c := Complex.cosh u
  set sh := Complex.sinh u
  have hdec : PP ε ζ - gg ζ = (Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ) * (c - 1) + (ε : ℂ) * ζ
      + A * sh / (ε : ℂ) + (1 + Complex.I) * (sh - u) / (ε : ℂ) := by
    have e1 : ss ε ζ * Complex.tanh (ss ε ζ / (2 * ε)) = A + (1 + Complex.I) := by
      rw [hAdef]; ring
    unfold PP gg
    have e2 : ss ε ζ / (ε : ℂ) * Complex.tanh (ss ε ζ / (2 * (ε : ℂ))) =
        (ss ε ζ * Complex.tanh (ss ε ζ / (2 * (ε : ℂ)))) / (ε : ℂ) := by ring
    rw [e2, e1]
    rw [hu]
    field_simp
    ring
  have hw : ‖Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖ ≤ 5 := by
    calc ‖Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖
        ≤ ‖Complex.I * (Real.pi : ℂ)‖ + ‖(ε : ℂ) * ζ‖ := norm_add_le _ _
      _ = Real.pi + ε * ‖ζ‖ := by
          rw [norm_mul, norm_mul, Complex.norm_I, hε']
          simp [abs_of_pos Real.pi_pos]
      _ ≤ 5 := by
          have := Real.pi_lt_four
          nlinarith
  have hsh : ‖sh‖ ≤ 4 * ε := by
    have : sh = (sh - u) + u := by ring
    calc ‖sh‖ = ‖(sh - u) + u‖ := by rw [← this]
      _ ≤ ‖sh - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 4 * ε := by
          have hu2 : ‖u‖ ^ 2 ≤ 9 * ε ^ 2 := by nlinarith [norm_nonneg u]
          nlinarith
  have h1I : ‖(1 + Complex.I)‖ ≤ 3 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  rw [hdec]
  have t1 : ‖(Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ) * (c - 1)‖ ≤ 30 * ε := by
    rw [norm_mul]
    have := norm_nonneg (c - 1)
    nlinarith
  have t2 : ‖(ε : ℂ) * ζ‖ ≤ 6 * ε := by
    rw [norm_mul, hε']; nlinarith
  have t3 : ‖A * sh / (ε : ℂ)‖ ≤ 68 * ε := by
    rw [norm_div, norm_mul, hε', div_le_iff₀ hε]
    have := norm_nonneg A
    have := norm_nonneg sh
    nlinarith
  have t4 : ‖(1 + Complex.I) * (sh - u) / (ε : ℂ)‖ ≤ 14 * ε := by
    rw [norm_div, norm_mul, hε', div_le_iff₀ hε]
    have := norm_nonneg (sh - u)
    have := norm_nonneg u
    nlinarith
  calc _ ≤ ‖(Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ) * (c - 1)‖ + ‖(ε : ℂ) * ζ‖
        + ‖A * sh / (ε : ℂ)‖ + ‖(1 + Complex.I) * (sh - u) / (ε : ℂ)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 200 * ε := by linarith

lemma cosh_ne_zero_of_re_pos (z : ℂ) (hz : 0 < z.re) : Complex.cosh z ≠ 0 := by
  set u := Complex.exp (-2 * z) with hu_def
  have e1 : Complex.exp (-z) = Complex.exp z * u := by
    rw [hu_def, ← Complex.exp_add]; congr 1; ring
  have hun : ‖u‖ < 1 := by
    rw [hu_def, Complex.norm_exp]
    have : (-2 * z).re = -2 * z.re := by simp
    rw [this]
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h1u : (1 + u) ≠ 0 := by
    intro h
    have : u = -1 := by linear_combination h
    rw [this] at hun
    simp at hun
  have hcos : Complex.cosh z = Complex.exp z * (1 + u) / 2 := by
    rw [Complex.cosh, e1]; ring
  rw [hcos]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero z) h1u) two_ne_zero

lemma qq_im_pos (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    0 < (qq ε ζ).im := by
  have h := qq_sub ε ζ hε hε1 hζ
  have h2 : |(qq ε ζ - 2 * Complex.I).im| ≤ ‖qq ε ζ - 2 * Complex.I‖ := Complex.abs_im_le_norm _
  have h3 : (qq ε ζ - 2 * Complex.I).im = (qq ε ζ).im - 2 := by simp
  have h4 : 25 * ε ^ 2 ≤ 1 := by nlinarith
  have := (abs_le.mp (h2.trans h)).1
  linarith

lemma ss_re_ge (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    1 / 2 ≤ (ss ε ζ).re := by
  have hcl := ss_close ε ζ hε hε1 hζ
  have h1 : |(ss ε ζ - (1 + Complex.I)).re| ≤ ‖ss ε ζ - (1 + Complex.I)‖ := Complex.abs_re_le_norm _
  have h2 : (ss ε ζ - (1 + Complex.I)).re = (ss ε ζ).re - 1 := by simp
  rw [h2] at h1
  have := (abs_le.mp h1).1
  nlinarith

lemma PP_diffAt (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    DifferentiableAt ℂ (PP ε) ζ := by
  have hεne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hq : qq ε ζ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    exact (qq_im_pos ε ζ hε hε1 hζ).ne'
  have hqd : DifferentiableAt ℂ (qq ε) ζ := by unfold qq; fun_prop
  have hs : DifferentiableAt ℂ (ss ε) ζ := by
    unfold ss
    exact hqd.cpow_const hq
  have hre : 0 < (ss ε ζ / (2 * (ε : ℂ))).re := by
    have : ss ε ζ / (2 * (ε : ℂ)) = ss ε ζ / ((2 * ε : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.div_ofReal_re]
    have := ss_re_ge ε ζ hε hε1 hζ
    positivity
  have hc := cosh_ne_zero_of_re_pos _ hre
  have h1 : DifferentiableAt ℂ (fun ζ => ss ε ζ / (2 * (ε : ℂ))) ζ := hs.div_const _
  have h2 : DifferentiableAt ℂ (fun ζ => Complex.sinh (ss ε ζ / (2 * (ε : ℂ)))) ζ := h1.csinh
  have h3 : DifferentiableAt ℂ (fun ζ => Complex.cosh (ss ε ζ / (2 * (ε : ℂ)))) ζ := h1.ccosh
  have h4 : DifferentiableAt ℂ (fun ζ : ℂ => Complex.sinh ((ε : ℂ) * ζ / 2)) ζ := by fun_prop
  unfold PP
  simp only [Complex.tanh_eq_sinh_div_cosh]
  refine DifferentiableAt.add (by fun_prop) ?_
  exact ((hs.div_const _).mul (h2.div h3 hc)).mul h4

lemma exists_zero (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 6 ∧ PP ε ζ = 0 := by
  set ζ0 : ℂ := -(Real.pi : ℂ) * (1 + Complex.I) with hζ0
  have hg0 : gg ζ0 = 0 := by
    unfold gg
    rw [hζ0]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(Real.pi : ℂ) / 2) * hI
  have h1I : ‖(1 + Complex.I)‖ ≤ 3 / 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1I' : 1 ≤ ‖(1 + Complex.I)‖ := by
    have := Complex.abs_re_le_norm (1 + Complex.I)
    simpa using this
  have hζ0n : ‖ζ0‖ ≤ 5 := by
    rw [hζ0, norm_mul, norm_neg]
    have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
    rw [this]
    have := Real.pi_lt_d2
    have := Real.pi_pos
    nlinarith
  have hball : ∀ z, z ∈ Metric.closedBall ζ0 1 → ‖z‖ ≤ 6 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have : ‖z‖ ≤ ‖z - ζ0‖ + ‖ζ0‖ := by
      have := norm_add_le (z - ζ0) ζ0
      simpa using this
    linarith
  by_contra hno
  push Not at hno
  have hne : ∀ z ∈ Metric.closedBall ζ0 1, PP ε z ≠ 0 := fun z hz => hno z (hball z hz)
  have hdiff : DifferentiableOn ℂ (fun z => (PP ε z)⁻¹) (closure (Metric.ball ζ0 1)) := by
    rw [closure_ball ζ0 one_ne_zero]
    intro z hz
    exact ((PP_diffAt ε z hε hε1 (hball z hz)).inv (hne z hz)).differentiableWithinAt
  obtain ⟨z, hzf, hzmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball) (Metric.nonempty_ball.mpr one_pos) hdiff.diffContOnCl
  rw [frontier_ball ζ0 one_ne_zero] at hzf
  have hz1 : ‖z - ζ0‖ = 1 := by
    rw [Metric.mem_sphere, dist_eq_norm] at hzf; exact hzf
  have hζ0cl : ζ0 ∈ closure (Metric.ball ζ0 1) := by
    rw [closure_ball ζ0 one_ne_zero]; exact Metric.mem_closedBall_self zero_le_one
  have hmax := hzmax hζ0cl
  simp only [Function.comp, norm_inv] at hmax
  have hzb : z ∈ Metric.closedBall ζ0 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hz1.le
  have hz6 := hball z hzb
  have hζ06 : ‖ζ0‖ ≤ 6 := by linarith
  have hPz := PP_close ε z hε hε1 hz6
  have hP0 := PP_close ε ζ0 hε hε1 hζ06
  rw [hg0, sub_zero] at hP0
  have hgz : ‖gg z‖ = ‖(1 + Complex.I)‖ / 2 := by
    have : gg z = gg z - gg ζ0 := by rw [hg0, sub_zero]
    rw [this]
    have h2 : gg z - gg ζ0 = (1 + Complex.I) / 2 * (z - ζ0) := by unfold gg; ring
    rw [h2, norm_mul, hz1, norm_div]
    simp
  have hPzlow : ‖gg z‖ - 200 * ε ≤ ‖PP ε z‖ := by
    have := norm_sub_norm_le (gg z) (PP ε z)
    rw [norm_sub_rev] at this
    linarith
  have hpz : 0 < ‖PP ε z‖ := norm_pos_iff.mpr (hne z hzb)
  have hp0 : 0 < ‖PP ε ζ0‖ := norm_pos_iff.mpr (hne ζ0 (Metric.mem_closedBall_self zero_le_one))
  have hmax' : ‖PP ε ζ0‖⁻¹ ≤ ‖PP ε z‖⁻¹ := hmax
  rw [inv_le_inv₀ hp0 hpz] at hmax'
  linarith

lemma hd_lin (a b : ℂ) (x : ℝ) : HasDerivAt (fun x : ℝ => a * (x : ℂ) + b) a x := by
  have := (((hasDerivAt_id x).ofReal_comp).const_mul a).add_const b
  simpa using this

lemma hd_cosh (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.cosh (a * (x : ℂ) + b)) (Complex.sinh (a * (x : ℂ) + b) * a) x :=
by
  have h := (Complex.hasDerivAt_cosh (a * (x : ℂ) + b)).scomp x (hd_lin a b x)
  rw [smul_eq_mul, mul_comm] at h
  exact h

lemma hd_sinh (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.sinh (a * (x : ℂ) + b)) (Complex.cosh (a * (x : ℂ) + b) * a) x :=
by
  have h := (Complex.hasDerivAt_sinh (a * (x : ℂ) + b)).scomp x (hd_lin a b x)
  rw [smul_eq_mul, mul_comm] at h
  exact h

lemma eigen_data (ε : ℝ) (ζ : ℂ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6)
    (hP : PP ε ζ = 0) :
    ∃ (lam : ℂ) (f g : ℝ → ℂ), -(25 * ε ^ 2) ≤ lam.re ∧ f 0 ≠ 0 ∧
      (∀ x : ℝ, HasDerivAt f (g x) x) ∧ Continuous f ∧ Continuous g ∧ g 0 = 0 ∧ g 1 = 0 ∧
      (∀ x : ℝ, 0 < x → x < 1 → x ≠ 1 / 2 →
        HasDerivAt g ((lam - Complex.I * (V x : ℂ)) / (ε : ℂ) ^ 2 * f x) x) := by
  have hεne : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set w : ℂ := Complex.I * (Real.pi : ℂ) + (ε : ℂ) * ζ with hw
  set μ : ℂ := ss ε ζ / (ε : ℂ) with hμ
  have hqq : qq ε ζ = (ε : ℂ) ^ 2 * w ^ 2 + 2 * Complex.I := rfl
  have hμ2 : μ ^ 2 = w ^ 2 + 2 * Complex.I / (ε : ℂ) ^ 2 := by
    rw [hμ, div_pow, ss_sq, hqq]
    field_simp
  have hμre : 0 < (μ / 2).re := by
    have : μ / 2 = ss ε ζ / ((2 * ε : ℝ) : ℂ) := by rw [hμ]; push_cast; field_simp
    rw [this, Complex.div_ofReal_re]
    have := ss_re_ge ε ζ hε hε1 hζ
    positivity
  have hcμ : Complex.cosh (μ / 2) ≠ 0 := cosh_ne_zero_of_re_pos _ hμre
  set B : ℂ := Complex.cosh (w / 2) / Complex.cosh (μ / 2) with hB
  -- matching condition
  have hsinw : Complex.sinh (w / 2) = Complex.I * Complex.cosh ((ε : ℂ) * ζ / 2) := by
    have : w / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (ε : ℂ) * ζ / 2 := by
      rw [hw]; push_cast; ring
    rw [this, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have hcosw : Complex.cosh (w / 2) = Complex.I * Complex.sinh ((ε : ℂ) * ζ / 2) := by
    have : w / 2 = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (ε : ℂ) * ζ / 2 := by
      rw [hw]; push_cast; ring
    rw [this, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp
  have hmatch : w * Complex.sinh (w / 2) = -(B * μ * Complex.sinh (μ / 2)) := by
    have hP' : w * Complex.cosh ((ε : ℂ) * ζ / 2) +
        μ * (Complex.sinh (μ / 2) / Complex.cosh (μ / 2)) * Complex.sinh ((ε : ℂ) * ζ / 2) = 0 := by
      have e1 : ss ε ζ / (2 * (ε : ℂ)) = μ / 2 := by rw [hμ]; field_simp
      unfold PP at hP
      rw [e1, Complex.tanh_eq_sinh_div_cosh] at hP
      exact hP
    rw [hsinw, hB, hcosw]
    linear_combination Complex.I * hP'

  obtain ⟨lam, hlam⟩ : ∃ lam : ℂ, lam = Complex.I + (ε : ℂ) ^ 2 * w ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℂ, f = fun x : ℝ => if x ≤ 1 / 2 then Complex.cosh (w * (x : ℂ) + 0)
      else B * Complex.cosh ((-μ) * (x : ℂ) + μ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun x : ℝ => if x ≤ 1 / 2 then w * Complex.sinh (w * (x : ℂ) + 0)
      else -(B * μ * Complex.sinh ((-μ) * (x : ℂ) + μ)) := ⟨_, rfl⟩
  have hfL : ∀ x : ℝ, x ≤ 1 / 2 → f x = Complex.cosh (w * (x : ℂ) + 0) := by
    intro x hx; rw [hf]; simp only [if_pos hx]
  have hfR : ∀ x : ℝ, 1 / 2 < x → f x = B * Complex.cosh ((-μ) * (x : ℂ) + μ) := by
    intro x hx; rw [hf]; simp only [if_neg (not_le.mpr hx)]
  have hgL : ∀ x : ℝ, x ≤ 1 / 2 → g x = w * Complex.sinh (w * (x : ℂ) + 0) := by
    intro x hx; rw [hg]; simp only [if_pos hx]
  have hgR : ∀ x : ℝ, 1 / 2 < x → g x = -(B * μ * Complex.sinh ((-μ) * (x : ℂ) + μ)) := by
    intro x hx; rw [hg]; simp only [if_neg (not_le.mpr hx)]
  have hval : Complex.cosh (w * ((1 / 2 : ℝ) : ℂ) + 0) = B * Complex.cosh ((-μ) * ((1 / 2 : ℝ) : ℂ) + μ) := by
    have e1 : w * ((1 / 2 : ℝ) : ℂ) + 0 = w / 2 := by push_cast; ring
    have e2 : (-μ) * ((1 / 2 : ℝ) : ℂ) + μ = μ / 2 := by push_cast; ring
    rw [e1, e2, hB]; field_simp
  have hgval : w * Complex.sinh (w * ((1 / 2 : ℝ) : ℂ) + 0) =
      -(B * μ * Complex.sinh ((-μ) * ((1 / 2 : ℝ) : ℂ) + μ)) := by
    have e1 : w * ((1 / 2 : ℝ) : ℂ) + 0 = w / 2 := by push_cast; ring
    have e2 : (-μ) * ((1 / 2 : ℝ) : ℂ) + μ = μ / 2 := by push_cast; ring
    rw [e1, e2]; exact hmatch
  have hder : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    rcases lt_trichotomy x (1 / 2) with hx | hx | hx
    · have hev : f =ᶠ[nhds x] fun y => Complex.cosh (w * (y : ℂ) + 0) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => hfL y (le_of_lt hy)
      refine ((hd_cosh w 0 x).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hgL x hx.le]; ring
    · subst hx
      have h1 : HasDerivWithinAt f (g (1 / 2)) (Set.Iic (1 / 2)) (1 / 2) := by
        refine (((hd_cosh w 0 (1 / 2)).hasDerivWithinAt (s := Set.Iic (1 / 2))).congr
          (fun y hy => hfL y hy) (hfL _ le_rfl)).congr_deriv ?_
        rw [hgL _ le_rfl]; ring
      have h2 : HasDerivWithinAt f (g (1 / 2)) (Set.Ici (1 / 2)) (1 / 2) := by
        have hR : ∀ y : ℝ, y ∈ Set.Ici (1 / 2 : ℝ) → f y = B * Complex.cosh ((-μ) * (y : ℂ) + μ) := by
          intro y hy
          rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with h | h
          · subst h; rw [hfL _ le_rfl]; exact hval
          · exact hfR y h
        refine ((((hd_cosh (-μ) μ (1 / 2)).const_mul B).hasDerivWithinAt (s := Set.Ici (1 / 2))).congr
          hR (hR _ (Set.mem_Ici.mpr le_rfl))).congr_deriv ?_
        rw [hgL _ le_rfl, hgval]; ring
      have h3 := h1.union h2
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at h3
      exact h3
    · have hev : f =ᶠ[nhds x] fun y => B * Complex.cosh ((-μ) * (y : ℂ) + μ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hfR y hy
      refine (((hd_cosh (-μ) μ x).const_mul B).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [hgR x hx]; ring
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hgc : Continuous g := by
    rw [hg]
    refine Continuous.if_le (f := fun x : ℝ => x) (g := fun _ : ℝ => (1 / 2 : ℝ)) ?_ ?_ continuous_id
      continuous_const ?_
    · fun_prop
    · fun_prop
    · intro x hx
      subst hx
      exact hgval
  have hwn : ‖w‖ ≤ 5 := by
    calc ‖w‖ ≤ ‖Complex.I * (Real.pi : ℂ)‖ + ‖(ε : ℂ) * ζ‖ := by rw [hw]; exact norm_add_le _ _
      _ = Real.pi + ε * ‖ζ‖ := by
          have hε' : ‖(ε : ℂ)‖ = ε := by simp [abs_of_pos hε]
          rw [norm_mul, norm_mul, Complex.norm_I, hε']
          simp [abs_of_pos Real.pi_pos]
      _ ≤ 5 := by
          have := Real.pi_lt_four
          nlinarith
  refine ⟨lam, f, g, ?_, ?_, hder, hfc, hgc, ?_, ?_, ?_⟩
  · have h1 : lam.re = ε ^ 2 * (w ^ 2).re := by
      rw [hlam]
      have : ((ε : ℂ) ^ 2 * w ^ 2) = ((ε ^ 2 : ℝ) : ℂ) * w ^ 2 := by push_cast; ring
      rw [Complex.add_re, this, Complex.re_ofReal_mul]
      simp
    rw [h1]
    have h2 : |(w ^ 2).re| ≤ ‖w ^ 2‖ := Complex.abs_re_le_norm _
    rw [norm_pow] at h2
    have h3 := (abs_le.mp h2).1
    have h4 : ‖w‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg ε]
  · rw [hfL 0 (by norm_num)]; simp
  · rw [hgL 0 (by norm_num)]; simp
  · rw [hgR 1 (by norm_num)]
    have : (-μ) * ((1 : ℝ) : ℂ) + μ = 0 := by simp
    rw [this]; simp
  · intro x hx0 hx1 hxne
    rcases lt_or_gt_of_ne hxne with hx | hx
    · have hev : g =ᶠ[nhds x] fun y => w * Complex.sinh (w * (y : ℂ) + 0) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => hgL y (le_of_lt hy)
      refine (((hd_sinh w 0 x).const_mul w).congr_of_eventuallyEq hev).congr_deriv ?_
      have hV : V x = 1 := by unfold V; rw [if_pos hx]
      rw [hfL x hx.le, hV, hlam]
      push_cast
      field_simp
      ring
    · have hev : g =ᶠ[nhds x] fun y => -(B * μ * Complex.sinh ((-μ) * (y : ℂ) + μ)) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hgR y hy
      refine ((((hd_sinh (-μ) μ x).const_mul (B * μ)).neg).congr_of_eventuallyEq hev).congr_deriv ?_
      have hV : V x = -1 := by unfold V; rw [if_neg (not_lt.mpr hx.le)]
      rw [hfR x hx, hV, hlam]
      push_cast
      have : (Complex.I + (ε : ℂ) ^ 2 * w ^ 2 - Complex.I * -1) / (ε : ℂ) ^ 2 = μ ^ 2 := by
        rw [hμ2]; field_simp; ring
      rw [this]; ring

end MO481881

theorem OMA.solution : type_of% @OMA.S_mo_481881.main := by
  intro δ hδ
  refine ⟨min (1 / 1000) (δ / 25), by positivity, ?_⟩
  intro ε hε hεlt
  have hε1 : ε ≤ 1 / 1000 := (lt_min_iff.mp hεlt).1.le
  have hε2 : ε < δ / 25 := (lt_min_iff.mp hεlt).2
  obtain ⟨ζ, hζ, hz⟩ := MO481881.exists_zero ε hε hε1
  obtain ⟨lam, f, g, hre, hf0, hder, hfc, hgc, hg0, hg1, hode⟩ :=
    MO481881.eigen_data ε ζ hε hε1 hζ hz
  have h25 : 25 * ε ^ 2 < δ := by nlinarith
  exact ⟨lam, f, g, by linarith, ⟨0, ⟨le_rfl, zero_le_one⟩, hf0⟩,
    fun x _ => (hder x).hasDerivWithinAt, hfc.continuousOn, hgc.continuousOn, hg0, hg1,
    fun x hx hne => hode x hx.1 hx.2 hne⟩
