import OMAStatements.S_mo_481881

open OMA.S_mo_481881 Complex Set

namespace MO481881

noncomputable def qq (ε : ℝ) (ζ : ℂ) : ℂ := (ε : ℂ) ^ 2 * (I * Real.pi + ε * ζ) ^ 2 + 2 * I
noncomputable def ss (ε : ℝ) (ζ : ℂ) : ℂ := qq ε ζ ^ ((2 : ℕ)⁻¹ : ℂ)
noncomputable def PP (ε : ℝ) (ζ : ℂ) : ℂ :=
  (I * Real.pi + ε * ζ) * cosh (ε * ζ / 2) + ss ε ζ / ε * tanh (ss ε ζ / (2 * ε)) * sinh (ε * ζ / 2)
noncomputable def gg (ζ : ℂ) : ℂ := I * Real.pi + (1 + I) / 2 * ζ

lemma n1I : ‖(1 : ℂ) + I‖ ≤ 3 / 2 := by
  rw [norm_def, normSq_apply]; simp; rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma nw {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖I * Real.pi + ε * ζ‖ ≤ 5 := by
  have h1 := norm_add_le (I * (Real.pi : ℂ)) ((ε : ℂ) * ζ)
  simp only [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hε, abs_of_pos Real.pi_pos] at h1
  nlinarith [Real.pi_lt_four]

lemma qq_sub {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖qq ε ζ - 2 * I‖ ≤ 25 * ε ^ 2 := by
  rw [show qq ε ζ - 2 * I = (ε : ℂ) ^ 2 * (I * Real.pi + ε * ζ) ^ 2 by unfold qq; ring]
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hε]
  have hw2 : ‖I * (Real.pi : ℂ) + (ε : ℂ) * ζ‖ ^ 2 ≤ 25 := by
    nlinarith [nw hε hε1 hζ, norm_nonneg (I * (Real.pi : ℂ) + (ε : ℂ) * ζ)]
  nlinarith [sq_nonneg ε]

lemma qq_im_pos {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    0 < (qq ε ζ).im := by
  have h := (abs_im_le_norm (qq ε ζ - 2 * I)).trans (qq_sub hε hε1 hζ)
  simp at h; nlinarith [(abs_le.mp h).1]

lemma ss_close {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖ss ε ζ - (1 + I)‖ ≤ 25 * ε ^ 2 := by
  have hqim := qq_im_pos hε hε1 hζ
  have hre : 0 ≤ (ss ε ζ).re := by
    have hq0 : qq ε ζ ≠ 0 := fun h => by rw [h] at hqim; simp at hqim
    rw [ss, cpow_def_of_ne_zero hq0, exp_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
    rw [show ((2 : ℕ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, mul_im]
    simp only [ofReal_im, mul_zero, ofReal_re, log_im, zero_add]
    exact ⟨by linarith [arg_nonneg_iff.mpr hqim.le, Real.pi_pos], by linarith [arg_le_pi (qq ε ζ)]⟩
  have hsq : ss ε ζ ^ 2 = qq ε ζ := by simp [ss]
  have hfac : (ss ε ζ - (1 + I)) * (ss ε ζ + (1 + I)) = qq ε ζ - 2 * I := by
    linear_combination hsq - I_sq
  have hlow : 1 ≤ ‖ss ε ζ + (1 + I)‖ := by
    have := abs_re_le_norm (ss ε ζ + (1 + I)); simp at this; linarith [(abs_le.mp this).2]
  have h5 : ‖ss ε ζ - (1 + I)‖ * ‖ss ε ζ + (1 + I)‖ ≤ 25 * ε ^ 2 := by
    rw [← norm_mul, hfac]; exact qq_sub hε hε1 hζ
  nlinarith [norm_nonneg (ss ε ζ - (1 + I))]

lemma ss_re_ge {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    1 / 2 ≤ (ss ε ζ).re := by
  have h := (abs_re_le_norm (ss ε ζ - (1 + I))).trans (ss_close hε hε1 hζ)
  simp at h; nlinarith [(abs_le.mp h).1]

lemma cosh_ne_zero {z : ℂ} (hz : 0 < z.re) : cosh z ≠ 0 := by
  have hun : ‖exp (-2 * z)‖ < 1 := by
    rw [norm_exp, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by simp; linarith)
  have h1u : 1 + exp (-2 * z) ≠ 0 := fun h => by
    have : exp (-2 * z) = -1 := by linear_combination h
    rw [this] at hun; simp at hun
  rw [show cosh z = exp z * (1 + exp (-2 * z)) / 2 by
    rw [cosh]; congr 1; rw [mul_add, mul_one, ← exp_add]; congr 2; ring]
  exact div_ne_zero (mul_ne_zero (exp_ne_zero z) h1u) two_ne_zero

lemma tau_close {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖ss ε ζ * tanh (ss ε ζ / (2 * ε)) - (1 + I)‖ ≤ 17 * ε := by
  set z := ss ε ζ / (2 * (ε : ℂ))
  set u := exp (-2 * z)
  have hu : ‖u‖ ≤ 2 * ε := by
    have h1 : -2 * z = -(ss ε ζ) / (ε : ℂ) := by dsimp [z]; field_simp
    rw [show u = exp (-(ss ε ζ) / (ε : ℂ)) from congrArg exp h1, norm_exp, div_ofReal_re]
    have hre := ss_re_ge hε hε1 hζ
    have hle : (-(ss ε ζ)).re / ε ≤ -(1 / (2 * ε)) := by
      rw [neg_re, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hε]; nlinarith
    calc Real.exp ((-(ss ε ζ)).re / ε) ≤ Real.exp (-(1 / (2 * ε))) := Real.exp_le_exp.mpr hle
      _ = (Real.exp (1 / (2 * ε)))⁻¹ := Real.exp_neg _
      _ ≤ 2 * ε := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), ← one_div]
        linarith [Real.add_one_le_exp (1 / (2 * ε))]
  have h1u : 1 / 2 ≤ ‖(1 : ℂ) + u‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-u); simp at this; linarith
  have ht : ‖tanh z - 1‖ ≤ 4 * ‖u‖ := by
    have he : exp (-z) = exp z * u := by rw [← exp_add]; congr 1; ring
    have h1u0 : 1 + u ≠ 0 := fun h => by rw [h, norm_zero] at h1u; linarith
    have hsub : tanh z - 1 = -2 * u / (1 + u) := by
      rw [tanh_eq_sinh_div_cosh, sinh, cosh, he]; field_simp [exp_ne_zero z, h1u0]; ring
    rw [hsub, norm_div, norm_mul, show ‖(-2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg u]
  have hss : ‖ss ε ζ‖ ≤ 2 := by
    have := norm_add_le (ss ε ζ - (1 + I)) (1 + I); simp at this
    nlinarith [ss_close hε hε1 hζ, n1I]
  rw [show ss ε ζ * tanh z - (1 + I) = ss ε ζ * (tanh z - 1) + (ss ε ζ - (1 + I)) by ring]
  have hmul : ‖ss ε ζ * (tanh z - 1)‖ ≤ 16 * ε := by
    rw [norm_mul]; nlinarith [norm_nonneg (ss ε ζ), norm_nonneg (tanh z - 1), norm_nonneg u]
  nlinarith [norm_add_le (ss ε ζ * (tanh z - 1)) (ss ε ζ - (1 + I)), ss_close hε hε1 hζ]

lemma PP_close {ε : ℝ} {ζ : ℂ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hζ : ‖ζ‖ ≤ 6) :
    ‖PP ε ζ - gg ζ‖ ≤ 200 * ε := by
  set u : ℂ := (ε : ℂ) * ζ / 2
  have hε' : ‖(ε : ℂ)‖ = ε := by simp [abs_of_pos hε]
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hun : ‖u‖ ≤ 3 * ε := by
    rw [show u = (ε : ℂ) * ζ / 2 from rfl, norm_div, norm_mul, hε',
      show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
    nlinarith
  have hu1 : ‖u‖ ≤ 1 := by linarith
  have hc : ‖cosh u - 1‖ ≤ 2 * ‖u‖ := by
    rw [show cosh u - 1 = ((exp u - 1) + (exp (-u) - 1)) / 2 by rw [cosh]; ring, norm_div,
      show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
    have h1 := norm_exp_sub_one_le hu1
    have h2 := norm_exp_sub_one_le (x := -u) (by simpa using hu1); rw [norm_neg] at h2
    linarith [norm_add_le (exp u - 1) (exp (-u) - 1)]
  have hs : ‖sinh u - u‖ ≤ ‖u‖ ^ 2 := by
    rw [show sinh u - u = ((exp u - 1 - u) - (exp (-u) - 1 - -u)) / 2 by rw [sinh]; ring,
      norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_iff₀ (by norm_num)]
    have h1 := norm_exp_sub_one_sub_id_le hu1
    have h2 := norm_exp_sub_one_sub_id_le (x := -u) (by simpa using hu1); rw [norm_neg] at h2
    linarith [norm_sub_le (exp u - 1 - u) (exp (-u) - 1 - -u)]
  set A : ℂ := ss ε ζ * tanh (ss ε ζ / (2 * ε)) - (1 + I)
  have hdec : PP ε ζ - gg ζ = (I * Real.pi + ε * ζ) * (cosh u - 1) + ε * ζ
      + A * sinh u / ε + (1 + I) * (sinh u - u) / ε := by
    unfold PP gg; dsimp [A, u]; field_simp [hε0]; ring
  have hsh : ‖sinh u‖ ≤ 4 * ε := by
    have := norm_add_le (sinh u - u) u; simp at this; nlinarith [norm_nonneg u]
  have t1 : ‖(I * Real.pi + ε * ζ) * (cosh u - 1)‖ ≤ 30 * ε := by
    rw [norm_mul]; nlinarith [nw hε hε1 hζ, norm_nonneg (cosh u - 1)]
  have t2 : ‖(ε : ℂ) * ζ‖ ≤ 6 * ε := by rw [norm_mul, hε']; nlinarith
  have t3 : ‖A * sinh u / ε‖ ≤ 68 * ε := by
    rw [norm_div, norm_mul, hε', div_le_iff₀ hε]
    nlinarith [tau_close hε hε1 hζ, norm_nonneg A, norm_nonneg (sinh u)]
  have t4 : ‖(1 + I) * (sinh u - u) / ε‖ ≤ 14 * ε := by
    rw [norm_div, norm_mul, hε', div_le_iff₀ hε]
    nlinarith [n1I, norm_nonneg (sinh u - u), norm_nonneg u]
  rw [hdec]
  calc _ ≤ ‖(I * Real.pi + ε * ζ) * (cosh u - 1) + ε * ζ + A * sinh u / ε‖ +
          ‖(1 + I) * (sinh u - u) / ε‖ := norm_add_le _ _
    _ ≤ ‖(I * Real.pi + ε * ζ) * (cosh u - 1) + ε * ζ‖ + ‖A * sinh u / ε‖ +
          ‖(1 + I) * (sinh u - u) / ε‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(I * Real.pi + ε * ζ) * (cosh u - 1)‖ + ‖(ε : ℂ) * ζ‖ + ‖A * sinh u / ε‖ +
          ‖(1 + I) * (sinh u - u) / ε‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 200 * ε := by linarith

lemma exists_zero {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ ζ : ℂ, ‖ζ‖ ≤ 6 ∧ PP ε ζ = 0 := by
  set ζ0 : ℂ := -(Real.pi : ℂ) * (1 + I)
  have hg0 : gg ζ0 = 0 := by unfold gg; dsimp [ζ0]; linear_combination (-(Real.pi : ℂ) / 2) * I_sq
  have h1I' : 1 ≤ ‖(1 : ℂ) + I‖ := by simpa using abs_re_le_norm (1 + I)
  have hζ0n : ‖ζ0‖ ≤ 5 := by
    simp only [ζ0, norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_lt_d2, Real.pi_pos, n1I]
  have hball : ∀ z ∈ Metric.closedBall ζ0 1, ‖z‖ ≤ 6 := fun z hz => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := norm_add_le (z - ζ0) ζ0; simp at this; linarith
  by_contra hno; push Not at hno
  have hne : ∀ z ∈ Metric.closedBall ζ0 1, PP ε z ≠ 0 := fun z hz => hno z (hball z hz)
  have hdiff : DifferentiableOn ℂ (fun z => (PP ε z)⁻¹) (closure (Metric.ball ζ0 1)) := by
    rw [closure_ball ζ0 one_ne_zero]
    intro z hz
    have hz6 := hball z hz
    have hqd : DifferentiableAt ℂ (qq ε) z := by unfold qq; fun_prop
    have hs : DifferentiableAt ℂ (ss ε) z := hqd.cpow_const
      (mem_slitPlane_iff.mpr (Or.inr (qq_im_pos hε hε1 hz6).ne'))
    have hre : 0 < (ss ε z / (2 * (ε : ℂ))).re := by
      rw [show ss ε z / (2 * (ε : ℂ)) = ss ε z / ((2 * ε : ℝ) : ℂ) by push_cast; ring,
        div_ofReal_re]
      have := ss_re_ge hε hε1 hz6; positivity
    have hP : DifferentiableAt ℂ (PP ε) z := by
      unfold PP; simp only [tanh_eq_sinh_div_cosh]
      exact DifferentiableAt.add (by fun_prop)
        (((hs.div_const _).mul ((hs.div_const _).csinh.div (hs.div_const _).ccosh
          (cosh_ne_zero hre))).mul (by fun_prop))
    exact (hP.inv (hne z hz)).differentiableWithinAt
  obtain ⟨z, hzf, hzmax⟩ := exists_mem_frontier_isMaxOn_norm
    Metric.isBounded_ball (Metric.nonempty_ball.mpr one_pos) hdiff.diffContOnCl
  rw [frontier_ball ζ0 one_ne_zero, Metric.mem_sphere, dist_eq_norm] at hzf
  have hzb : z ∈ Metric.closedBall ζ0 1 := by rw [Metric.mem_closedBall, dist_eq_norm]; exact hzf.le
  have hP0 := PP_close hε hε1 (show ‖ζ0‖ ≤ 6 by linarith); rw [hg0, sub_zero] at hP0
  have hgz : ‖gg z‖ = ‖(1 : ℂ) + I‖ / 2 := by
    have hsub : gg z - gg ζ0 = (1 + I) / 2 * (z - ζ0) := by unfold gg; ring
    rw [show gg z = (1 + I) / 2 * (z - ζ0) by linear_combination hg0 + hsub]
    simp [hzf]
  have hPz : ‖gg z‖ - 200 * ε ≤ ‖PP ε z‖ := by
    have := norm_sub_norm_le (gg z) (PP ε z); rw [norm_sub_rev] at this
    linarith [PP_close hε hε1 (hball z hzb)]
  have hmax : ‖PP ε ζ0‖⁻¹ ≤ ‖PP ε z‖⁻¹ := by
    simpa [Function.comp] using hzmax (by
      rw [closure_ball ζ0 one_ne_zero]; exact Metric.mem_closedBall_self zero_le_one)
  rw [inv_le_inv₀ (norm_pos_iff.mpr (hne ζ0 (Metric.mem_closedBall_self zero_le_one)))
    (norm_pos_iff.mpr (hne z hzb))] at hmax
  linarith

lemma hdL (a b : ℂ) (x : ℝ) : HasDerivAt (fun x : ℝ => a * (x : ℂ) + b) a x := by
  simpa using (((hasDerivAt_id x).ofReal_comp).const_mul a).add_const b

lemma hdC (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => cosh (a * x + b)) (sinh (a * x + b) * a) x := by
  have h := (hasDerivAt_cosh (a * (x : ℂ) + b)).scomp x (hdL a b x)
  rw [smul_eq_mul, mul_comm] at h; exact h

lemma hdS (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => sinh (a * x + b)) (cosh (a * x + b) * a) x := by
  have h := (hasDerivAt_sinh (a * (x : ℂ) + b)).scomp x (hdL a b x)
  rw [smul_eq_mul, mul_comm] at h; exact h

end MO481881

open MO481881 in
theorem OMA.solution : type_of% @OMA.S_mo_481881.main := by
  intro δ hδ
  refine ⟨min (1 / 1000) (δ / 25), by positivity, fun ε hε hεlt => ?_⟩
  have hε1 : ε ≤ 1 / 1000 := (lt_min_iff.mp hεlt).1.le
  have hε2 : ε < δ / 25 := (lt_min_iff.mp hεlt).2
  obtain ⟨ζ, hζ, hP⟩ := exists_zero hε hε1
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  set w : ℂ := I * Real.pi + ε * ζ
  set μ : ℂ := ss ε ζ / ε
  have hμ2 : μ ^ 2 = w ^ 2 + 2 * I / (ε : ℂ) ^ 2 := by
    dsimp [μ]; rw [div_pow, show ss ε ζ ^ 2 = qq ε ζ by simp [ss], qq]; dsimp [w]; field_simp [hε0]
  have hcμ : cosh (μ / 2) ≠ 0 := cosh_ne_zero (by
    rw [show μ / 2 = ss ε ζ / ((2 * ε : ℝ) : ℂ) by dsimp [μ]; push_cast; field_simp [hε0],
      div_ofReal_re]
    have := ss_re_ge hε hε1 hζ; positivity)
  set B : ℂ := cosh (w / 2) / cosh (μ / 2)
  have hw2 : w / 2 = ((Real.pi / 2 : ℝ) : ℂ) * I + ε * ζ / 2 := by dsimp [w]; push_cast; ring
  have hsinw : sinh (w / 2) = I * cosh (ε * ζ / 2) := by
    rw [hw2, sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin, ← ofReal_cos,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
  have hcosw : cosh (w / 2) = I * sinh (ε * ζ / 2) := by
    rw [hw2, cosh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin, ← ofReal_cos,
      Real.sin_pi_div_two, Real.cos_pi_div_two]; simp
  have hmatch : w * sinh (w / 2) = -(B * μ * sinh (μ / 2)) := by
    unfold PP at hP
    rw [show ss ε ζ / (2 * (ε : ℂ)) = μ / 2 by dsimp [μ]; field_simp [hε0],
      tanh_eq_sinh_div_cosh] at hP
    dsimp [B, μ] at *; rw [hsinw, hcosw]; linear_combination I * hP
  let lam : ℂ := I + (ε : ℂ) ^ 2 * w ^ 2
  let f : ℝ → ℂ := fun x => if x ≤ 1 / 2 then cosh (w * x + 0) else B * cosh ((-μ) * x + μ)
  let g : ℝ → ℂ := fun x => if x ≤ 1 / 2 then w * sinh (w * x + 0)
    else -(B * μ * sinh ((-μ) * x + μ))
  have hval : cosh (w * ((1 / 2 : ℝ) : ℂ) + 0) = B * cosh ((-μ) * ((1 / 2 : ℝ) : ℂ) + μ) := by
    rw [show w * ((1 / 2 : ℝ) : ℂ) + 0 = w / 2 by push_cast; ring,
      show (-μ) * ((1 / 2 : ℝ) : ℂ) + μ = μ / 2 by push_cast; ring]; dsimp [B]; field_simp [hcμ]
  have hgval : w * sinh (w * ((1 / 2 : ℝ) : ℂ) + 0) =
      -(B * μ * sinh ((-μ) * ((1 / 2 : ℝ) : ℂ) + μ)) := by
    rw [show w * ((1 / 2 : ℝ) : ℂ) + 0 = w / 2 by push_cast; ring,
      show (-μ) * ((1 / 2 : ℝ) : ℂ) + μ = μ / 2 by push_cast; ring]; exact hmatch
  have hder : ∀ x : ℝ, HasDerivAt f (g x) x := fun x => by
    rcases lt_trichotomy x (1 / 2) with hx | rfl | hx
    · refine ((hdC w 0 x).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy => if_pos (le_of_lt hy))).congr_deriv ?_
      simp only [g, if_pos hx.le]; ring
    · have h1 : HasDerivWithinAt f (g (1 / 2)) (Iic (1 / 2)) (1 / 2) :=
        (((hdC w 0 (1 / 2)).hasDerivWithinAt (s := Iic (1 / 2))).congr (fun y hy => if_pos hy)
          (if_pos le_rfl)).congr_deriv (by simp only [g, if_pos le_rfl]; ring)
      have hR : ∀ y ∈ Ici (1 / 2 : ℝ), f y = B * cosh ((-μ) * y + μ) := fun y hy => by
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | h
        · exact (if_pos le_rfl).trans hval
        · exact if_neg (not_le.mpr h)
      have h2 : HasDerivWithinAt f (g (1 / 2)) (Ici (1 / 2)) (1 / 2) :=
        (((hdC (-μ) μ (1 / 2)).const_mul B).hasDerivWithinAt.congr hR
          (hR _ (mem_Ici.mpr le_rfl))).congr_deriv
          (by simp only [g, if_pos le_rfl, hgval]; ring)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using h1.union h2
    · refine (((hdC (-μ) μ x).const_mul B).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy =>
          if_neg (not_le.mpr hy))).congr_deriv ?_
      simp only [g, if_neg (not_le.mpr hx)]; ring
  refine ⟨lam, f, g, ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩,
    fun x _ => (hder x).hasDerivWithinAt,
    (continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt).continuousOn,
    (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun x hx => by subst hx; exact hgval).continuousOn,
    by simp [g],
    by simp only [g, if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]; simp,
    fun x hx hne => ?_⟩
  · have hre : lam.re = ε ^ 2 * (w ^ 2).re := by
      rw [show lam = I + ((ε ^ 2 : ℝ) : ℂ) * w ^ 2 by dsimp [lam]; push_cast; ring,
        add_re, re_ofReal_mul]; simp
    have h2 := (abs_re_le_norm (w ^ 2)).trans_eq (norm_pow w 2)
    have hw2 : ‖w‖ ^ 2 ≤ 25 := by nlinarith [nw hε hε1 hζ, norm_nonneg w]
    have h25 : 25 * ε ^ 2 < δ := by nlinarith
    nlinarith [(abs_le.mp h2).1, sq_nonneg ε]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine (((hdS w 0 x).const_mul w).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => if_pos (le_of_lt hy))).congr_deriv ?_
      simp only [f, V, if_pos hlt.le, if_pos hlt, lam]; push_cast; field_simp [hε0]; ring
    · refine ((((hdS (-μ) μ x).const_mul (B * μ)).neg).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy =>
          if_neg (not_le.mpr hy))).congr_deriv ?_
      simp only [f, V, if_neg (not_le.mpr hgt), if_neg (not_lt.mpr hgt.le), lam]
      push_cast
      rw [show (I + (ε : ℂ) ^ 2 * w ^ 2 - I * (-1)) / (ε : ℂ) ^ 2 = μ ^ 2 by
        rw [hμ2]; field_simp [hε0]; ring]
      ring
