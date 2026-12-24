import OMAStatements.S_mo_481206

open MeasureTheory Filter Topology
open scoped FourierTransform SchwartzMap

namespace OMA.P_mo_481206

open OMA.S_mo_481206

/-- Every non-constant continuous function admits `x₀ ≠ 0` and `u₀ > 0` with
`G x₀ ≠ G ((1 + u₀^2) * x₀)`. -/
private lemma exists_dilated_ne {G : ℝ → ℂ} (hGc : Continuous G)
    (hGnc : ∃ x₁ x₂ : ℝ, G x₁ ≠ G x₂) :
    ∃ x₀ u₀ : ℝ, x₀ ≠ 0 ∧ 0 < u₀ ∧ G x₀ ≠ G ((1 + u₀ ^ 2) * x₀) := by
  by_contra h
  push Not at h
  have hpos : ∀ a b : ℝ, 0 < a → a < b → G a = G b := by
    intro a b ha hab
    have hba : 0 < b / a - 1 := by rw [sub_pos, one_lt_div ha]; exact hab
    have hu : 0 < Real.sqrt (b / a - 1) := Real.sqrt_pos.mpr hba
    have hmul : (1 + (Real.sqrt (b / a - 1)) ^ 2) * a = b := by
      rw [Real.sq_sqrt hba.le]
      field_simp [ha.ne']
      ring
    simpa [hmul] using h a (Real.sqrt (b / a - 1)) ha.ne' hu
  have hneg : ∀ a b : ℝ, b < a → a < 0 → G a = G b := by
    intro a b hba ha
    have hdiv : 1 < b / a := by
      rw [one_lt_div_of_neg ha]; exact hba
    have hsub : 0 < b / a - 1 := sub_pos.mpr hdiv
    have hu : 0 < Real.sqrt (b / a - 1) := Real.sqrt_pos.mpr hsub
    have hmul : (1 + (Real.sqrt (b / a - 1)) ^ 2) * a = b := by
      rw [Real.sq_sqrt hsub.le]
      field_simp [ha.ne]
      ring
    simpa [hmul] using h a (Real.sqrt (b / a - 1)) ha.ne hu
  have hpos_const : ∀ x : ℝ, 0 < x → G x = G 1 := by
    intro x hx
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact hpos x 1 hx hlt
    · rfl
    · exact (hpos 1 x zero_lt_one hgt).symm
  have hneg_const : ∀ x : ℝ, x < 0 → G x = G (-1) := by
    intro x hx
    rcases lt_trichotomy x (-1) with hlt | rfl | hgt
    · exact (hneg (-1) x hlt (by norm_num)).symm
    · rfl
    · exact hneg x (-1) hgt hx
  have hG1 : G 1 = G 0 := by
    have ht : Tendsto (fun n : ℕ => G (1 / ((n : ℝ) + 1))) atTop (𝓝 (G 0)) := by
      refine (hGc.tendsto 0).comp ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have heq : (fun n : ℕ => G (1 / ((n : ℝ) + 1))) = fun _ => G 1 := by
      ext n
      exact hpos_const _ (by positivity)
    rw [heq] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hGm1 : G (-1) = G 0 := by
    have ht : Tendsto (fun n : ℕ => G (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (G 0)) := by
      have ht0 : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      exact (hGc.tendsto 0).comp ht0
    have heq : (fun n : ℕ => G (-(1 / ((n : ℝ) + 1)))) = fun _ => G (-1) := by
      ext n
      exact hneg_const _ (by positivity |> neg_lt_zero.mpr)
    rw [heq] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  have hconst : ∀ x : ℝ, G x = G 0 := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact (hneg_const x hx).trans hGm1
    · rfl
    · exact (hpos_const x hx).trans hG1
  rcases hGnc with ⟨x₁, x₂, hne⟩
  exact hne ((hconst x₁).trans (hconst x₂).symm)

/-- The Fourier-side multiplier $m_{R, z}(k) = e^{i z R \arctan(k/R)} (1 + k^2/R^2)^{-1/2}$. -/
private noncomputable def mFun (R z k : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
    (((Real.sqrt (1 + (k / R) ^ 2))⁻¹ : ℝ) : ℂ)

/-- Explicit $k$-derivative of `mFun R z`. -/
private noncomputable def mDeriv (R z k : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
    ((Complex.I * ((z / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) : ℝ) : ℂ)) -
      (((k / R ^ 2) / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) : ℝ) : ℂ))

private lemma one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

private lemma sqrt_one_add_sq_pos (t : ℝ) : 0 < Real.sqrt (1 + t ^ 2) :=
  Real.sqrt_pos.mpr (one_add_sq_pos t)

private lemma one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ Real.sqrt (1 + t ^ 2) := by
  have : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
  simpa using Real.sqrt_le_sqrt this

private lemma hasDerivAt_mFun {R : ℝ} (hR : 0 < R) (z k : ℝ) :
    HasDerivAt (mFun R z) (mDeriv R z k) k := by
  unfold mFun mDeriv
  have hd_div : HasDerivAt (fun t : ℝ => t / R) (1 / R) k := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id k).div_const R
  have hd_atan : HasDerivAt (fun t : ℝ => Real.arctan (t / R))
      ((1 + (k / R) ^ 2)⁻¹ * (1 / R)) k := by
    simpa [Function.comp_def, one_div] using (Real.hasDerivAt_arctan (k / R)).comp k hd_div
  have hd_phase_real : HasDerivAt (fun t : ℝ => z * R * Real.arctan (t / R))
      (z / (1 + (k / R) ^ 2)) k := by
    refine (hd_atan.const_mul (z * R)).congr_deriv ?_
    field_simp [hR.ne', (one_add_sq_pos (k / R)).ne']
    try ring
  have hd_phase_c : HasDerivAt
      (fun t : ℝ => Complex.I * ((z * R * Real.arctan (t / R) : ℝ) : ℂ))
      (Complex.I * ((z / (1 + (k / R) ^ 2) : ℝ) : ℂ)) k := by
    simpa using (hd_phase_real.ofReal_comp).const_mul Complex.I
  have hd_exp : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * ((z * R * Real.arctan (t / R) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
        (Complex.I * ((z / (1 + (k / R) ^ 2) : ℝ) : ℂ))) k :=
    hd_phase_c.cexp
  have hd_sq : HasDerivAt (fun t : ℝ => 1 + (t / R) ^ 2) (2 * k / R ^ 2) k := by
    refine ((hd_div.pow 2).const_add (1 : ℝ)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 + (t / R) ^ 2))
      ((k / R ^ 2) / Real.sqrt (1 + (k / R) ^ 2)) k := by
    refine (hd_sq.sqrt (one_add_sq_pos (k / R)).ne').congr_deriv ?_
    field_simp [hR.ne', (sqrt_one_add_sq_pos (k / R)).ne']
    try ring
  have hd_inv_sqrt : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + (t / R) ^ 2))⁻¹)
      (-((k / R ^ 2) / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)))) k := by
    refine (hd_sqrt.inv (sqrt_one_add_sq_pos (k / R)).ne').congr_deriv ?_
    rw [Real.sq_sqrt (one_add_sq_pos (k / R)).le]
    field_simp [hR.ne', (one_add_sq_pos (k / R)).ne', (sqrt_one_add_sq_pos (k / R)).ne']
    try ring
  refine (hd_exp.mul hd_inv_sqrt.ofReal_comp).congr_deriv ?_
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_neg,
    div_eq_mul_inv, mul_inv]
  ring

private lemma norm_mFun_eq (R z k : ℝ) :
    ‖mFun R z k‖ = (Real.sqrt (1 + (k / R) ^ 2))⁻¹ := by
  unfold mFun
  rw [norm_mul, show Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ) =
      ((z * R * Real.arctan (k / R) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

private lemma norm_mFun_le_one (R z k : ℝ) : ‖mFun R z k‖ ≤ 1 := by
  rw [norm_mFun_eq]
  exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq (k / R))

private lemma norm_mDeriv_le {R : ℝ} (hR : 0 < R) (z k : ℝ) :
    ‖mDeriv R z k‖ ≤ (|z| + 1 / R) * (1 + (k / R) ^ 2)⁻¹ := by
  unfold mDeriv
  rw [norm_mul, show Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ) =
      ((z * R * Real.arctan (k / R) : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  have hs1 : 1 ≤ Real.sqrt (1 + (k / R) ^ 2) := one_le_sqrt_one_add_sq (k / R)
  have hspos : 0 < Real.sqrt (1 + (k / R) ^ 2) := sqrt_one_add_sq_pos (k / R)
  have h1pos : 0 < 1 + (k / R) ^ 2 := one_add_sq_pos (k / R)
  have hkr : |k / R| ≤ Real.sqrt (1 + (k / R) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc
    ‖Complex.I * ((z / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) : ℝ) : ℂ) -
        (((k / R ^ 2) / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) : ℝ) : ℂ)‖
      ≤ ‖Complex.I * ((z / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) : ℝ) : ℂ)‖ +
        ‖(((k / R ^ 2) / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) : ℝ) : ℂ)‖ :=
        norm_sub_le _ _
    _ = |z| / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) +
        |k / R ^ 2| / ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
          abs_of_pos (mul_pos h1pos hspos)]
    _ ≤ |z| / (1 + (k / R) ^ 2) + (1 / R) / (1 + (k / R) ^ 2) := by
        apply add_le_add
        · exact div_le_div_of_nonneg_left (abs_nonneg z) h1pos (le_mul_of_one_le_right h1pos.le hs1)
        · have hkR : |k / R ^ 2| = (1 / R) * |k / R| := by
            rw [show k / R ^ 2 = (1 / R) * (k / R) by ring, abs_mul,
              abs_of_pos (one_div_pos.mpr hR)]
          rw [hkR, div_le_div_iff₀ (mul_pos h1pos hspos) h1pos]
          calc 1 / R * |k / R| * (1 + (k / R) ^ 2)
              = (1 / R * (1 + (k / R) ^ 2)) * |k / R| := by ring
            _ ≤ (1 / R * (1 + (k / R) ^ 2)) * Real.sqrt (1 + (k / R) ^ 2) :=
                mul_le_mul_of_nonneg_left hkr (mul_nonneg (one_div_nonneg.mpr hR.le) h1pos.le)
            _ = 1 / R * ((1 + (k / R) ^ 2) * Real.sqrt (1 + (k / R) ^ 2)) := by ring
    _ = (|z| + 1 / R) * (1 + (k / R) ^ 2)⁻¹ := by ring

private lemma integrable_mDeriv {R : ℝ} (hR : 0 < R) (z : ℝ) :
    Integrable (mDeriv R z) := by
  have hint : Integrable (fun k : ℝ => (|z| + 1 / R) * (1 + (k / R) ^ 2)⁻¹) := by
    have h0 : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq
    exact (h0.comp_div hR.ne').const_mul (|z| + 1 / R)
  have hcont : Continuous (mDeriv R z) := by
    unfold mDeriv
    fun_prop (disch := intro k; exact (mul_pos (one_add_sq_pos (k / R)) (sqrt_one_add_sq_pos (k / R))).ne')
  exact hint.mono' hcont.aestronglyMeasurable (ae_of_all _ (norm_mDeriv_le hR z))

private lemma integrand_eq_exp_mul_mFun (R z x k : ℝ) :
    Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
      ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ) =
    mFun R z k * Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) := by
  unfold mFun
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  have hexp :
      Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((z * R * Real.arctan (k / R) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Integration by parts for the truncated oscillatory integral away from `x = 0`. -/
private lemma oscillatory_ibp {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0) (M : ℝ) :
    (∫ k in (-M)..M,
      Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
        ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ)) =
    mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) -
    mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) -
    ∫ k in (-M)..M, mDeriv R z k *
      (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) := by
  simp_rw [integrand_eq_exp_mul_mFun]
  have hcx : (-Complex.I * (x : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hx)
  let v : ℝ → ℂ := fun k => Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))
  have hv : ∀ k : ℝ, HasDerivAt v (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))) k := by
    intro k
    have h1 : HasDerivAt (fun t : ℝ => -Complex.I * ((x * t : ℝ) : ℂ)) (-Complex.I * (x : ℂ)) k := by
      have hmul : HasDerivAt (fun t : ℝ => x * t) x k := by
        simpa using (hasDerivAt_id k).const_mul x
      simpa using hmul.ofReal_comp.const_mul (-Complex.I)
    have h2 := h1.cexp.div_const (-Complex.I * (x : ℂ))
    exact h2.congr_deriv (by rw [mul_div_cancel_right₀ _ hcx])
  have hu_cont' : Continuous (mFun R z) := continuous_iff_continuousAt.mpr fun k => (hasDerivAt_mFun hR z k).continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun k => (hv k).continuousAt
  have hu'_int : IntervalIntegrable (mDeriv R z) volume (-M) M :=
    (integrable_mDeriv hR z).intervalIntegrable
  have hv'_int : IntervalIntegrable (fun k : ℝ => Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))) volume (-M) M :=
    (by fun_prop : Continuous fun k : ℝ => Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))).intervalIntegrable _ _
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont'.continuousOn hv_cont.continuousOn
    (fun k _ => hasDerivAt_mFun hR z k) (fun k _ => hv k) hu'_int hv'_int

private lemma norm_oscillatory_trunc_le {R : ℝ} (hR : 0 < R) (z : ℝ) {x η : ℝ}
    (hη : 0 < η) (hx : η ≤ |x|) {M : ℝ} (hM : 0 ≤ M) :
    ‖∫ k in (-M)..M,
      Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
        ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ)‖ ≤
    (2 + ∫ k : ℝ, ‖mDeriv R z k‖) / η := by
  have hx0 : x ≠ 0 := by
    intro h; subst h; simp at hx; linarith
  rw [oscillatory_ibp hR z hx0 M]
  have hnorm_v : ∀ t : ℝ,
      ‖Complex.exp (-Complex.I * ((x * t : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))‖ = |x|⁻¹ := by
    intro t
    rw [norm_div, show -Complex.I * ((x * t : ℝ) : ℂ) = ((-(x * t) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, one_div]
  have h1 : ‖mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ ≤ |x|⁻¹ := by
    rw [norm_mul, hnorm_v]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg x)) (norm_mFun_le_one R z M)
  have h2 : ‖mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ ≤ |x|⁻¹ := by
    rw [norm_mul, hnorm_v]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg x)) (norm_mFun_le_one R z (-M))
  have h3 : ‖∫ k in (-M)..M, mDeriv R z k *
      (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ ≤
      |x|⁻¹ * ∫ k : ℝ, ‖mDeriv R z k‖ := by
    have hle : (-M) ≤ M := by linarith
    calc
      ‖∫ k in (-M)..M, mDeriv R z k *
          (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖
        ≤ ∫ k in (-M)..M, ‖mDeriv R z k *
          (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ = ∫ k in (-M)..M, ‖mDeriv R z k‖ * |x|⁻¹ := by
          refine intervalIntegral.integral_congr fun k _ => ?_
          rw [norm_mul, hnorm_v]
      _ = (∫ k in (-M)..M, ‖mDeriv R z k‖) * |x|⁻¹ := intervalIntegral.integral_mul_const _ _
      _ ≤ (∫ k : ℝ, ‖mDeriv R z k‖) * |x|⁻¹ := by
          gcongr
          rw [intervalIntegral.integral_of_le hle]
          exact setIntegral_le_integral (integrable_mDeriv hR z).norm (ae_of_all _ fun _ => norm_nonneg _)
      _ = |x|⁻¹ * ∫ k : ℝ, ‖mDeriv R z k‖ := mul_comm _ _
  have hinv : |x|⁻¹ ≤ η⁻¹ := inv_anti₀ hη hx
  have hint_nonneg : 0 ≤ ∫ k : ℝ, ‖mDeriv R z k‖ := integral_nonneg fun _ => norm_nonneg _
  calc
    ‖mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) -
      mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) -
      ∫ k in (-M)..M, mDeriv R z k *
        (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖
      ≤ ‖mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ +
        ‖mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ +
        ‖∫ k in (-M)..M, mDeriv R z k *
          (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ := by
        calc _ ≤ ‖_ - _‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ |x|⁻¹ + |x|⁻¹ + |x|⁻¹ * ∫ k : ℝ, ‖mDeriv R z k‖ := by linarith
    _ = (2 + ∫ k : ℝ, ‖mDeriv R z k‖) * |x|⁻¹ := by ring
    _ ≤ (2 + ∫ k : ℝ, ‖mDeriv R z k‖) * η⁻¹ := by gcongr
    _ = (2 + ∫ k : ℝ, ‖mDeriv R z k‖) / η := by rw [div_eq_mul_inv]

private lemma tendsto_oscillatory_trunc {R : ℝ} (hR : 0 < R) (z : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun M : ℝ =>
      ∫ k in (-M)..M,
        Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
          ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 (oscillatoryKernel R z x)) := by
  let g : ℝ → ℂ := fun k => mDeriv R z k *
    (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))
  have hg_int : Integrable g := by
    have hcont : Continuous (fun k : ℝ => Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) := by
      fun_prop
    refine ((integrable_mDeriv hR z).norm.const_mul |x|⁻¹).mono'
      ((integrable_mDeriv hR z).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    dsimp [g]
    rw [norm_mul, norm_div, show -Complex.I * ((x * k : ℝ) : ℂ) = ((-(x * k) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, one_div, mul_comm]
  have hbound_zero : Tendsto (fun M : ℝ =>
      mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℝ, 0 < M →
        ‖mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ ≤
        (R * |x|⁻¹) / M := by
      intro M hM
      rw [norm_mul, norm_mFun_eq, norm_div,
        show -Complex.I * ((x * M : ℝ) : ℂ) = ((-(x * M) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, one_div]
      have hsq : M / R ≤ Real.sqrt (1 + (M / R) ^ 2) := by
        calc M / R = Real.sqrt ((M / R) ^ 2) := (Real.sqrt_sq (div_nonneg hM.le hR.le)).symm
          _ ≤ Real.sqrt (1 + (M / R) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hinv : (Real.sqrt (1 + (M / R) ^ 2))⁻¹ ≤ R / M := by
        calc (Real.sqrt (1 + (M / R) ^ 2))⁻¹ ≤ (M / R)⁻¹ := inv_anti₀ (div_pos hM hR) hsq
          _ = R / M := inv_div M R
      calc (Real.sqrt (1 + (M / R) ^ 2))⁻¹ * |x|⁻¹ ≤ (R / M) * |x|⁻¹ := by gcongr
        _ = (R * |x|⁻¹) / M := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun M hM => hnorm M (by linarith)⟩) ?_
    have h0 := tendsto_inv_atTop_zero.const_mul (R * |x|⁻¹)
    rw [mul_zero] at h0
    exact h0.congr (fun M => (div_eq_mul_inv _ M).symm)
  have hbound_zero_neg : Tendsto (fun M : ℝ =>
      mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℝ, 0 < M →
        ‖mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ)))‖ ≤
        (R * |x|⁻¹) / M := by
      intro M hM
      rw [norm_mul, norm_mFun_eq, norm_div,
        show -Complex.I * ((x * (-M) : ℝ) : ℂ) = ((-(x * (-M)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, one_div]
      have hsq : M / R ≤ Real.sqrt (1 + ((-M) / R) ^ 2) := by
        rw [neg_div, neg_sq]
        calc M / R = Real.sqrt ((M / R) ^ 2) := (Real.sqrt_sq (div_nonneg hM.le hR.le)).symm
          _ ≤ Real.sqrt (1 + (M / R) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      have hinv : (Real.sqrt (1 + ((-M) / R) ^ 2))⁻¹ ≤ R / M := by
        calc (Real.sqrt (1 + ((-M) / R) ^ 2))⁻¹ ≤ (M / R)⁻¹ := inv_anti₀ (div_pos hM hR) hsq
          _ = R / M := inv_div M R
      calc (Real.sqrt (1 + ((-M) / R) ^ 2))⁻¹ * |x|⁻¹ ≤ (R / M) * |x|⁻¹ := by gcongr
        _ = (R * |x|⁻¹) / M := by ring
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun M hM => hnorm M (by linarith)⟩) ?_
    have h0 := tendsto_inv_atTop_zero.const_mul (R * |x|⁻¹)
    rw [mul_zero] at h0
    exact h0.congr (fun M => (div_eq_mul_inv _ M).symm)
  have hint_tendsto : Tendsto (fun M : ℝ => ∫ k in (-M)..M, g k) atTop (𝓝 (∫ k : ℝ, g k)) :=
    intervalIntegral_tendsto_integral hg_int tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun M : ℝ =>
      ∫ k in (-M)..M,
        Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
          ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 (-(∫ k : ℝ, g k))) := by
    have hsub : Tendsto (fun M : ℝ =>
        mFun R z M * (Complex.exp (-Complex.I * ((x * M : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) -
        mFun R z (-M) * (Complex.exp (-Complex.I * ((x * (-M) : ℝ) : ℂ)) / (-Complex.I * (x : ℂ))) -
        ∫ k in (-M)..M, g k) atTop (𝓝 (-(∫ k : ℝ, g k))) := by
      simpa using (hbound_zero.sub hbound_zero_neg).sub hint_tendsto
    exact hsub.congr fun M => (oscillatory_ibp hR z hx M).symm
  have hval : oscillatoryKernel R z x = -(∫ k : ℝ, g k) := hlim.limUnder_eq
  rwa [hval]

/-- Our MO Fourier transform agrees with Mathlib's `𝓕` rescaled by `1 / (2π)`. -/
private lemma mo_ft_eq_fourier (h : ℝ → ℂ) (k : ℝ) :
    (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x) =
    𝓕 h (k / (2 * Real.pi)) := by
  rw [Real.fourier_eq']
  congr 1
  ext x
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 1
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : -2 * Real.pi * (k / (2 * Real.pi) * x) = -(x * k) := by
    field_simp [hpi]
  rw [hreal]
  push_cast
  ring

/-- Fourier inversion in the $e^{-ixk}$ convention for Schwartz functions. -/
private lemma mo_fourier_inversion (h : 𝓢(ℝ, ℂ)) (y : ℝ) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) *
      (∫ x : ℝ, Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * h x)) =
    ((2 * Real.pi : ℝ) : ℂ) * h y := by
  simp_rw [mo_ft_eq_fourier (h : ℝ → ℂ)]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hchange := Measure.integral_comp_div
    (g := fun w : ℝ => Complex.exp (Complex.I * ((y * (2 * Real.pi * w) : ℝ) : ℂ)) * 𝓕 (h : ℝ → ℂ) w)
    (2 * Real.pi)
  have h1 :
      (∫ ξ : ℝ, Complex.exp (Complex.I * ((y * ξ : ℝ) : ℂ)) * 𝓕 (h : ℝ → ℂ) (ξ / (2 * Real.pi))) =
      |2 * Real.pi| • ∫ w : ℝ, Complex.exp (Complex.I * ((y * (2 * Real.pi * w) : ℝ) : ℂ)) * 𝓕 (h : ℝ → ℂ) w := by
    rw [← hchange]
    congr 1
    ext ξ
    congr 2
    field_simp [hpi_pos.ne']
  rw [h1, abs_of_pos hpi_pos, Complex.real_smul]
  congr 1
  have hinv : 𝓕⁻ (𝓕 h : 𝓢(ℝ, ℂ)) = h := FourierTransform.fourierInv_fourier_eq h
  have hval := congrArg (fun s : 𝓢(ℝ, ℂ) => s y) hinv
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_eq'] at hval
  rw [← hval]
  congr 1
  ext w
  simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 1
  congr 1
  push_cast
  ring

/-- Fubini + Dominated Convergence identity connecting the `x`-space integral with the `k`-space
integral for Schwartz functions supported away from `0`. -/
private lemma integral_oscillatoryKernel_mul {R : ℝ} (hR : 0 < R) (z : ℝ) {η : ℝ} (hη : 0 < η)
    (h : 𝓢(ℝ, ℂ)) (hsupp : ∀ x : ℝ, |x| < η → h x = 0) :
    Integrable (fun x : ℝ => oscillatoryKernel R z x * h x) ∧
    (∫ x : ℝ, oscillatoryKernel R z x * h x) =
      ∫ k : ℝ, mFun R z k * (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x) := by
  let I : ℝ → ℝ → ℂ := fun M x =>
    ∫ k in (-M)..M,
      Complex.exp (-Complex.I * ((x * k - z * R * Real.arctan (k / R) : ℝ) : ℂ)) /
        ((Real.sqrt (1 + (k / R) ^ 2) : ℝ) : ℂ)
  let C₁ : ℝ := (2 + ∫ k : ℝ, ‖mDeriv R z k‖) / η
  have hI_bound : ∀ M : ℝ, 0 ≤ M → ∀ x : ℝ, ‖I M x * h x‖ ≤ C₁ * ‖h x‖ := by
    intro M hM x
    by_cases hx : |x| < η
    · simp [hsupp x hx]
    · push Not at hx
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_oscillatory_trunc_le hR z hη hx hM) (norm_nonneg _)
  have hI_meas : ∀ M : ℝ, AEStronglyMeasurable (fun x : ℝ => I M x * h x) volume := by
    intro M
    have hcont : Continuous (I M) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hprod : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-Complex.I * ((p.1 * p.2 - z * R * Real.arctan (p.2 / R) : ℝ) : ℂ)) /
            ((Real.sqrt (1 + (p.2 / R) ^ 2) : ℝ) : ℂ)) := by
        fun_prop (disch := intro p; exact Complex.ofReal_ne_zero.mpr (sqrt_one_add_sq_pos (p.2 / R)).ne')
      exact hprod
    exact (hcont.mul h.continuous).aestronglyMeasurable
  have hI_lim : ∀ x : ℝ, Tendsto (fun M : ℝ => I M x * h x) atTop (𝓝 (oscillatoryKernel R z x * h x)) := by
    intro x
    by_cases hx : |x| < η
    · simp [hsupp x hx]
    · push Not at hx
      have hx0 : x ≠ 0 := by intro h0; subst h0; simp at hx; linarith
      exact (tendsto_oscillatory_trunc hR z hx0).mul_const (h x)
  have hdom : Integrable (fun x : ℝ => C₁ * ‖h x‖) := h.integrable.norm.const_mul C₁
  have hmeas_lim : AEStronglyMeasurable (fun x : ℝ => oscillatoryKernel R z x * h x) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ => hI_meas (n : ℝ))
      (ae_of_all _ fun x => (hI_lim x).comp tendsto_natCast_atTop_atTop)
  have hint_lim : Integrable (fun x : ℝ => oscillatoryKernel R z x * h x) := by
    refine hdom.mono' hmeas_lim (ae_of_all _ fun x => ?_)
    exact le_of_tendsto (hI_lim x).norm (eventually_atTop.mpr ⟨0, fun M hM => hI_bound M hM x⟩)
  have hdct : Tendsto (fun M : ℝ => ∫ x : ℝ, I M x * h x) atTop
      (𝓝 (∫ x : ℝ, oscillatoryKernel R z x * h x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x => C₁ * ‖h x‖)
      (Eventually.of_forall hI_meas)
      (eventually_atTop.mpr ⟨0, fun M hM => ae_of_all _ (hI_bound M hM)⟩)
      hdom (ae_of_all _ hI_lim)
  have hfubini : ∀ M : ℝ, 0 ≤ M →
      (∫ x : ℝ, I M x * h x) =
      ∫ k in (-M)..M, mFun R z k * (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x) := by
    intro M hM
    have hle : -M ≤ M := by linarith
    have hstep1 : ∀ x : ℝ, I M x * h x =
        ∫ k in Set.Ioc (-M) M, (mFun R z k * Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))) * h x := by
      intro x
      dsimp [I]
      rw [intervalIntegral.integral_of_le hle, ← integral_mul_const]
      congr 1; ext k; rw [integrand_eq_exp_mul_mFun]
    simp_rw [hstep1]
    have hprod_int : Integrable (Function.uncurry fun x k : ℝ =>
        (mFun R z k * Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))) * h x)
        (volume.prod (volume.restrict (Set.Ioc (-M) M))) := by
      have hcont : Continuous (Function.uncurry fun x k : ℝ =>
          (mFun R z k * Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ))) * h x) := by
        unfold Function.uncurry mFun
        fun_prop (disch := intro p; exact (sqrt_one_add_sq_pos (p.2 / R)).ne')
      have hbound_int : Integrable (Function.uncurry fun x (_ : ℝ) => ‖h x‖)
          (volume.prod (volume.restrict (Set.Ioc (-M) M))) := by
        have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (-M) M)) :=
          ⟨by simp [Real.volume_Ioc]⟩
        exact h.integrable.norm.comp_fst (volume.restrict (Set.Ioc (-M) M))
      refine hbound_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      simp only [Function.uncurry, norm_mul,
        show -Complex.I * ((p.1 * p.2 : ℝ) : ℂ) = ((-(p.1 * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_mFun_le_one R z p.2)
    rw [integral_integral_swap hprod_int, intervalIntegral.integral_of_le hle]
    congr 1; ext k
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have hft_int : Integrable (fun k : ℝ => mFun R z k *
      (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x)) := by
    simp_rw [mo_ft_eq_fourier (h : ℝ → ℂ)]
    have h1 : Integrable (fun k : ℝ => 𝓕 (h : ℝ → ℂ) (k / (2 * Real.pi))) := by
      have h2 : Integrable (𝓕 (h : ℝ → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]
        exact (𝓕 h).integrable
      exact h2.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hcont_m : Continuous (mFun R z) :=
      continuous_iff_continuousAt.mpr fun k => (hasDerivAt_mFun hR z k).continuousAt
    refine h1.norm.mono' (hcont_m.aestronglyMeasurable.mul h1.aestronglyMeasurable)
      (ae_of_all _ fun k => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_mFun_le_one R z k)
  have hlim_k : Tendsto (fun M : ℝ =>
      ∫ k in (-M)..M, mFun R z k * (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x))
      atTop (𝓝 (∫ k : ℝ, mFun R z k * (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x))) :=
    intervalIntegral_tendsto_integral hft_int tendsto_neg_atTop_atBot tendsto_id
  have hdct' : Tendsto (fun M : ℝ => ∫ x : ℝ, I M x * h x) atTop
      (𝓝 (∫ k : ℝ, mFun R z k * (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * h x))) :=
    hlim_k.congr' (eventually_atTop.mpr ⟨0, fun M hM => (hfubini M hM).symm⟩)
  exact ⟨hint_lim, tendsto_nhds_unique hdct hdct'⟩

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    simpa [mul_comm] using h1.cexp
  have hbound : ∀ t : ℝ, ‖Complex.I * Complex.exp (Complex.I * (t : ℂ))‖ ≤ 1 := by
    intro t
    rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
    (f' := fun t : ℝ => Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    (s := Set.univ) (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbound t)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs, one_mul] using hlip

private lemma abs_inv_sqrt_sub_le (u₀ s : ℝ) :
    |(Real.sqrt (1 + (u₀ + s) ^ 2))⁻¹ - (Real.sqrt (1 + u₀ ^ 2))⁻¹| ≤ |s| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ => (Real.sqrt (1 + r ^ 2))⁻¹)
      (-(t / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)))) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun r : ℝ => Real.sqrt (1 + r ^ 2)) (t / Real.sqrt (1 + t ^ 2)) t := by
      refine (h1.sqrt (one_add_sq_pos t).ne').congr_deriv ?_
      field_simp [(sqrt_one_add_sq_pos t).ne']
      try ring
    refine (h2.inv (sqrt_one_add_sq_pos t).ne').congr_deriv ?_
    rw [Real.sq_sqrt (one_add_sq_pos t).le]
    field_simp [(one_add_sq_pos t).ne', (sqrt_one_add_sq_pos t).ne']
    try ring
  have hbound : ∀ t : ℝ, ‖-(t / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2)))‖ ≤ 1 := by
    intro t
    rw [norm_neg, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos (one_add_sq_pos t) (sqrt_one_add_sq_pos t)),
      div_le_one (mul_pos (one_add_sq_pos t) (sqrt_one_add_sq_pos t))]
    have ht : |t| ≤ Real.sqrt (1 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h1 : 1 ≤ 1 + t ^ 2 := by nlinarith
    nlinarith [sqrt_one_add_sq_pos t]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbound t)
    convex_univ (Set.mem_univ u₀) (Set.mem_univ (u₀ + s))
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using hlip

private lemma abs_arctan_linear_approx (u₀ s : ℝ) :
    |Real.arctan (u₀ + s) - Real.arctan u₀ - s / (1 + u₀ ^ 2)| ≤ s ^ 2 := by
  let g : ℝ → ℝ := fun r => Real.arctan (u₀ + r) - Real.arctan u₀ - r / (1 + u₀ ^ 2)
  have hd : ∀ r : ℝ, HasDerivAt g ((1 + (u₀ + r) ^ 2)⁻¹ - (1 + u₀ ^ 2)⁻¹) r := by
    intro r
    have h1 : HasDerivAt (fun t : ℝ => Real.arctan (u₀ + t)) (1 + (u₀ + r) ^ 2)⁻¹ r := by
      have h0 := (Real.hasDerivAt_arctan (u₀ + r)).comp r ((hasDerivAt_id r).const_add u₀)
      simpa [Function.comp_def, one_div] using h0
    have h2 : HasDerivAt (fun t : ℝ => t / (1 + u₀ ^ 2)) (1 + u₀ ^ 2)⁻¹ r := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const (1 + u₀ ^ 2)
    exact (h1.sub_const (Real.arctan u₀)).fun_sub h2
  have hd_atan' : ∀ t : ℝ, |(1 + (u₀ + t) ^ 2)⁻¹ - (1 + u₀ ^ 2)⁻¹| ≤ |t| := by
    intro t
    have hder : ∀ w : ℝ, HasDerivAt (fun r : ℝ => (1 + r ^ 2)⁻¹) (-2 * w / (1 + w ^ 2) ^ 2) w := by
      intro w
      have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * w) w := by
        simpa [pow_one] using ((hasDerivAt_id w).pow 2).const_add (1 : ℝ)
      refine (h1.inv (one_add_sq_pos w).ne').congr_deriv ?_
      ring
    have hb : ∀ w : ℝ, ‖-2 * w / (1 + w ^ 2) ^ 2‖ ≤ 1 := by
      intro w
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (one_add_sq_pos w)),
        div_le_one (sq_pos_of_pos (one_add_sq_pos w)), show |-2 * w| = 2 * |w| by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]]
      have h1 : 2 * |w| ≤ 1 + w ^ 2 := by
        have := sq_nonneg (|w| - 1)
        rw [sub_sq, sq_abs] at this
        linarith
      nlinarith [one_add_sq_pos w]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (fun w _ => (hder w).hasDerivWithinAt) (fun w _ => hb w)
      convex_univ (Set.mem_univ u₀) (Set.mem_univ (u₀ + t))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hlip
  have hIcc : ∀ t ∈ Set.Icc (min 0 s) (max 0 s), ‖(1 + (u₀ + t) ^ 2)⁻¹ - (1 + u₀ ^ 2)⁻¹‖ ≤ |s| := by
    intro t ht
    rw [Real.norm_eq_abs]
    refine (hd_atan' t).trans ?_
    rcases le_total 0 s with hs | hs
    · rw [min_eq_left hs, max_eq_right hs] at ht
      rw [abs_of_nonneg ht.1, abs_of_nonneg hs]; exact ht.2
    · rw [min_eq_right hs, max_eq_left hs] at ht
      rw [abs_of_nonpos ht.2, abs_of_nonpos hs]; linarith [ht.1]
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (s := Set.Icc (min 0 s) (max 0 s))
    (fun t _ => (hd t).hasDerivWithinAt) hIcc (convex_Icc _ _)
    ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  calc |g s| ≤ |s| * |s| := hlip
    _ = s ^ 2 := by rw [← sq, sq_abs]

/-- Uniform convergence of the modulated oscillatory integral to the transported profile. -/
private lemma uniform_modulated_approx {η : ℝ} (hη : 0 < η) (h : 𝓢(ℝ, ℂ))
    (hcs : HasCompactSupport (h : ℝ → ℂ))
    (hsupp : ∀ x : ℝ, |x| < η → h x = 0) (u₀ Zmax ε : ℝ) (hZ : 0 ≤ Zmax) (hε : 0 < ε) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R → ∀ z : ℝ, |z| ≤ Zmax →
      Integrable (fun x : ℝ => oscillatoryKernel R z x *
        (h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))) ∧
      ‖(∫ x : ℝ, oscillatoryKernel R z x *
          (h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))) -
        Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) *
          (((2 * Real.pi / Real.sqrt (1 + u₀ ^ 2) : ℝ) : ℂ) * h (z / (1 + u₀ ^ 2)))‖ ≤ ε := by
  let hhat : ℝ → ℂ := fun ξ => ∫ x : ℝ, Complex.exp (-Complex.I * ((x * ξ : ℝ) : ℂ)) * h x
  have hhhat_int : Integrable hhat := by
    have h1 : Integrable (fun ξ : ℝ => 𝓕 (h : ℝ → ℂ) (ξ / (2 * Real.pi))) := by
      have h2 : Integrable (𝓕 (h : ℝ → ℂ)) := by
        rw [← SchwartzMap.fourier_coe]
        exact (𝓕 h).integrable
      exact h2.comp_div (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have heq : hhat = fun ξ => 𝓕 (h : ℝ → ℂ) (ξ / (2 * Real.pi)) :=
      funext fun ξ => mo_ft_eq_fourier (h : ℝ → ℂ) ξ
    rw [heq]
    exact h1
  have htail_lim : Tendsto (fun A : ℝ => ∫ ξ in (-A)..A, ‖hhat ξ‖) atTop (𝓝 (∫ ξ : ℝ, ‖hhat ξ‖)) :=
    intervalIntegral_tendsto_integral hhhat_int.norm tendsto_neg_atTop_atBot tendsto_id
  have htail_ev := (Metric.tendsto_atTop.mp htail_lim) (ε / 4) (by linarith)
  rcases htail_ev with ⟨A₀, hA₀⟩
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := by positivity
  have hA_tail : ∫ ξ in (Set.Ioc (-A) A)ᶜ, ‖hhat ξ‖ ≤ ε / 4 := by
    have hdiff := hA₀ A (le_max_left _ _)
    rw [Real.dist_eq, intervalIntegral.integral_of_le (by linarith : -A ≤ A)] at hdiff
    have hadd := integral_add_compl (measurableSet_Ioc (a := -A) (b := A)) hhhat_int.norm
    have hcompl_eq : (∫ ξ in (Set.Ioc (-A) A)ᶜ, ‖hhat ξ‖) =
        (∫ ξ : ℝ, ‖hhat ξ‖) - ∫ ξ in Set.Ioc (-A) A, ‖hhat ξ‖ := by linarith
    rw [hcompl_eq]
    have := (abs_lt.mp hdiff).1
    linarith
  let M_int : ℝ := ∫ ξ : ℝ, ‖hhat ξ‖
  have hM_nonneg : 0 ≤ M_int := integral_nonneg fun _ => norm_nonneg _
  let R₀ : ℝ := max 1 (2 * (A + Zmax * A ^ 2) * (M_int + 1) / ε)
  refine ⟨R₀, by positivity, fun R hR z hz => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR
  have h_mod_cs : HasCompactSupport (fun x : ℝ => h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) :=
    hcs.mul_right
  have h_mod_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (h : ℝ → ℂ) := h.smooth'
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Complex.I * ((R * u₀ * x : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))
      exact Complex.contDiff_exp.comp hlin
    exact h1.mul h2
  let hR_sch : 𝓢(ℝ, ℂ) := h_mod_cs.toSchwartzMap h_mod_smooth
  have hR_supp : ∀ x : ℝ, |x| < η → hR_sch x = 0 := by
    intro x hx
    change h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)) = 0
    simp [hsupp x hx]
  obtain ⟨hint_x, heq_k⟩ := integral_oscillatoryKernel_mul hR_pos z hη hR_sch hR_supp
  refine ⟨hint_x, ?_⟩
  -- Rewrite the k-integral by translating k = R * u₀ + ξ
  have hft_shift : ∀ k : ℝ,
      (∫ x : ℝ, Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) * hR_sch x) = hhat (k - R * u₀) := by
    intro k
    dsimp [hhat, hR_sch]
    congr 1; ext x
    change Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) *
        (h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((x * (k - R * u₀) : ℝ) : ℂ)) * h x
    rw [show Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) *
        (h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) =
        (Complex.exp (-Complex.I * ((x * k : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) * h x by ring,
      ← Complex.exp_add]
    congr 2; push_cast; ring
  have htrans :
      (∫ k : ℝ, mFun R z k * hhat (k - R * u₀)) =
      ∫ ξ : ℝ, mFun R z (ξ + R * u₀) * hhat ξ := by
    simpa [add_sub_cancel_right] using
      (MeasureTheory.integral_add_right_eq_self
        (fun k : ℝ => mFun R z k * hhat (k - R * u₀)) (R * u₀)).symm
  -- Rewrite the target using mo_fourier_inversion
  have hinv := mo_fourier_inversion h (z / (1 + u₀ ^ 2))
  have htarget :
      Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) *
        (((2 * Real.pi / Real.sqrt (1 + u₀ ^ 2) : ℝ) : ℂ) * h (z / (1 + u₀ ^ 2))) =
      Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) *
        ∫ ξ : ℝ, (Complex.exp (Complex.I * ((z / (1 + u₀ ^ 2) * ξ : ℝ) : ℂ)) *
          (((Real.sqrt (1 + u₀ ^ 2))⁻¹ : ℝ) : ℂ)) * hhat ξ := by
    have hmul :
        (((2 * Real.pi / Real.sqrt (1 + u₀ ^ 2) : ℝ) : ℂ) * h (z / (1 + u₀ ^ 2))) =
        (((Real.sqrt (1 + u₀ ^ 2))⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * h (z / (1 + u₀ ^ 2))) := by
      push_cast; ring
    rw [hmul, ← hinv, ← integral_const_mul]
    congr 1; congr 1; ext ξ; ring
  -- Factor out exp(I * z * R * arctan u₀) from mFun R z (ξ + R * u₀)
  let W₁ : ℝ → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((z * R * (Real.arctan (u₀ + ξ / R) - Real.arctan u₀) : ℝ) : ℂ)) *
      (((Real.sqrt (1 + (u₀ + ξ / R) ^ 2))⁻¹ : ℝ) : ℂ)
  let W₂ : ℝ → ℂ := fun ξ =>
    Complex.exp (Complex.I * ((z / (1 + u₀ ^ 2) * ξ : ℝ) : ℂ)) *
      (((Real.sqrt (1 + u₀ ^ 2))⁻¹ : ℝ) : ℂ)
  have hm_factor : ∀ ξ : ℝ,
      mFun R z (ξ + R * u₀) =
      Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) * W₁ ξ := by
    intro ξ
    have hdiv : (ξ + R * u₀) / R = u₀ + ξ / R := by field_simp [hR_pos.ne']; ring
    unfold mFun
    dsimp [W₁]
    rw [hdiv, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hInt1 : Integrable (fun ξ : ℝ => W₁ ξ * hhat ξ) := by
    have hcont : Continuous W₁ := by
      dsimp [W₁]
      fun_prop (disch := intro ξ; exact (sqrt_one_add_sq_pos (u₀ + ξ / R)).ne')
    refine hhhat_int.norm.mono' (hcont.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    have hW1 : ‖W₁ ξ‖ ≤ 1 := by
      dsimp [W₁]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq _)
    exact mul_le_of_le_one_left (norm_nonneg _) hW1
  have hInt2 : Integrable (fun ξ : ℝ => W₂ ξ * hhat ξ) := by
    have hcont : Continuous W₂ := by
      dsimp [W₂]
      fun_prop
    refine hhhat_int.norm.mono' (hcont.aestronglyMeasurable.mul hhhat_int.aestronglyMeasurable)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    have hW2 : ‖W₂ ξ‖ ≤ 1 := by
      dsimp [W₂]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq _)
    exact mul_le_of_le_one_left (norm_nonneg _) hW2
  have hdiff_eq :
      (∫ x : ℝ, oscillatoryKernel R z x * (h x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))) -
        Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) *
          (((2 * Real.pi / Real.sqrt (1 + u₀ ^ 2) : ℝ) : ℂ) * h (z / (1 + u₀ ^ 2))) =
      Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) *
        ∫ ξ : ℝ, (W₁ ξ - W₂ ξ) * hhat ξ := by
    change (∫ x : ℝ, oscillatoryKernel R z x * hR_sch x) - _ = _
    rw [heq_k]
    simp_rw [hft_shift]
    rw [htrans, htarget]
    have hfac : (∫ ξ : ℝ, mFun R z (ξ + R * u₀) * hhat ξ) =
        Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ)) *
          ∫ ξ : ℝ, W₁ ξ * hhat ξ := by
      rw [← integral_const_mul]
      congr 1; ext ξ; rw [hm_factor ξ, mul_assoc]
    rw [hfac, ← mul_sub, ← integral_sub hInt1 hInt2]
    congr 1; congr 1; ext ξ; ring
  rw [hdiff_eq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- Pointwise bounds on ‖W₁ ξ - W₂ ξ‖
  have hW_le2 : ∀ ξ : ℝ, ‖W₁ ξ - W₂ ξ‖ ≤ 2 := by
    intro ξ
    have h1 : ‖W₁ ξ‖ ≤ 1 := by
      dsimp [W₁]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq _)
    have h2 : ‖W₂ ξ‖ ≤ 1 := by
      dsimp [W₂]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq _)
    linarith [norm_sub_le (W₁ ξ) (W₂ ξ)]
  have hW_small : ∀ ξ : ℝ, ‖W₁ ξ - W₂ ξ‖ ≤ (|ξ| + Zmax * ξ ^ 2) / R := by
    intro ξ
    dsimp [W₁, W₂]
    set e₁ := Complex.exp (Complex.I * ((z * R * (Real.arctan (u₀ + ξ / R) - Real.arctan u₀) : ℝ) : ℂ))
    set e₂ := Complex.exp (Complex.I * ((z / (1 + u₀ ^ 2) * ξ : ℝ) : ℂ))
    set r₁ : ℝ := (Real.sqrt (1 + (u₀ + ξ / R) ^ 2))⁻¹
    set r₂ : ℝ := (Real.sqrt (1 + u₀ ^ 2))⁻¹
    have hsplit : e₁ * (r₁ : ℂ) - e₂ * (r₂ : ℂ) = e₁ * ((r₁ - r₂ : ℝ) : ℂ) + (e₁ - e₂) * (r₂ : ℂ) := by
      push_cast; ring
    rw [hsplit]
    have he1 : ‖e₁‖ = 1 := by dsimp [e₁]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have hr2 : ‖(r₂ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (one_le_sqrt_one_add_sq _)
    have hterm1 : ‖e₁ * ((r₁ - r₂ : ℝ) : ℂ)‖ ≤ |ξ| / R := by
      rw [norm_mul, he1, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |r₁ - r₂| ≤ |ξ / R| := abs_inv_sqrt_sub_le u₀ (ξ / R)
        _ = |ξ| / R := by rw [abs_div, abs_of_pos hR_pos]
    have hterm2 : ‖(e₁ - e₂) * (r₂ : ℂ)‖ ≤ Zmax * ξ ^ 2 / R := by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) hr2).trans ?_
      refine (norm_exp_I_sub_le _ _).trans ?_
      have hphase :
          z * R * (Real.arctan (u₀ + ξ / R) - Real.arctan u₀) - z / (1 + u₀ ^ 2) * ξ =
          z * R * (Real.arctan (u₀ + ξ / R) - Real.arctan u₀ - (ξ / R) / (1 + u₀ ^ 2)) := by
        field_simp [hR_pos.ne']
      rw [hphase, abs_mul, abs_mul, abs_of_pos hR_pos]
      calc |z| * R * |Real.arctan (u₀ + ξ / R) - Real.arctan u₀ - (ξ / R) / (1 + u₀ ^ 2)|
        ≤ Zmax * R * (ξ / R) ^ 2 := by
            have h1 := abs_arctan_linear_approx u₀ (ξ / R)
            have h2 : |z| * R ≤ Zmax * R := by gcongr
            calc |z| * R * |Real.arctan (u₀ + ξ / R) - Real.arctan u₀ - (ξ / R) / (1 + u₀ ^ 2)|
              ≤ |z| * R * (ξ / R) ^ 2 := by gcongr
              _ ≤ Zmax * R * (ξ / R) ^ 2 := by gcongr
        _ = Zmax * ξ ^ 2 / R := by field_simp [hR_pos.ne']
    calc ‖e₁ * ((r₁ - r₂ : ℝ) : ℂ) + (e₁ - e₂) * (r₂ : ℂ)‖
      ≤ ‖e₁ * ((r₁ - r₂ : ℝ) : ℂ)‖ + ‖(e₁ - e₂) * (r₂ : ℂ)‖ := norm_add_le _ _
      _ ≤ |ξ| / R + Zmax * ξ ^ 2 / R := add_le_add hterm1 hterm2
      _ = (|ξ| + Zmax * ξ ^ 2) / R := by ring
  -- Split the integral into Set.Ioc (-A) A and its complement
  have hDiff_int : Integrable (fun ξ : ℝ => (W₁ ξ - W₂ ξ) * hhat ξ) := by
    have heq : (fun ξ : ℝ => (W₁ ξ - W₂ ξ) * hhat ξ) = fun ξ => W₁ ξ * hhat ξ - W₂ ξ * hhat ξ := by
      ext ξ; ring
    rw [heq]; exact hInt1.sub hInt2
  calc
    ‖∫ ξ : ℝ, (W₁ ξ - W₂ ξ) * hhat ξ‖
      ≤ ∫ ξ : ℝ, ‖(W₁ ξ - W₂ ξ) * hhat ξ‖ := norm_integral_le_integral_norm _
    _ = (∫ ξ in Set.Ioc (-A) A, ‖(W₁ ξ - W₂ ξ) * hhat ξ‖) +
        (∫ ξ in (Set.Ioc (-A) A)ᶜ, ‖(W₁ ξ - W₂ ξ) * hhat ξ‖) :=
        (integral_add_compl measurableSet_Ioc hDiff_int.norm).symm
    _ ≤ ((A + Zmax * A ^ 2) / R) * M_int + 2 * (ε / 4) := by
        apply add_le_add
        · calc
            ∫ ξ in Set.Ioc (-A) A, ‖(W₁ ξ - W₂ ξ) * hhat ξ‖
              ≤ ∫ ξ in Set.Ioc (-A) A, ((A + Zmax * A ^ 2) / R) * ‖hhat ξ‖ := by
                refine setIntegral_mono_on hDiff_int.norm.integrableOn
                  (hhhat_int.norm.const_mul _).integrableOn measurableSet_Ioc fun ξ hξ => ?_
                rw [norm_mul]
                have hξ_abs : |ξ| ≤ A := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
                have hξ_sq : ξ ^ 2 ≤ A ^ 2 := by
                  rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ξ]) hξ_abs
                have hbd : ‖W₁ ξ - W₂ ξ‖ ≤ (A + Zmax * A ^ 2) / R := by
                  refine (hW_small ξ).trans ?_
                  gcongr
                exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
            _ = ((A + Zmax * A ^ 2) / R) * ∫ ξ in Set.Ioc (-A) A, ‖hhat ξ‖ :=
                integral_const_mul _ _
            _ ≤ ((A + Zmax * A ^ 2) / R) * M_int :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_le_integral hhhat_int.norm (ae_of_all _ fun _ => norm_nonneg _))
                  (by positivity)
        · calc
            ∫ ξ in (Set.Ioc (-A) A)ᶜ, ‖(W₁ ξ - W₂ ξ) * hhat ξ‖
              ≤ ∫ ξ in (Set.Ioc (-A) A)ᶜ, 2 * ‖hhat ξ‖ := by
                refine setIntegral_mono_on hDiff_int.norm.integrableOn
                  (hhhat_int.norm.const_mul 2).integrableOn measurableSet_Ioc.compl fun ξ _ => ?_
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hW_le2 ξ) (norm_nonneg _)
            _ = 2 * ∫ ξ in (Set.Ioc (-A) A)ᶜ, ‖hhat ξ‖ := integral_const_mul _ _
            _ ≤ 2 * (ε / 4) := by gcongr
    _ ≤ ε / 2 + ε / 2 := by
        have hR2 : 2 * (A + Zmax * A ^ 2) * (M_int + 1) / ε ≤ R := le_trans (le_max_right _ _) hR
        have h1 : ((A + Zmax * A ^ 2) / R) * M_int ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
          have h2 : 2 * (A + Zmax * A ^ 2) * (M_int + 1) ≤ R * ε := (div_le_iff₀ hε).mp hR2
          have h3 : (A + Zmax * A ^ 2) * M_int ≤ (A + Zmax * A ^ 2) * (M_int + 1) := by
            have : 0 ≤ A + Zmax * A ^ 2 := by positivity
            linarith
          linarith
        linarith
    _ = ε := by ring

end OMA.P_mo_481206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481206.main) := by
  intro ⟨G, hG_smooth, ⟨CG, hG_bdd⟩, hG_nc, h_disj⟩
  have hGc : Continuous G := hG_smooth.continuous
  obtain ⟨x₀, u₀, hx₀, hu₀, hGne⟩ := OMA.P_mo_481206.exists_dilated_ne hGc hG_nc
  let lam : ℝ := 1 + u₀ ^ 2
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  let z₀ : ℝ := lam * x₀
  let D : ℝ := ‖G x₀ - G z₀‖
  have hD_pos : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hGne)
  -- Use continuity of G at x₀ and z₀ to choose δ > 0
  have hcont_x₀ := Metric.continuousAt_iff.mp (hGc.continuousAt (x := x₀)) (D / 4) (by linarith)
  have hcont_z₀ := Metric.continuousAt_iff.mp (hGc.continuousAt (x := z₀)) (D / 4) (by linarith)
  rcases hcont_x₀ with ⟨δ₁, hδ₁, hG_x₀⟩
  rcases hcont_z₀ with ⟨δ₂, hδ₂, hG_z₀⟩
  let δ : ℝ := min (|x₀| / 2) (min δ₁ (δ₂ / lam))
  have hδ_pos : 0 < δ := by
    have : 0 < |x₀| / 2 := by positivity
    have : 0 < δ₂ / lam := div_pos hδ₂ hlam_pos
    exact lt_min ‹_› (lt_min hδ₁ ‹_›)
  let η : ℝ := |x₀| / 2
  have hη_pos : 0 < η := by positivity
  let ηz : ℝ := lam * (δ / 2)
  have hηz_pos : 0 < ηz := by positivity
  -- Smooth compactly supported bump function φ centered at x₀ with rIn = δ/2, rOut = δ
  let φ : ContDiffBump x₀ := ⟨δ / 2, δ, by linarith, by linarith⟩
  let c₀ : ℝ := min 1 (Real.sqrt (2 * δ))⁻¹
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith)))
  have hc₀_le1 : c₀ ≤ 1 := min_le_left _ _
  have hc₀_sq : c₀ ^ 2 * (2 * δ) ≤ 1 := by
    have h1 : c₀ ≤ (Real.sqrt (2 * δ))⁻¹ := min_le_right _ _
    have h2 : c₀ ^ 2 ≤ ((Real.sqrt (2 * δ))⁻¹) ^ 2 := sq_le_sq' (by linarith) h1
    have h3 : ((Real.sqrt (2 * δ))⁻¹) ^ 2 * (2 * δ) = 1 := by
      rw [inv_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * δ)]
      exact inv_mul_cancel₀ (by linarith)
    calc c₀ ^ 2 * (2 * δ) ≤ ((Real.sqrt (2 * δ))⁻¹) ^ 2 * (2 * δ) := by gcongr
      _ = 1 := h3
  -- Build h₁ = c₀ * φ and h₂ = c₀ * G * φ as Schwartz functions supported in {|x| ≥ η}
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff
  have hφ_cs : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) :=
    φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hh₁_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (c₀ : ℂ) * ((φ x : ℝ) : ℂ)) :=
    contDiff_const.mul hφ_smooth
  have hh₁_cs : HasCompactSupport (fun x : ℝ => (c₀ : ℂ) * ((φ x : ℝ) : ℂ)) :=
    hφ_cs.mul_left
  have hh₂_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => G x * ((c₀ : ℂ) * ((φ x : ℝ) : ℂ))) :=
    hG_smooth.mul hh₁_smooth
  have hh₂_cs : HasCompactSupport (fun x : ℝ => G x * ((c₀ : ℂ) * ((φ x : ℝ) : ℂ))) :=
    hh₁_cs.mul_left
  let h₁ : 𝓢(ℝ, ℂ) := hh₁_cs.toSchwartzMap hh₁_smooth
  let h₂ : 𝓢(ℝ, ℂ) := hh₂_cs.toSchwartzMap hh₂_smooth
  have hφ_zero_near0 : ∀ x : ℝ, |x| < η → φ x = 0 := by
    intro x hx
    apply φ.zero_of_le_dist
    change δ ≤ |x - x₀|
    have hδ_le : δ ≤ |x₀| / 2 := min_le_left _ _
    have htri : |x₀| - |x| ≤ |x - x₀| := by
      have := abs_sub_abs_le_abs_sub x₀ x
      rw [abs_sub_comm] at this
      linarith
    dsimp [η] at hx
    linarith
  have hh₁_supp : ∀ x : ℝ, |x| < η → h₁ x = 0 := by
    intro x hx; change (c₀ : ℂ) * ((φ x : ℝ) : ℂ) = 0; simp [hφ_zero_near0 x hx]
  have hh₂_supp : ∀ x : ℝ, |x| < η → h₂ x = 0 := by
    intro x hx; change G x * ((c₀ : ℂ) * ((φ x : ℝ) : ℂ)) = 0; simp [hφ_zero_near0 x hx]
  -- Define lower bound constant γ > 0
  let γ : ℝ := (2 * Real.pi / Real.sqrt lam) * c₀ * (D / 2)
  have hγ_pos : 0 < γ := by
    have : 0 < 2 * Real.pi / Real.sqrt lam := div_pos (by positivity) (Real.sqrt_pos.mpr hlam_pos)
    positivity
  let CG' : ℝ := max CG 0 + 1
  have hCG'_pos : 0 < CG' := by positivity
  have hG_bdd' : ∀ x : ℝ, ‖G x‖ ≤ CG' := fun x =>
    (hG_bdd x).trans (le_trans (le_max_left _ _) (by linarith))
  let Zmax : ℝ := |z₀| + ηz
  have hZmax_nonneg : 0 ≤ Zmax := by positivity
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := OMA.P_mo_481206.uniform_modulated_approx hη_pos h₁ hh₁_cs hh₁_supp
    u₀ Zmax (γ / (4 * CG')) hZmax_nonneg (by positivity)
  obtain ⟨R₂, hR₂_pos, hR₂⟩ := OMA.P_mo_481206.uniform_modulated_approx hη_pos h₂ hh₂_cs hh₂_supp
    u₀ Zmax (γ / 4) hZmax_nonneg (by positivity)
  let R₀ : ℝ := max (max R₁ R₂) (max 1 (2 / ηz))
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1) (le_trans (le_max_left _ _) (le_max_right _ _))
  -- For every R ≥ R₀, build test function f_R and get uniform lower bound γ / 2 on [z₀ - ηz, z₀ + ηz]
  have hmain_bound : ∀ R : ℝ, R₀ ≤ R →
      let fR : ℝ → ℂ := fun x => h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))
      MemLp fR 2 volume ∧ eLpNorm fR 2 volume ≤ 1 ∧ (∀ x : ℝ, ‖fR x‖ ≤ 1) ∧
      ∀ z ∈ Set.Icc (z₀ - ηz) (z₀ + ηz),
        γ / 2 ≤ ‖OMA.S_mo_481206.integralOp G R fR z‖ := by
    intro R hR
    dsimp only
    let fR : ℝ → ℂ := fun x => h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))
    have hfR_norm : ∀ x : ℝ, ‖fR x‖ ≤ c₀ := by
      intro x
      dsimp [fR, h₁]
      change ‖((c₀ : ℂ) * ((φ x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))‖ ≤ c₀
      rw [norm_mul, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le,
        Real.norm_of_nonneg φ.nonneg]
      exact mul_le_of_le_one_right hc₀_pos.le φ.le_one
    have hfR_le1 : ∀ x : ℝ, ‖fR x‖ ≤ 1 := fun x => (hfR_norm x).trans hc₀_le1
    have hfR_zero_out : ∀ x : ℝ, x ∉ Set.Icc (x₀ - δ) (x₀ + δ) → fR x = 0 := by
      intro x hx
      have hdist : δ ≤ dist x x₀ := by
        rw [Real.dist_eq]
        by_contra hlt
        push Not at hlt
        have habs := abs_lt.mp hlt
        exact hx ⟨by linarith, by linarith⟩
      dsimp [fR, h₁]
      change ((c₀ : ℂ) * ((φ x : ℝ) : ℂ)) * _ = 0
      simp [φ.zero_of_le_dist hdist]
    have hfR_cont : Continuous fR := by
      dsimp [fR]
      have h1 : Continuous (h₁ : ℝ → ℂ) := h₁.continuous
      have h2 : Continuous (fun x : ℝ => Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) := by
        fun_prop
      exact h1.mul h2
    have hfR_cs : HasCompactSupport fR := hh₁_cs.mul_right
    have hfR_memLp : MemLp fR 2 volume := hfR_cont.memLp_of_hasCompactSupport hfR_cs
    have hfR_L2 : eLpNorm fR 2 volume ≤ 1 := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      have h_int_le : (∫⁻ x : ℝ, ‖fR x‖ₑ ^ (2 : ℝ)) ≤ 1 := by
        calc
          (∫⁻ x : ℝ, ‖fR x‖ₑ ^ (2 : ℝ))
            ≤ ∫⁻ x : ℝ, (Set.Icc (x₀ - δ) (x₀ + δ)).indicator (fun _ => ENNReal.ofReal (c₀ ^ 2)) x := by
              refine lintegral_mono fun x => ?_
              by_cases hx : x ∈ Set.Icc (x₀ - δ) (x₀ + δ)
              · rw [Set.indicator_of_mem hx, ← ofReal_norm, ENNReal.rpow_two,
                  ← ENNReal.ofReal_pow (norm_nonneg _)]
                exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [norm_nonneg (fR x)]) (hfR_norm x))
              · rw [Set.indicator_of_notMem hx, hfR_zero_out x hx, enorm_zero,
                  ENNReal.zero_rpow_of_pos (by norm_num)]
          _ = ENNReal.ofReal (c₀ ^ 2) * volume (Set.Icc (x₀ - δ) (x₀ + δ)) := by
              rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
          _ = ENNReal.ofReal (c₀ ^ 2) * ENNReal.ofReal (2 * δ) := by
              rw [Real.volume_Icc]
              congr 2; ring
          _ = ENNReal.ofReal (c₀ ^ 2 * (2 * δ)) := (ENNReal.ofReal_mul (sq_nonneg c₀)).symm
          _ ≤ 1 := (ENNReal.ofReal_le_ofReal hc₀_sq).trans ENNReal.ofReal_one.le
      calc (∫⁻ x : ℝ, ‖fR x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (1 : ENNReal) ^ (1 / (2 : ℝ)) := ENNReal.rpow_le_rpow h_int_le (by norm_num)
        _ = 1 := ENNReal.one_rpow _
    refine ⟨hfR_memLp, hfR_L2, hfR_le1, fun z hz => ?_⟩
    have hz_abs : |z| ≤ Zmax := by
      rw [abs_le]
      have h1 := le_abs_self z₀
      have h2 := neg_le_abs z₀
      constructor <;> linarith [hz.1, hz.2]
    obtain ⟨hint1, hb1⟩ := hR₁ R (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR) z hz_abs
    obtain ⟨hint2, hb2⟩ := hR₂ R (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR) z hz_abs
    have hop_eq : OMA.S_mo_481206.integralOp G R fR z =
        (∫ x : ℝ, OMA.S_mo_481206.oscillatoryKernel R z x *
          (h₂ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))) -
        G z * (∫ x : ℝ, OMA.S_mo_481206.oscillatoryKernel R z x *
          (h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))) := by
      unfold OMA.S_mo_481206.integralOp OMA.S_mo_481206.kernel
      rw [← integral_const_mul, ← integral_sub hint2 (hint1.const_mul (G z))]
      congr 1; ext x
      dsimp [fR, h₁, h₂]
      change (G x - G z) * OMA.S_mo_481206.oscillatoryKernel R z x *
          (((c₀ : ℂ) * ((φ x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) =
        OMA.S_mo_481206.oscillatoryKernel R z x *
          ((G x * ((c₀ : ℂ) * ((φ x : ℝ) : ℂ))) * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) -
        G z * (OMA.S_mo_481206.oscillatoryKernel R z x *
          (((c₀ : ℂ) * ((φ x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))))
      ring
    rw [hop_eq]
    set A₂ := ∫ x : ℝ, OMA.S_mo_481206.oscillatoryKernel R z x *
        (h₂ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))
    set A₁ := ∫ x : ℝ, OMA.S_mo_481206.oscillatoryKernel R z x *
        (h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ)))
    set E := Complex.exp (Complex.I * ((z * R * Real.arctan u₀ : ℝ) : ℂ))
    set B₂ := E * (((2 * Real.pi / Real.sqrt lam : ℝ) : ℂ) * h₂ (z / lam))
    set B₁ := E * (((2 * Real.pi / Real.sqrt lam : ℝ) : ℂ) * h₁ (z / lam))
    -- Lower bound on ‖B₂ - G z * B₁‖
    have hφ_val : φ (z / lam) = 1 := by
      apply φ.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |z / lam - x₀| ≤ δ / 2
      have heq : z / lam - x₀ = (z - z₀) / lam := by dsimp [z₀]; field_simp [hlam_pos.ne']
      rw [heq, abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      have habs : |z - z₀| ≤ ηz := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      dsimp [ηz] at habs
      linarith
    have hG_diff : D / 2 ≤ ‖G (z / lam) - G z‖ := by
      have hx_dist : dist (z / lam) x₀ < δ₁ := by
        rw [Real.dist_eq]
        have heq : z / lam - x₀ = (z - z₀) / lam := by dsimp [z₀]; field_simp [hlam_pos.ne']
        rw [heq, abs_div, abs_of_pos hlam_pos, div_lt_iff₀ hlam_pos]
        have habs : |z - z₀| ≤ ηz := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hδ_le : δ ≤ δ₁ := le_trans (min_le_right _ _) (min_le_left _ _)
        dsimp [ηz] at habs
        nlinarith
      have hz_dist : dist z z₀ < δ₂ := by
        rw [Real.dist_eq]
        have habs : |z - z₀| ≤ ηz := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
        have hδ_le : δ ≤ δ₂ / lam := le_trans (min_le_right _ _) (min_le_right _ _)
        have h1 : lam * δ ≤ δ₂ := (le_div_iff₀' hlam_pos).mp hδ_le
        dsimp [ηz] at habs
        nlinarith
      have h1 : ‖G (z / lam) - G x₀‖ < D / 4 := by simpa [dist_eq_norm] using hG_x₀ hx_dist
      have h2 : ‖G z - G z₀‖ < D / 4 := by simpa [dist_eq_norm] using hG_z₀ hz_dist
      have htri : D ≤ ‖G (z / lam) - G x₀‖ + ‖G (z / lam) - G z‖ + ‖G z - G z₀‖ := by
        dsimp [D]
        have heq : G x₀ - G z₀ = -(G (z / lam) - G x₀) + (G (z / lam) - G z) + (G z - G z₀) := by ring
        rw [heq]
        calc ‖-(G (z / lam) - G x₀) + (G (z / lam) - G z) + (G z - G z₀)‖
          ≤ ‖-(G (z / lam) - G x₀) + (G (z / lam) - G z)‖ + ‖G z - G z₀‖ := norm_add_le _ _
          _ ≤ (‖-(G (z / lam) - G x₀)‖ + ‖G (z / lam) - G z‖) + ‖G z - G z₀‖ := by
              gcongr; exact norm_add_le _ _
          _ = ‖G (z / lam) - G x₀‖ + ‖G (z / lam) - G z‖ + ‖G z - G z₀‖ := by rw [norm_neg]
      linarith
    have hB_norm : γ ≤ ‖B₂ - G z * B₁‖ := by
      have hBeq : B₂ - G z * B₁ =
          E * (((2 * Real.pi / Real.sqrt lam : ℝ) : ℂ) * ((c₀ : ℂ) * (G (z / lam) - G z))) := by
        dsimp [B₂, B₁, h₂, h₁]
        change E * (((2 * Real.pi / Real.sqrt lam : ℝ) : ℂ) * (G (z / lam) * ((c₀ : ℂ) * ((φ (z / lam) : ℝ) : ℂ)))) -
          G z * (E * (((2 * Real.pi / Real.sqrt lam : ℝ) : ℂ) * ((c₀ : ℂ) * ((φ (z / lam) : ℝ) : ℂ)))) = _
        rw [hφ_val]; push_cast; ring
      rw [hBeq, norm_mul, norm_mul, norm_mul,
        show ‖E‖ = 1 by dsimp [E]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I],
        one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _)),
        Real.norm_of_nonneg hc₀_pos.le, ← mul_assoc]
      dsimp [γ]
      have : 0 ≤ (2 * Real.pi / Real.sqrt lam) * c₀ := by positivity
      gcongr
    have hErr : ‖(A₂ - G z * A₁) - (B₂ - G z * B₁)‖ ≤ γ / 2 := by
      have hsp : (A₂ - G z * A₁) - (B₂ - G z * B₁) = (A₂ - B₂) - G z * (A₁ - B₁) := by ring
      rw [hsp]
      calc ‖(A₂ - B₂) - G z * (A₁ - B₁)‖
        ≤ ‖A₂ - B₂‖ + ‖G z * (A₁ - B₁)‖ := norm_sub_le _ _
        _ = ‖A₂ - B₂‖ + ‖G z‖ * ‖A₁ - B₁‖ := by rw [norm_mul]
        _ ≤ γ / 4 + CG' * (γ / (4 * CG')) := by
            gcongr
            · exact hG_bdd' z
        _ = γ / 2 := by field_simp [hCG'_pos.ne']; ring
    have hrev := norm_sub_norm_le (B₂ - G z * B₁) (A₂ - G z * A₁)
    rw [norm_sub_rev (B₂ - G z * B₁) (A₂ - G z * A₁)] at hrev
    linarith
  -- Helper: a nonnegative ENNReal sequence bounded below by a positive constant eventually cannot tend to 0
  have not_tendsto_zero_of_eventually_ge : ∀ (F : ℝ → ENNReal) (c : ENNReal),
      c ≠ 0 → (∀ R : ℝ, R₀ ≤ R → c ≤ F R) → ¬ Tendsto F atTop (𝓝 0) := by
    intro F c hc hge ht
    have hle : c ≤ 0 := ge_of_tendsto ht (eventually_atTop.mpr ⟨R₀, hge⟩)
    exact hc (le_antisymm hle zero_le)
  -- Helper: integer lattice points in [z₀ - ηz, z₀ + ηz] for R ≥ R₀
  have hlat : ∀ R : ℝ, R₀ ≤ R →
      let lo : ℤ := ⌈R * (z₀ - ηz)⌉
      let hi : ℤ := ⌊R * (z₀ + ηz)⌋
      (Finset.Icc lo hi).Nonempty ∧
      R * ηz ≤ ((Finset.Icc lo hi).card : ℝ) ∧
      ∀ n ∈ Finset.Icc lo hi, ((n : ℝ) / R) ∈ Set.Icc (z₀ - ηz) (z₀ + ηz) := by
    intro R hR
    have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have hR2 : 2 / ηz ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hR
    have hR_pos : 0 < R := by linarith
    have hRη : 2 ≤ R * ηz := by rwa [div_le_iff₀ hηz_pos] at hR2
    dsimp only
    set lo : ℤ := ⌈R * (z₀ - ηz)⌉
    set hi : ℤ := ⌊R * (z₀ + ηz)⌋
    have hlo_lt : (lo : ℝ) < R * (z₀ - ηz) + 1 := Int.ceil_lt_add_one _
    have hhi_gt : R * (z₀ + ηz) - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
    have hdiff : R * ηz < (hi : ℝ) - (lo : ℝ) + 1 := by linarith
    have hle : lo ≤ hi := by
      have : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
      have : lo < hi + 1 := by exact_mod_cast this
      omega
    refine ⟨Finset.nonempty_Icc.mpr hle, ?_, ?_⟩
    · rw [Int.card_Icc]
      have hcast : ((hi + 1 - lo).toNat : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
        have hnn : 0 ≤ hi + 1 - lo := by omega
        have hz : ((hi + 1 - lo).toNat : ℤ) = hi - lo + 1 := by
          rw [Int.toNat_of_nonneg hnn]; ring
        calc ((hi + 1 - lo).toNat : ℝ) = (((hi + 1 - lo).toNat : ℤ) : ℝ) := (Int.cast_natCast _).symm
          _ = ((hi - lo + 1 : ℤ) : ℝ) := by rw [hz]
          _ = (hi : ℝ) - (lo : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      exact hdiff.le
    · intro n hn
      rw [Finset.mem_Icc] at hn
      constructor
      · rw [le_div_iff₀ hR_pos]
        calc (z₀ - ηz) * R = R * (z₀ - ηz) := mul_comm _ _
          _ ≤ (lo : ℝ) := Int.le_ceil _
          _ ≤ (n : ℝ) := by exact_mod_cast hn.1
      · rw [div_le_iff₀ hR_pos]
        calc (n : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hn.2
          _ ≤ R * (z₀ + ηz) := Int.floor_le _
          _ = (z₀ + ηz) * R := mul_comm _ _
  -- Refute all three disjuncts!
  rcases h_disj with h_schur | h_wop | h_uop
  · refine not_tendsto_zero_of_eventually_ge (OMA.S_mo_481206.schurSup G)
      (ENNReal.ofReal (γ / 2)) (by simp; linarith) ?_ h_schur
    intro R hR
    obtain ⟨_, _, hfR_le1, hbound⟩ := hmain_bound R hR
    obtain ⟨⟨n₀, hn₀⟩, _, hmem⟩ := hlat R hR
    let z : ℝ := (n₀ : ℝ) / R
    have hz := hmem n₀ hn₀
    have hγ2 : ENNReal.ofReal (γ / 2) ≤ ‖OMA.S_mo_481206.integralOp G R
        (fun x => h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))) z‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound z hz)
    refine hγ2.trans ?_
    refine le_trans ?_ (le_iSup (fun n : ℤ => ∫⁻ x : ℝ, ‖OMA.S_mo_481206.kernel G R ((n : ℝ) / R) x‖ₑ) n₀)
    unfold OMA.S_mo_481206.integralOp
    refine (MeasureTheory.enorm_integral_le_lintegral_enorm _).trans ?_
    refine lintegral_mono fun x => ?_
    rw [enorm_mul]
    have hf1 : ‖h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (hfR_le1 x)).trans ENNReal.ofReal_one.le
    exact mul_le_of_le_one_right zero_le hf1
  · refine not_tendsto_zero_of_eventually_ge (OMA.S_mo_481206.weightedOpNorm G)
      ((ENNReal.ofReal (ηz * (γ / 2) ^ 2)) ^ (1 / 2 : ℝ))
      (by
        have hpos : 0 < ηz * (γ / 2) ^ 2 := by positivity
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top).ne')
      ?_ h_wop
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    obtain ⟨hfR_memLp, hfR_L2, _, hbound⟩ := hmain_bound R hR
    obtain ⟨_, hcard, hmem⟩ := hlat R hR
    let fR : ℝ → ℂ := fun x => h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))
    refine le_trans ?_ (le_iSup₂_of_le fR hfR_memLp (le_iSup_of_le hfR_L2 le_rfl))
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    let S := Finset.Icc ⌈R * (z₀ - ηz)⌉ ⌊R * (z₀ + ηz)⌋
    have hsum : ENNReal.ofReal (R * ηz) * ENNReal.ofReal ((γ / 2) ^ 2) ≤
        ∑' n : ℤ, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 := by
      calc ENNReal.ofReal (R * ηz) * ENNReal.ofReal ((γ / 2) ^ 2)
        ≤ (S.card : ENNReal) * ENNReal.ofReal ((γ / 2) ^ 2) := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hcard
        _ = ∑ _n ∈ S, ENNReal.ofReal ((γ / 2) ^ 2) := by simp
        _ ≤ ∑ n ∈ S, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [norm_nonneg (OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R))])
              (hbound _ (hmem n hn)))
        _ ≤ ∑' n : ℤ, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 :=
            ENNReal.sum_le_tsum S
    calc ENNReal.ofReal (ηz * (γ / 2) ^ 2)
      = ENNReal.ofReal (1 / R) * (ENNReal.ofReal (R * ηz) * ENNReal.ofReal ((γ / 2) ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hR_pos.ne']
      _ ≤ ENNReal.ofReal (1 / R) * ∑' n : ℤ, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 := by
          gcongr
  · refine not_tendsto_zero_of_eventually_ge (OMA.S_mo_481206.unweightedOpNorm G)
      ((ENNReal.ofReal (ηz * (γ / 2) ^ 2)) ^ (1 / 2 : ℝ))
      (by
        have hpos : 0 < ηz * (γ / 2) ^ 2 := by positivity
        exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top).ne')
      ?_ h_uop
    intro R hR
    have hR1 : 1 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR
    have hR_pos : 0 < R := by linarith
    obtain ⟨hfR_memLp, hfR_L2, _, hbound⟩ := hmain_bound R hR
    obtain ⟨_, hcard, hmem⟩ := hlat R hR
    let fR : ℝ → ℂ := fun x => h₁ x * Complex.exp (Complex.I * ((R * u₀ * x : ℝ) : ℂ))
    refine le_trans ?_ (le_iSup₂_of_le fR hfR_memLp (le_iSup_of_le hfR_L2 le_rfl))
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    let S := Finset.Icc ⌈R * (z₀ - ηz)⌉ ⌊R * (z₀ + ηz)⌋
    have hsum : ENNReal.ofReal (R * ηz) * ENNReal.ofReal ((γ / 2) ^ 2) ≤
        ∑' n : ℤ, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 := by
      calc ENNReal.ofReal (R * ηz) * ENNReal.ofReal ((γ / 2) ^ 2)
        ≤ (S.card : ENNReal) * ENNReal.ofReal ((γ / 2) ^ 2) := by
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal hcard
        _ = ∑ _n ∈ S, ENNReal.ofReal ((γ / 2) ^ 2) := by simp
        _ ≤ ∑ n ∈ S, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [norm_nonneg (OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R))])
              (hbound _ (hmem n hn)))
        _ ≤ ∑' n : ℤ, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 :=
            ENNReal.sum_le_tsum S
    have hle_R : ηz * (γ / 2) ^ 2 ≤ R * ηz * (γ / 2) ^ 2 := by
      have : 0 ≤ ηz * (γ / 2) ^ 2 := by positivity
      nlinarith
    calc ENNReal.ofReal (ηz * (γ / 2) ^ 2)
      ≤ ENNReal.ofReal (R * ηz * (γ / 2) ^ 2) := ENNReal.ofReal_le_ofReal hle_R
      _ = ENNReal.ofReal (R * ηz) * ENNReal.ofReal ((γ / 2) ^ 2) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ∑' n : ℤ, ‖OMA.S_mo_481206.integralOp G R fR ((n : ℝ) / R)‖ₑ ^ 2 := hsum
