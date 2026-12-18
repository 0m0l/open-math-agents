import OMAStatements.S_mo_448870

open MeasureTheory Set
open scoped Nat

namespace OMA.S_mo_448870

private theorem integrable_gamma_scaled (m : ℕ) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-(r * t))) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent
    (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  have hs := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => Real.exp (-t) * t ^ m) 0 hr).2 (by simpa only [mul_zero] using h)
  have he :
      (fun t : ℝ => (r ^ m)⁻¹ * (Real.exp (-(r * t)) * (r * t) ^ m)) =
        (fun t : ℝ => t ^ m * Real.exp (-(r * t))) := by
    funext t
    rw [mul_pow]
    field_simp [pow_ne_zero m hr.ne']
  rw [← he]
  exact hs.const_mul _

/-- An integrable bound for the cosine series uses Gamma densities at rate `1 - a`. -/
private theorem integrable_weight (m : ℕ) (a : ℝ) (ha : a < 1) :
    IntegrableOn (fun t : ℝ => t ^ (m + 1) / (Real.exp t - 1) * Real.exp (a * t))
      (Ioi 0) := by
  have hr : 0 < 1 - a := sub_pos.mpr ha
  have hb := (integrable_gamma_scaled m (1 - a) hr).add
    (integrable_gamma_scaled (m + 1) (1 - a) hr)
  let g : ℝ → ℝ := fun t => t ^ (m + 1) / (Real.exp t - 1) * Real.exp (a * t)
  change Integrable g (volume.restrict (Ioi 0))
  refine hb.mono' (by unfold g; fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hx := Real.exp_pos t
  have hd : 0 < Real.exp t - 1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr ht')
  have he : t * Real.exp t ≤ (1 + t) * (Real.exp t - 1) := by
    linarith [Real.add_one_le_exp t]
  have hq : t / (Real.exp t - 1) ≤ (1 + t) / Real.exp t :=
    (div_le_div_iff₀ hd hx).2 he
  have hne : 0 ≤ g t := by dsimp [g]; positivity
  rw [Real.norm_of_nonneg hne]
  calc
    g t = t ^ m * Real.exp (a * t) * (t / (Real.exp t - 1)) := by
      dsimp [g]; rw [pow_succ]; ring
    _ ≤ t ^ m * Real.exp (a * t) * ((1 + t) / Real.exp t) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (fun t : ℝ => t ^ m * Real.exp (-((1 - a) * t)) +
        t ^ (m + 1) * Real.exp (-((1 - a) * t))) t := by
      dsimp only
      rw [div_eq_mul_inv, ← Real.exp_neg, pow_succ]
      rw [show -((1 - a) * t) = a * t + -t by ring, Real.exp_add]
      ring

private theorem geometric_kernel {t : ℝ} (ht : 0 < t) :
    HasSum (fun j : ℕ => Real.exp (-(((j + 1 : ℕ) : ℝ) * t)))
      ((Real.exp t - 1)⁻¹) := by
  have hp : 0 < Real.exp t := Real.exp_pos _
  have hp1 : 1 < Real.exp t := by simpa using Real.exp_lt_exp.mpr ht
  have hlt : Real.exp (-t) < 1 := by
    simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le hlt).mul_left
    (Real.exp (-t))
  have hterm : (fun j : ℕ => Real.exp (-(((j + 1 : ℕ) : ℝ) * t))) =
      (fun j : ℕ => Real.exp (-t) * Real.exp (-t) ^ j) := by
    funext j
    rw [Nat.cast_add, Nat.cast_one]
    rw [show -(((j : ℝ) + 1) * t) = -t + j * (-t) by ring, Real.exp_add,
      Real.exp_nat_mul]
  have hval : (Real.exp t - 1)⁻¹ = Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
    rw [Real.exp_neg]
    have hp' : Real.exp t ≠ 0 := hp.ne'
    have ht' : Real.exp t - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
    field_simp
  rw [hterm, hval]
  exact h

private theorem gamma_moment (m j : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ m * Real.exp (-(((j + 1 : ℕ) : ℝ) * t))) =
      (m ! : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) ^ (m + 1))) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := ((m + 1 : ℕ) : ℝ)) (r := ((j + 1 : ℕ) : ℝ))
    (by positivity) (by positivity)
  have hc : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hg : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m ! : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial m
  simpa only [hc, Real.rpow_natCast, hg, div_pow, one_pow, mul_comm] using h

/-- Integrating the geometric expansion of the kernel gives the Euler value. -/
private theorem euler_moment (n : ℕ) (hn : 0 < n) :
    (∫ t : ℝ in Ioi 0, t ^ (2 * n - 1) / (Real.exp t - 1)) =
      ((2 * n - 1)! : ℝ) * eulerValue n := by
  let m := 2 * n - 1
  have hm : m + 1 = 2 * n := by dsimp [m]; omega
  have hmp : m - 1 + 1 = m := by dsimp [m]; omega
  let F : ℕ → ℝ → ℝ := fun j t => t ^ m * Real.exp (-(((j + 1 : ℕ) : ℝ) * t))
  let f : ℝ → ℝ := fun t => t ^ m / (Real.exp t - 1)
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasSum (fun j => F j t) (f t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simpa [F, f, div_eq_mul_inv] using (geometric_kernel ht).mul_left (t ^ m)
  have hint : Integrable f (volume.restrict (Ioi 0)) := by
    change IntegrableOn f (Ioi 0)
    have h := integrable_weight (m - 1) 0 (by norm_num)
    simpa [f, hmp] using h
  have hseries := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    F (f := f) (F := F) (by intro j; unfold F; fun_prop)
    (by
      intro j
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      dsimp [F]
      rw [abs_of_nonneg (by positivity)])
    (hpoint.mono fun t h => h.summable)
    (by
      apply hint.congr
      filter_upwards [hpoint] with t h
      exact h.tsum_eq.symm)
    hpoint
  have hz : HasSum (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) ^ (2 * n))) (eulerValue n) := by
    apply (hasSum_nat_add_iff 1 (f := fun j : ℕ => 1 / ((j : ℝ) ^ (2 * n)))
      (g := eulerValue n)).2
    simpa [eulerValue, show 2 * n ≠ 0 by omega] using hasSum_zeta_nat hn.ne'
  have hscaled := hz.mul_left ((m ! : ℕ) : ℝ)
  have hterms : (fun j : ℕ => ∫ t : ℝ in Ioi 0, F j t) =
      (fun j : ℕ => ((m ! : ℕ) : ℝ) * (1 / (((j + 1 : ℕ) : ℝ) ^ (2 * n)))) := by
    funext j
    change (∫ t : ℝ in Ioi 0, t ^ m * Real.exp (-(((j + 1 : ℕ) : ℝ) * t))) = _
    rw [gamma_moment, hm]
  rw [hterms] at hseries
  exact hseries.unique hscaled

private theorem cosh_weight_integrable (m : ℕ) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    IntegrableOn (fun t : ℝ => t ^ (m + 1) / (Real.exp t - 1) * Real.cosh (a * t))
      (Ioi 0) := by
  refine (integrable_weight m a ha').mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hd : 0 < Real.exp t - 1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr ht')
  have hc : 0 ≤ Real.cosh (a * t) := (Real.cosh_pos _).le
  have hw : 0 ≤ t ^ (m + 1) / (Real.exp t - 1) := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg hw hc)]
  refine mul_le_mul_of_nonneg_left ?_ hw
  have h : Real.exp (-(a * t)) ≤ Real.exp (a * t) :=
    Real.exp_le_exp.mpr (by linarith [mul_pos ha ht'])
  rw [Real.cosh_eq]
  linarith

theorem summation (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (ha' : a < 1) :
    HasSum (bernoulliTerm n a) (cosineZeta n a) := by
  let w : ℝ → ℝ := fun t => t ^ (2 * n - 1) / (Real.exp t - 1)
  let T : ℕ → ℝ → ℝ := fun j t => w t * ((-1 : ℝ) ^ j * (a * t) ^ (2 * j) / (2 * j)!)
  let B : ℕ → ℝ → ℝ := fun j t => w t * ((a * t) ^ (2 * j) / (2 * j)!)
  have hb : ∀ t, HasSum (fun j => B j t) (w t * Real.cosh (a * t)) :=
    fun t => (Real.hasSum_cosh (a * t)).mul_left (w t)
  have hbc : IntegrableOn (fun t => w t * Real.cosh (a * t)) (Ioi 0) := by
    have h : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    simpa [w, h] using cosh_weight_integrable (2 * n - 2) a ha ha'
  have hnorm (j : ℕ) :
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ‖T j t‖ ≤ B j t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    have hd : 0 < Real.exp t - 1 := sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr ht')
    have hw : 0 ≤ w t := by unfold w; positivity
    simp [T, B, norm_mul, norm_div, norm_pow, Real.norm_of_nonneg hw,
      Real.norm_of_nonneg (mul_nonneg ha.le ht'.le)]
  have hs := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    B (F := T) (f := fun t => w t * Real.cos (a * t))
    (by intro j; unfold T w; fun_prop)
    hnorm
    (.of_forall fun t => (hb t).summable)
    (hbc.congr (.of_forall fun t => (hb t).tsum_eq.symm))
    (.of_forall fun t => (Real.hasSum_cos (a * t)).mul_left (w t))
  have hncast : (2 : ℝ) * n = ((2 * n - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show 2 * n = 2 * n - 1 + 1 by omega)
  have hg : Real.Gamma (2 * (n : ℝ)) = ((2 * n - 1)! : ℝ) := by
    rw [hncast, Real.Gamma_nat_eq_factorial]
  have hterms : bernoulliTerm n a =
      (fun j : ℕ => (∫ t : ℝ in Ioi 0, T j t) / Real.Gamma (2 * (n : ℝ))) := by
    funext j
    change bernoulliTerm n a j = (∫ t : ℝ in Ioi 0, T j t) / Real.Gamma (2 * (n : ℝ))
    have hexp : 2 * n - 1 + 2 * j = 2 * (n + j) - 1 := by omega
    have hT : T j = fun t =>
        ((-1 : ℝ) ^ j * a ^ (2 * j) / (2 * j)!) *
          (t ^ (2 * (n + j) - 1) / (Real.exp t - 1)) := by
      funext t
      unfold T w
      rw [← hexp, pow_add, mul_pow]
      ring
    rw [hT, integral_const_mul, euler_moment (n + j) (by omega), hg, bernoulliTerm]
    ring
  have hval : cosineZeta n a =
      (∫ t : ℝ in Ioi 0, w t * Real.cos (a * t)) / Real.Gamma (2 * (n : ℝ)) := by
    unfold cosineZeta
    congr 1
    apply integral_congr_ae
    exact .of_forall (fun t => by dsimp [w]; ring)
  rw [hterms, hval]
  exact hs.div_const _

end OMA.S_mo_448870

theorem OMA.solution : type_of% @OMA.S_mo_448870.main := OMA.S_mo_448870.summation
