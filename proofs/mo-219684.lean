import OMAStatements.S_mo_219684

open Complex Filter MeasureTheory Set Topology HurwitzZeta

namespace Moment

private lemma stripBound (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖completedRiemannZeta₀ z‖ ≤ C := by
  let P := (hurwitzEvenFEPair 0).toStrongFEPair
  have hp : IsStrongFEPair P := WeakFEPair.isStrongFEPair_toStrongFEPair _
  let g := fun (r t : ℝ) => ‖(t : ℂ) ^ ((r : ℂ) / 2 - 1) • P.f t‖
  have hg (r : ℝ) : IntegrableOn (g r) (Ioi 0) := by
    have h : MellinConvergent P.f ((r : ℂ) / 2) :=
      mellinConvergent_of_isBigO_rpow (a := r / 2 + 1) (b := r / 2 - 1)
        P.hf_int (hp.hf_top _) (by simp) (hp.hf_zero _) (by simp)
    exact Integrable.norm h
  let C := ∫ t in Ioi (0 : ℝ), g a t + g b t
  refine ⟨|C|, abs_nonneg _, fun z ha hb => ?_⟩
  change ‖mellin P.f (z / 2) / 2‖ ≤ _
  rw [norm_div, Complex.norm_ofNat]
  have h : ‖mellin P.f (z / 2)‖ ≤ C := by
    apply norm_integral_le_of_norm_le ((hg a).add (hg b))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change ‖(t : ℂ) ^ (z / 2 - 1) • P.f t‖ ≤ g a t + g b t
    unfold g
    simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, div_ofNat_re, ofReal_re, one_re]
    rcases le_total t 1 with h | h
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht h (by linarith))
          (norm_nonneg _)) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (by linarith))
          (norm_nonneg _))
  linarith [le_abs_self C, abs_nonneg C]

private lemma gammaBound (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, ∀ z : ℂ, z.re = r → ‖z‖ ^ n * ‖Gamma z‖ ≤ C := by
  induction n generalizing r with
  | zero =>
    refine ⟨∫ t in Ioi (0 : ℝ), ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ ((r : ℂ) - 1)‖, fun z hz => ?_⟩
    rw [pow_zero, one_mul, Gamma_eq_integral (by linarith)]
    apply norm_integral_le_of_norm_le (GammaIntegral_convergent (s := (r : ℂ)) (by simpa)).norm
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    simp [norm_cpow_eq_rpow_re_of_pos ht, hz]
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih (r + 1) (by linarith)
    refine ⟨C, fun z hz => ?_⟩
    have hn : z ≠ 0 := by intro h; simp [h] at hz; linarith
    have hl : ‖z‖ ≤ ‖z + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp only [normSq_apply, add_re, add_im, one_re, one_im, hz]
      nlinarith
    specialize hC (z + 1) (by simp [hz])
    rw [Gamma_add_one _ hn, norm_mul] at hC
    rw [pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hl n)
      (by positivity)) hC

private lemma rightBound (n : ℕ) (b : ℝ) (hb : 1 < b) :
    ∃ C : ℝ, ∀ z : ℂ, z.re = b → ‖z‖ ^ n * ‖completedRiemannZeta z‖ ≤ C := by
  obtain ⟨C, hC⟩ := gammaBound n (b / 2) (by linarith)
  let D := ∑' m : ℕ, 1 / (m : ℝ) ^ b
  refine ⟨D * Real.pi ^ (-b / 2) * (2 ^ n * C), fun z hz => ?_⟩
  have hp : 0 < z.re := by linarith
  have hn : z ≠ 0 := by intro h; simp [h] at hp
  have hD : ‖riemannZeta z‖ ≤ D := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by linarith)]
    have he (m : ℕ) : ‖1 / (m : ℂ) ^ z‖ = 1 / (m : ℝ) ^ b := by
      rw [norm_div, norm_one, ← ofReal_natCast,
        norm_cpow_eq_rpow_re_of_nonneg (by positivity) hp.ne', hz]
    apply le_trans (norm_tsum_le_tsum_norm _)
    · simp_rw [he]; exact le_rfl
    · simp_rw [he]; exact Real.summable_one_div_nat_rpow.mpr hb
  have hd := (norm_nonneg _).trans hD
  have he := (div_eq_iff (Gammaℝ_ne_zero_of_re_pos hp)).mp
    (riemannZeta_def_of_ne_zero hn).symm
  rw [he, Gammaℝ_def, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    div_ofNat_re, neg_re, hz]
  specialize hC (z / 2) (by simp [hz])
  rw [norm_div, Complex.norm_ofNat] at hC
  calc
    _ = ‖riemannZeta z‖ * Real.pi ^ (-b / 2) *
        (2 ^ n * ((‖z‖ / 2) ^ n * ‖Gamma (z / 2)‖)) := by
          rw [div_pow]; field_simp
    _ ≤ _ := by gcongr

private noncomputable def F (n : ℕ) (z : ℂ) :=
  (z * (1 - z)) ^ n * (z * (1 - z) * completedRiemannZeta₀ z - 1)

private lemma F_eq (n : ℕ) {z : ℂ} (h : z ≠ 0) (h' : z ≠ 1) :
    F n z = (z * (1 - z)) ^ (n + 1) * completedRiemannZeta z := by
  have ha : 1 - z ≠ 0 := sub_ne_zero.mpr h'.symm
  rw [F, completedRiemannZeta_eq, pow_succ]
  field_simp
  ring

private lemma edges (n : ℕ) (b : ℝ) (hb : 1 < b) :
    ∃ C : ℝ, ∀ z : ℂ, z.re = b → ‖F n z‖ ≤ C := by
  obtain ⟨C, hC⟩ := rightBound (2 * (n + 1)) b hb
  refine ⟨2 ^ (n + 1) * C, fun z hz => ?_⟩
  have h : 1 ≤ ‖z‖ := by linarith [re_le_norm z]
  have hl : ‖1 - z‖ ≤ 2 * ‖z‖ := by
    linarith [norm_sub_le (1 : ℂ) z, norm_one (α := ℂ)]
  rw [F_eq n (by intro e; simp [e] at hz; linarith)
    (by intro e; simp [e] at hz; linarith), norm_mul, norm_pow, norm_mul]
  calc
    _ ≤ (‖z‖ * (2 * ‖z‖)) ^ (n + 1) * ‖completedRiemannZeta z‖ := by gcongr
    _ = 2 ^ (n + 1) * (‖z‖ ^ (2 * (n + 1)) * ‖completedRiemannZeta z‖) := by
      rw [pow_mul, ← mul_assoc (2 ^ (n + 1)), ← mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hC z hz) (by positivity)

private lemma uniform (n : ℕ) (b : ℝ) (hb : 1 < b) :
    ∃ C : ℝ, ∀ z : ℂ, 1 - b ≤ z.re → z.re ≤ b → ‖F n z‖ ≤ C := by
  obtain ⟨C, hC⟩ := edges n b hb
  obtain ⟨M, hM, hm⟩ := stripBound (1 - b) b
  refine ⟨C, fun z ha hz => ?_⟩
  have hf : Differentiable ℂ (F n) := by
    unfold F
    have := differentiable_completedZeta₀
    fun_prop
  refine PhragmenLindelof.vertical_strip hf.diffContOnCl ?_ ?_ hC ha hz
  · let c := Real.pi / (b - (1 - b)) / 2
    have hc : 0 < c := by
      unfold c
      have : 0 < b - (1 - b) := by linarith
      positivity
    refine ⟨c, by unfold c at *; linarith, ↑(2 * (n + 1) : ℕ), ?_⟩
    let D := b + 1 + 1 / c
    have hd : 1 ≤ D := by unfold D; linarith [one_div_pos.mpr hc]
    have hd' : 0 ≤ D := by linarith
    refine Asymptotics.IsBigO.of_bound (D ^ (2 * (n + 1)) * (M + 1)) ?_
    filter_upwards [Filter.Eventually.filter_mono inf_le_right
      (Filter.eventually_mem_set.mpr (show re ⁻¹' Ioo (1 - b) b ∈ 𝓟 (re ⁻¹' Ioo (1 - b) b)
        from Filter.mem_principal_self _))] with w hw
    change 1 - b < w.re ∧ w.re < b at hw
    let E := Real.exp (Real.exp (c * |w.im|))
    have he : 1 ≤ E := Real.one_le_exp (Real.exp_pos _).le
    have he' : 0 ≤ E := by linarith
    have ht : |w.im| ≤ 1 / c * E := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
      unfold E
      linarith [Real.add_one_le_exp (c * |w.im|),
        Real.add_one_le_exp (Real.exp (c * |w.im|))]
    have hw' : ‖w‖ + 1 ≤ D * E := by
      have h := norm_le_abs_re_add_abs_im w
      have hr : |w.re| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
      unfold D
      nlinarith
    have hp : ‖w * (1 - w)‖ ≤ (D * E) ^ 2 := by
      rw [norm_mul, sq]
      have h := norm_sub_le (1 : ℂ) w
      rw [norm_one] at h
      gcongr <;> linarith
    have h1 : 1 ≤ (D * E) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hd he)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_nat_mul]
    unfold F
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ((D * E) ^ 2) ^ n * ((D * E) ^ 2 * M + (D * E) ^ 2) := by
        apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hp n) _ (norm_nonneg _) (by positivity)
        apply (norm_sub_le _ _).trans
        rw [norm_mul, norm_one]
        exact add_le_add (mul_le_mul hp (hm w hw.1.le hw.2.le) (norm_nonneg _) (by positivity)) h1
      _ = D ^ (2 * (n + 1)) * (M + 1) * E ^ (2 * (n + 1)) := by
        rw [← mul_add_one, ← mul_assoc, ← pow_succ, ← pow_mul, mul_pow]
        ring
  · intro w hw
    have h := hC (1 - w) (by simp [hw])
    simpa only [F, sub_sub_cancel, completedRiemannZeta₀_one_sub, mul_comm (1 - w) w] using h

end Moment

theorem OMA.solution : type_of% @OMA.S_mo_219684.main := by
  intro σ k hk
  let z := fun t : ℝ => (σ : ℂ) + t * I
  have hi (t : ℝ) : (z t).im = t := by simp [z]
  have hn (t : ℝ) (ht : 1 < t) : z t ≠ 0 ∧ z t ≠ 1 := by
    constructor <;> intro h <;> have he := hi t <;> rw [h] at he <;> simp at he <;> linarith
  obtain ⟨n, hn'⟩ := exists_nat_gt (1 / (2 * k))
  have hk' : 0 < 2 * k := by positivity
  have hp : -((↑(n + 1 : ℕ) : ℝ) * (2 * k)) < -1 := by
    push_cast
    linarith [(div_lt_iff₀ hk').mp hn']
  obtain ⟨C, hC⟩ := Moment.uniform n (|σ| + 2) (by linarith [abs_nonneg σ])
  let f := fun t : ℝ => ‖completedRiemannZeta (z t)‖ ^ (2 * k)
  have hc : ContinuousOn f (Ioi 1) := by
    intro t ht
    obtain ⟨h0, h1⟩ := hn t ht
    have hz : Continuous z := by unfold z; fun_prop
    exact (((differentiableAt_completedZeta h0 h1).continuousAt.comp
      hz.continuousAt).norm.rpow_const (Or.inr hk'.le)).continuousWithinAt
  have hint : IntegrableOn f (Ioi 1) := by
    apply ((integrableOn_Ioi_rpow_of_lt hp zero_lt_one).const_mul
      (|C| ^ (2 * k))).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1 < t at ht
    obtain ⟨h0, h1⟩ := hn t ht
    have ht' : 0 < t := by linarith
    have hr : (z t).re = σ := by simp [z]
    have h := hC (z t) (by linarith [neg_le_abs σ]) (by linarith [le_abs_self σ])
    rw [Moment.F_eq n h0 h1, norm_mul, norm_pow, norm_mul] at h
    have hu : t ≤ ‖z t‖ := by simpa [hi] using im_le_norm (z t)
    have hv : 1 ≤ ‖1 - z t‖ := by
      have hh := abs_im_le_norm (1 - z t)
      rw [sub_im, one_im, hi, zero_sub, abs_neg, abs_of_pos ht'] at hh
      linarith
    have hl : ‖completedRiemannZeta (z t)‖ ≤ |C| / t ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      apply le_trans _ (h.trans (le_abs_self C))
      have ht'' : t ≤ ‖z t‖ * ‖1 - z t‖ := hu.trans (le_mul_of_one_le_right (norm_nonneg _) hv)
      gcongr
    change ‖‖completedRiemannZeta (z t)‖ ^ (2 * k)‖ ≤ |C| ^ (2 * k) * t ^ _
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ht'.le, ← div_eq_mul_inv,
      Real.rpow_mul ht'.le, Real.rpow_natCast]
    exact (Real.rpow_le_rpow (norm_nonneg _) hl hk'.le).trans_eq
      (Real.div_rpow (abs_nonneg _) (by positivity) _)
  exact ⟨_, intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id⟩
