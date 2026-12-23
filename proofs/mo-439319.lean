import OMAStatements.S_mo_439319

namespace OMA

open MeasureTheory OMA.S_mo_439319
open scoped BigOperators

/-! ### Section 1: 1D Wronskian, Picone, Wirtinger, and Trig Orthogonality -/

section OneDimTools

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s) :
    ∀ s ∈ Set.Icc a b, f s = f a := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rfl
  have hcont : ContinuousOn f (Set.Icc a s) :=
    fun t ht => (hf t ⟨ht.1, ht.2.trans hs.2⟩).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo a s) :=
    fun t ht => (hf t ⟨ht.1.le, ht.2.le.trans hs.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff
  have hfc : deriv f c = 0 := (hf c ⟨hc.1.le, hc.2.le.trans hs.2⟩).deriv
  rw [hfc] at hslope
  have hne : s - a ≠ 0 := by linarith
  have hnum : f s - f a = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
  linarith

private lemma wronskian_zero_of_positive_sol {a b : ℝ} (hab : a < b)
    {K y y' j j' : ℝ → ℝ}
    (hj_pos : ∀ s ∈ Set.Icc a b, 0 < j s)
    (hy : ∀ s ∈ Set.Icc a b, HasDerivAt y (y' s) s)
    (hy' : ∀ s ∈ Set.Icc a b, HasDerivAt y' (-(K s * y s)) s)
    (hj : ∀ s ∈ Set.Icc a b, HasDerivAt j (j' s) s)
    (hj' : ∀ s ∈ Set.Icc a b, HasDerivAt j' (-(K s * j s)) s)
    (hya : y a = 0) (hyb : y b = 0) :
    ∀ s ∈ Set.Icc a b, y s = 0 := by
  let W : ℝ → ℝ := fun s => j s * y' s - j' s * y s
  have hW_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt W 0 s := by
    intro s hs
    have h1 := (hj s hs).fun_mul (hy' s hs)
    have h2 := (hj' s hs).fun_mul (hy s hs)
    have h3 := h1.fun_sub h2
    have hval : (j' s * y' s + j s * -(K s * y s)) - (-(K s * j s) * y s + j' s * y' s) = 0 := by ring
    rwa [hval] at h3
  let q : ℝ → ℝ := fun s => y s / j s
  have hq_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt q (W s / j s ^ 2) s := by
    intro s hs
    have h1 := (hy s hs).fun_div (hj s hs) (hj_pos s hs).ne'
    have hval : (y' s * j s - y s * j' s) / j s ^ 2 = W s / j s ^ 2 := by dsimp only [W]; ring
    rwa [hval] at h1
  have hq_cont : ContinuousOn q (Set.Icc a b) :=
    fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt
  have hqa : q a = 0 := by simp [q, hya]
  have hqb : q b = 0 := by simp [q, hyb]
  obtain ⟨c, hc, hqc⟩ := exists_hasDerivAt_eq_zero hab hq_cont (by rw [hqa, hqb])
    (fun s hs => hq_deriv s (Set.Ioo_subset_Icc_self hs))
  have hc_mem : c ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hc
  have hWc : W c = 0 := by
    have hjc : j c ^ 2 ≠ 0 := pow_ne_zero 2 (hj_pos c hc_mem).ne'
    exact (div_eq_zero_iff.mp hqc).resolve_right hjc
  have hW_zero : ∀ s ∈ Set.Icc a b, W s = 0 := by
    intro s hs
    have hs_eq := eq_const_of_hasDerivAt_zero hab.le hW_deriv s hs
    have hc_eq := eq_const_of_hasDerivAt_zero hab.le hW_deriv c hc_mem
    linarith
  have hq_zero_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt q 0 s := by
    intro s hs
    simpa [hW_zero s hs] using hq_deriv s hs
  intro s hs
  have hqs : q s = 0 := by
    rw [eq_const_of_hasDerivAt_zero hab.le hq_zero_deriv s hs, hqa]
  dsimp only [q] at hqs
  exact (div_eq_zero_iff.mp hqs).resolve_right (hj_pos s hs).ne'

private lemma picone_periodic_nonneg {L : ℝ} (hL : 0 < L)
    {K κ κ' y y' : ℝ → ℝ}
    (hκ_cont : ContinuousOn κ (Set.Icc 0 L))
    (hκ'_cont : ContinuousOn κ' (Set.Icc 0 L))
    (hy'_cont : ContinuousOn y' (Set.Icc 0 L))
    (hκ : ∀ s ∈ Set.Icc 0 L, HasDerivAt κ (κ' s) s)
    (hy : ∀ s ∈ Set.Icc 0 L, HasDerivAt y (y' s) s)
    (hK : ∀ s ∈ Set.Icc 0 L, K s = -(κ' s + κ s ^ 2))
    (hκ_per : κ L = κ 0) (hy_per : y L = y 0) :
    0 ≤ ∫ s in (0 : ℝ)..L, (y' s ^ 2 - K s * y s ^ 2) := by
  have hy_cont : ContinuousOn y (Set.Icc 0 L) :=
    fun s hs => (hy s hs).continuousAt.continuousWithinAt
  let F : ℝ → ℝ := fun s => κ s * y s ^ 2
  let F' : ℝ → ℝ := fun s => κ' s * y s ^ 2 + κ s * (2 * y s * y' s)
  have hF_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (F' s) s := by
    intro s hs
    rw [Set.uIcc_of_le hL.le] at hs
    have hysq : HasDerivAt (fun t => y t ^ 2) (2 * y s * y' s) s := by
      have h1 := (hy s hs).fun_pow 2
      have hval : (2 : ℕ) * y s ^ (2 - 1) * y' s = 2 * y s * y' s := by ring
      rwa [hval] at h1
    exact (hκ s hs).fun_mul hysq
  have hF'_cont : ContinuousOn F' (Set.Icc 0 L) :=
    (hκ'_cont.mul (hy_cont.pow 2)).add (hκ_cont.mul ((continuousOn_const.mul hy_cont).mul hy'_cont))
  have hsq_cont : ContinuousOn (fun s => (y' s - κ s * y s) ^ 2) (Set.Icc 0 L) :=
    (hy'_cont.sub (hκ_cont.mul hy_cont)).pow 2
  have hF'_int : IntervalIntegrable F' volume 0 L :=
    hF'_cont.intervalIntegrable_of_Icc hL.le
  have hsq_int : IntervalIntegrable (fun s => (y' s - κ s * y s) ^ 2) volume 0 L :=
    hsq_cont.intervalIntegrable_of_Icc hL.le
  have hcongr : ∫ s in (0 : ℝ)..L, (y' s ^ 2 - K s * y s ^ 2) =
      ∫ s in (0 : ℝ)..L, ((y' s - κ s * y s) ^ 2 + F' s) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hL.le] at hs
    rw [hK s hs]
    dsimp only [F']
    ring
  rw [hcongr, intervalIntegral.integral_add hsq_int hF'_int]
  have hftc : ∫ s in (0 : ℝ)..L, F' s = F L - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hF'_int
  have hF0 : F L - F 0 = 0 := by dsimp only [F]; rw [hκ_per, hy_per, sub_self]
  rw [hftc, hF0, add_zero]
  exact intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _

private lemma contDiff_deriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
  (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private lemma wirtinger_2pi {y : ℝ → ℝ}
    (hy_sm : ContDiff ℝ (⊤ : ℕ∞) y)
    (hy_per : ∀ s, y (s + 2 * Real.pi) = y s)
    (hy_mean : ∫ s in (0 : ℝ)..(2 * Real.pi), y s = 0) :
    ∫ s in (0 : ℝ)..(2 * Real.pi), y s ^ 2 ≤
      ∫ s in (0 : ℝ)..(2 * Real.pi), deriv y s ^ 2 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
  have hy'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv y) := contDiff_deriv_real hy_sm
  have hy'_per : Function.Periodic (deriv y) (2 * Real.pi) := by
    intro s
    have h1 : HasDerivAt (fun t => y (t + 2 * Real.pi)) (deriv y (s + 2 * Real.pi)) s := by
      have hd := ((hy_sm.differentiable (by simp)).differentiableAt (x := s + 2 * Real.pi)).hasDerivAt
      have hc := hd.comp s ((hasDerivAt_id s).add_const (2 * Real.pi))
      rw [mul_one] at hc
      exact hc
    have h2 : (fun t => y (t + 2 * Real.pi)) = y := funext hy_per
    rw [h2] at h1
    exact h1.deriv.symm
  let yc : ℝ → ℂ := fun s => (y s : ℂ)
  let y'c : ℝ → ℂ := fun s => ((deriv y s : ℝ) : ℂ)
  have hyc_per : Function.Periodic yc (2 * Real.pi) := fun s => congrArg Complex.ofReal (hy_per s)
  have hy'c_per : Function.Periodic y'c (2 * Real.pi) := fun s => congrArg Complex.ofReal (hy'_per s)
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hyc_per.lift, continuous_quot_lift _ (Complex.continuous_ofReal.comp hy_sm.continuous)⟩
  let G' : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hy'c_per.lift, continuous_quot_lift _ (Complex.continuous_ofReal.comp hy'_sm.continuous)⟩
  have hG_coeff : ∀ k : ℤ,
      fourierCoeff (⇑G) k = (2 * Real.pi : ℂ)⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (((k : ℝ) * s : ℝ) : ℂ)) * (y s : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral (f := ⇑G) (n := k) (a := 0), zero_add]
    have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; simp
    rw [Complex.real_smul, h1]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    change fourier (-k) (s : AddCircle (2 * Real.pi)) * G (s : AddCircle (2 * Real.pi)) = _
    have hGs : G (s : AddCircle (2 * Real.pi)) = (y s : ℂ) := rfl
    rw [hGs, fourier_coe_apply]
    congr 1; congr 1
    push_cast; field_simp [h2pi_ne]
  have hG'_coeff : ∀ k : ℤ,
      fourierCoeff (⇑G') k = (2 * Real.pi : ℂ)⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (((k : ℝ) * s : ℝ) : ℂ)) * ((deriv y s : ℝ) : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral (f := ⇑G') (n := k) (a := 0), zero_add]
    have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; simp
    rw [Complex.real_smul, h1]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    change fourier (-k) (s : AddCircle (2 * Real.pi)) * G' (s : AddCircle (2 * Real.pi)) = _
    have hGs : G' (s : AddCircle (2 * Real.pi)) = ((deriv y s : ℝ) : ℂ) := rfl
    rw [hGs, fourier_coe_apply]
    congr 1; congr 1
    push_cast; field_simp [h2pi_ne]
  -- Integration by parts: fourierCoeff G' k = (I * k) * fourierCoeff G k
  have hibp : ∀ k : ℤ, fourierCoeff (⇑G') k = (Complex.I * (k : ℂ)) * fourierCoeff (⇑G) k := by
    intro k
    rw [hG'_coeff k, hG_coeff k]
    let u : ℝ → ℂ := fun s => Complex.exp (-Complex.I * (((k : ℝ) * s : ℝ) : ℂ))
    let u' : ℝ → ℂ := fun s => (-Complex.I * (k : ℂ)) * u s
    have hu_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt u (u' s) s := by
      intro s _
      have harg : HasDerivAt (fun t : ℝ => -Complex.I * (((k : ℝ) * t : ℝ) : ℂ))
          (-Complex.I * (k : ℂ)) s := by
        have h1 : HasDerivAt (fun t : ℝ => ((k : ℝ) * t : ℝ)) (k : ℝ) s := by
          simpa using (hasDerivAt_id' s).const_mul (k : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => (((k : ℝ) * t : ℝ) : ℂ)) ((k : ℝ) : ℂ) s :=
          h1.ofReal_comp
        simpa using h2.const_mul (-Complex.I)
      have hce := harg.cexp
      have heq : Complex.exp (-Complex.I * (((k : ℝ) * s : ℝ) : ℂ)) * (-Complex.I * (k : ℂ)) = u' s := by
        dsimp only [u', u]; ring
      rwa [heq] at hce
    have hv_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ => (y t : ℂ)) ((deriv y s : ℝ) : ℂ) s := by
      intro s _
      exact (((hy_sm.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt).ofReal_comp
    have hu'_int : IntervalIntegrable u' volume 0 (2 * Real.pi) :=
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
    have hv'_int : IntervalIntegrable (fun s : ℝ => ((deriv y s : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp hy'_sm.continuous).intervalIntegrable 0 (2 * Real.pi)
    have hmul := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu'_int hv'_int
    have hu2pi : u (2 * Real.pi) = 1 := by
      dsimp only [u]
      have : -Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (-k : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hu0 : u 0 = 1 := by simp [u]
    have hy2pi : y (2 * Real.pi) = y 0 := by simpa using hy_per 0
    have hbdry : u (2 * Real.pi) * (y (2 * Real.pi) : ℂ) - u 0 * (y 0 : ℂ) = 0 := by
      rw [hu2pi, hu0, hy2pi, sub_self]
    rw [hbdry, zero_sub] at hmul
    have hint_eq : ∫ s in (0 : ℝ)..(2 * Real.pi), u' s * (y s : ℂ) =
        (-Complex.I * (k : ℂ)) * ∫ s in (0 : ℝ)..(2 * Real.pi), u s * (y s : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext s; dsimp only [u']; ring
    rw [hmul, hint_eq]
    ring
  have hc0 : fourierCoeff (⇑G) 0 = 0 := by
    rw [hG_coeff 0]
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [intervalIntegral.integral_ofReal, hy_mean, Complex.ofReal_zero, mul_zero]
  -- Apply Parseval to G.toLp and G'.toLp
  let fLp := ContinuousMap.toLp (2 : ENNReal) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ G
  let f'Lp := ContinuousMap.toLp (2 : ENNReal) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ G'
  have hf_ae : (fLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] ⇑G :=
    ContinuousMap.coeFn_toLp _ G
  have hf'_ae : (f'Lp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] ⇑G' :=
    ContinuousMap.coeFn_toLp _ G'
  have hsum_G : HasSum (fun k : ℤ => ‖fourierCoeff (⇑G) k‖ ^ 2)
      (∫ t : AddCircle (2 * Real.pi), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    have h := hasSum_sq_fourierCoeff fLp
    have hcoeff_eq := fourierCoeff_congr_ae hf_ae
    have hint_eq : (∫ t : AddCircle (2 * Real.pi), ‖(fLp : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2
        ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * Real.pi), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hf_ae] with t ht
      rw [ht]
    rw [hcoeff_eq, hint_eq] at h
    exact h
  have hsum_G' : HasSum (fun k : ℤ => ‖fourierCoeff (⇑G') k‖ ^ 2)
      (∫ t : AddCircle (2 * Real.pi), ‖G' t‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    have h := hasSum_sq_fourierCoeff f'Lp
    have hcoeff_eq := fourierCoeff_congr_ae hf'_ae
    have hint_eq : (∫ t : AddCircle (2 * Real.pi), ‖(f'Lp : AddCircle (2 * Real.pi) → ℂ) t‖ ^ 2
        ∂AddCircle.haarAddCircle) =
        ∫ t : AddCircle (2 * Real.pi), ‖G' t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hf'_ae] with t ht
      rw [ht]
    rw [hcoeff_eq, hint_eq] at h
    exact h
  have hle_coeff : ∀ k : ℤ, ‖fourierCoeff (⇑G) k‖ ^ 2 ≤ ‖fourierCoeff (⇑G') k‖ ^ 2 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [hc0]
    · rw [hibp k, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
        exact_mod_cast this
      have hk2 : (1 : ℝ) ≤ |(k : ℝ)| ^ 2 := by nlinarith
      nlinarith [sq_nonneg ‖fourierCoeff (⇑G) k‖]
  have hhaar_le : (∫ t : AddCircle (2 * Real.pi), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
      ∫ t : AddCircle (2 * Real.pi), ‖G' t‖ ^ 2 ∂AddCircle.haarAddCircle :=
    hasSum_le hle_coeff hsum_G hsum_G'
  have hvol_rel : ∀ (H : C(AddCircle (2 * Real.pi), ℂ)) (h : ℝ → ℝ),
      (∀ s : ℝ, H (s : AddCircle (2 * Real.pi)) = (h s : ℂ)) →
      ∫ s in (0 : ℝ)..(2 * Real.pi), h s ^ 2 =
        (2 * Real.pi) * ∫ t : AddCircle (2 * Real.pi), ‖H t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    intro H h hH
    have hpre := AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 (fun t => ‖H t‖ ^ 2)
    rw [zero_add] at hpre
    have h1 : ∫ s in (0 : ℝ)..(2 * Real.pi), h s ^ 2 =
        ∫ s in (0 : ℝ)..(2 * Real.pi), ‖H (s : AddCircle (2 * Real.pi))‖ ^ 2 := by
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [hH s, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, hpre, AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi),
      integral_smul_measure, ENNReal.toReal_ofReal h2pi_pos.le, smul_eq_mul]
  rw [hvol_rel G y (fun _ => rfl), hvol_rel G' (deriv y) (fun _ => rfl)]
  exact mul_le_mul_of_nonneg_left hhaar_le h2pi_pos.le

-- Elementary trig integrals on [0, 2π] for Part 1c
private lemma integral_cos_nat_mul_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ := by
    intro θ _
    have h0 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    have h1 := ((Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h0).div_const (n : ℝ)
    have hval : Real.cos ((n : ℝ) * θ) * (n : ℝ) / (n : ℝ) = Real.cos ((n : ℝ) * θ) :=
      mul_div_cancel_right₀ _ hn_pos.ne'
    rwa [hval] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    have : (n : ℝ) * (2 * Real.pi) = 0 + (n : ℕ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  simp [hsin]

private lemma integral_sin_nat_mul_two_pi (n : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * θ) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => -(Real.cos ((n : ℝ) * t) / (n : ℝ))) (Real.sin ((n : ℝ) * θ)) θ := by
    intro θ _
    have h0 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    have h1 := (((Real.hasDerivAt_cos ((n : ℝ) * θ)).comp θ h0).div_const (n : ℝ)).neg
    have hval : -(-(Real.sin ((n : ℝ) * θ)) * (n : ℝ) / (n : ℝ)) = Real.sin ((n : ℝ) * θ) := by
      field_simp [hn_pos.ne']
    rwa [hval] at h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcos : Real.cos ((n : ℝ) * (2 * Real.pi)) = 1 := by
    have : (n : ℝ) * (2 * Real.pi) = 0 + (n : ℕ) * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  simp [hcos]

private lemma integral_cos_mul_cos_two_pi {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ) =
      if k = l then Real.pi else 0 := by
  have hrew : ∀ θ : ℝ, Real.cos ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((k + l : ℕ) : ℝ) * θ) + Real.cos (((k : ℝ) - (l : ℝ)) * θ)) := by
    intro θ
    have hadd := Real.cos_add ((k : ℝ) * θ) ((l : ℝ) * θ)
    have hsub := Real.cos_sub ((k : ℝ) * θ) ((l : ℝ) * θ)
    have h1 : (k : ℝ) * θ + (l : ℝ) * θ = ((k + l : ℕ) : ℝ) * θ := by push_cast; ring
    have h2 : (k : ℝ) * θ - (l : ℝ) * θ = ((k : ℝ) - (l : ℝ)) * θ := by ring
    rw [h1] at hadd; rw [h2] at hsub
    linarith
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsum0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((k + l : ℕ) : ℝ) * θ) = 0 :=
    integral_cos_nat_mul_two_pi (by omega)
  rw [hsum0, zero_add]
  split_ifs with hkl
  · subst hkl
    simp [intervalIntegral.integral_const]
  · rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hsub : ∀ θ, Real.cos (((k : ℝ) - (l : ℝ)) * θ) = Real.cos (((l - k : ℕ) : ℝ) * θ) := by
        intro θ
        rw [← Real.cos_neg]
        congr 1
        have : ((l - k : ℕ) : ℝ) = (l : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le
        rw [this]; ring
      simp_rw [hsub]
      rw [integral_cos_nat_mul_two_pi (by omega), mul_zero]
    · have hsub : ∀ θ, Real.cos (((k : ℝ) - (l : ℝ)) * θ) = Real.cos (((k - l : ℕ) : ℝ) * θ) := by
        intro θ
        congr 1
        have : ((k - l : ℕ) : ℝ) = (k : ℝ) - (l : ℝ) := Nat.cast_sub hgt.le
        rw [this]
      simp_rw [hsub]
      rw [integral_cos_nat_mul_two_pi (by omega), mul_zero]

private lemma integral_sin_mul_sin_two_pi {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.sin ((l : ℝ) * θ) =
      if k = l then Real.pi else 0 := by
  have hrew : ∀ θ : ℝ, Real.sin ((k : ℝ) * θ) * Real.sin ((l : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.cos (((k : ℝ) - (l : ℝ)) * θ) - Real.cos (((k + l : ℕ) : ℝ) * θ)) := by
    intro θ
    have hadd := Real.cos_add ((k : ℝ) * θ) ((l : ℝ) * θ)
    have hsub := Real.cos_sub ((k : ℝ) * θ) ((l : ℝ) * θ)
    have h1 : (k : ℝ) * θ + (l : ℝ) * θ = ((k + l : ℕ) : ℝ) * θ := by push_cast; ring
    have h2 : (k : ℝ) * θ - (l : ℝ) * θ = ((k : ℝ) - (l : ℝ)) * θ := by ring
    rw [h1] at hadd; rw [h2] at hsub
    linarith
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsum0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (((k + l : ℕ) : ℝ) * θ) = 0 :=
    integral_cos_nat_mul_two_pi (by omega)
  rw [hsum0, sub_zero]
  split_ifs with hkl
  · subst hkl
    simp [intervalIntegral.integral_const]
  · rcases lt_or_gt_of_ne hkl with hlt | hgt
    · have hsub : ∀ θ, Real.cos (((k : ℝ) - (l : ℝ)) * θ) = Real.cos (((l - k : ℕ) : ℝ) * θ) := by
        intro θ
        rw [← Real.cos_neg]
        congr 1
        have : ((l - k : ℕ) : ℝ) = (l : ℝ) - (k : ℝ) := Nat.cast_sub hlt.le
        rw [this]; ring
      simp_rw [hsub]
      rw [integral_cos_nat_mul_two_pi (by omega), mul_zero]
    · have hsub : ∀ θ, Real.cos (((k : ℝ) - (l : ℝ)) * θ) = Real.cos (((k - l : ℕ) : ℝ) * θ) := by
        intro θ
        congr 1
        have : ((k - l : ℕ) : ℝ) = (k : ℝ) - (l : ℝ) := Nat.cast_sub hgt.le
        rw [this]
      simp_rw [hsub]
      rw [integral_cos_nat_mul_two_pi (by omega), mul_zero]

private lemma integral_sin_mul_cos_two_pi (k l : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ) = 0 := by
  have hrew : ∀ θ : ℝ, Real.sin ((k : ℝ) * θ) * Real.cos ((l : ℝ) * θ) =
      (1 / 2 : ℝ) * (Real.sin (((k + l : ℕ) : ℝ) * θ) + Real.sin (((k : ℝ) - (l : ℝ)) * θ)) := by
    intro θ
    have hadd := Real.sin_add ((k : ℝ) * θ) ((l : ℝ) * θ)
    have hsub := Real.sin_sub ((k : ℝ) * θ) ((l : ℝ) * θ)
    have h1 : (k : ℝ) * θ + (l : ℝ) * θ = ((k + l : ℕ) : ℝ) * θ := by push_cast; ring
    have h2 : (k : ℝ) * θ - (l : ℝ) * θ = ((k : ℝ) - (l : ℝ)) * θ := by ring
    rw [h1] at hadd; rw [h2] at hsub
    linarith
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_sin_nat_mul_two_pi (k + l), zero_add]
  rcases le_total l k with hlk | hkl
  · have hsub : ∀ θ, Real.sin (((k : ℝ) - (l : ℝ)) * θ) = Real.sin (((k - l : ℕ) : ℝ) * θ) := by
      intro θ; congr 1; rw [Nat.cast_sub hlk]
    simp_rw [hsub]
    rw [integral_sin_nat_mul_two_pi (k - l), mul_zero]
  · have hsub : ∀ θ, Real.sin (((k : ℝ) - (l : ℝ)) * θ) = -(Real.sin (((l - k : ℕ) : ℝ) * θ)) := by
      intro θ
      rw [← Real.sin_neg]
      congr 1
      rw [Nat.cast_sub hkl]; ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_neg, integral_sin_nat_mul_two_pi (l - k), neg_zero, mul_zero]

end OneDimTools

/-! ### Section 2: Berger Spheres on $S^3$ and the Hopf Flow (Part 1 of `main`) -/

section BergerS3

private noncomputable def bergerParam (ε : ℝ) : ℝ :=
  if 0 < ε then ε else 1

private lemma bergerParam_pos (ε : ℝ) : 0 < bergerParam ε := by
  unfold bergerParam; split_ifs with h <;> linarith

private lemma bergerParam_of_pos {ε : ℝ} (hε : 0 < ε) : bergerParam ε = ε :=
  if_pos hε

private lemma dot4_comm (u v : Fin 4 → ℝ) : dot4 u v = dot4 v u := by
  unfold dot4; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma dot4_add_left (u₁ u₂ v : Fin 4 → ℝ) : dot4 (u₁ + u₂) v = dot4 u₁ v + dot4 u₂ v := by
  unfold dot4
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp [add_mul]

private lemma dot4_add_right (u v₁ v₂ : Fin 4 → ℝ) : dot4 u (v₁ + v₂) = dot4 u v₁ + dot4 u v₂ := by
  rw [dot4_comm, dot4_add_left, dot4_comm v₁, dot4_comm v₂]

private lemma dot4_smul_left (c : ℝ) (u v : Fin 4 → ℝ) : dot4 (c • u) v = c * dot4 u v := by
  unfold dot4
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

private lemma dot4_smul_right (c : ℝ) (u v : Fin 4 → ℝ) : dot4 u (c • v) = c * dot4 u v := by
  rw [dot4_comm, dot4_smul_left, dot4_comm]

private lemma dot4_self_eq_zero {u : Fin 4 → ℝ} (h : dot4 u u = 0) : u = 0 := by
  unfold dot4 at h
  rw [Fin.sum_univ_four] at h
  simp only [← sq] at h
  ext i
  fin_cases i <;>
    (dsimp; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)])

-- Orthonormal frame identities on S³ for {p, hopfField p, hopfE1 p, hopfE2 p}
private lemma frame_dot_self {p : Fin 4 → ℝ} (hp : p ∈ S3) :
    dot4 p p = 1 ∧ dot4 (hopfField p) (hopfField p) = 1 ∧
    dot4 (hopfE1 p) (hopfE1 p) = 1 ∧ dot4 (hopfE2 p) (hopfE2 p) = 1 := by
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    simpa [S3, Fin.sum_univ_four] using hp
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [dot4, hopfField, hopfE1, hopfE2, Fin.sum_univ_four]; linarith)

private lemma frame_orthog (p : Fin 4 → ℝ) :
    dot4 p (hopfField p) = 0 ∧ dot4 p (hopfE1 p) = 0 ∧ dot4 p (hopfE2 p) = 0 ∧
    dot4 (hopfField p) (hopfE1 p) = 0 ∧ dot4 (hopfField p) (hopfE2 p) = 0 ∧
    dot4 (hopfE1 p) (hopfE2 p) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [dot4, hopfField, hopfE1, hopfE2, Fin.sum_univ_four]; ring)

private lemma frame_parseval {p : Fin 4 → ℝ} (hp : p ∈ S3) (u v : Fin 4 → ℝ) :
    dot4 u v =
      dot4 u p * dot4 v p + dot4 u (hopfField p) * dot4 v (hopfField p) +
      dot4 u (hopfE1 p) * dot4 v (hopfE1 p) + dot4 u (hopfE2 p) * dot4 v (hopfE2 p) := by
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    simpa [S3, Fin.sum_univ_four] using hp
  simp only [dot4, hopfField, hopfE1, hopfE2, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  calc u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
      = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) *
          (u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3) := by rw [h1, one_mul]
    _ = _ := by ring

private lemma frame_expand {p : Fin 4 → ℝ} (hp : p ∈ S3) (u : Fin 4 → ℝ) :
    u = dot4 u p • p + dot4 u (hopfField p) • hopfField p +
      dot4 u (hopfE1 p) • hopfE1 p + dot4 u (hopfE2 p) • hopfE2 p := by
  have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    simpa [S3, Fin.sum_univ_four] using hp
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot4, hopfField, hopfE1, hopfE2,
    Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  fin_cases i
  · dsimp; calc u 0 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * u 0 := by rw [h1, one_mul]
      _ = _ := by ring
  · dsimp; calc u 1 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * u 1 := by rw [h1, one_mul]
      _ = _ := by ring
  · dsimp; calc u 2 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * u 2 := by rw [h1, one_mul]
      _ = _ := by ring
  · dsimp; calc u 3 = (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * u 3 := by rw [h1, one_mul]
      _ = _ := by ring

private lemma tangent_frame_expand {p u : Fin 4 → ℝ} (hp : p ∈ S3) (hu : IsTangentS3 p u) :
    u = dot4 u (hopfField p) • hopfField p +
      dot4 u (hopfE1 p) • hopfE1 p + dot4 u (hopfE2 p) • hopfE2 p := by
  have h := frame_expand hp u
  have hup : dot4 u p = 0 := by rw [dot4_comm]; exact hu
  rw [hup, zero_smul, zero_add] at h
  exact h

private lemma contDiff_dot4 {U V : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => dot4 (U p) (V p)) := by
  unfold dot4
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp hU).mul ((contDiff_apply ℝ ℝ i).comp hV)

private lemma contDiff_hopfField : ContDiff ℝ (⊤ : ℕ∞) hopfField := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [hopfField] <;> fun_prop

private lemma contDiff_hopfE1 : ContDiff ℝ (⊤ : ℕ∞) hopfE1 := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [hopfE1] <;> fun_prop

private lemma contDiff_hopfE2 : ContDiff ℝ (⊤ : ℕ∞) hopfE2 := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [hopfE2] <;> fun_prop

private lemma fderiv_hopfField (p u : Fin 4 → ℝ) : fderiv ℝ hopfField p u = hopfField u := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := hopfField
        map_add' := fun a b => by ext i; fin_cases i <;> simp [hopfField] <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp [hopfField] }
  have hL : (hopfField : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = ⇑L := rfl
  rw [hL, L.fderiv]

private lemma fderiv_hopfE1 (p u : Fin 4 → ℝ) : fderiv ℝ hopfE1 p u = hopfE1 u := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := hopfE1
        map_add' := fun a b => by ext i; fin_cases i <;> simp [hopfE1] <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp [hopfE1] }
  have hL : (hopfE1 : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = ⇑L := rfl
  rw [hL, L.fderiv]

private lemma fderiv_hopfE2 (p u : Fin 4 → ℝ) : fderiv ℝ hopfE2 p u = hopfE2 u := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := hopfE2
        map_add' := fun a b => by ext i; fin_cases i <;> simp [hopfE2] <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp [hopfE2] }
  have hL : (hopfE2 : (Fin 4 → ℝ) → (Fin 4 → ℝ)) = ⇑L := rfl
  rw [hL, L.fderiv]

private lemma fderiv_dot4 {U V : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hV : ContDiff ℝ (⊤ : ℕ∞) V) (p w : Fin 4 → ℝ) :
    fderiv ℝ (fun q => dot4 (U q) (V q)) p w =
      dot4 (fderiv ℝ U p w) (V p) + dot4 (U p) (fderiv ℝ V p w) := by
  have hU_diff : DifferentiableAt ℝ U p := (hU.differentiable (by simp)).differentiableAt
  have hV_diff : DifferentiableAt ℝ V p := (hV.differentiable (by simp)).differentiableAt
  have hterm : ∀ i : Fin 4,
      HasFDerivAt (fun q => U q i * V q i)
        (U p i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ V p)) +
          V p i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ U p))) p := by
    intro i
    have hUi : HasFDerivAt (fun q => U q i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ U p)) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp p hU_diff.hasFDerivAt
    have hVi : HasFDerivAt (fun q => V q i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ V p)) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp p hV_diff.hasFDerivAt
    exact hUi.fun_mul hVi
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hterm i
  have hfd : fderiv ℝ (fun q => dot4 (U q) (V q)) p = _ := hsum.fderiv
  have heval := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L w) hfd
  rw [heval]
  simp only [sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib, dot4]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- If a smooth function $h : \mathbb{R}^4 \to \mathbb{R}$ vanishes on $S^3$, then
$dh_p(u) = 0$ for every $p \in S^3$ and every $u \in T_p S^3$. -/
private lemma fderiv_eq_zero_of_vanish_S3 {h : (Fin 4 → ℝ) → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (h0 : ∀ q ∈ S3, h q = 0)
    {p u : Fin 4 → ℝ} (hp : p ∈ S3) (hu : IsTangentS3 p u) :
    fderiv ℝ h p u = 0 := by
  let a : ℝ := dot4 u u
  have ha_nn : 0 ≤ a := by
    dsimp only [a, dot4]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  let c : ℝ → Fin 4 → ℝ := fun t => (Real.sqrt (1 + t ^ 2 * a))⁻¹ • (p + t • u)
  have hden_pos : ∀ t : ℝ, 0 < 1 + t ^ 2 * a := fun t => by nlinarith [sq_nonneg t]
  have hc_S3 : ∀ t : ℝ, c t ∈ S3 := by
    intro t
    have hdot : dot4 (p + t • u) (p + t • u) = 1 + t ^ 2 * a := by
      rw [dot4_add_left, dot4_add_right, dot4_add_right, dot4_smul_left, dot4_smul_right,
        dot4_smul_left, dot4_smul_right, (frame_dot_self hp).1, hu, dot4_comm u p, hu]
      dsimp only [a]; ring
    have hsc : dot4 (c t) (c t) = 1 := by
      dsimp only [c]
      rw [dot4_smul_left, dot4_smul_right, hdot]
      have hsq : Real.sqrt (1 + t ^ 2 * a) ^ 2 = 1 + t ^ 2 * a := Real.sq_sqrt (hden_pos t).le
      have hne : Real.sqrt (1 + t ^ 2 * a) ≠ 0 := (Real.sqrt_pos.mpr (hden_pos t)).ne'
      field_simp [hne]
      linarith
    simpa [S3, dot4, sq] using hsc
  have hc0 : c 0 = p := by simp [c]
  have hc_deriv : HasDerivAt c u 0 := by
    have hinv : HasDerivAt (fun t : ℝ => (Real.sqrt (1 + t ^ 2 * a))⁻¹) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * a) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * (0 : ℝ) ^ (2 - 1) * 1) 0 :=
          HasDerivAt.fun_pow (hasDerivAt_id' (0 : ℝ)) 2
        have hm := hsq.mul_const a
        simpa using hm.const_add 1
      have h2 := h1.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 * a ≠ 0)
      have h3 := h2.fun_inv (by norm_num : Real.sqrt (1 + 0 ^ 2 * a) ≠ 0)
      simpa using h3
    have hlin : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
      have hsm : HasDerivAt (fun t : ℝ => t • u) ((1 : ℝ) • u) 0 :=
        (hasDerivAt_id' (0 : ℝ)).smul_const u
      simpa using hsm.const_add p
    have hsmul := HasDerivAt.fun_smul hinv hlin
    simpa [c] using hsmul
  have hcomp : HasDerivAt (fun t => h (c t)) (fderiv ℝ h p u) 0 := by
    have hh_fd : HasFDerivAt h (fderiv ℝ h p) p :=
      ((hh.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
    have hh_fd' : HasFDerivAt h (fderiv ℝ h p) (c 0) := by rwa [hc0]
    exact hh_fd'.comp_hasDerivAt 0 hc_deriv
  have hzero : (fun t => h (c t)) = fun _ => 0 := funext fun t => h0 (c t) (hc_S3 t)
  rw [hzero] at hcomp
  exact hcomp.unique (hasDerivAt_const 0 (0 : ℝ))

private noncomputable def bergerMetric (ε : ℝ) : MetricS3 where
  val p u v := dot4 u v + (bergerParam ε ^ 2 - 1) * dot4 u (hopfField p) * dot4 v (hopfField p)
  smooth u v := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p => dot4 u (hopfField p)) :=
      contDiff_dot4 contDiff_const contDiff_hopfField
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p => dot4 v (hopfField p)) :=
      contDiff_dot4 contDiff_const contDiff_hopfField
    exact contDiff_const.add ((contDiff_const.mul h1).mul h2)
  symm p u v := by rw [dot4_comm u v]; ring
  add_left p u₁ u₂ v := by rw [dot4_add_left, dot4_add_left]; ring
  smul_left p c u v := by rw [dot4_smul_left, dot4_smul_left]; ring
  pos_def p hp v hv hvne := by
    have hpars := frame_parseval hp v v
    have hvp : dot4 v p = 0 := by rw [dot4_comm]; exact hv
    rw [hvp, zero_mul, zero_add] at hpars
    simp only [← sq] at hpars
    have hval : dot4 v v + (bergerParam ε ^ 2 - 1) * dot4 v (hopfField p) * dot4 v (hopfField p) =
        bergerParam ε ^ 2 * dot4 v (hopfField p) ^ 2 +
          dot4 v (hopfE1 p) ^ 2 + dot4 v (hopfE2 p) ^ 2 := by
      nlinarith [hpars]
    rw [hval]
    have hvv_pos : 0 < dot4 v v := by
      have hnn : 0 ≤ dot4 v v := by unfold dot4; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      exact lt_of_le_of_ne hnn fun h0 => hvne (dot4_self_eq_zero h0.symm)
    have he_pos : 0 < bergerParam ε ^ 2 := sq_pos_of_pos (bergerParam_pos ε)
    have hsq_pos : 0 < dot4 v (hopfField p) ^ 2 + dot4 v (hopfE1 p) ^ 2 + dot4 v (hopfE2 p) ^ 2 := by
      linarith [hpars]
    by_cases h0 : dot4 v (hopfField p) = 0
    · rw [h0] at hsq_pos ⊢; linarith
    · have hterm_pos : 0 < bergerParam ε ^ 2 * dot4 v (hopfField p) ^ 2 :=
        mul_pos he_pos (sq_pos_of_ne_zero h0)
      nlinarith [sq_nonneg (dot4 v (hopfE1 p)), sq_nonneg (dot4 v (hopfE2 p))]

private noncomputable def bergerNabla (ε : ℝ)
    (U V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let e := bergerParam ε
  let u0 := dot4 (U p) (hopfField p)
  let u1 := dot4 (U p) (hopfE1 p)
  let u2 := dot4 (U p) (hopfE2 p)
  let v0 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfField q)
  let v1 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfE1 q)
  let v2 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfE2 q)
  (fderiv ℝ v0 p (U p) + u2 * v1 p - u1 * v2 p) • hopfField p +
  (fderiv ℝ v1 p (U p) - (e ^ 2 - 2) * u0 * v2 p - e ^ 2 * u2 * v0 p) • hopfE1 p +
  (fderiv ℝ v2 p (U p) + (e ^ 2 - 2) * u0 * v1 p + e ^ 2 * u1 * v0 p) • hopfE2 p

private lemma bergerVal_eq_frame {ε : ℝ} {p u v : Fin 4 → ℝ}
    (hp : p ∈ S3) (hu : IsTangentS3 p u) (_hv : IsTangentS3 p v) :
    (bergerMetric ε).val p u v =
      bergerParam ε ^ 2 * dot4 u (hopfField p) * dot4 v (hopfField p) +
      dot4 u (hopfE1 p) * dot4 v (hopfE1 p) +
      dot4 u (hopfE2 p) * dot4 v (hopfE2 p) := by
  dsimp only [bergerMetric]
  have hpars := frame_parseval hp u v
  have hup : dot4 u p = 0 := by rw [dot4_comm]; exact hu
  rw [hup, zero_mul, zero_add] at hpars
  linarith

private lemma bergerNabla_dot {ε : ℝ} (U V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) {p : Fin 4 → ℝ} (hp : p ∈ S3) :
    let e := bergerParam ε
    let u0 := dot4 (U p) (hopfField p)
    let u1 := dot4 (U p) (hopfE1 p)
    let u2 := dot4 (U p) (hopfE2 p)
    let v0 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfField q)
    let v1 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfE1 q)
    let v2 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfE2 q)
    dot4 (bergerNabla ε U V p) (hopfField p) = fderiv ℝ v0 p (U p) + u2 * v1 p - u1 * v2 p ∧
    dot4 (bergerNabla ε U V p) (hopfE1 p) = fderiv ℝ v1 p (U p) - (e ^ 2 - 2) * u0 * v2 p - e ^ 2 * u2 * v0 p ∧
    dot4 (bergerNabla ε U V p) (hopfE2 p) = fderiv ℝ v2 p (U p) + (e ^ 2 - 2) * u0 * v1 p + e ^ 2 * u1 * v0 p := by
  have hd := frame_dot_self hp
  have ho := frame_orthog p
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [bergerNabla, dot4_add_left, dot4_smul_left, hd.2.1, hd.2.2.1, hd.2.2.2,
       ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2,
       dot4_comm (hopfE1 p) (hopfField p), dot4_comm (hopfE2 p) (hopfField p),
       dot4_comm (hopfE2 p) (hopfE1 p)]
     ring)

private lemma bergerNabla_isLeviCivita (ε : ℝ) :
    IsLeviCivitaS3 (bergerMetric ε) (bergerNabla ε) := by
  set e := bergerParam ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Smoothness and tangency
    intro U V hU hV _ _
    constructor
    · unfold bergerNabla
      have hv0 : ContDiff ℝ (⊤ : ℕ∞) (fun q => dot4 (V q) (hopfField q)) :=
        contDiff_dot4 hV contDiff_hopfField
      have hv1 : ContDiff ℝ (⊤ : ℕ∞) (fun q => dot4 (V q) (hopfE1 q)) :=
        contDiff_dot4 hV contDiff_hopfE1
      have hv2 : ContDiff ℝ (⊤ : ℕ∞) (fun q => dot4 (V q) (hopfE2 q)) :=
        contDiff_dot4 hV contDiff_hopfE2
      have hu0 : ContDiff ℝ (⊤ : ℕ∞) (fun q => dot4 (U q) (hopfField q)) :=
        contDiff_dot4 hU contDiff_hopfField
      have hu1 : ContDiff ℝ (⊤ : ℕ∞) (fun q => dot4 (U q) (hopfE1 q)) :=
        contDiff_dot4 hU contDiff_hopfE1
      have hu2 : ContDiff ℝ (⊤ : ℕ∞) (fun q => dot4 (U q) (hopfE2 q)) :=
        contDiff_dot4 hU contDiff_hopfE2
      have hdv0 : ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (fun r => dot4 (V r) (hopfField r)) q (U q)) :=
        (hv0.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hU
      have hdv1 : ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (fun r => dot4 (V r) (hopfE1 r)) q (U q)) :=
        (hv1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hU
      have hdv2 : ContDiff ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ (fun r => dot4 (V r) (hopfE2 r)) q (U q)) :=
        (hv2.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hU
      exact (((hdv0.add (hu2.mul hv1)).sub (hu1.mul hv2)).smul contDiff_hopfField).add
        ((((hdv1.sub ((contDiff_const.mul hu0).mul hv2)).sub ((contDiff_const.mul hu2).mul hv0)).smul
          contDiff_hopfE1)) |>.add
        (((hdv2.add ((contDiff_const.mul hu0).mul hv1)).add ((contDiff_const.mul hu1).mul hv0)).smul
          contDiff_hopfE2)
    · intro p _
      have ho := frame_orthog p
      dsimp only [IsTangentS3, bergerNabla]
      simp only [dot4_add_right, dot4_smul_right, ho.1, ho.2.1, ho.2.2.1]
      ring
  · -- (2) Additivity in U
    intro U₁ U₂ V p _
    dsimp only [bergerNabla]
    simp only [map_add, dot4_add_left]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · -- (3) C∞-linearity in U
    intro f U V p _
    dsimp only [bergerNabla]
    simp only [map_smul, dot4_smul_left, smul_eq_mul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · -- (4) Additivity in V
    intro U V₁ V₂ hV₁ hV₂ p _
    dsimp only [bergerNabla]
    have hadd_fd : ∀ F : (Fin 4 → ℝ) → (Fin 4 → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
        fderiv ℝ (fun q => dot4 (V₁ q + V₂ q) (F q)) p (U p) =
          fderiv ℝ (fun q => dot4 (V₁ q) (F q)) p (U p) +
          fderiv ℝ (fun q => dot4 (V₂ q) (F q)) p (U p) := by
      intro F hF
      have h1 : DifferentiableAt ℝ (fun q => dot4 (V₁ q) (F q)) p :=
        ((contDiff_dot4 hV₁ hF).differentiable (by simp)).differentiableAt
      have h2 : DifferentiableAt ℝ (fun q => dot4 (V₂ q) (F q)) p :=
        ((contDiff_dot4 hV₂ hF).differentiable (by simp)).differentiableAt
      have heq : (fun q => dot4 (V₁ q + V₂ q) (F q)) =
          (fun q => dot4 (V₁ q) (F q) + dot4 (V₂ q) (F q)) :=
        funext fun q => dot4_add_left (V₁ q) (V₂ q) (F q)
      rw [heq, fderiv_fun_add h1 h2, add_apply]
    rw [hadd_fd hopfField contDiff_hopfField, hadd_fd hopfE1 contDiff_hopfE1,
      hadd_fd hopfE2 contDiff_hopfE2]
    simp only [dot4_add_left]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · -- (5) Leibniz in V
    intro f U V hf hV hV_tan p hp
    dsimp only [bergerNabla]
    have hsmul_fd : ∀ F : (Fin 4 → ℝ) → (Fin 4 → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
        fderiv ℝ (fun q => dot4 (f q • V q) (F q)) p (U p) =
          fderiv ℝ f p (U p) * dot4 (V p) (F p) +
          f p * fderiv ℝ (fun q => dot4 (V q) (F q)) p (U p) := by
      intro F hF
      have hf_diff : DifferentiableAt ℝ f p := (hf.differentiable (by simp)).differentiableAt
      have hVF_diff : DifferentiableAt ℝ (fun q => dot4 (V q) (F q)) p :=
        ((contDiff_dot4 hV hF).differentiable (by simp)).differentiableAt
      have heq : (fun q => dot4 (f q • V q) (F q)) =
          (fun q => f q * dot4 (V q) (F q)) :=
        funext fun q => dot4_smul_left (f q) (V q) (F q)
      rw [heq, fderiv_fun_mul hf_diff hVF_diff]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hsmul_fd hopfField contDiff_hopfField, hsmul_fd hopfE1 contDiff_hopfE1,
      hsmul_fd hopfE2 contDiff_hopfE2]
    simp only [dot4_smul_left]
    have hVexp := tangent_frame_expand hp (hV_tan p hp)
    rw [show (fderiv ℝ f p (U p)) • V p =
        (fderiv ℝ f p (U p)) •
          (dot4 (V p) (hopfField p) • hopfField p +
            dot4 (V p) (hopfE1 p) • hopfE1 p +
            dot4 (V p) (hopfE2 p) • hopfE2 p) by rw [← hVexp]]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · -- (6) Torsion-free: ∇_U V - ∇_V U = [U, V]
    intro U V hU hV hU_tan hV_tan p hp
    -- First show lieBracket4 U V p is tangent to S³
    have hUV_tan : IsTangentS3 p (lieBracket4 U V p) := by
      have hV0 : fderiv ℝ (fun q => dot4 (V q) (id q)) p (U p) = 0 :=
        fderiv_eq_zero_of_vanish_S3 (contDiff_dot4 hV contDiff_id)
          (fun q hq => by rw [dot4_comm]; exact hV_tan q hq) hp (hU_tan p hp)
      have hU0 : fderiv ℝ (fun q => dot4 (U q) (id q)) p (V p) = 0 :=
        fderiv_eq_zero_of_vanish_S3 (contDiff_dot4 hU contDiff_id)
          (fun q hq => by rw [dot4_comm]; exact hU_tan q hq) hp (hV_tan p hp)
      rw [fderiv_dot4 hV contDiff_id, fderiv_id, ContinuousLinearMap.id_apply] at hV0
      rw [fderiv_dot4 hU contDiff_id, fderiv_id, ContinuousLinearMap.id_apply] at hU0
      dsimp only [id_eq] at hV0 hU0
      dsimp only [IsTangentS3, lieBracket4]
      rw [dot4_comm, sub_eq_add_neg, dot4_add_left, ← neg_one_smul ℝ (fderiv ℝ U p (V p)),
        dot4_smul_left]
      have hcomm : dot4 (V p) (U p) = dot4 (U p) (V p) := dot4_comm _ _
      linarith
    -- Check all 3 frame components of ∇_U V - ∇_V U vs lieBracket4 U V
    have hUV_sub_tan : IsTangentS3 p (bergerNabla ε U V p - bergerNabla ε V U p) := by
      have h1 : IsTangentS3 p (bergerNabla ε U V p) := by
        have ho := frame_orthog p
        dsimp only [IsTangentS3, bergerNabla]
        simp only [dot4_add_right, dot4_smul_right, ho.1, ho.2.1, ho.2.2.1]; ring
      have h2 : IsTangentS3 p (bergerNabla ε V U p) := by
        have ho := frame_orthog p
        dsimp only [IsTangentS3, bergerNabla]
        simp only [dot4_add_right, dot4_smul_right, ho.1, ho.2.1, ho.2.2.1]; ring
      dsimp only [IsTangentS3] at h1 h2 ⊢
      rw [sub_eq_add_neg, dot4_add_right, ← neg_one_smul ℝ (bergerNabla ε V U p),
        dot4_smul_right, h1, h2]; ring
    -- Algebraic cross-bracket identities for frame fields on S³
    have hUexp := tangent_frame_expand hp (hU_tan p hp)
    have hVexp := tangent_frame_expand hp (hV_tan p hp)
    set u0 := dot4 (U p) (hopfField p)
    set u1 := dot4 (U p) (hopfE1 p)
    set u2 := dot4 (U p) (hopfE2 p)
    set v0 := dot4 (V p) (hopfField p)
    set v1 := dot4 (V p) (hopfE1 p)
    set v2 := dot4 (V p) (hopfE2 p)
    have hbr_X : dot4 (V p) (hopfField (U p)) - dot4 (U p) (hopfField (V p)) =
        2 * (u1 * v2 - u2 * v1) := by
      have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
        simpa [S3, Fin.sum_univ_four] using hp
      rw [hUexp, hVexp]
      simp only [dot4, hopfField, hopfE1, hopfE2, Fin.sum_univ_four,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      calc _ = 2 * (u1 * v2 - u2 * v1) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by ring
        _ = 2 * (u1 * v2 - u2 * v1) := by rw [h1, mul_one]
    have hbr_E1 : dot4 (V p) (hopfE1 (U p)) - dot4 (U p) (hopfE1 (V p)) =
        2 * (u2 * v0 - u0 * v2) := by
      have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
        simpa [S3, Fin.sum_univ_four] using hp
      rw [hUexp, hVexp]
      simp only [dot4, hopfField, hopfE1, hopfE2, Fin.sum_univ_four,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      calc _ = 2 * (u2 * v0 - u0 * v2) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by ring
        _ = 2 * (u2 * v0 - u0 * v2) := by rw [h1, mul_one]
    have hbr_E2 : dot4 (V p) (hopfE2 (U p)) - dot4 (U p) (hopfE2 (V p)) =
        2 * (u0 * v1 - u1 * v0) := by
      have h1 : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
        simpa [S3, Fin.sum_univ_four] using hp
      rw [hUexp, hVexp]
      simp only [dot4, hopfField, hopfE1, hopfE2, Fin.sum_univ_four,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      calc _ = 2 * (u0 * v1 - u1 * v0) * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) := by ring
        _ = 2 * (u0 * v1 - u1 * v0) := by rw [h1, mul_one]
    have hdot_sub : ∀ a b w : Fin 4 → ℝ, dot4 (a - b) w = dot4 a w - dot4 b w := by
      intro a b w
      rw [sub_eq_add_neg, dot4_add_left, ← neg_one_smul ℝ b, dot4_smul_left]; ring
    have hnb1 := bergerNabla_dot (ε := ε) U V hp
    have hnb2 := bergerNabla_dot (ε := ε) V U hp
    have hlie_X : dot4 (lieBracket4 U V p) (hopfField p) =
        fderiv ℝ (fun q => dot4 (V q) (hopfField q)) p (U p) -
        fderiv ℝ (fun q => dot4 (U q) (hopfField q)) p (V p) -
        (dot4 (V p) (hopfField (U p)) - dot4 (U p) (hopfField (V p))) := by
      dsimp only [lieBracket4]
      rw [hdot_sub, fderiv_dot4 hV contDiff_hopfField, fderiv_dot4 hU contDiff_hopfField,
        fderiv_hopfField, fderiv_hopfField]
      ring
    have hlie_E1 : dot4 (lieBracket4 U V p) (hopfE1 p) =
        fderiv ℝ (fun q => dot4 (V q) (hopfE1 q)) p (U p) -
        fderiv ℝ (fun q => dot4 (U q) (hopfE1 q)) p (V p) -
        (dot4 (V p) (hopfE1 (U p)) - dot4 (U p) (hopfE1 (V p))) := by
      dsimp only [lieBracket4]
      rw [hdot_sub, fderiv_dot4 hV contDiff_hopfE1, fderiv_dot4 hU contDiff_hopfE1,
        fderiv_hopfE1, fderiv_hopfE1]
      ring
    have hlie_E2 : dot4 (lieBracket4 U V p) (hopfE2 p) =
        fderiv ℝ (fun q => dot4 (V q) (hopfE2 q)) p (U p) -
        fderiv ℝ (fun q => dot4 (U q) (hopfE2 q)) p (V p) -
        (dot4 (V p) (hopfE2 (U p)) - dot4 (U p) (hopfE2 (V p))) := by
      dsimp only [lieBracket4]
      rw [hdot_sub, fderiv_dot4 hV contDiff_hopfE2, fderiv_dot4 hU contDiff_hopfE2,
        fderiv_hopfE2, fderiv_hopfE2]
      ring
    rw [tangent_frame_expand hp hUV_sub_tan, tangent_frame_expand hp hUV_tan]
    have hc0 : dot4 (bergerNabla ε U V p - bergerNabla ε V U p) (hopfField p) =
        dot4 (lieBracket4 U V p) (hopfField p) := by
      rw [hdot_sub, hnb1.1, hnb2.1, hlie_X, hbr_X]; ring
    have hc1 : dot4 (bergerNabla ε U V p - bergerNabla ε V U p) (hopfE1 p) =
        dot4 (lieBracket4 U V p) (hopfE1 p) := by
      rw [hdot_sub, hnb1.2.1, hnb2.2.1, hlie_E1, hbr_E1]; ring
    have hc2 : dot4 (bergerNabla ε U V p - bergerNabla ε V U p) (hopfE2 p) =
        dot4 (lieBracket4 U V p) (hopfE2 p) := by
      rw [hdot_sub, hnb1.2.2, hnb2.2.2, hlie_E2, hbr_E2]; ring
    rw [hc0, hc1, hc2]
  · -- (7) Metric-compatible
    intro U V W hU hV hW hU_tan hV_tan hW_tan p hp
    let v0 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfField q)
    let v1 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfE1 q)
    let v2 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (V q) (hopfE2 q)
    let w0 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (W q) (hopfField q)
    let w1 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (W q) (hopfE1 q)
    let w2 : (Fin 4 → ℝ) → ℝ := fun q => dot4 (W q) (hopfE2 q)
    have hv0_sm : ContDiff ℝ (⊤ : ℕ∞) v0 := contDiff_dot4 hV contDiff_hopfField
    have hv1_sm : ContDiff ℝ (⊤ : ℕ∞) v1 := contDiff_dot4 hV contDiff_hopfE1
    have hv2_sm : ContDiff ℝ (⊤ : ℕ∞) v2 := contDiff_dot4 hV contDiff_hopfE2
    have hw0_sm : ContDiff ℝ (⊤ : ℕ∞) w0 := contDiff_dot4 hW contDiff_hopfField
    have hw1_sm : ContDiff ℝ (⊤ : ℕ∞) w1 := contDiff_dot4 hW contDiff_hopfE1
    have hw2_sm : ContDiff ℝ (⊤ : ℕ∞) w2 := contDiff_dot4 hW contDiff_hopfE2
    let f1 : (Fin 4 → ℝ) → ℝ := fun q => (bergerMetric ε).val q (V q) (W q)
    let f2 : (Fin 4 → ℝ) → ℝ := fun q => e ^ 2 * v0 q * w0 q + v1 q * w1 q + v2 q * w2 q
    have hf1_sm : ContDiff ℝ (⊤ : ℕ∞) f1 := by
      dsimp only [f1, bergerMetric]
      exact (contDiff_dot4 hV hW).add ((contDiff_const.mul hv0_sm).mul hw0_sm)
    have hf2_sm : ContDiff ℝ (⊤ : ℕ∞) f2 :=
      ((contDiff_const.mul hv0_sm).mul hw0_sm).add (hv1_sm.mul hw1_sm) |>.add (hv2_sm.mul hw2_sm)
    have hdiff0 : fderiv ℝ (fun q => f1 q - f2 q) p (U p) = 0 :=
      fderiv_eq_zero_of_vanish_S3 (hf1_sm.sub hf2_sm)
        (fun q hq => by
          dsimp only [f1, f2, v0, v1, v2, w0, w1, w2]
          rw [bergerVal_eq_frame hq (hV_tan q hq) (hW_tan q hq), sub_self])
        hp (hU_tan p hp)
    rw [fderiv_fun_sub ((hf1_sm.differentiable (by simp)).differentiableAt)
      ((hf2_sm.differentiable (by simp)).differentiableAt), sub_apply] at hdiff0
    have hf1_eq : fderiv ℝ f1 p (U p) = fderiv ℝ f2 p (U p) := sub_eq_zero.mp hdiff0
    have hf2_deriv : fderiv ℝ f2 p (U p) =
        e ^ 2 * (fderiv ℝ v0 p (U p) * w0 p + v0 p * fderiv ℝ w0 p (U p)) +
        (fderiv ℝ v1 p (U p) * w1 p + v1 p * fderiv ℝ w1 p (U p)) +
        (fderiv ℝ v2 p (U p) * w2 p + v2 p * fderiv ℝ w2 p (U p)) := by
      have hv0d := ((hv0_sm.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hv1d := ((hv1_sm.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hv2d := ((hv2_sm.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hw0d := ((hw0_sm.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hw1d := ((hw1_sm.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have hw2d := ((hw2_sm.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt
      have ht0 := (hv0d.const_mul (e ^ 2)).fun_mul hw0d
      have ht1 := hv1d.fun_mul hw1d
      have ht2 := hv2d.fun_mul hw2d
      have htot := (ht0.fun_add ht1).fun_add ht2
      have hfd := htot.fderiv
      have heval := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ => L (U p)) hfd
      change fderiv ℝ (fun q => e ^ 2 * v0 q * w0 q + v1 q * w1 q + v2 q * w2 q) p (U p) = _
      rw [heval]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    have hnbV_tan : IsTangentS3 p (bergerNabla ε U V p) := by
      have ho := frame_orthog p
      dsimp only [IsTangentS3, bergerNabla]
      simp only [dot4_add_right, dot4_smul_right, ho.1, ho.2.1, ho.2.2.1]; ring
    have hnbW_tan : IsTangentS3 p (bergerNabla ε U W p) := by
      have ho := frame_orthog p
      dsimp only [IsTangentS3, bergerNabla]
      simp only [dot4_add_right, dot4_smul_right, ho.1, ho.2.1, ho.2.2.1]; ring
    have hnbV := bergerNabla_dot (ε := ε) U V hp
    have hnbW := bergerNabla_dot (ε := ε) U W hp
    change fderiv ℝ f1 p (U p) = _
    rw [hf1_eq, hf2_deriv, bergerVal_eq_frame hp hnbV_tan (hW_tan p hp),
      bergerVal_eq_frame hp (hV_tan p hp) hnbW_tan,
      hnbV.1, hnbV.2.1, hnbV.2.2, hnbW.1, hnbW.2.1, hnbW.2.2]
    dsimp only [v0, v1, v2, w0, w1, w2]
    ring

-- Exact covariant derivatives of frame fields along T_ε = ε⁻¹ • hopfField
private lemma berger_frame_nabla {ε : ℝ} (hε : 0 < ε) {p : Fin 4 → ℝ} (hp : p ∈ S3) :
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ε⁻¹ • hopfField q
    bergerNabla ε T T p = 0 ∧
    bergerNabla ε T hopfField p = 0 ∧
    bergerNabla ε T hopfE1 p = (ε - 2 / ε) • hopfE2 p ∧
    bergerNabla ε T hopfE2 p = -(ε - 2 / ε) • hopfE1 p ∧
    bergerNabla ε hopfE1 T p = ε • hopfE2 p ∧
    bergerNabla ε hopfE2 T p = (-ε) • hopfE1 p := by
  have he : bergerParam ε = ε := bergerParam_of_pos hε
  have hd := frame_dot_self hp
  have ho := frame_orthog p
  have hT_tan : ∀ q ∈ S3, IsTangentS3 q (ε⁻¹ • hopfField q) := fun q _ => by
    dsimp only [IsTangentS3]; rw [dot4_smul_right, (frame_orthog q).1, mul_zero]
  have hT_dot0 : dot4 (ε⁻¹ • hopfField p) (hopfField p) = ε⁻¹ := by
    rw [dot4_smul_left, hd.2.1, mul_one]
  have hT_dot1 : dot4 (ε⁻¹ • hopfField p) (hopfE1 p) = 0 := by
    rw [dot4_smul_left, ho.2.2.2.1, mul_zero]
  have hT_dot2 : dot4 (ε⁻¹ • hopfField p) (hopfE2 p) = 0 := by
    rw [dot4_smul_left, ho.2.2.2.2.1, mul_zero]
  have hfd_const_S3 : ∀ (F G : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (c : ℝ) (u : Fin 4 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G → IsTangentS3 p u →
      (∀ q ∈ S3, dot4 (F q) (G q) = c) →
      fderiv ℝ (fun q => dot4 (F q) (G q)) p u = 0 := by
    intro F G c u hF hG hu hc
    have h0 := fderiv_eq_zero_of_vanish_S3 ((contDiff_dot4 hF hG).sub contDiff_const)
      (fun q hq => by rw [hc q hq, sub_self]) hp hu
    rw [fderiv_fun_sub ((contDiff_dot4 hF hG).differentiable (by simp)).differentiableAt
      (differentiableAt_const c), fderiv_fun_const, Pi.zero_apply, sub_apply,
      zero_apply, sub_zero] at h0
    exact h0
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) (fun q => ε⁻¹ • hopfField q) := contDiff_hopfField.const_smul ε⁻¹
  have h1 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfField q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ ε⁻¹ _ hT_sm contDiff_hopfField (hT_tan p hp)
      (fun q hq => by rw [dot4_smul_left, (frame_dot_self hq).2.1, mul_one])
  have h2 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfE1 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ hT_sm contDiff_hopfE1 (hT_tan p hp)
      (fun q _ => by rw [dot4_smul_left, (frame_orthog q).2.2.2.1, mul_zero])
  have h3 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfE2 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ hT_sm contDiff_hopfE2 (hT_tan p hp)
      (fun q _ => by rw [dot4_smul_left, (frame_orthog q).2.2.2.2.1, mul_zero])
  have hX0 : fderiv ℝ (fun q => dot4 (hopfField q) (hopfField q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 1 _ contDiff_hopfField contDiff_hopfField (hT_tan p hp)
      (fun q hq => (frame_dot_self hq).2.1)
  have hX1 : fderiv ℝ (fun q => dot4 (hopfField q) (hopfE1 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ contDiff_hopfField contDiff_hopfE1 (hT_tan p hp)
      (fun q _ => (frame_orthog q).2.2.2.1)
  have hX2 : fderiv ℝ (fun q => dot4 (hopfField q) (hopfE2 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ contDiff_hopfField contDiff_hopfE2 (hT_tan p hp)
      (fun q _ => (frame_orthog q).2.2.2.2.1)
  have hE1_0 : fderiv ℝ (fun q => dot4 (hopfE1 q) (hopfField q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ contDiff_hopfE1 contDiff_hopfField (hT_tan p hp)
      (fun q _ => by rw [dot4_comm]; exact (frame_orthog q).2.2.2.1)
  have hE1_1 : fderiv ℝ (fun q => dot4 (hopfE1 q) (hopfE1 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 1 _ contDiff_hopfE1 contDiff_hopfE1 (hT_tan p hp)
      (fun q hq => (frame_dot_self hq).2.2.1)
  have hE1_2 : fderiv ℝ (fun q => dot4 (hopfE1 q) (hopfE2 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ contDiff_hopfE1 contDiff_hopfE2 (hT_tan p hp)
      (fun q _ => (frame_orthog q).2.2.2.2.2)
  have hE2_0 : fderiv ℝ (fun q => dot4 (hopfE2 q) (hopfField q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ contDiff_hopfE2 contDiff_hopfField (hT_tan p hp)
      (fun q _ => by rw [dot4_comm]; exact (frame_orthog q).2.2.2.2.1)
  have hE2_1 : fderiv ℝ (fun q => dot4 (hopfE2 q) (hopfE1 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 0 _ contDiff_hopfE2 contDiff_hopfE1 (hT_tan p hp)
      (fun q _ => by rw [dot4_comm]; exact (frame_orthog q).2.2.2.2.2)
  have hE2_2 : fderiv ℝ (fun q => dot4 (hopfE2 q) (hopfE2 q)) p (ε⁻¹ • hopfField p) = 0 :=
    hfd_const_S3 _ _ 1 _ contDiff_hopfE2 contDiff_hopfE2 (hT_tan p hp)
      (fun q hq => (frame_dot_self hq).2.2.2)
  have hE1T0 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfField q)) p (hopfE1 p) = 0 :=
    hfd_const_S3 _ _ ε⁻¹ _ hT_sm contDiff_hopfField (frame_orthog p).2.1
      (fun q hq => by rw [dot4_smul_left, (frame_dot_self hq).2.1, mul_one])
  have hE1T1 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfE1 q)) p (hopfE1 p) = 0 :=
    hfd_const_S3 _ _ 0 _ hT_sm contDiff_hopfE1 (frame_orthog p).2.1
      (fun q _ => by rw [dot4_smul_left, (frame_orthog q).2.2.2.1, mul_zero])
  have hE1T2 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfE2 q)) p (hopfE1 p) = 0 :=
    hfd_const_S3 _ _ 0 _ hT_sm contDiff_hopfE2 (frame_orthog p).2.1
      (fun q _ => by rw [dot4_smul_left, (frame_orthog q).2.2.2.2.1, mul_zero])
  have hE2T0 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfField q)) p (hopfE2 p) = 0 :=
    hfd_const_S3 _ _ ε⁻¹ _ hT_sm contDiff_hopfField (frame_orthog p).2.2.1
      (fun q hq => by rw [dot4_smul_left, (frame_dot_self hq).2.1, mul_one])
  have hE2T1 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfE1 q)) p (hopfE2 p) = 0 :=
    hfd_const_S3 _ _ 0 _ hT_sm contDiff_hopfE1 (frame_orthog p).2.2.1
      (fun q _ => by rw [dot4_smul_left, (frame_orthog q).2.2.2.1, mul_zero])
  have hE2T2 : fderiv ℝ (fun q => dot4 (ε⁻¹ • hopfField q) (hopfE2 q)) p (hopfE2 p) = 0 :=
    hfd_const_S3 _ _ 0 _ hT_sm contDiff_hopfE2 (frame_orthog p).2.2.1
      (fun q _ => by rw [dot4_smul_left, (frame_orthog q).2.2.2.2.1, mul_zero])
  have hcoef : (ε ^ 2 - 2) * ε⁻¹ = ε - 2 / ε := by field_simp [hε.ne']
  have hcoef2 : ε ^ 2 * ε⁻¹ = ε := by field_simp [hε.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [bergerNabla]
    rw [he, hT_dot0, hT_dot1, hT_dot2, h1, h2, h3]; simp
  · dsimp only [bergerNabla]
    rw [he, hT_dot0, hT_dot1, hT_dot2, hX0, hX1, hX2, hd.2.1, ho.2.2.2.1, ho.2.2.2.2.1]; simp
  · dsimp only [bergerNabla]
    rw [he, hT_dot0, hT_dot1, hT_dot2, hE1_0, hE1_1, hE1_2,
      dot4_comm (hopfE1 p) (hopfField p), ho.2.2.2.1, hd.2.2.1, ho.2.2.2.2.2]
    simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_smul, hcoef]
  · dsimp only [bergerNabla]
    rw [he, hT_dot0, hT_dot1, hT_dot2, hE2_0, hE2_1, hE2_2,
      dot4_comm (hopfE2 p) (hopfField p), ho.2.2.2.2.1,
      dot4_comm (hopfE2 p) (hopfE1 p), ho.2.2.2.2.2, hd.2.2.2]
    simp only [mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_smul, zero_sub, hcoef]
  · dsimp only [bergerNabla]
    rw [he, hT_dot0, hT_dot1, hT_dot2, hE1T0, hE1T1, hE1T2,
      dot4_comm (hopfE1 p) (hopfField p), ho.2.2.2.1, hd.2.2.1, ho.2.2.2.2.2]
    simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_smul, hcoef2]
  · dsimp only [bergerNabla]
    rw [he, hT_dot0, hT_dot1, hT_dot2, hE2T0, hE2T1, hE2T2,
      dot4_comm (hopfE2 p) (hopfField p), ho.2.2.2.2.1,
      dot4_comm (hopfE2 p) (hopfE1 p), ho.2.2.2.2.2, hd.2.2.2]
    simp only [zero_mul, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_smul, zero_sub, hcoef2,
      neg_smul]

private lemma berger_riemann_along_T {ε : ℝ} (hε : 0 < ε) {p : Fin 4 → ℝ} (hp : p ∈ S3) :
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ε⁻¹ • hopfField q
    riemannS3 (bergerNabla ε) hopfField T T p = 0 ∧
    riemannS3 (bergerNabla ε) hopfE1 T T p = (ε ^ 2) • hopfE1 p ∧
    riemannS3 (bergerNabla ε) hopfE2 T T p = (ε ^ 2) • hopfE2 p := by
  let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ε⁻¹ • hopfField q
  have hlc := bergerNabla_isLeviCivita ε
  -- Helper: if V = W on S³ and both smooth, then ∇_U V p = ∇_U W p for U tangent at p ∈ S³
  have hnabla_congr_S3 : ∀ U V W : (Fin 4 → ℝ) → (Fin 4 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) V → ContDiff ℝ (⊤ : ℕ∞) W → IsTangentS3 p (U p) →
      (∀ q ∈ S3, V q = W q) → bergerNabla ε U V p = bergerNabla ε U W p := by
    intro U V W hV hW hU hVW
    have hfd_eq : ∀ F : (Fin 4 → ℝ) → (Fin 4 → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
        fderiv ℝ (fun q => dot4 (V q) (F q)) p (U p) =
        fderiv ℝ (fun q => dot4 (W q) (F q)) p (U p) := by
      intro F hF
      have h0 := fderiv_eq_zero_of_vanish_S3
        ((contDiff_dot4 hV hF).sub (contDiff_dot4 hW hF))
        (fun q hq => by rw [hVW q hq, sub_self]) hp hU
      rw [fderiv_fun_sub ((contDiff_dot4 hV hF).differentiable (by simp)).differentiableAt
        ((contDiff_dot4 hW hF).differentiable (by simp)).differentiableAt,
        sub_apply] at h0
      exact sub_eq_zero.mp h0
    dsimp only [bergerNabla]
    rw [hfd_eq hopfField contDiff_hopfField, hfd_eq hopfE1 contDiff_hopfE1,
      hfd_eq hopfE2 contDiff_hopfE2, hVW p hp]
  have hT_sm : ContDiff ℝ (⊤ : ℕ∞) T := contDiff_hopfField.const_smul ε⁻¹
  have hT_tan : ∀ q ∈ S3, IsTangentS3 q (T q) := fun q _ => by
    dsimp only [IsTangentS3, T]; rw [dot4_smul_right, (frame_orthog q).1, mul_zero]
  have hTT_sm : ContDiff ℝ (⊤ : ℕ∞) (bergerNabla ε T T) :=
    (hlc.1 T T hT_sm hT_sm hT_tan hT_tan).1
  have hE1T_sm : ContDiff ℝ (⊤ : ℕ∞) (bergerNabla ε hopfE1 T) :=
    (hlc.1 hopfE1 T contDiff_hopfE1 hT_sm (fun q _ => (frame_orthog q).2.1) hT_tan).1
  have hE2T_sm : ContDiff ℝ (⊤ : ℕ∞) (bergerNabla ε hopfE2 T) :=
    (hlc.1 hopfE2 T contDiff_hopfE2 hT_sm (fun q _ => (frame_orthog q).2.2.1) hT_tan).1
  have hXT_sm : ContDiff ℝ (⊤ : ℕ∞) (bergerNabla ε hopfField T) :=
    (hlc.1 hopfField T contDiff_hopfField hT_sm (fun q _ => (frame_orthog q).1) hT_tan).1
  -- Lie brackets with T: [X, T] = 0, [E1, T] = (2/ε) E2, [E2, T] = -(2/ε) E1
  have hfdT_gen : ∀ u, fderiv ℝ (fun q => ε⁻¹ • hopfField q) p u = ε⁻¹ • hopfField u := by
    intro u
    have hfd := ((contDiff_hopfField.differentiable (by simp)).differentiableAt (x := p)).hasFDerivAt.const_smul ε⁻¹
    change fderiv ℝ (ε⁻¹ • hopfField) p u = ε⁻¹ • hopfField u
    rw [hfd.fderiv, smul_apply, fderiv_hopfField]
  have hbr_XT : lieBracket4 hopfField T p = 0 := by
    dsimp only [lieBracket4, T]
    rw [hfdT_gen, fderiv_hopfField]
    ext i; fin_cases i <;> simp [hopfField]
  have hbr_E1T : lieBracket4 hopfE1 T p = (2 / ε) • hopfE2 p := by
    dsimp only [lieBracket4, T]
    rw [hfdT_gen, fderiv_hopfE1]
    ext i; fin_cases i <;> simp [hopfField, hopfE1, hopfE2, div_eq_mul_inv] <;> ring
  have hbr_E2T : lieBracket4 hopfE2 T p = (-(2 / ε)) • hopfE1 p := by
    dsimp only [lieBracket4, T]
    rw [hfdT_gen, fderiv_hopfE2]
    ext i; fin_cases i <;> simp [hopfField, hopfE1, hopfE2, div_eq_mul_inv] <;> ring
  -- Pointwise value of bergerNabla ε U V p depends only on U p!
  have hU_pt : ∀ U₁ U₂ V, U₁ p = U₂ p → bergerNabla ε U₁ V p = bergerNabla ε U₂ V p := by
    intro U₁ U₂ V hUeq; dsimp only [bergerNabla]; rw [hUeq]
  have hTT_zero : ∀ q ∈ S3, bergerNabla ε T T q = 0 := fun q hq => (berger_frame_nabla hε hq).1
  have hzero_nabla : ∀ U, IsTangentS3 p (U p) → bergerNabla ε U (bergerNabla ε T T) p = 0 := by
    intro U hU
    rw [hnabla_congr_S3 U _ (fun _ => 0) hTT_sm contDiff_const hU hTT_zero]
    dsimp only [bergerNabla]
    simp [dot4]
  have hconst_smul : ∀ (U V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (c : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) V → (∀ q ∈ S3, IsTangentS3 q (V q)) →
      bergerNabla ε U (fun q => c • V q) p = c • bergerNabla ε U V p := by
    intro U V c hV hV_tan
    have h := hlc.2.2.2.2.1 (fun _ => c) U V contDiff_const hV hV_tan p hp
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, zero_add] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · -- R(X, T) T = 0
    dsimp only [riemannS3]
    rw [hzero_nabla hopfField (frame_orthog p).1]
    have hXT0 : ∀ q ∈ S3, bergerNabla ε hopfField T q = 0 := fun q hq => by
      have h1 : bergerNabla ε (fun r => ε • T r) T q = ε • bergerNabla ε T T q :=
        hlc.2.2.1 (fun _ => ε) T T q hq
      have h2 : (fun r => ε • T r) = hopfField := funext fun r => by
        dsimp only [T]; rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
      rw [h2, (berger_frame_nabla hε hq).1, smul_zero] at h1
      exact h1
    rw [hnabla_congr_S3 T _ (fun _ => 0) hXT_sm contDiff_const (hT_tan p hp) hXT0]
    rw [hU_pt (lieBracket4 hopfField T) (fun _ => 0) T hbr_XT]
    dsimp only [bergerNabla]; simp [dot4]
  · -- R(E1, T) T = ε² E1
    dsimp only [riemannS3]
    rw [hzero_nabla hopfE1 (frame_orthog p).2.1]
    rw [hnabla_congr_S3 T _ (fun q => ε • hopfE2 q) hE1T_sm (contDiff_hopfE2.const_smul ε)
      (hT_tan p hp) (fun q hq => (berger_frame_nabla hε hq).2.2.2.2.1)]
    rw [hconst_smul T hopfE2 ε contDiff_hopfE2 (fun q _ => (frame_orthog q).2.2.1)]
    rw [(berger_frame_nabla hε hp).2.2.2.1]
    rw [hU_pt (lieBracket4 hopfE1 T) (fun q => (2 / ε) • hopfE2 q) T hbr_E1T]
    rw [hlc.2.2.1 (fun _ => 2 / ε) hopfE2 T p hp, (berger_frame_nabla hε hp).2.2.2.2.2]
    ext i; simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hε.ne']; ring
  · -- R(E2, T) T = ε² E2
    dsimp only [riemannS3]
    rw [hzero_nabla hopfE2 (frame_orthog p).2.2.1]
    rw [hnabla_congr_S3 T _ (fun q => (-ε) • hopfE1 q) hE2T_sm (contDiff_hopfE1.const_smul (-ε))
      (hT_tan p hp) (fun q hq => (berger_frame_nabla hε hq).2.2.2.2.2)]
    rw [hconst_smul T hopfE1 (-ε) contDiff_hopfE1 (fun q _ => (frame_orthog q).2.1)]
    rw [(berger_frame_nabla hε hp).2.2.1]
    rw [hU_pt (lieBracket4 hopfE2 T) (fun q => (-(2 / ε)) • hopfE1 q) T hbr_E2T]
    rw [hlc.2.2.1 (fun _ => -(2 / ε)) hopfE1 T p hp, (berger_frame_nabla hε hp).2.2.2.2.1]
    ext i; simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hε.ne']; ring

-- Parallel orthonormal frame along γ_ε(s) = hopfOrbit0 (s / ε)
private lemma hopfOrbit0_mem_S3 (t : ℝ) : hopfOrbit0 t ∈ S3 := by
  simp only [S3, Set.mem_ofPred_eq, hopfOrbit0, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have := Real.cos_sq_add_sin_sq t
  linarith

private noncomputable def parallelP1 (ε s : ℝ) : Fin 4 → ℝ :=
  let ω := ε - 2 / ε
  let p := hopfOrbit0 (s / ε)
  Real.cos (ω * s) • hopfE1 p - Real.sin (ω * s) • hopfE2 p

private noncomputable def parallelP2 (ε s : ℝ) : Fin 4 → ℝ :=
  let ω := ε - 2 / ε
  let p := hopfOrbit0 (s / ε)
  Real.sin (ω * s) • hopfE1 p + Real.cos (ω * s) • hopfE2 p

private lemma contDiff_hopfOrbit0 : ContDiff ℝ (⊤ : ℕ∞) hopfOrbit0 := by
  refine contDiff_pi.mpr fun i => ?_
  fin_cases i <;> simp [hopfOrbit0] <;> fun_prop

private lemma contDiff_parallelP1 (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (parallelP1 ε) := by
  unfold parallelP1
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun s => hopfOrbit0 (s / ε)) :=
    contDiff_hopfOrbit0.comp (contDiff_id.div_const ε)
  exact ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul (contDiff_hopfE1.comp hγ)).sub
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul (contDiff_hopfE2.comp hγ))

private lemma contDiff_parallelP2 (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (parallelP2 ε) := by
  unfold parallelP2
  have hγ : ContDiff ℝ (⊤ : ℕ∞) (fun s => hopfOrbit0 (s / ε)) :=
    contDiff_hopfOrbit0.comp (contDiff_id.div_const ε)
  exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul (contDiff_hopfE1.comp hγ)).add
    ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul (contDiff_hopfE2.comp hγ))

private lemma parallelP_orthonormal (ε s : ℝ) :
    let p := hopfOrbit0 (s / ε)
    IsTangentS3 p (parallelP1 ε s) ∧ IsTangentS3 p (parallelP2 ε s) ∧
    dot4 (parallelP1 ε s) (hopfField p) = 0 ∧ dot4 (parallelP2 ε s) (hopfField p) = 0 ∧
    dot4 (parallelP1 ε s) (parallelP1 ε s) = 1 ∧ dot4 (parallelP2 ε s) (parallelP2 ε s) = 1 ∧
    dot4 (parallelP1 ε s) (parallelP2 ε s) = 0 := by
  have hp := hopfOrbit0_mem_S3 (s / ε)
  have hd := frame_dot_self hp
  have ho := frame_orthog (hopfOrbit0 (s / ε))
  have hcs := Real.cos_sq_add_sin_sq ((ε - 2 / ε) * s)
  have hsub : ∀ a b w : Fin 4 → ℝ, dot4 (a - b) w = dot4 a w - dot4 b w := fun a b w => by
    rw [sub_eq_add_neg, dot4_add_left, ← neg_one_smul ℝ b, dot4_smul_left]; ring
  have hsubr : ∀ w a b : Fin 4 → ℝ, dot4 w (a - b) = dot4 w a - dot4 w b := fun w a b => by
    rw [dot4_comm, hsub, dot4_comm a, dot4_comm b]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [IsTangentS3, parallelP1]
    rw [hsubr, dot4_smul_right, dot4_smul_right, ho.2.1, ho.2.2.1]; ring
  · dsimp only [IsTangentS3, parallelP2]
    rw [dot4_add_right, dot4_smul_right, dot4_smul_right, ho.2.1, ho.2.2.1]; ring
  · dsimp only [parallelP1]
    rw [hsub, dot4_smul_left, dot4_smul_left, dot4_comm (hopfE1 _), ho.2.2.2.1,
      dot4_comm (hopfE2 _), ho.2.2.2.2.1]; ring
  · dsimp only [parallelP2]
    rw [dot4_add_left, dot4_smul_left, dot4_smul_left, dot4_comm (hopfE1 _), ho.2.2.2.1,
      dot4_comm (hopfE2 _), ho.2.2.2.2.1]; ring
  · dsimp only [parallelP1]
    rw [hsub, hsubr, hsubr, dot4_smul_left, dot4_smul_left, dot4_smul_left, dot4_smul_left,
      dot4_smul_right, dot4_smul_right, dot4_smul_right, dot4_smul_right,
      hd.2.2.1, hd.2.2.2, ho.2.2.2.2.2, dot4_comm (hopfE2 _) (hopfE1 _), ho.2.2.2.2.2]
    nlinarith
  · dsimp only [parallelP2]
    rw [dot4_add_left, dot4_add_right, dot4_add_right, dot4_smul_left, dot4_smul_left,
      dot4_smul_left, dot4_smul_left, dot4_smul_right, dot4_smul_right, dot4_smul_right,
      dot4_smul_right, hd.2.2.1, hd.2.2.2, ho.2.2.2.2.2,
      dot4_comm (hopfE2 _) (hopfE1 _), ho.2.2.2.2.2]
    nlinarith
  · dsimp only [parallelP1, parallelP2]
    rw [hsub, dot4_add_right, dot4_add_right, dot4_smul_left, dot4_smul_left,
      dot4_smul_left, dot4_smul_left, dot4_smul_right, dot4_smul_right, dot4_smul_right,
      dot4_smul_right, hd.2.2.1, hd.2.2.2, ho.2.2.2.2.2,
      dot4_comm (hopfE2 _) (hopfE1 _), ho.2.2.2.2.2]
    ring

private lemma normal_expand_parallel {ε : ℝ} (hε : 0 < ε) {W : ℝ → Fin 4 → ℝ}
    (hW_tan : ∀ s, IsTangentS3 (hopfOrbit0 (s / ε)) (W s))
    (hW_norm : ∀ s, (bergerMetric ε).val (hopfOrbit0 (s / ε)) (W s) (ε⁻¹ • hopfField (hopfOrbit0 (s / ε))) = 0)
    (s : ℝ) :
    W s = dot4 (W s) (parallelP1 ε s) • parallelP1 ε s +
      dot4 (W s) (parallelP2 ε s) • parallelP2 ε s := by
  have hp := hopfOrbit0_mem_S3 (s / ε)
  have hT_tan : IsTangentS3 (hopfOrbit0 (s / ε)) (ε⁻¹ • hopfField (hopfOrbit0 (s / ε))) := by
    dsimp only [IsTangentS3]; rw [dot4_smul_right, (frame_orthog _).1, mul_zero]
  have hval := hW_norm s
  rw [bergerVal_eq_frame hp (hW_tan s) hT_tan, bergerParam_of_pos hε] at hval
  have hT0 : dot4 (ε⁻¹ • hopfField (hopfOrbit0 (s / ε))) (hopfField (hopfOrbit0 (s / ε))) = ε⁻¹ := by
    rw [dot4_smul_left, (frame_dot_self hp).2.1, mul_one]
  have hT1 : dot4 (ε⁻¹ • hopfField (hopfOrbit0 (s / ε))) (hopfE1 (hopfOrbit0 (s / ε))) = 0 := by
    rw [dot4_smul_left, (frame_orthog _).2.2.2.1, mul_zero]
  have hT2 : dot4 (ε⁻¹ • hopfField (hopfOrbit0 (s / ε))) (hopfE2 (hopfOrbit0 (s / ε))) = 0 := by
    rw [dot4_smul_left, (frame_orthog _).2.2.2.2.1, mul_zero]
  rw [hT0, hT1, hT2] at hval
  have hWX : dot4 (W s) (hopfField (hopfOrbit0 (s / ε))) = 0 := by
    have hmul : ε * dot4 (W s) (hopfField (hopfOrbit0 (s / ε))) = 0 := by
      have : ε ^ 2 * dot4 (W s) (hopfField (hopfOrbit0 (s / ε))) * ε⁻¹ =
          ε * dot4 (W s) (hopfField (hopfOrbit0 (s / ε))) := by field_simp [hε.ne']
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hε.ne'
  have hexp := tangent_frame_expand hp (hW_tan s)
  rw [hWX, zero_smul, zero_add] at hexp
  have hsubr : ∀ w a b : Fin 4 → ℝ, dot4 w (a - b) = dot4 w a - dot4 w b := fun w a b => by
    rw [dot4_comm, sub_eq_add_neg, dot4_add_left, ← neg_one_smul ℝ b, dot4_smul_left,
      dot4_comm a, dot4_comm b]; ring
  have hcs := Real.cos_sq_add_sin_sq ((ε - 2 / ε) * s)
  dsimp only [parallelP1, parallelP2]
  rw [hsubr, dot4_add_right, dot4_smul_right, dot4_smul_right, dot4_smul_right, dot4_smul_right]
  nth_rw 1 [hexp]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  calc dot4 (W s) (hopfE1 (hopfOrbit0 (s / ε))) * hopfE1 (hopfOrbit0 (s / ε)) i +
        dot4 (W s) (hopfE2 (hopfOrbit0 (s / ε))) * hopfE2 (hopfOrbit0 (s / ε)) i
      = (Real.cos ((ε - 2 / ε) * s) ^ 2 + Real.sin ((ε - 2 / ε) * s) ^ 2) *
          (dot4 (W s) (hopfE1 (hopfOrbit0 (s / ε))) * hopfE1 (hopfOrbit0 (s / ε)) i +
            dot4 (W s) (hopfE2 (hopfOrbit0 (s / ε))) * hopfE2 (hopfOrbit0 (s / ε)) i) := by
        rw [hcs, one_mul]
    _ = _ := by ring

private lemma covDeriv_and_curv_parallel {ε : ℝ} (hε : 0 < ε)
    {y1 y2 : ℝ → ℝ} (hy1 : ContDiff ℝ (⊤ : ℕ∞) y1) (hy2 : ContDiff ℝ (⊤ : ℕ∞) y2) :
    let γ : ℝ → Fin 4 → ℝ := fun s => hopfOrbit0 (s / ε)
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ε⁻¹ • hopfField q
    let W : ℝ → Fin 4 → ℝ := fun s => y1 s • parallelP1 ε s + y2 s • parallelP2 ε s
    (∀ s, covDerivAlongS3 (bergerNabla ε) T γ W s =
      deriv y1 s • parallelP1 ε s + deriv y2 s • parallelP2 ε s) ∧
    (∀ s, curvOpAlongS3 (bergerNabla ε) T γ W s =
      (ε ^ 2 * y1 s) • parallelP1 ε s + (ε ^ 2 * y2 s) • parallelP2 ε s) := by
  intro γ T W
  set ω := ε - 2 / ε
  have hw_comp : ∀ s,
      dot4 (W s) (hopfField (γ s)) = 0 ∧
      dot4 (W s) (hopfE1 (γ s)) = y1 s * Real.cos (ω * s) + y2 s * Real.sin (ω * s) ∧
      dot4 (W s) (hopfE2 (γ s)) = -(y1 s * Real.sin (ω * s)) + y2 s * Real.cos (ω * s) := by
    intro s
    have hp := hopfOrbit0_mem_S3 (s / ε)
    have hd := frame_dot_self hp
    have ho := frame_orthog (hopfOrbit0 (s / ε))
    have hsub : ∀ a b w : Fin 4 → ℝ, dot4 (a - b) w = dot4 a w - dot4 b w := fun a b w => by
      rw [sub_eq_add_neg, dot4_add_left, ← neg_one_smul ℝ b, dot4_smul_left]; ring
    refine ⟨?_, ?_, ?_⟩ <;>
      (dsimp only [W, parallelP1, parallelP2, γ]
       simp only [dot4_add_left, dot4_smul_left, hsub, hd.2.2.1, hd.2.2.2,
         dot4_comm (hopfE1 _) (hopfField _), dot4_comm (hopfE2 _) (hopfField _),
         dot4_comm (hopfE2 _) (hopfE1 _), ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2]
       ring)
  constructor
  · intro s
    have hp := hopfOrbit0_mem_S3 (s / ε)
    have hfn := berger_frame_nabla hε hp
    dsimp only [covDerivAlongS3]
    have hw0_eq : (fun τ => dot4 (W τ) (hopfField (γ τ))) = fun _ => 0 :=
      funext fun τ => (hw_comp τ).1
    have hw1_eq : (fun τ => dot4 (W τ) (hopfE1 (γ τ))) =
        fun τ => y1 τ * Real.cos (ω * τ) + y2 τ * Real.sin (ω * τ) :=
      funext fun τ => (hw_comp τ).2.1
    have hw2_eq : (fun τ => dot4 (W τ) (hopfE2 (γ τ))) =
        fun τ => -(y1 τ * Real.sin (ω * τ)) + y2 τ * Real.cos (ω * τ) :=
      funext fun τ => (hw_comp τ).2.2
    rw [hw0_eq, hw1_eq, hw2_eq]
    have hd1 : HasDerivAt (fun τ => y1 τ * Real.cos (ω * τ) + y2 τ * Real.sin (ω * τ))
        ((deriv y1 s * Real.cos (ω * s) - y1 s * (Real.sin (ω * s) * ω)) +
          (deriv y2 s * Real.sin (ω * s) + y2 s * (Real.cos (ω * s) * ω))) s := by
      have h1d := ((hy1.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
      have h2d := ((hy2.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
      have hlin : HasDerivAt (fun τ : ℝ => ω * τ) ω s := by
        simpa using (hasDerivAt_id' s).const_mul ω
      have hc : HasDerivAt (fun τ => Real.cos (ω * τ)) (-(Real.sin (ω * s)) * ω) s := hlin.cos
      have hs : HasDerivAt (fun τ => Real.sin (ω * τ)) (Real.cos (ω * s) * ω) s := hlin.sin
      have hsum := HasDerivAt.fun_add (HasDerivAt.fun_mul h1d hc) (HasDerivAt.fun_mul h2d hs)
      have heq : deriv y1 s * Real.cos (ω * s) + y1 s * (-(Real.sin (ω * s)) * ω) +
          (deriv y2 s * Real.sin (ω * s) + y2 s * (Real.cos (ω * s) * ω)) =
          (deriv y1 s * Real.cos (ω * s) - y1 s * (Real.sin (ω * s) * ω)) +
          (deriv y2 s * Real.sin (ω * s) + y2 s * (Real.cos (ω * s) * ω)) := by ring
      rwa [heq] at hsum
    have hd2 : HasDerivAt (fun τ => -(y1 τ * Real.sin (ω * τ)) + y2 τ * Real.cos (ω * τ))
        (-(deriv y1 s * Real.sin (ω * s) + y1 s * (Real.cos (ω * s) * ω)) +
          (deriv y2 s * Real.cos (ω * s) - y2 s * (Real.sin (ω * s) * ω))) s := by
      have h1d := ((hy1.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
      have h2d := ((hy2.differentiable (by simp)).differentiableAt (x := s)).hasDerivAt
      have hlin : HasDerivAt (fun τ : ℝ => ω * τ) ω s := by
        simpa using (hasDerivAt_id' s).const_mul ω
      have hc : HasDerivAt (fun τ => Real.cos (ω * τ)) (-(Real.sin (ω * s)) * ω) s := hlin.cos
      have hs : HasDerivAt (fun τ => Real.sin (ω * τ)) (Real.cos (ω * s) * ω) s := hlin.sin
      have hsum := HasDerivAt.fun_add (HasDerivAt.fun_neg (HasDerivAt.fun_mul h1d hs)) (HasDerivAt.fun_mul h2d hc)
      have heq : -(deriv y1 s * Real.sin (ω * s) + y1 s * (Real.cos (ω * s) * ω)) +
          (deriv y2 s * Real.cos (ω * s) + y2 s * (-(Real.sin (ω * s)) * ω)) =
          -(deriv y1 s * Real.sin (ω * s) + y1 s * (Real.cos (ω * s) * ω)) +
          (deriv y2 s * Real.cos (ω * s) - y2 s * (Real.sin (ω * s) * ω)) := by ring
      rwa [heq] at hsum
    rw [deriv_const, hd1.deriv, hd2.deriv, (hw_comp s).1, (hw_comp s).2.1, (hw_comp s).2.2,
      hfn.2.1, hfn.2.2.1, hfn.2.2.2.1]
    dsimp only [parallelP1, parallelP2, γ]
    change _ = _
    have hω_def : ω = ε - 2 / ε := rfl
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hω_def]
    ring
  · intro s
    have hp := hopfOrbit0_mem_S3 (s / ε)
    have hr := berger_riemann_along_T hε hp
    dsimp only [curvOpAlongS3]
    rw [(hw_comp s).1, (hw_comp s).2.1, (hw_comp s).2.2, hr.1, hr.2.1, hr.2.2]
    dsimp only [parallelP1, parallelP2, γ]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring

private lemma indexForm_parallel {ε : ℝ} (hε : 0 < ε) (L : ℝ)
    {y1 y2 : ℝ → ℝ} (hy1 : ContDiff ℝ (⊤ : ℕ∞) y1) (hy2 : ContDiff ℝ (⊤ : ℕ∞) y2) :
    let γ : ℝ → Fin 4 → ℝ := fun s => hopfOrbit0 (s / ε)
    let T : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ε⁻¹ • hopfField q
    let W : ℝ → Fin 4 → ℝ := fun s => y1 s • parallelP1 ε s + y2 s • parallelP2 ε s
    indexFormS3 (bergerMetric ε) (bergerNabla ε) T γ W L =
      ∫ s in (0 : ℝ)..L,
        (deriv y1 s ^ 2 - ε ^ 2 * y1 s ^ 2 + (deriv y2 s ^ 2 - ε ^ 2 * y2 s ^ 2)) := by
  intro γ T W
  have hcc := covDeriv_and_curv_parallel hε hy1 hy2
  dsimp only [indexFormS3]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [hcc.1 s, hcc.2 s]
  have hp := hopfOrbit0_mem_S3 (s / ε)
  have hpo := parallelP_orthonormal ε s
  have hdotP : ∀ a1 a2 b1 b2 : ℝ,
      (bergerMetric ε).val (γ s)
        (a1 • parallelP1 ε s + a2 • parallelP2 ε s)
        (b1 • parallelP1 ε s + b2 • parallelP2 ε s) = a1 * b1 + a2 * b2 := by
    intro a1 a2 b1 b2
    dsimp only [bergerMetric]
    rw [dot4_add_left, dot4_add_right, dot4_add_right,
      dot4_add_left, dot4_add_left,
      dot4_smul_left, dot4_smul_left, dot4_smul_left, dot4_smul_left,
      dot4_smul_left, dot4_smul_left, dot4_smul_left, dot4_smul_left,
      dot4_smul_right, dot4_smul_right, dot4_smul_right, dot4_smul_right,
      hpo.2.2.1, hpo.2.2.2.1, hpo.2.2.2.2.1, hpo.2.2.2.2.2.1,
      hpo.2.2.2.2.2.2, dot4_comm (parallelP2 ε s) (parallelP1 ε s), hpo.2.2.2.2.2.2]
    ring
  rw [hdotP, hdotP]
  ring

private lemma parallelP_periodic_nat {m : ℕ} (hm : 1 ≤ m) (s : ℝ) :
    parallelP1 (m : ℝ) (s + 2 * Real.pi * (m : ℝ)) = parallelP1 (m : ℝ) s ∧
    parallelP2 (m : ℝ) (s + 2 * Real.pi * (m : ℝ)) = parallelP2 (m : ℝ) s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hγ : hopfOrbit0 ((s + 2 * Real.pi * (m : ℝ)) / (m : ℝ)) = hopfOrbit0 (s / (m : ℝ)) := by
    have harg : (s + 2 * Real.pi * (m : ℝ)) / (m : ℝ) = s / (m : ℝ) + 2 * Real.pi := by
      field_simp [hm_pos.ne']
    rw [harg]
    ext i; fin_cases i <;> simp [hopfOrbit0, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hω : ((m : ℝ) - 2 / (m : ℝ)) * (s + 2 * Real.pi * (m : ℝ)) =
      ((m : ℝ) - 2 / (m : ℝ)) * s + (((m : ℤ) ^ 2 - 2 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hm_pos.ne']
  have hcos : Real.cos (((m : ℝ) - 2 / (m : ℝ)) * (s + 2 * Real.pi * (m : ℝ))) =
      Real.cos (((m : ℝ) - 2 / (m : ℝ)) * s) := by
    rw [hω, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin (((m : ℝ) - 2 / (m : ℝ)) * (s + 2 * Real.pi * (m : ℝ))) =
      Real.sin (((m : ℝ) - 2 / (m : ℝ)) * s) := by
    rw [hω, Real.sin_add_int_mul_two_pi]
  constructor <;> simp [parallelP1, parallelP2, hγ, hcos, hsin]

-- Explicit trig basis for Part (1c)
private noncomputable def trigBase (m : ℕ) (j : Fin (2 * m ^ 2 - 1)) (θ : ℝ) : ℝ :=
  if j.val = 0 then 1
  else if j.val ≤ m ^ 2 - 1 then Real.cos ((j.val : ℝ) * θ)
  else Real.sin (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)

private lemma trigBase_orthog {m : ℕ} (hm : 1 ≤ m) (i j : Fin (2 * m ^ 2 - 1)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), trigBase m i θ * trigBase m j θ =
      if i = j then (if i.val = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  unfold trigBase
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte]
    by_cases hj0 : j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      simp [hj0, hij]
    · have hij : i ≠ j := fun h => by subst h; omega
      simp only [hj0, hij, ↓reduceIte, one_mul]
      by_cases hj_le : j.val ≤ m ^ 2 - 1
      · simp only [hj_le, ↓reduceIte]
        exact integral_cos_nat_mul_two_pi (by omega)
      · simp only [hj_le, ↓reduceIte]
        exact integral_sin_nat_mul_two_pi _
  · simp only [hi0, ↓reduceIte]
    by_cases hi_le : i.val ≤ m ^ 2 - 1
    · simp only [hi_le, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => by subst h; omega
        simp only [hj0, hij, ↓reduceIte, mul_one]
        exact integral_cos_nat_mul_two_pi (by omega)
      · simp only [hj0, ↓reduceIte]
        by_cases hj_le : j.val ≤ m ^ 2 - 1
        · simp only [hj_le, ↓reduceIte]
          rw [integral_cos_mul_cos_two_pi (by omega) (by omega)]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hij, hne]
        · have hij : i ≠ j := fun h => by subst h; omega
          simp only [hj_le, hij, ↓reduceIte]
          have hcomm : ∀ θ, Real.cos ((i.val : ℝ) * θ) * Real.sin (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ) =
              Real.sin (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ) * Real.cos ((i.val : ℝ) * θ) := fun _ => mul_comm _ _
          simp_rw [hcomm]
          exact integral_sin_mul_cos_two_pi _ _
    · simp only [hi_le, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => by subst h; omega
        simp only [hj0, hij, ↓reduceIte, mul_one]
        exact integral_sin_nat_mul_two_pi _
      · simp only [hj0, ↓reduceIte]
        by_cases hj_le : j.val ≤ m ^ 2 - 1
        · have hij : i ≠ j := fun h => by subst h; omega
          simp only [hj_le, hij, ↓reduceIte]
          exact integral_sin_mul_cos_two_pi _ _
        · simp only [hj_le, ↓reduceIte]
          have hi_sub : 1 ≤ i.val - (m ^ 2 - 1) := by omega
          have hj_sub : 1 ≤ j.val - (m ^ 2 - 1) := by omega
          rw [integral_sin_mul_sin_two_pi hi_sub hj_sub]
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.val - (m ^ 2 - 1) ≠ j.val - (m ^ 2 - 1) := by omega
            simp [hij, hne]

private def trigFreq (m : ℕ) (j : Fin (2 * m ^ 2 - 1)) : ℕ :=
  if j.val = 0 then 0
  else if j.val ≤ m ^ 2 - 1 then j.val
  else j.val - (m ^ 2 - 1)

private lemma trigFreq_lt {m : ℕ} (hm : 1 ≤ m) (j : Fin (2 * m ^ 2 - 1)) :
    trigFreq m j < m ^ 2 := by
  unfold trigFreq
  have hlt := j.isLt
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  split_ifs <;> omega

private lemma trigBase_deriv_orthog {m : ℕ} (hm : 1 ≤ m) (i j : Fin (2 * m ^ 2 - 1)) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (trigBase m i) θ * deriv (trigBase m j) θ =
      if i = j then (trigFreq m i : ℝ) ^ 2 * (if i.val = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hderiv_eq : ∀ r : Fin (2 * m ^ 2 - 1),
      deriv (trigBase m r) =
        if r.val = 0 then fun _ => (0 : ℝ)
        else if r.val ≤ m ^ 2 - 1 then fun θ => -((r.val : ℝ) * Real.sin ((r.val : ℝ) * θ))
        else fun θ => ((r.val - (m ^ 2 - 1) : ℕ) : ℝ) * Real.cos (((r.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ) := by
    intro r
    unfold trigBase
    split_ifs with h0 hle
    · ext θ; simp
    · ext θ
      have hlin : HasDerivAt (fun t : ℝ => (r.val : ℝ) * t) (r.val : ℝ) θ := by
        simpa using (hasDerivAt_id' θ).const_mul (r.val : ℝ)
      rw [hlin.cos.deriv]; ring
    · ext θ
      have hlin : HasDerivAt (fun t : ℝ => ((r.val - (m ^ 2 - 1) : ℕ) : ℝ) * t)
          ((r.val - (m ^ 2 - 1) : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id' θ).const_mul ((r.val - (m ^ 2 - 1) : ℕ) : ℝ)
      rw [hlin.sin.deriv]; ring
  rw [hderiv_eq i, hderiv_eq j]
  unfold trigFreq
  by_cases hi0 : i.val = 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte]
    by_cases hi_le : i.val ≤ m ^ 2 - 1
    · simp only [hi_le, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => by subst h; omega
        simp [hj0, hij]
      · simp only [hj0, ↓reduceIte]
        by_cases hj_le : j.val ≤ m ^ 2 - 1
        · simp only [hj_le, ↓reduceIte]
          have hrew : ∀ θ, -((i.val : ℝ) * Real.sin ((i.val : ℝ) * θ)) * -((j.val : ℝ) * Real.sin ((j.val : ℝ) * θ)) =
              ((i.val : ℝ) * (j.val : ℝ)) * (Real.sin ((i.val : ℝ) * θ) * Real.sin ((j.val : ℝ) * θ)) := fun _ => by ring
          simp_rw [hrew, intervalIntegral.integral_const_mul]
          rw [integral_sin_mul_sin_two_pi (by omega) (by omega)]
          by_cases hij : i = j
          · subst hij; simp [sq]
          · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
            simp [hij, hne]
        · have hij : i ≠ j := fun h => by subst h; omega
          simp only [hj_le, hij, ↓reduceIte]
          have hrew : ∀ θ, -((i.val : ℝ) * Real.sin ((i.val : ℝ) * θ)) *
              (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * Real.cos (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) =
              (-((i.val : ℝ) * ((j.val - (m ^ 2 - 1) : ℕ) : ℝ))) *
                (Real.sin ((i.val : ℝ) * θ) * Real.cos (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) := fun _ => by ring
          simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_cos_two_pi, mul_zero]
    · simp only [hi_le, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · have hij : i ≠ j := fun h => by subst h; omega
        simp [hj0, hij]
      · simp only [hj0, ↓reduceIte]
        by_cases hj_le : j.val ≤ m ^ 2 - 1
        · have hij : i ≠ j := fun h => by subst h; omega
          simp only [hj_le, hij, ↓reduceIte]
          have hrew : ∀ θ, (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * Real.cos (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) *
              -((j.val : ℝ) * Real.sin ((j.val : ℝ) * θ)) =
              (-(((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * (j.val : ℝ))) *
                (Real.sin ((j.val : ℝ) * θ) * Real.cos (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) := fun _ => by ring
          simp_rw [hrew, intervalIntegral.integral_const_mul, integral_sin_mul_cos_two_pi, mul_zero]
        · simp only [hj_le, ↓reduceIte]
          have hi_sub : 1 ≤ i.val - (m ^ 2 - 1) := by omega
          have hj_sub : 1 ≤ j.val - (m ^ 2 - 1) := by omega
          have hrew : ∀ θ,
              (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * Real.cos (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) *
              (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * Real.cos (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) =
              (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * ((j.val - (m ^ 2 - 1) : ℕ) : ℝ)) *
                (Real.cos (((i.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ) * Real.cos (((j.val - (m ^ 2 - 1) : ℕ) : ℝ) * θ)) :=
            fun _ => by ring
          simp_rw [hrew, intervalIntegral.integral_const_mul]
          rw [integral_cos_mul_cos_two_pi hi_sub hj_sub]
          by_cases hij : i = j
          · subst hij; simp [sq]
          · have hne : i.val - (m ^ 2 - 1) ≠ j.val - (m ^ 2 - 1) := by omega
            simp [hij, hne]

private lemma trig_1d_index_neg {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 * m ^ 2 - 1) → ℝ) :
    let y : ℝ → ℝ := fun s => ∑ j, a j * trigBase m j (s / (m : ℝ))
    (∫ s in (0 : ℝ)..(2 * Real.pi * (m : ℝ)), (deriv y s ^ 2 - (m : ℝ) ^ 2 * y s ^ 2)) ≤ 0 ∧
    ((∃ j, a j ≠ 0) →
      (∫ s in (0 : ℝ)..(2 * Real.pi * (m : ℝ)), (deriv y s ^ 2 - (m : ℝ) ^ 2 * y s ^ 2)) < 0) := by
  intro y
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let z : ℝ → ℝ := fun θ => ∑ j, a j * trigBase m j θ
  have htb_sm : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (trigBase m j) := by
    intro j; unfold trigBase; split_ifs <;> fun_prop
  have hz_sm : ContDiff ℝ (⊤ : ℕ∞) z :=
    ContDiff.sum fun j _ => contDiff_const.mul (htb_sm j)
  have hdy : ∀ s, deriv y s = (m : ℝ)⁻¹ * deriv z (s / (m : ℝ)) := by
    intro s
    have hy_eq : y = z ∘ fun t => t / (m : ℝ) := rfl
    have hzd := ((hz_sm.differentiable (by simp)).differentiableAt (x := s / (m : ℝ))).hasDerivAt
    have hdiv : HasDerivAt (fun t : ℝ => t / (m : ℝ)) (m : ℝ)⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id' s).mul_const (m : ℝ)⁻¹
    rw [hy_eq, (hzd.comp s hdiv).deriv, mul_comm]
  have hdz : ∀ θ, deriv z θ = ∑ j, a j * deriv (trigBase m j) θ := by
    intro θ
    have hterm : ∀ j, HasDerivAt (fun t => a j * trigBase m j t) (a j * deriv (trigBase m j) θ) θ :=
      fun j => (((htb_sm j).differentiable (by simp)).differentiableAt (x := θ)).hasDerivAt.const_mul (a j)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
    exact hsum.deriv
  have hchg :
      ∫ s in (0 : ℝ)..(2 * Real.pi * (m : ℝ)), (deriv y s ^ 2 - (m : ℝ) ^ 2 * y s ^ 2) =
      (m : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((m : ℝ)⁻¹ ^ 2 * deriv z θ ^ 2 - (m : ℝ) ^ 2 * z θ ^ 2) := by
    have hcongr : ∀ s, deriv y s ^ 2 - (m : ℝ) ^ 2 * y s ^ 2 =
        (fun θ => (m : ℝ)⁻¹ ^ 2 * deriv z θ ^ 2 - (m : ℝ) ^ 2 * z θ ^ 2) (s / (m : ℝ)) := by
      intro s; rw [hdy s, mul_pow]
    simp_rw [hcongr]
    have hsub := intervalIntegral.integral_comp_div
      (f := fun θ => (m : ℝ)⁻¹ ^ 2 * deriv z θ ^ 2 - (m : ℝ) ^ 2 * z θ ^ 2)
      (a := (0 : ℝ)) (b := 2 * Real.pi * (m : ℝ)) (c := (m : ℝ)) hm_pos.ne'
    rw [zero_div, mul_div_cancel_right₀ _ hm_pos.ne', smul_eq_mul] at hsub
    exact hsub
  -- Expand ∫ z^2 and ∫ (z')^2 via orthogonality
  have htb_cont : ∀ j, Continuous (trigBase m j) := fun j => (htb_sm j).continuous
  have hint_z2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), z θ ^ 2 =
      ∑ j : Fin (2 * m ^ 2 - 1), a j ^ 2 * (if j.val = 0 then 2 * Real.pi else Real.pi) := by
    have hexp : ∀ θ, z θ ^ 2 =
        ∑ i, ∑ j, (a i * a j) * (trigBase m i θ * trigBase m j θ) := by
      intro θ; dsimp only [z]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
      (continuous_finsetSum _ fun j _ => by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable
      (by fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, trigBase_orthog hm]
    simp [sq]
  have hdtb_cont : ∀ j, Continuous (deriv (trigBase m j)) :=
    fun j => (contDiff_deriv_real (htb_sm j)).continuous
  have hint_dz2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv z θ ^ 2 =
      ∑ j : Fin (2 * m ^ 2 - 1), a j ^ 2 * ((trigFreq m j : ℝ) ^ 2 *
        (if j.val = 0 then 2 * Real.pi else Real.pi)) := by
    have hexp : ∀ θ, deriv z θ ^ 2 =
        ∑ i, ∑ j, (a i * a j) * (deriv (trigBase m i) θ * deriv (trigBase m j) θ) := by
      intro θ; rw [hdz θ, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
      (continuous_finsetSum _ fun j _ => by fun_prop) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable
      (by fun_prop) _ _)]
    simp_rw [intervalIntegral.integral_const_mul, trigBase_deriv_orthog hm]
    simp [sq]
  have hdz_cont : Continuous (deriv z) :=
    (contDiff_deriv_real hz_sm).continuous
  have hz_cont : Continuous z := hz_sm.continuous
  have hval : ∫ s in (0 : ℝ)..(2 * Real.pi * (m : ℝ)), (deriv y s ^ 2 - (m : ℝ) ^ 2 * y s ^ 2) =
      (m : ℝ) * ∑ j : Fin (2 * m ^ 2 - 1),
        a j ^ 2 * ((if j.val = 0 then 2 * Real.pi else Real.pi) *
          ((m : ℝ)⁻¹ ^ 2 * (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 2)) := by
    rw [hchg, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hint_dz2, hint_z2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  have hcoeff_neg : ∀ j : Fin (2 * m ^ 2 - 1),
      (if j.val = 0 then 2 * Real.pi else Real.pi) *
        ((m : ℝ)⁻¹ ^ 2 * (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 2) < 0 := by
    intro j
    have hpi : 0 < (if j.val = 0 then 2 * Real.pi else Real.pi) := by
      split_ifs <;> positivity
    have hlt : (trigFreq m j : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast trigFreq_lt hm j
    have hsq : (trigFreq m j : ℝ) ^ 2 < (m : ℝ) ^ 4 := by
      have h0 : (0 : ℝ) ≤ (trigFreq m j : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hdiff : (m : ℝ)⁻¹ ^ 2 * (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 2 < 0 := by
      have hm2_pos : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hm_pos
      have hmul : (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ ^ 2 * (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 2) =
          (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 4 := by field_simp [hm_pos.ne']
      nlinarith
    exact mul_neg_of_pos_of_neg hpi hdiff
  rw [hval]
  constructor
  · exact mul_nonpos_of_nonneg_of_nonpos hm_pos.le
      (Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hcoeff_neg j).le)
  · rintro ⟨j₀, hj₀⟩
    have hstrict : a j₀ ^ 2 * ((if j₀.val = 0 then 2 * Real.pi else Real.pi) *
        ((m : ℝ)⁻¹ ^ 2 * (trigFreq m j₀ : ℝ) ^ 2 - (m : ℝ) ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hj₀) (hcoeff_neg j₀)
    have hsum_neg : (∑ j : Fin (2 * m ^ 2 - 1),
        a j ^ 2 * ((if j.val = 0 then 2 * Real.pi else Real.pi) *
          ((m : ℝ)⁻¹ ^ 2 * (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 2))) < 0 := by
      have hle := Finset.sum_le_sum (s := Finset.univ.erase j₀)
        (f := fun j => a j ^ 2 * ((if j.val = 0 then 2 * Real.pi else Real.pi) *
          ((m : ℝ)⁻¹ ^ 2 * (trigFreq m j : ℝ) ^ 2 - (m : ℝ) ^ 2)))
        (g := fun _ => (0 : ℝ))
        (fun j _ => mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hcoeff_neg j).le)
      simp only [Finset.sum_const_zero] at hle
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      linarith
    exact mul_neg_of_pos_of_neg hm_pos hsum_neg

private lemma part1_berger_S3 :
    ∃ (g : ℝ → MetricS3)
      (nabla : ℝ → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) → ((Fin 4 → ℝ) → (Fin 4 → ℝ)) →
        (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      (∀ ε : ℝ, 0 < ε →
        IsLeviCivitaS3 (g ε) (nabla ε) ∧
        (∀ p ∈ S3, (g ε).val p (ε⁻¹ • hopfField p) (ε⁻¹ • hopfField p) = 1) ∧
        (∀ p ∈ S3, nabla ε (fun q => ε⁻¹ • hopfField q) (fun q => ε⁻¹ • hopfField q) p = 0)) ∧
      (∀ s0 : ℝ, 0 < s0 → s0 ≤ Real.pi →
        ∀ J : ℝ → Fin 4 → ℝ,
          IsNormalJacobiS3 (g (1 / 2)) (nabla (1 / 2)) (fun q => (1 / 2 : ℝ)⁻¹ • hopfField q)
            (fun s => hopfOrbit0 (s / (1 / 2))) J →
          J 0 = 0 → J s0 = 0 → ∀ s ∈ Set.Icc (0 : ℝ) s0, J s = 0) ∧
      ((∃ J : ℝ → Fin 4 → ℝ,
          IsNormalJacobiS3 (g 1) (nabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
            (fun s => hopfOrbit0 (s / 1)) J ∧
          J 0 = 0 ∧ J Real.pi = 0 ∧ J (Real.pi / 2) ≠ 0) ∧
       (∃ P1 P2 : ℝ → Fin 4 → ℝ,
          (∀ c1 c2 : ℝ, (c1 ≠ 0 ∨ c2 ≠ 0) →
            let W : ℝ → Fin 4 → ℝ := fun s => c1 • P1 s + c2 • P2 s
            ContDiff ℝ (⊤ : ℕ∞) W ∧
            (∀ s, W (s + 2 * Real.pi) = W s) ∧
            (∀ s, IsTangentS3 (hopfOrbit0 s) (W s)) ∧
            (∀ s, (g 1).val (hopfOrbit0 s) (W s) (hopfField (hopfOrbit0 s)) = 0) ∧
            indexFormS3 (g 1) (nabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
              (fun s => hopfOrbit0 (s / 1)) W (2 * Real.pi) < 0) ∧
          (∀ W : ℝ → Fin 4 → ℝ,
            ContDiff ℝ (⊤ : ℕ∞) W →
            (∀ s, W (s + 2 * Real.pi) = W s) →
            (∀ s, IsTangentS3 (hopfOrbit0 s) (W s)) →
            (∀ s, (g 1).val (hopfOrbit0 s) (W s) (hopfField (hopfOrbit0 s)) = 0) →
            (∫ s in (0 : ℝ)..(2 * Real.pi), (g 1).val (hopfOrbit0 s) (W s) (P1 s)) = 0 →
            (∫ s in (0 : ℝ)..(2 * Real.pi), (g 1).val (hopfOrbit0 s) (W s) (P2 s)) = 0 →
            0 ≤ indexFormS3 (g 1) (nabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
              (fun s => hopfOrbit0 (s / 1)) W (2 * Real.pi)))) ∧
      (∀ m : ℕ, 1 ≤ m →
        let L : ℝ := 2 * Real.pi * (m : ℝ)
        let γm : ℝ → Fin 4 → ℝ := fun s => hopfOrbit0 (s / (m : ℝ))
        let Tm : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ((m : ℝ)⁻¹) • hopfField q
        (∃ S : Finset ℝ, S.card = 2 * m ^ 2 - 1 ∧
          ∀ s0 ∈ S, 0 < s0 ∧ s0 < L ∧
            ∃ J : ℝ → Fin 4 → ℝ,
              IsNormalJacobiS3 (g m) (nabla m) Tm γm J ∧
              J 0 = 0 ∧ J s0 = 0 ∧ ∃ s1, J s1 ≠ 0) ∧
        (∃ B : Fin (2 * (2 * m ^ 2 - 1)) → ℝ → Fin 4 → ℝ,
          ∀ c : Fin (2 * (2 * m ^ 2 - 1)) → ℝ, (∃ i, c i ≠ 0) →
            let W : ℝ → Fin 4 → ℝ := fun s => ∑ i, c i • B i s
            ContDiff ℝ (⊤ : ℕ∞) W ∧
            (∀ s, W (s + L) = W s) ∧
            (∀ s, IsTangentS3 (γm s) (W s)) ∧
            (∀ s, (g m).val (γm s) (W s) (Tm (γm s)) = 0) ∧
            indexFormS3 (g m) (nabla m) Tm γm W L < 0)) := by
  refine ⟨bergerMetric, bergerNabla, ?_, ?_, ?_, ?_⟩
  · -- Basic Berger sphere properties
    intro ε hε
    refine ⟨bergerNabla_isLeviCivita ε, ?_, ?_⟩
    · intro p hp
      have hT_tan : IsTangentS3 p (ε⁻¹ • hopfField p) := by
        dsimp only [IsTangentS3]; rw [dot4_smul_right, (frame_orthog p).1, mul_zero]
      rw [bergerVal_eq_frame hp hT_tan hT_tan, bergerParam_of_pos hε]
      rw [dot4_smul_left, (frame_dot_self hp).2.1, mul_one,
        dot4_smul_left, (frame_orthog p).2.2.2.1, mul_zero,
        dot4_smul_left, (frame_orthog p).2.2.2.2.1, mul_zero]
      field_simp [hε.ne']; ring
    · intro p hp; exact (berger_frame_nabla hε hp).1
  · -- (1a) ε = 1/2: zero interior conjugate points on (0, π]
    intro s0 hs0_pos hs0_le J hJ hJ0 hJs0 s hs
    have hε : (0 : ℝ) < 1 / 2 := by norm_num
    let y1 : ℝ → ℝ := fun τ => dot4 (J τ) (parallelP1 (1 / 2) τ)
    let y2 : ℝ → ℝ := fun τ => dot4 (J τ) (parallelP2 (1 / 2) τ)
    have hJ_exp : ∀ τ, J τ = y1 τ • parallelP1 (1 / 2) τ + y2 τ • parallelP2 (1 / 2) τ :=
      fun τ => normal_expand_parallel hε hJ.2.1 hJ.2.2.1 τ
    have hy1_sm : ContDiff ℝ (⊤ : ℕ∞) y1 := by
      unfold y1 dot4
      exact ContDiff.sum fun i _ =>
        ((contDiff_apply ℝ ℝ i).comp hJ.1).mul ((contDiff_apply ℝ ℝ i).comp (contDiff_parallelP1 (1 / 2)))
    have hy2_sm : ContDiff ℝ (⊤ : ℕ∞) y2 := by
      unfold y2 dot4
      exact ContDiff.sum fun i _ =>
        ((contDiff_apply ℝ ℝ i).comp hJ.1).mul ((contDiff_apply ℝ ℝ i).comp (contDiff_parallelP2 (1 / 2)))
    have hJ_eq : J = fun τ => y1 τ • parallelP1 (1 / 2) τ + y2 τ • parallelP2 (1 / 2) τ :=
      funext hJ_exp
    have hcc1 := covDeriv_and_curv_parallel hε hy1_sm hy2_sm
    have hdy1_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv y1) := contDiff_deriv_real hy1_sm
    have hdy2_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv y2) := contDiff_deriv_real hy2_sm
    have hcc2 := covDeriv_and_curv_parallel hε hdy1_sm hdy2_sm
    have hode : ∀ τ, deriv (deriv y1) τ = -((1 / 2 : ℝ) ^ 2 * y1 τ) ∧
        deriv (deriv y2) τ = -((1 / 2 : ℝ) ^ 2 * y2 τ) := by
      intro τ
      have hj := hJ.2.2.2 τ
      rw [hJ_eq] at hj
      have hcov1 : covDerivAlongS3 (bergerNabla (1 / 2)) (fun q => (1 / 2 : ℝ)⁻¹ • hopfField q)
          (fun t => hopfOrbit0 (t / (1 / 2)))
          (fun t => y1 t • parallelP1 (1 / 2) t + y2 t • parallelP2 (1 / 2) t) =
          fun t => deriv y1 t • parallelP1 (1 / 2) t + deriv y2 t • parallelP2 (1 / 2) t :=
        funext hcc1.1
      rw [hcov1, hcc2.1 τ, hcc1.2 τ] at hj
      have hpo := parallelP_orthonormal (1 / 2) τ
      have hdot0 : ∀ w : Fin 4 → ℝ, dot4 0 w = 0 := fun _ => by simp [dot4]
      have h1 := congrArg (fun v => dot4 v (parallelP1 (1 / 2) τ)) hj
      have h2 := congrArg (fun v => dot4 v (parallelP2 (1 / 2) τ)) hj
      simp only [dot4_add_left, dot4_smul_left, hpo.2.2.2.2.1, hpo.2.2.2.2.2.1, hpo.2.2.2.2.2.2,
        dot4_comm (parallelP2 _ _) (parallelP1 _ _), hdot0] at h1 h2
      constructor <;> linarith
    -- Positive comparison solution j(τ) = cos(τ/2 - π/4) on [0, s0] ⊆ [0, π]
    let j : ℝ → ℝ := fun τ => Real.cos (τ / 2 - Real.pi / 4)
    let j' : ℝ → ℝ := fun τ => -(1 / 2 : ℝ) * Real.sin (τ / 2 - Real.pi / 4)
    have hj_pos : ∀ τ ∈ Set.Icc (0 : ℝ) s0, 0 < j τ := by
      intro τ hτ
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [hτ.1, hτ.2, Real.pi_pos]
    have hj_d : ∀ τ ∈ Set.Icc (0 : ℝ) s0, HasDerivAt j (j' τ) τ := by
      intro τ _
      have h1 : HasDerivAt (fun t : ℝ => t / 2 - Real.pi / 4) (1 / 2) τ := by
        simpa using ((hasDerivAt_id τ).div_const 2).sub_const (Real.pi / 4)
      have h2 := (Real.hasDerivAt_cos (τ / 2 - Real.pi / 4)).comp τ h1
      have heq : -(Real.sin (τ / 2 - Real.pi / 4)) * (1 / 2 : ℝ) = j' τ := by
        dsimp only [j']; ring
      rwa [heq] at h2
    have hj'_d : ∀ τ ∈ Set.Icc (0 : ℝ) s0, HasDerivAt j' (-((1 / 2 : ℝ) ^ 2 * j τ)) τ := by
      intro τ _
      have h1 : HasDerivAt (fun t : ℝ => t / 2 - Real.pi / 4) (1 / 2) τ := by
        simpa using ((hasDerivAt_id τ).div_const 2).sub_const (Real.pi / 4)
      have h2 := ((Real.hasDerivAt_sin (τ / 2 - Real.pi / 4)).comp τ h1).const_mul (-(1 / 2 : ℝ))
      have heq : -(1 / 2 : ℝ) * (Real.cos (τ / 2 - Real.pi / 4) * (1 / 2 : ℝ)) = -((1 / 2 : ℝ) ^ 2 * j τ) := by
        dsimp only [j]; ring
      rwa [heq] at h2
    have hy1_0 : y1 0 = 0 := by simp [y1, hJ0, dot4]
    have hy1_s0 : y1 s0 = 0 := by simp [y1, hJs0, dot4]
    have hy2_0 : y2 0 = 0 := by simp [y2, hJ0, dot4]
    have hy2_s0 : y2 s0 = 0 := by simp [y2, hJs0, dot4]
    have hy1_zero := wronskian_zero_of_positive_sol hs0_pos (K := fun _ => (1 / 2 : ℝ) ^ 2)
      hj_pos
      (fun τ _ => ((hy1_sm.differentiable (by simp)).differentiableAt (x := τ)).hasDerivAt)
      (fun τ _ => by
        rw [← (hode τ).1]
        exact ((hdy1_sm.differentiable (by simp)).differentiableAt (x := τ)).hasDerivAt)
      hj_d hj'_d hy1_0 hy1_s0 s hs
    have hy2_zero := wronskian_zero_of_positive_sol hs0_pos (K := fun _ => (1 / 2 : ℝ) ^ 2)
      hj_pos
      (fun τ _ => ((hy2_sm.differentiable (by simp)).differentiableAt (x := τ)).hasDerivAt)
      (fun τ _ => by
        rw [← (hode τ).2]
        exact ((hdy2_sm.differentiable (by simp)).differentiableAt (x := τ)).hasDerivAt)
      hj_d hj'_d hy2_0 hy2_s0 s hs
    rw [hJ_exp s, hy1_zero, hy2_zero]; simp
  · -- (1b) ε = 1: conjugate point at π + exact closed-geodesic Morse index 2
    have hε : (0 : ℝ) < 1 := zero_lt_one
    constructor
    · -- Conjugate point at s = π via J(s) = sin s • P1 1 s
      refine ⟨fun s => Real.sin s • parallelP1 1 s, ?_, ?_, ?_, ?_⟩
      · refine ⟨Real.contDiff_sin.smul (contDiff_parallelP1 1), ?_, ?_, ?_⟩
        · intro s
          have hpo := parallelP_orthonormal 1 s
          dsimp only [IsTangentS3]
          rw [dot4_smul_right, hpo.1, mul_zero]
        · intro s
          have hpo := parallelP_orthonormal 1 s
          dsimp only [bergerMetric]
          rw [dot4_smul_left, dot4_smul_right, dot4_smul_left, hpo.2.2.1]; simp
        · intro s
          have hW_eq : (fun t => Real.sin t • parallelP1 1 t) =
              fun t => Real.sin t • parallelP1 1 t + (0 : ℝ) • parallelP2 1 t := by ext t; simp
          have hcc1 := covDeriv_and_curv_parallel hε Real.contDiff_sin (contDiff_const (c := (0 : ℝ)))
          have hdsin : deriv Real.sin = Real.cos := funext fun t => (Real.hasDerivAt_sin t).deriv
          have hdcos : deriv Real.cos = fun t => -Real.sin t := funext fun t => (Real.hasDerivAt_cos t).deriv
          have hcc2 := covDeriv_and_curv_parallel hε Real.contDiff_cos (contDiff_const (c := (0 : ℝ)))
          rw [hW_eq]
          have hcov1 : covDerivAlongS3 (bergerNabla 1) (fun q => (1 : ℝ)⁻¹ • hopfField q)
              (fun t => hopfOrbit0 (t / 1))
              (fun t => Real.sin t • parallelP1 1 t + (0 : ℝ) • parallelP2 1 t) =
              fun t => Real.cos t • parallelP1 1 t + (0 : ℝ) • parallelP2 1 t := by
            ext t; rw [hcc1.1 t, hdsin, deriv_const]
          rw [hcov1, hcc2.1 s, hcc1.2 s, hdcos, deriv_const]
          ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
      · simp
      · simp [Real.sin_pi]
      · intro h0
        have hpo := parallelP_orthonormal 1 (Real.pi / 2)
        have hd := congrArg (fun v => dot4 v (parallelP1 1 (Real.pi / 2))) h0
        rw [dot4_smul_left, hpo.2.2.2.2.1, Real.sin_pi_div_two] at hd
        simp [dot4] at hd
    · -- Exact closed-geodesic Morse index 2 with P1 1, P2 1
      refine ⟨parallelP1 1, parallelP2 1, ?_, ?_⟩
      · intro c1 c2 hne
        dsimp only
        have hper1 := parallelP_periodic_nat (m := 1) le_rfl
        have hpo := parallelP_orthonormal 1
        refine ⟨((contDiff_parallelP1 1).const_smul c1).add
          ((contDiff_parallelP2 1).const_smul c2), ?_, ?_, ?_, ?_⟩
        · intro s
          have hp := hper1 s
          simp only [Nat.cast_one, mul_one] at hp
          rw [hp.1, hp.2]
        · intro s
          have h := hpo s
          simp only [div_one] at h
          dsimp only [IsTangentS3]
          rw [dot4_add_right, dot4_smul_right, dot4_smul_right, h.1, h.2.1]; ring
        · intro s
          have h := hpo s
          simp only [div_one] at h
          dsimp only [bergerMetric]
          rw [dot4_add_left, dot4_smul_left, dot4_smul_left, h.2.2.1, h.2.2.2.1]; simp
        · rw [indexForm_parallel hε (2 * Real.pi) contDiff_const contDiff_const]
          simp only [deriv_const, zero_pow (by norm_num : 2 ≠ 0), zero_sub, one_pow, one_mul,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          have hsq : 0 < c1 ^ 2 + c2 ^ 2 := by
            rcases hne with h1 | h2
            · linarith [sq_pos_of_ne_zero h1, sq_nonneg c2]
            · linarith [sq_nonneg c1, sq_pos_of_ne_zero h2]
          nlinarith [Real.pi_pos]
      · intro W hW_sm hW_per hW_tan hW_norm hmean1 hmean2
        have hW_tan' : ∀ s, IsTangentS3 (hopfOrbit0 (s / 1)) (W s) := fun s => by
          simpa [div_one] using hW_tan s
        have hW_norm' : ∀ s, (bergerMetric 1).val (hopfOrbit0 (s / 1)) (W s)
            ((1 : ℝ)⁻¹ • hopfField (hopfOrbit0 (s / 1))) = 0 := fun s => by
          simpa [div_one, inv_one, one_smul] using hW_norm s
        let y1 : ℝ → ℝ := fun s => dot4 (W s) (parallelP1 1 s)
        let y2 : ℝ → ℝ := fun s => dot4 (W s) (parallelP2 1 s)
        have hW_exp : W = fun s => y1 s • parallelP1 1 s + y2 s • parallelP2 1 s :=
          funext fun s => normal_expand_parallel hε hW_tan' hW_norm' s
        have hy1_sm : ContDiff ℝ (⊤ : ℕ∞) y1 := by
          unfold y1 dot4
          exact ContDiff.sum fun i _ =>
            ((contDiff_apply ℝ ℝ i).comp hW_sm).mul ((contDiff_apply ℝ ℝ i).comp (contDiff_parallelP1 1))
        have hy2_sm : ContDiff ℝ (⊤ : ℕ∞) y2 := by
          unfold y2 dot4
          exact ContDiff.sum fun i _ =>
            ((contDiff_apply ℝ ℝ i).comp hW_sm).mul ((contDiff_apply ℝ ℝ i).comp (contDiff_parallelP2 1))
        have hy1_per : ∀ s, y1 (s + 2 * Real.pi) = y1 s := fun s => by
          have hp := parallelP_periodic_nat (m := 1) le_rfl s
          simp only [Nat.cast_one, mul_one] at hp
          dsimp only [y1]; rw [hW_per s, hp.1]
        have hy2_per : ∀ s, y2 (s + 2 * Real.pi) = y2 s := fun s => by
          have hp := parallelP_periodic_nat (m := 1) le_rfl s
          simp only [Nat.cast_one, mul_one] at hp
          dsimp only [y2]; rw [hW_per s, hp.2]
        have hg_dot : ∀ s (P : Fin 4 → ℝ), dot4 P (hopfField (hopfOrbit0 s)) = 0 →
            (bergerMetric 1).val (hopfOrbit0 s) (W s) P = dot4 (W s) P := by
          intro s P hP
          dsimp only [bergerMetric]; rw [hP, mul_zero, add_zero]
        have hy1_mean : ∫ s in (0 : ℝ)..(2 * Real.pi), y1 s = 0 := by
          calc ∫ s in (0 : ℝ)..(2 * Real.pi), y1 s
              = ∫ s in (0 : ℝ)..(2 * Real.pi), (bergerMetric 1).val (hopfOrbit0 s) (W s) (parallelP1 1 s) := by
                refine intervalIntegral.integral_congr fun s _ => ?_
                have hpo := parallelP_orthonormal 1 s
                simp only [div_one] at hpo
                exact (hg_dot s (parallelP1 1 s) hpo.2.2.1).symm
            _ = 0 := hmean1
        have hy2_mean : ∫ s in (0 : ℝ)..(2 * Real.pi), y2 s = 0 := by
          calc ∫ s in (0 : ℝ)..(2 * Real.pi), y2 s
              = ∫ s in (0 : ℝ)..(2 * Real.pi), (bergerMetric 1).val (hopfOrbit0 s) (W s) (parallelP2 1 s) := by
                refine intervalIntegral.integral_congr fun s _ => ?_
                have hpo := parallelP_orthonormal 1 s
                simp only [div_one] at hpo
                exact (hg_dot s (parallelP2 1 s) hpo.2.2.2.1).symm
            _ = 0 := hmean2
        have hw1 := wirtinger_2pi hy1_sm hy1_per hy1_mean
        have hw2 := wirtinger_2pi hy2_sm hy2_per hy2_mean
        rw [hW_exp, indexForm_parallel hε (2 * Real.pi) hy1_sm hy2_sm]
        simp only [one_pow, one_mul]
        have hdy1_cont : Continuous (deriv y1) := (contDiff_deriv_real hy1_sm).continuous
        have hdy2_cont : Continuous (deriv y2) := (contDiff_deriv_real hy2_sm).continuous
        have hy1_cont : Continuous y1 := hy1_sm.continuous
        have hy2_cont : Continuous y2 := hy2_sm.continuous
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_sub
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_sub
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
        linarith
  · -- (1c) General m ≥ 1: 2m² - 1 conjugate points + 2(2m² - 1)-dim negative subspace
    intro m hm
    dsimp only
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    constructor
    · -- 2m² - 1 conjugate points s_k = k * π / m for 1 ≤ k < 2m²
      let f : ℕ → ℝ := fun k => (k : ℝ) * Real.pi / (m : ℝ)
      have hf_inj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        have h1 : (a : ℝ) * Real.pi = (b : ℝ) * Real.pi := by
          have := congrArg (fun x => x * (m : ℝ)) hab
          simpa [div_mul_cancel₀ _ hm_pos.ne'] using this
        have h2 : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ Real.pi_pos.ne' h1
        exact_mod_cast h2
      refine ⟨(Finset.Ico 1 (2 * m ^ 2)).image f, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hf_inj, Nat.card_Ico]
      · intro s0 hs0
        rw [Finset.mem_image] at hs0
        obtain ⟨k, hk, rfl⟩ := hs0
        rw [Finset.mem_Ico] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        refine ⟨by dsimp only [f]; positivity, ?_, ?_⟩
        · dsimp only [f]
          rw [div_lt_iff₀ hm_pos]
          have hlt : (k : ℝ) < 2 * (m : ℝ) ^ 2 := by exact_mod_cast hk.2
          nlinarith [Real.pi_pos]
        · -- Witness J(s) = sin(m * s) • P1 m s
          let ys : ℝ → ℝ := fun s => Real.sin ((m : ℝ) * s)
          have hys_sm : ContDiff ℝ (⊤ : ℕ∞) ys := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
          refine ⟨fun s => ys s • parallelP1 m s, ?_, ?_, ?_, ?_⟩
          · refine ⟨hys_sm.smul (contDiff_parallelP1 m), ?_, ?_, ?_⟩
            · intro s
              have hpo := parallelP_orthonormal (m : ℝ) s
              dsimp only [IsTangentS3]; rw [dot4_smul_right, hpo.1, mul_zero]
            · intro s
              have hpo := parallelP_orthonormal (m : ℝ) s
              dsimp only [bergerMetric]
              rw [dot4_smul_left, dot4_smul_right, dot4_smul_left, hpo.2.2.1]; simp
            · intro s
              have hW_eq : (fun t => ys t • parallelP1 m t) =
                  fun t => ys t • parallelP1 m t + (0 : ℝ) • parallelP2 m t := by ext t; simp
              have hcc1 := covDeriv_and_curv_parallel hm_pos hys_sm (contDiff_const (c := (0 : ℝ)))
              have hd1 : deriv ys = fun t => (m : ℝ) * Real.cos ((m : ℝ) * t) := by
                ext t
                have hlin : HasDerivAt (fun τ : ℝ => (m : ℝ) * τ) (m : ℝ) t := by
                  simpa using (hasDerivAt_id' t).const_mul (m : ℝ)
                rw [show ys = fun τ => Real.sin ((m : ℝ) * τ) from rfl, hlin.sin.deriv]; ring
              have hd2 : deriv (fun t => (m : ℝ) * Real.cos ((m : ℝ) * t)) =
                  fun t => -((m : ℝ) ^ 2 * ys t) := by
                ext t
                have hlin : HasDerivAt (fun τ : ℝ => (m : ℝ) * τ) (m : ℝ) t := by
                  simpa using (hasDerivAt_id' t).const_mul (m : ℝ)
                rw [(hlin.cos.const_mul (m : ℝ)).deriv]; dsimp only [ys]; ring
              have hcos_sm : ContDiff ℝ (⊤ : ℕ∞) (fun t => (m : ℝ) * Real.cos ((m : ℝ) * t)) :=
                contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
              have hcc2 := covDeriv_and_curv_parallel hm_pos hcos_sm (contDiff_const (c := (0 : ℝ)))
              rw [hW_eq]
              have hcov1 : covDerivAlongS3 (bergerNabla m) (fun q => (m : ℝ)⁻¹ • hopfField q)
                  (fun t => hopfOrbit0 (t / (m : ℝ)))
                  (fun t => ys t • parallelP1 m t + (0 : ℝ) • parallelP2 m t) =
                  fun t => ((m : ℝ) * Real.cos ((m : ℝ) * t)) • parallelP1 m t + (0 : ℝ) • parallelP2 m t := by
                ext t; rw [hcc1.1 t, hd1, deriv_const]
              rw [hcov1, hcc2.1 s, hcc1.2 s, hd2, deriv_const]
              ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
          · simp [ys]
          · have harg : (m : ℝ) * f k = (k : ℝ) * Real.pi := by
              dsimp only [f]; field_simp [hm_pos.ne']
            simp [ys, harg, Real.sin_nat_mul_pi]
          · refine ⟨Real.pi / (2 * (m : ℝ)), fun h0 => ?_⟩
            have hpo := parallelP_orthonormal (m : ℝ) (Real.pi / (2 * (m : ℝ)))
            have hd := congrArg (fun v => dot4 v (parallelP1 m (Real.pi / (2 * (m : ℝ))))) h0
            have harg : (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 := by
              field_simp [hm_pos.ne']
            rw [dot4_smul_left, hpo.2.2.2.2.1, show ys (Real.pi / (2 * (m : ℝ))) = 1 by
              simp [ys, harg, Real.sin_pi_div_two]] at hd
            simp [dot4] at hd
    · -- 2(2m² - 1)-dim subspace of 2πm-periodic normal variations with negative index form
      set M := 2 * m ^ 2 - 1
      let B : Fin (2 * M) → ℝ → Fin 4 → ℝ := fun i s =>
        if h : i.val < M then
          trigBase m ⟨i.val, h⟩ (s / (m : ℝ)) • parallelP1 m s
        else
          trigBase m ⟨i.val - M, by omega⟩ (s / (m : ℝ)) • parallelP2 m s
      refine ⟨B, ?_⟩
      intro c ⟨i₀, hi₀⟩
      let a1 : Fin M → ℝ := fun j => c ⟨j.val, by omega⟩
      let a2 : Fin M → ℝ := fun j => c ⟨M + j.val, by omega⟩
      let y1 : ℝ → ℝ := fun s => ∑ j : Fin M, a1 j * trigBase m j (s / (m : ℝ))
      let y2 : ℝ → ℝ := fun s => ∑ j : Fin M, a2 j * trigBase m j (s / (m : ℝ))
      have hW_eq : (fun s => ∑ i : Fin (2 * M), c i • B i s) =
          fun s => y1 s • parallelP1 m s + y2 s • parallelP2 m s := by
        ext s
        have hsplit : (∑ i : Fin (2 * M), c i • B i s) =
            (∑ j : Fin M, a1 j • (trigBase m j (s / (m : ℝ)) • parallelP1 m s)) +
            (∑ j : Fin M, a2 j • (trigBase m j (s / (m : ℝ)) • parallelP2 m s)) := by
          have hsum_add := Fin.sum_univ_add (a := M) (b := M) (f := fun i : Fin (M + M) =>
            c ⟨i.val, by omega⟩ • B ⟨i.val, by omega⟩ s)
          have hlhs : (∑ i : Fin (2 * M), c i • B i s) =
              ∑ i : Fin (M + M), c ⟨i.val, by omega⟩ • B ⟨i.val, by omega⟩ s := by
            refine Fintype.sum_equiv (finCongr (by omega : 2 * M = M + M)) _ _ (fun i => rfl)
          rw [hlhs, hsum_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp [B, a1, Fin.castAdd, j.isLt]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hnot : ¬ (M + j.val < M) := by omega
            simp [B, a2, Fin.natAdd, hnot]
        rw [hsplit]
        have h1 : (∑ j : Fin M, a1 j • (trigBase m j (s / (m : ℝ)) • parallelP1 m s)) =
            y1 s • parallelP1 m s := by
          simp_rw [smul_smul]; rw [← Finset.sum_smul]
        have h2 : (∑ j : Fin M, a2 j • (trigBase m j (s / (m : ℝ)) • parallelP2 m s)) =
            y2 s • parallelP2 m s := by
          simp_rw [smul_smul]; rw [← Finset.sum_smul]
        rw [h1, h2]
      have htb_sm : ∀ j : Fin M, ContDiff ℝ (⊤ : ℕ∞) (fun s => trigBase m j (s / (m : ℝ))) := by
        intro j; unfold trigBase; split_ifs <;> fun_prop
      have hy1_sm : ContDiff ℝ (⊤ : ℕ∞) y1 :=
        ContDiff.sum fun j _ => contDiff_const.mul (htb_sm j)
      have hy2_sm : ContDiff ℝ (⊤ : ℕ∞) y2 :=
        ContDiff.sum fun j _ => contDiff_const.mul (htb_sm j)
      have htb_per : ∀ (j : Fin M) (s : ℝ),
          trigBase m j ((s + 2 * Real.pi * (m : ℝ)) / (m : ℝ)) = trigBase m j (s / (m : ℝ)) := by
        intro j s
        have harg : (s + 2 * Real.pi * (m : ℝ)) / (m : ℝ) = s / (m : ℝ) + 2 * Real.pi := by
          field_simp [hm_pos.ne']
        rw [harg]; unfold trigBase; split_ifs
        · rfl
        · rw [mul_add, Real.cos_add_nat_mul_two_pi]
        · rw [mul_add, Real.sin_add_nat_mul_two_pi]
      have hW_pt : ∀ s, ∑ i : Fin (2 * M), c i • B i s =
          y1 s • parallelP1 m s + y2 s • parallelP2 m s := fun s => congrFun hW_eq s
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hW_eq]
        exact (hy1_sm.smul (contDiff_parallelP1 m)).add (hy2_sm.smul (contDiff_parallelP2 m))
      · intro s
        rw [hW_pt, hW_pt]
        have hp := parallelP_periodic_nat hm s
        have h1 : y1 (s + 2 * Real.pi * (m : ℝ)) = y1 s := by
          dsimp only [y1]; exact Finset.sum_congr rfl fun j _ => by rw [htb_per j s]
        have h2 : y2 (s + 2 * Real.pi * (m : ℝ)) = y2 s := by
          dsimp only [y2]; exact Finset.sum_congr rfl fun j _ => by rw [htb_per j s]
        rw [h1, h2, hp.1, hp.2]
      · intro s
        rw [hW_pt]
        have hpo := parallelP_orthonormal (m : ℝ) s
        dsimp only [IsTangentS3]
        rw [dot4_add_right, dot4_smul_right, dot4_smul_right, hpo.1, hpo.2.1]; ring
      · intro s
        rw [hW_pt]
        have hpo := parallelP_orthonormal (m : ℝ) s
        dsimp only [bergerMetric]
        simp only [dot4_add_left, dot4_smul_left, dot4_smul_right, hpo.2.2.1, hpo.2.2.2.1]
        ring
      · rw [hW_eq, indexForm_parallel hm_pos (2 * Real.pi * (m : ℝ)) hy1_sm hy2_sm]
        have hdy1_cont : Continuous (deriv y1) := (contDiff_deriv_real hy1_sm).continuous
        have hdy2_cont : Continuous (deriv y2) := (contDiff_deriv_real hy2_sm).continuous
        have hy1_cont : Continuous y1 := hy1_sm.continuous
        have hy2_cont : Continuous y2 := hy2_sm.continuous
        rw [intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        have ht1 := trig_1d_index_neg hm a1
        have ht2 := trig_1d_index_neg hm a2
        by_cases hlt : i₀.val < M
        · have ha1 : ∃ j, a1 j ≠ 0 := ⟨⟨i₀.val, hlt⟩, by simpa [a1] using hi₀⟩
          linarith [ht1.2 ha1, ht2.1]
        · have ha2 : ∃ j, a2 j ≠ 0 :=
            ⟨⟨i₀.val - M, by omega⟩, by
              have heq : (⟨M + (i₀.val - M), by omega⟩ : Fin (2 * M)) = i₀ :=
                Fin.ext (by dsimp; omega)
              simpa [a2, heq] using hi₀⟩
          linarith [ht1.1, ht2.2 ha2]

end BergerS3

/-! ### Section 3: Universal 2D Cartan–Riccati obstruction (Part 2) -/

section Part2_Universal2D

private lemma contDiffOn_fderiv_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := by
  intro p hp
  exact ((hf.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffWithinAt

private lemma contDiffOn_partialX {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialX f) U :=
  (contDiffOn_fderiv_open hU hf).clm_apply contDiffOn_const

private lemma contDiffOn_partialY {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialY f) U :=
  (contDiffOn_fderiv_open hU hf).clm_apply contDiffOn_const

private lemma contDiffOn_partialCoord {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (k : Fin 2) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (partialCoord k f) U := by
  fin_cases k
  · exact contDiffOn_partialX hU hf
  · exact contDiffOn_partialY hU hf

private lemma contDiffOn_fst_comp {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).1) U :=
  contDiffOn_fst.comp hA (Set.mapsTo_univ _ _)

private lemma contDiffOn_snd_comp {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).2) U :=
  contDiffOn_snd.comp hA (Set.mapsTo_univ _ _)

private lemma contDiffOn_vecDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {A : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (vecDeriv A f) U :=
  ((contDiffOn_fst_comp hA).mul (contDiffOn_partialX hU hf)).add
    ((contDiffOn_snd_comp hA).mul (contDiffOn_partialY hU hf))

private lemma diffAt_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {p : E} (hp : p ∈ U) :
    DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)

private lemma vecDeriv_eq_fderiv (f : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    vecDeriv A f p = fderiv ℝ f p (A p) := by
  have hsplit : A p = (A p).1 • ((1 : ℝ), (0 : ℝ)) + (A p).2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

private lemma partialX_partialY_comm {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    partialX (partialY f) p = partialY (partialX f) p := by
  have hf_at : ContDiffAt ℝ (⊤ : ℕ∞) f p := hf.contDiffAt (hU.mem_nhds hp)
  have hf2 : ContDiffAt ℝ (2 : ℕ∞) f p := hf_at.of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym := hf2.isSymmSndFDerivAt (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    diffAt_of_contDiffOn hU (contDiffOn_fderiv_open hU hf) hp
  have heval : ∀ u v : ℝ × ℝ,
      fderiv ℝ (fun q => fderiv ℝ f q v) p u = fderiv ℝ (fderiv ℝ f) p u v := by
    intro u v
    let ev : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hc : HasFDerivAt (ev ∘ fderiv ℝ f) (ev.comp (fderiv ℝ (fderiv ℝ f) p)) p :=
      ev.hasFDerivAt.comp p hfd_diff.hasFDerivAt
    have hfd := hc.fderiv
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L u) hfd
  change fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
    fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1)
  rw [heval (1, 0) (0, 1), heval (0, 1) (1, 0)]
  exact hsym.eq (1, 0) (0, 1)

private lemma vecDeriv_const {A : ℝ × ℝ → ℝ × ℝ} (c : ℝ) (p : ℝ × ℝ) :
    vecDeriv A (fun _ => c) p = 0 := by
  simp [vecDeriv, partialX, partialY, fderiv_fun_const]

private lemma vecDeriv_add {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContDiffOn ℝ (⊤ : ℕ∞) f1 U) (hf2 : ContDiffOn ℝ (⊤ : ℕ∞) f2 U)
    (A : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ U) :
    vecDeriv A (fun q => f1 q + f2 q) p = vecDeriv A f1 p + vecDeriv A f2 p := by
  rw [vecDeriv_eq_fderiv, vecDeriv_eq_fderiv, vecDeriv_eq_fderiv,
    fderiv_fun_add (diffAt_of_contDiffOn hU hf1 hp) (diffAt_of_contDiffOn hU hf2 hp), add_apply]

private lemma vecDeriv_sub {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContDiffOn ℝ (⊤ : ℕ∞) f1 U) (hf2 : ContDiffOn ℝ (⊤ : ℕ∞) f2 U)
    (A : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ U) :
    vecDeriv A (fun q => f1 q - f2 q) p = vecDeriv A f1 p - vecDeriv A f2 p := by
  rw [vecDeriv_eq_fderiv, vecDeriv_eq_fderiv, vecDeriv_eq_fderiv,
    fderiv_fun_sub (diffAt_of_contDiffOn hU hf1 hp) (diffAt_of_contDiffOn hU hf2 hp), sub_apply]

private lemma vecDeriv_mul {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f1 f2 : ℝ × ℝ → ℝ} (hf1 : ContDiffOn ℝ (⊤ : ℕ∞) f1 U) (hf2 : ContDiffOn ℝ (⊤ : ℕ∞) f2 U)
    (A : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ U) :
    vecDeriv A (fun q => f1 q * f2 q) p =
      vecDeriv A f1 p * f2 p + f1 p * vecDeriv A f2 p := by
  rw [vecDeriv_eq_fderiv, vecDeriv_eq_fderiv, vecDeriv_eq_fderiv,
    fderiv_fun_mul (diffAt_of_contDiffOn hU hf1 hp) (diffAt_of_contDiffOn hU hf2 hp)]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma vecDeriv_congr_open {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f1 f2 : ℝ × ℝ → ℝ} (heq : ∀ q ∈ U, f1 q = f2 q) (A : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ U) :
    vecDeriv A f1 p = vecDeriv A f2 p := by
  have hfg : f1 =ᶠ[nhds p] f2 := Filter.eventually_of_mem (hU.mem_nhds hp) heq
  have hfd : fderiv ℝ f1 p = fderiv ℝ f2 p := hfg.fderiv_eq
  simp only [vecDeriv, partialX, partialY, hfd]

private noncomputable def lieBracket2D (A B : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (vecDeriv A (fun q => (B q).1) p - vecDeriv B (fun q => (A q).1) p,
   vecDeriv A (fun q => (B q).2) p - vecDeriv B (fun q => (A q).2) p)

private lemma contDiffOn_lieBracket2D {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {A B : ℝ × ℝ → ℝ × ℝ} (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (lieBracket2D A B) U := by
  have hA1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).1) U := contDiffOn_fst.comp hA (Set.mapsTo_univ _ _)
  have hA2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).2) U := contDiffOn_snd.comp hA (Set.mapsTo_univ _ _)
  have hB1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).1) U := contDiffOn_fst.comp hB (Set.mapsTo_univ _ _)
  have hB2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).2) U := contDiffOn_snd.comp hB (Set.mapsTo_univ _ _)
  exact ((contDiffOn_vecDeriv hU hA hB1).sub (contDiffOn_vecDeriv hU hB hA1)).prodMk
    ((contDiffOn_vecDeriv hU hA hB2).sub (contDiffOn_vecDeriv hU hB hA2))

private lemma vecDeriv_comm_eq_lieBracket {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {A B : ℝ × ℝ → ℝ × ℝ} {f : ℝ × ℝ → ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {p : ℝ × ℝ} (hp : p ∈ U) :
    vecDeriv A (vecDeriv B f) p - vecDeriv B (vecDeriv A f) p =
      vecDeriv (lieBracket2D A B) f p := by
  have hA1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).1) U := contDiffOn_fst.comp hA (Set.mapsTo_univ _ _)
  have hA2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).2) U := contDiffOn_snd.comp hA (Set.mapsTo_univ _ _)
  have hB1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).1) U := contDiffOn_fst.comp hB (Set.mapsTo_univ _ _)
  have hB2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).2) U := contDiffOn_snd.comp hB (Set.mapsTo_univ _ _)
  have hfx := contDiffOn_partialX hU hf
  have hfy := contDiffOn_partialY hU hf
  have hAB : vecDeriv A (vecDeriv B f) p =
      vecDeriv A (fun q => (B q).1) p * partialX f p + (B p).1 * vecDeriv A (partialX f) p +
      (vecDeriv A (fun q => (B q).2) p * partialY f p + (B p).2 * vecDeriv A (partialY f) p) := by
    change vecDeriv A (fun q => (B q).1 * partialX f q + (B q).2 * partialY f q) p = _
    rw [vecDeriv_add hU (hB1.mul hfx) (hB2.mul hfy) A hp,
      vecDeriv_mul hU hB1 hfx A hp, vecDeriv_mul hU hB2 hfy A hp]
  have hBA : vecDeriv B (vecDeriv A f) p =
      vecDeriv B (fun q => (A q).1) p * partialX f p + (A p).1 * vecDeriv B (partialX f) p +
      (vecDeriv B (fun q => (A q).2) p * partialY f p + (A p).2 * vecDeriv B (partialY f) p) := by
    change vecDeriv B (fun q => (A q).1 * partialX f q + (A q).2 * partialY f q) p = _
    rw [vecDeriv_add hU (hA1.mul hfx) (hA2.mul hfy) B hp,
      vecDeriv_mul hU hA1 hfx B hp, vecDeriv_mul hU hA2 hfy B hp]
  rw [hAB, hBA]
  have hcomm := partialX_partialY_comm hU hf hp
  dsimp only [vecDeriv, lieBracket2D]
  rw [hcomm]
  ring

private lemma metricInner_pos {U : Set (ℝ × ℝ)} (g : Metric2D U)
    {p : ℝ × ℝ} (hp : p ∈ U) {u : ℝ × ℝ} (hu : u ≠ (0, 0)) :
    0 < metricInner g p u u := by
  have hg00 := g.pos00 p hp
  have hdet := g.posDet p hp
  have hid : g.g00 p * metricInner g p u u =
      (g.g00 p * u.1 + g.g01 p * u.2) ^ 2 +
        (g.g00 p * g.g11 p - g.g01 p ^ 2) * u.2 ^ 2 := by
    dsimp only [metricInner]; ring
  have hpos : 0 < g.g00 p * metricInner g p u u := by
    rw [hid]
    by_cases hu2 : u.2 = 0
    · have hu1 : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 hu2)
      rw [hu2]
      have hne : g.g00 p * u.1 ≠ 0 := mul_ne_zero hg00.ne' hu1
      nlinarith [sq_pos_of_ne_zero hne]
    · have h2 : 0 < (g.g00 p * g.g11 p - g.g01 p ^ 2) * u.2 ^ 2 :=
        mul_pos hdet (sq_pos_of_ne_zero hu2)
      nlinarith [sq_nonneg (g.g00 p * u.1 + g.g01 p * u.2)]
  nlinarith

private lemma metricInner_symm {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u v : ℝ × ℝ) :
    metricInner g p u v = metricInner g p v u := by
  dsimp only [metricInner]; ring

private lemma metricInner_add_left {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u₁ u₂ v : ℝ × ℝ) :
    metricInner g p (u₁ + u₂) v = metricInner g p u₁ v + metricInner g p u₂ v := by
  dsimp only [metricInner, Prod.fst_add, Prod.snd_add]; ring

private lemma metricInner_add_right {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u v₁ v₂ : ℝ × ℝ) :
    metricInner g p u (v₁ + v₂) = metricInner g p u v₁ + metricInner g p u v₂ := by
  rw [metricInner_symm, metricInner_add_left, metricInner_symm g p v₁, metricInner_symm g p v₂]

private lemma metricInner_sub_left {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u₁ u₂ v : ℝ × ℝ) :
    metricInner g p (u₁ - u₂) v = metricInner g p u₁ v - metricInner g p u₂ v := by
  dsimp only [metricInner, Prod.fst_sub, Prod.snd_sub]; ring

private lemma metricInner_sub_right {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u v₁ v₂ : ℝ × ℝ) :
    metricInner g p u (v₁ - v₂) = metricInner g p u v₁ - metricInner g p u v₂ := by
  rw [metricInner_symm, metricInner_sub_left, metricInner_symm g p v₁, metricInner_symm g p v₂]

private lemma metricInner_smul_left {U : Set (ℝ × ℝ)} (g : Metric2D U) (p : ℝ × ℝ) (c : ℝ) (u v : ℝ × ℝ) :
    metricInner g p (c • u) v = c * metricInner g p u v := by
  dsimp only [metricInner, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma metricInner_smul_right {U : Set (ℝ × ℝ)} (g : Metric2D U) (p : ℝ × ℝ) (c : ℝ) (u v : ℝ × ℝ) :
    metricInner g p u (c • v) = c * metricInner g p u v := by
  rw [metricInner_symm, metricInner_smul_left, metricInner_symm]

private lemma metricInner_lagrange {U : Set (ℝ × ℝ)} (g : Metric2D U) (p u v : ℝ × ℝ) :
    metricInner g p u u * metricInner g p v v - metricInner g p u v ^ 2 =
      (u.1 * v.2 - u.2 * v.1) ^ 2 * (g.g00 p * g.g11 p - g.g01 p ^ 2) := by
  dsimp only [metricInner]; ring

private lemma contDiffOn_metricComp {U : Set (ℝ × ℝ)} (g : Metric2D U) (i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (metricComp g i j) U := by
  fin_cases i <;> fin_cases j
  · exact g.smooth00
  · exact g.smooth01
  · exact g.smooth01
  · exact g.smooth11

private lemma contDiffOn_invMetricComp {U : Set (ℝ × ℝ)} (g : Metric2D U) (i j : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (invMetricComp g i j) U := by
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g.g00 p * g.g11 p - g.g01 p ^ 2) U :=
    (g.smooth00.mul g.smooth11).sub (g.smooth01.pow 2)
  have hdet_ne : ∀ p ∈ U, g.g00 p * g.g11 p - g.g01 p ^ 2 ≠ 0 := fun p hp => (g.posDet p hp).ne'
  fin_cases i <;> fin_cases j
  · exact g.smooth11.div hdet_sm hdet_ne
  · exact g.smooth01.neg.div hdet_sm hdet_ne
  · exact g.smooth01.neg.div hdet_sm hdet_ne
  · exact g.smooth00.div hdet_sm hdet_ne

private lemma contDiffOn_christoffel {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    (k i j : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (christoffel g k i j) U := by
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  exact (contDiffOn_invMetricComp g k l).mul
    (((contDiffOn_partialCoord hU i (contDiffOn_metricComp g j l)).add
      (contDiffOn_partialCoord hU j (contDiffOn_metricComp g i l))).sub
      (contDiffOn_partialCoord hU l (contDiffOn_metricComp g i j)))

private lemma christoffel_symm {U : Set (ℝ × ℝ)} (g : Metric2D U) (k i j : Fin 2) (p : ℝ × ℝ) :
    christoffel g k i j p = christoffel g k j i p := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsym : metricComp g i j = metricComp g j i := by
    ext q; fin_cases i <;> fin_cases j <;> rfl
  rw [hsym]; ring

private lemma sum_metric_christoffel {U : Set (ℝ × ℝ)} (g : Metric2D U)
    {p : ℝ × ℝ} (hp : p ∈ U) (i j k : Fin 2) :
    (∑ m : Fin 2, (metricComp g m j p * christoffel g m i k p +
      metricComp g i m p * christoffel g m j k p)) =
      partialCoord k (metricComp g i j) p := by
  have hdet : g.g00 p * g.g11 p - g.g01 p ^ 2 ≠ 0 := (g.posDet p hp).ne'
  have hmc00 : metricComp g 0 0 = g.g00 := rfl
  have hmc01 : metricComp g 0 1 = g.g01 := rfl
  have hmc10 : metricComp g 1 0 = g.g01 := rfl
  have hmc11 : metricComp g 1 1 = g.g11 := rfl
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    (dsimp only [Fin.zero_eta, Fin.mk_one]
     simp only [Fin.sum_univ_two, christoffel, invMetricComp, partialCoord, hmc00, hmc01, hmc10, hmc11]
     generalize hd : g.g00 p * g.g11 p - g.g01 p ^ 2 = d at hdet ⊢
     field_simp [hdet]
     rw [← hd]
     ring)

private lemma contDiffOn_covDeriv2D {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {A B : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (covDeriv2D g A B) U := by
  have hA1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).1) U := contDiffOn_fst.comp hA (Set.mapsTo_univ _ _)
  have hA2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (A q).2) U := contDiffOn_snd.comp hA (Set.mapsTo_univ _ _)
  have hB1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).1) U := contDiffOn_fst.comp hB (Set.mapsTo_univ _ _)
  have hB2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).2) U := contDiffOn_snd.comp hB (Set.mapsTo_univ _ _)
  unfold covDeriv2D
  refine ContDiffOn.prodMk ?_ ?_
  · exact ((((contDiffOn_vecDeriv hU hA hB1).add
      (((contDiffOn_christoffel hU g 0 0 0).mul hA1).mul hB1)).add
      (((contDiffOn_christoffel hU g 0 0 1).mul hA1).mul hB2)).add
      (((contDiffOn_christoffel hU g 0 1 0).mul hA2).mul hB1)).add
      (((contDiffOn_christoffel hU g 0 1 1).mul hA2).mul hB2)
  · exact ((((contDiffOn_vecDeriv hU hA hB2).add
      (((contDiffOn_christoffel hU g 1 0 0).mul hA1).mul hB1)).add
      (((contDiffOn_christoffel hU g 1 0 1).mul hA1).mul hB2)).add
      (((contDiffOn_christoffel hU g 1 1 0).mul hA2).mul hB1)).add
      (((contDiffOn_christoffel hU g 1 1 1).mul hA2).mul hB2)

private lemma covDeriv2D_add_left {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A₁ A₂ B : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    covDeriv2D g (fun q => A₁ q + A₂ q) B p = covDeriv2D g A₁ B p + covDeriv2D g A₂ B p := by
  ext <;> (simp only [covDeriv2D, vecDeriv, Prod.fst_add, Prod.snd_add]; ring)

private lemma covDeriv2D_sub_left {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A₁ A₂ B : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    covDeriv2D g (fun q => A₁ q - A₂ q) B p = covDeriv2D g A₁ B p - covDeriv2D g A₂ B p := by
  ext <;> (simp only [covDeriv2D, vecDeriv, Prod.fst_sub, Prod.snd_sub]; ring)

private lemma covDeriv2D_smul_left {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (f : ℝ × ℝ → ℝ) (A B : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    covDeriv2D g (fun q => f q • A q) B p = f p • covDeriv2D g A B p := by
  ext <;> (simp only [covDeriv2D, vecDeriv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private lemma covDeriv2D_pt_left {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A₁ A₂ B : ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ} (hA : A₁ p = A₂ p) :
    covDeriv2D g A₁ B p = covDeriv2D g A₂ B p := by
  simp only [covDeriv2D, vecDeriv, hA]

private lemma covDeriv2D_congr_right {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    (A B₁ B₂ : ℝ × ℝ → ℝ × ℝ) (hB : ∀ q ∈ U, B₁ q = B₂ q) {p : ℝ × ℝ} (hp : p ∈ U) :
    covDeriv2D g A B₁ p = covDeriv2D g A B₂ p := by
  have h1 : vecDeriv A (fun q => (B₁ q).1) p = vecDeriv A (fun q => (B₂ q).1) p :=
    vecDeriv_congr_open hU (fun q hq => congrArg Prod.fst (hB q hq)) A hp
  have h2 : vecDeriv A (fun q => (B₁ q).2) p = vecDeriv A (fun q => (B₂ q).2) p :=
    vecDeriv_congr_open hU (fun q hq => congrArg Prod.snd (hB q hq)) A hp
  ext <;> simp only [covDeriv2D, h1, h2, hB p hp]

private lemma covDeriv2D_add_right {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    (A B₁ B₂ : ℝ × ℝ → ℝ × ℝ) (hB₁ : ContDiffOn ℝ (⊤ : ℕ∞) B₁ U) (hB₂ : ContDiffOn ℝ (⊤ : ℕ∞) B₂ U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    covDeriv2D g A (fun q => B₁ q + B₂ q) p = covDeriv2D g A B₁ p + covDeriv2D g A B₂ p := by
  have h1 := vecDeriv_add hU (contDiffOn_fst_comp hB₁) (contDiffOn_fst_comp hB₂) A hp
  have h2 := vecDeriv_add hU (contDiffOn_snd_comp hB₁) (contDiffOn_snd_comp hB₂) A hp
  ext
  · simp only [covDeriv2D, Prod.fst_add, Prod.snd_add, h1]; ring
  · simp only [covDeriv2D, Prod.fst_add, Prod.snd_add, h2]; ring

private lemma covDeriv2D_leibniz_right {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    (f : ℝ × ℝ → ℝ) (A B : ℝ × ℝ → ℝ × ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    covDeriv2D g A (fun q => f q • B q) p =
      vecDeriv A f p • B p + f p • covDeriv2D g A B p := by
  have h1 := vecDeriv_mul hU hf (contDiffOn_fst_comp hB) A hp
  have h2 := vecDeriv_mul hU hf (contDiffOn_snd_comp hB) A hp
  ext
  · simp only [covDeriv2D, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1]; ring
  · simp only [covDeriv2D, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h2]; ring

private lemma covDeriv2D_torsion_free {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A B : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    covDeriv2D g A B p - covDeriv2D g B A p = lieBracket2D A B p := by
  have hs0 := christoffel_symm g 0 0 1 p
  have hs1 := christoffel_symm g 1 0 1 p
  ext
  · simp only [covDeriv2D, lieBracket2D, Prod.fst_sub]; rw [hs0]; ring
  · simp only [covDeriv2D, lieBracket2D, Prod.snd_sub]; rw [hs1]; ring

private lemma covDeriv2D_metric_compat {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {A B C : ℝ × ℝ → ℝ × ℝ}
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    vecDeriv A (fun q => metricInner g q (B q) (C q)) p =
      metricInner g p (covDeriv2D g A B p) (C p) +
      metricInner g p (B p) (covDeriv2D g A C p) := by
  have hB1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).1) U := contDiffOn_fst.comp hB (Set.mapsTo_univ _ _)
  have hB2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (B q).2) U := contDiffOn_snd.comp hB (Set.mapsTo_univ _ _)
  have hC1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (C q).1) U := contDiffOn_fst.comp hC (Set.mapsTo_univ _ _)
  have hC2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (C q).2) U := contDiffOn_snd.comp hC (Set.mapsTo_univ _ _)
  have hlhs : vecDeriv A (fun q => metricInner g q (B q) (C q)) p =
      vecDeriv A g.g00 p * (B p).1 * (C p).1 +
        g.g00 p * (vecDeriv A (fun q => (B q).1) p * (C p).1 + (B p).1 * vecDeriv A (fun q => (C q).1) p) +
      vecDeriv A g.g01 p * ((B p).1 * (C p).2 + (B p).2 * (C p).1) +
        g.g01 p * ((vecDeriv A (fun q => (B q).1) p * (C p).2 + (B p).1 * vecDeriv A (fun q => (C q).2) p) +
          (vecDeriv A (fun q => (B q).2) p * (C p).1 + (B p).2 * vecDeriv A (fun q => (C q).1) p)) +
      vecDeriv A g.g11 p * (B p).2 * (C p).2 +
        g.g11 p * (vecDeriv A (fun q => (B q).2) p * (C p).2 + (B p).2 * vecDeriv A (fun q => (C q).2) p) := by
    dsimp only [metricInner]
    rw [vecDeriv_add hU ((g.smooth00.mul hB1).mul hC1 |>.add (g.smooth01.mul ((hB1.mul hC2).add (hB2.mul hC1))))
      ((g.smooth11.mul hB2).mul hC2) A hp,
      vecDeriv_add hU ((g.smooth00.mul hB1).mul hC1) (g.smooth01.mul ((hB1.mul hC2).add (hB2.mul hC1))) A hp,
      vecDeriv_mul hU (g.smooth00.mul hB1) hC1 A hp, vecDeriv_mul hU g.smooth00 hB1 A hp,
      vecDeriv_mul hU g.smooth01 ((hB1.mul hC2).add (hB2.mul hC1)) A hp,
      vecDeriv_add hU (hB1.mul hC2) (hB2.mul hC1) A hp,
      vecDeriv_mul hU hB1 hC2 A hp, vecDeriv_mul hU hB2 hC1 A hp,
      vecDeriv_mul hU (g.smooth11.mul hB2) hC2 A hp, vecDeriv_mul hU g.smooth11 hB2 A hp]
    ring
  rw [hlhs]
  have hmc00 : metricComp g 0 0 = g.g00 := rfl
  have hmc01 : metricComp g 0 1 = g.g01 := rfl
  have hmc10 : metricComp g 1 0 = g.g01 := rfl
  have hmc11 : metricComp g 1 1 = g.g11 := rfl
  have h00_0 := sum_metric_christoffel g hp 0 0 0
  have h00_1 := sum_metric_christoffel g hp 0 0 1
  have h01_0 := sum_metric_christoffel g hp 0 1 0
  have h01_1 := sum_metric_christoffel g hp 0 1 1
  have h11_0 := sum_metric_christoffel g hp 1 1 0
  have h11_1 := sum_metric_christoffel g hp 1 1 1
  simp only [Fin.sum_univ_two, partialCoord, hmc00, hmc01, hmc10, hmc11] at h00_0 h00_1 h01_0 h01_1 h11_0 h11_1
  have hs0 := christoffel_symm g 0 0 1 p
  have hs1 := christoffel_symm g 1 0 1 p
  dsimp only [metricInner, covDeriv2D]
  have hv00 : vecDeriv A g.g00 p = (A p).1 * partialX g.g00 p + (A p).2 * partialY g.g00 p := rfl
  have hv01 : vecDeriv A g.g01 p = (A p).1 * partialX g.g01 p + (A p).2 * partialY g.g01 p := rfl
  have hv11 : vecDeriv A g.g11 p = (A p).1 * partialX g.g11 p + (A p).2 * partialY g.g11 p := rfl
  rw [hv00, hv01, hv11, ← h00_0, ← h00_1, ← h01_0, ← h01_1, ← h11_0, ← h11_1, hs0, hs1]
  ring

private noncomputable def riemannOp2D {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A B C : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  covDeriv2D g A (covDeriv2D g B C) p -
  covDeriv2D g B (covDeriv2D g A C) p -
  covDeriv2D g (lieBracket2D A B) C p

private lemma riemannOp2D_antisym_AB {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A B C : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    riemannOp2D g B A C p = -(riemannOp2D g A B C p) := by
  have hbr : lieBracket2D B A p = -(lieBracket2D A B p) := by
    ext <;> simp only [lieBracket2D, Prod.fst_neg, Prod.snd_neg] <;> ring
  have hcov : covDeriv2D g (lieBracket2D B A) C p = -(covDeriv2D g (lieBracket2D A B) C p) := by
    rw [covDeriv2D_pt_left g (lieBracket2D B A) (fun q => (-1 : ℝ) • lieBracket2D A B q) C (by simp [hbr]),
      covDeriv2D_smul_left]
    ext <;> simp
  unfold riemannOp2D
  rw [hcov]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] <;> ring

private lemma riemannOp2D_self_AB {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (A C : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) :
    riemannOp2D g A A C p = (0, 0) := by
  have h := riemannOp2D_antisym_AB g A A C p
  ext
  · have h1 := congrArg Prod.fst h; simp only [Prod.fst_neg] at h1; linarith
  · have h2 := congrArg Prod.snd h; simp only [Prod.snd_neg] at h2; linarith

private lemma riemannOp2D_add_A {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {A₁ A₂ B C : ℝ × ℝ → ℝ × ℝ}
    (hA₁ : ContDiffOn ℝ (⊤ : ℕ∞) A₁ U) (hA₂ : ContDiffOn ℝ (⊤ : ℕ∞) A₂ U)
    (_hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    riemannOp2D g (fun q => A₁ q + A₂ q) B C p = riemannOp2D g A₁ B C p + riemannOp2D g A₂ B C p := by
  have hbr : lieBracket2D (fun q => A₁ q + A₂ q) B p = lieBracket2D A₁ B p + lieBracket2D A₂ B p := by
    have h1 := vecDeriv_add hU (contDiffOn_fst_comp hA₁) (contDiffOn_fst_comp hA₂) B hp
    have h2 := vecDeriv_add hU (contDiffOn_snd_comp hA₁) (contDiffOn_snd_comp hA₂) B hp
    ext
    · simp only [lieBracket2D, Prod.fst_add, h1]
      simp only [vecDeriv, Prod.fst_add, Prod.snd_add]; ring
    · simp only [lieBracket2D, Prod.snd_add, h2]
      simp only [vecDeriv, Prod.fst_add, Prod.snd_add]; ring
  unfold riemannOp2D
  rw [covDeriv2D_add_left,
    covDeriv2D_congr_right hU g B (covDeriv2D g (fun q => A₁ q + A₂ q) C)
      (fun q => covDeriv2D g A₁ C q + covDeriv2D g A₂ C q)
      (fun q _ => covDeriv2D_add_left g A₁ A₂ C q) hp,
    covDeriv2D_add_right hU g B (covDeriv2D g A₁ C) (covDeriv2D g A₂ C)
      (contDiffOn_covDeriv2D hU g hA₁ hC) (contDiffOn_covDeriv2D hU g hA₂ hC) hp,
    covDeriv2D_pt_left g (lieBracket2D (fun q => A₁ q + A₂ q) B)
      (fun q => lieBracket2D A₁ B q + lieBracket2D A₂ B q) C hbr,
    covDeriv2D_add_left]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma riemannOp2D_smul_A {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {f : ℝ × ℝ → ℝ} {A B C : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (_hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    riemannOp2D g (fun q => f q • A q) B C p = f p • riemannOp2D g A B C p := by
  have hbr : lieBracket2D (fun q => f q • A q) B p =
      f p • lieBracket2D A B p - vecDeriv B f p • A p := by
    have h1 := vecDeriv_mul hU hf (contDiffOn_fst_comp hA) B hp
    have h2 := vecDeriv_mul hU hf (contDiffOn_snd_comp hA) B hp
    ext
    · simp only [lieBracket2D, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, h1]
      simp only [vecDeriv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    · simp only [lieBracket2D, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, h2]
      simp only [vecDeriv, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  unfold riemannOp2D
  rw [covDeriv2D_smul_left,
    covDeriv2D_congr_right hU g B (covDeriv2D g (fun q => f q • A q) C)
      (fun q => f q • covDeriv2D g A C q)
      (fun q _ => covDeriv2D_smul_left g f A C q) hp,
    covDeriv2D_leibniz_right hU g f B (covDeriv2D g A C) hf (contDiffOn_covDeriv2D hU g hA hC) hp,
    covDeriv2D_pt_left g (lieBracket2D (fun q => f q • A q) B)
      (fun q => f q • lieBracket2D A B q - vecDeriv B f q • A q) C hbr,
    covDeriv2D_sub_left, covDeriv2D_smul_left, covDeriv2D_smul_left]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

private lemma riemannOp2D_add_B {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {A B₁ B₂ C : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB₁ : ContDiffOn ℝ (⊤ : ℕ∞) B₁ U)
    (hB₂ : ContDiffOn ℝ (⊤ : ℕ∞) B₂ U) (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    riemannOp2D g A (fun q => B₁ q + B₂ q) C p = riemannOp2D g A B₁ C p + riemannOp2D g A B₂ C p := by
  have h1 := riemannOp2D_antisym_AB g A (fun q => B₁ q + B₂ q) C p
  have h2 := riemannOp2D_add_A hU g hB₁ hB₂ hA hC hp
  rw [riemannOp2D_antisym_AB g A B₁ C p, riemannOp2D_antisym_AB g A B₂ C p] at h2
  ext
  · have := congrArg Prod.fst (h1.symm.trans h2)
    simp only [Prod.fst_neg, Prod.fst_add] at this ⊢; linarith
  · have := congrArg Prod.snd (h1.symm.trans h2)
    simp only [Prod.snd_neg, Prod.snd_add] at this ⊢; linarith

private lemma riemannOp2D_smul_B {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {f : ℝ × ℝ → ℝ} {A B C : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    riemannOp2D g A (fun q => f q • B q) C p = f p • riemannOp2D g A B C p := by
  have h1 := riemannOp2D_antisym_AB g A (fun q => f q • B q) C p
  have h2 := riemannOp2D_smul_A hU g hf hB hA hC hp
  rw [riemannOp2D_antisym_AB g A B C p] at h2
  ext
  · have := congrArg Prod.fst (h1.symm.trans h2)
    simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul] at this ⊢; linarith
  · have := congrArg Prod.snd (h1.symm.trans h2)
    simp only [Prod.snd_neg, Prod.smul_snd, smul_eq_mul] at this ⊢; linarith

private lemma riemannOp2D_add_C {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {A B C₁ C₂ : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    (hC₁ : ContDiffOn ℝ (⊤ : ℕ∞) C₁ U) (hC₂ : ContDiffOn ℝ (⊤ : ℕ∞) C₂ U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    riemannOp2D g A B (fun q => C₁ q + C₂ q) p = riemannOp2D g A B C₁ p + riemannOp2D g A B C₂ p := by
  unfold riemannOp2D
  rw [covDeriv2D_congr_right hU g A (covDeriv2D g B (fun q => C₁ q + C₂ q))
      (fun q => covDeriv2D g B C₁ q + covDeriv2D g B C₂ q)
      (fun q hq => covDeriv2D_add_right hU g B C₁ C₂ hC₁ hC₂ hq) hp,
    covDeriv2D_add_right hU g A (covDeriv2D g B C₁) (covDeriv2D g B C₂)
      (contDiffOn_covDeriv2D hU g hB hC₁) (contDiffOn_covDeriv2D hU g hB hC₂) hp,
    covDeriv2D_congr_right hU g B (covDeriv2D g A (fun q => C₁ q + C₂ q))
      (fun q => covDeriv2D g A C₁ q + covDeriv2D g A C₂ q)
      (fun q hq => covDeriv2D_add_right hU g A C₁ C₂ hC₁ hC₂ hq) hp,
    covDeriv2D_add_right hU g B (covDeriv2D g A C₁) (covDeriv2D g A C₂)
      (contDiffOn_covDeriv2D hU g hA hC₁) (contDiffOn_covDeriv2D hU g hA hC₂) hp,
    covDeriv2D_add_right hU g (lieBracket2D A B) C₁ C₂ hC₁ hC₂ hp]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> ring

private lemma riemannOp2D_smul_C {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {f : ℝ × ℝ → ℝ} {A B C : ℝ × ℝ → ℝ × ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U) (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    riemannOp2D g A B (fun q => f q • C q) p = f p • riemannOp2D g A B C p := by
  have hBf := contDiffOn_vecDeriv hU hB hf
  have hAf := contDiffOn_vecDeriv hU hA hf
  have hcomm := vecDeriv_comm_eq_lieBracket hU hA hB hf hp
  unfold riemannOp2D
  rw [covDeriv2D_congr_right hU g A (covDeriv2D g B (fun q => f q • C q))
      (fun q => vecDeriv B f q • C q + f q • covDeriv2D g B C q)
      (fun q hq => covDeriv2D_leibniz_right hU g f B C hf hC hq) hp,
    covDeriv2D_add_right hU g A (fun q => vecDeriv B f q • C q) (fun q => f q • covDeriv2D g B C q)
      (hBf.smul hC) (hf.smul (contDiffOn_covDeriv2D hU g hB hC)) hp,
    covDeriv2D_leibniz_right hU g (vecDeriv B f) A C hBf hC hp,
    covDeriv2D_leibniz_right hU g f A (covDeriv2D g B C) hf (contDiffOn_covDeriv2D hU g hB hC) hp,
    covDeriv2D_congr_right hU g B (covDeriv2D g A (fun q => f q • C q))
      (fun q => vecDeriv A f q • C q + f q • covDeriv2D g A C q)
      (fun q hq => covDeriv2D_leibniz_right hU g f A C hf hC hq) hp,
    covDeriv2D_add_right hU g B (fun q => vecDeriv A f q • C q) (fun q => f q • covDeriv2D g A C q)
      (hAf.smul hC) (hf.smul (contDiffOn_covDeriv2D hU g hA hC)) hp,
    covDeriv2D_leibniz_right hU g (vecDeriv A f) B C hAf hC hp,
    covDeriv2D_leibniz_right hU g f B (covDeriv2D g A C) hf (contDiffOn_covDeriv2D hU g hA hC) hp,
    covDeriv2D_leibniz_right hU g f (lieBracket2D A B) C hf hC hp]
  ext
  · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [← hcomm]; ring
  · simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [← hcomm]; ring

private lemma metricInner_riemannOp2D_antisym {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {A B C D : ℝ × ℝ → ℝ × ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    (hC : ContDiffOn ℝ (⊤ : ℕ∞) C U) (hD : ContDiffOn ℝ (⊤ : ℕ∞) D U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    metricInner g p (riemannOp2D g A B C p) (D p) +
      metricInner g p (C p) (riemannOp2D g A B D p) = 0 := by
  let f : ℝ × ℝ → ℝ := fun q => metricInner g q (C q) (D q)
  have hf_sm : ContDiffOn ℝ (⊤ : ℕ∞) f U := by
    have hC1 := contDiffOn_fst.comp hC (Set.mapsTo_univ _ _)
    have hC2 := contDiffOn_snd.comp hC (Set.mapsTo_univ _ _)
    have hD1 := contDiffOn_fst.comp hD (Set.mapsTo_univ _ _)
    have hD2 := contDiffOn_snd.comp hD (Set.mapsTo_univ _ _)
    exact (((g.smooth00.mul hC1).mul hD1).add (g.smooth01.mul ((hC1.mul hD2).add (hC2.mul hD1)))).add
      ((g.smooth11.mul hC2).mul hD2)
  have hcomm := vecDeriv_comm_eq_lieBracket hU hA hB hf_sm hp
  have hBf_eq : ∀ q ∈ U, vecDeriv B f q =
      metricInner g q (covDeriv2D g B C q) (D q) + metricInner g q (C q) (covDeriv2D g B D q) :=
    fun q hq => covDeriv2D_metric_compat hU g hC hD hq
  have hAf_eq : ∀ q ∈ U, vecDeriv A f q =
      metricInner g q (covDeriv2D g A C q) (D q) + metricInner g q (C q) (covDeriv2D g A D q) :=
    fun q hq => covDeriv2D_metric_compat hU g hC hD hq
  have hmetric_sm : ∀ (X Y : ℝ × ℝ → ℝ × ℝ), ContDiffOn ℝ (⊤ : ℕ∞) X U → ContDiffOn ℝ (⊤ : ℕ∞) Y U →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => metricInner g q (X q) (Y q)) U := fun X Y hX hY =>
    let hX1 := contDiffOn_fst.comp hX (Set.mapsTo_univ _ _)
    let hX2 := contDiffOn_snd.comp hX (Set.mapsTo_univ _ _)
    let hY1 := contDiffOn_fst.comp hY (Set.mapsTo_univ _ _)
    let hY2 := contDiffOn_snd.comp hY (Set.mapsTo_univ _ _)
    (((g.smooth00.mul hX1).mul hY1).add (g.smooth01.mul ((hX1.mul hY2).add (hX2.mul hY1)))).add
      ((g.smooth11.mul hX2).mul hY2)
  have hAB : vecDeriv A (vecDeriv B f) p =
      metricInner g p (covDeriv2D g A (covDeriv2D g B C) p) (D p) +
      metricInner g p (covDeriv2D g B C p) (covDeriv2D g A D p) +
      metricInner g p (covDeriv2D g A C p) (covDeriv2D g B D p) +
      metricInner g p (C p) (covDeriv2D g A (covDeriv2D g B D) p) := by
    rw [vecDeriv_congr_open hU hBf_eq A hp,
      vecDeriv_add hU (hmetric_sm _ _ (contDiffOn_covDeriv2D hU g hB hC) hD)
        (hmetric_sm _ _ hC (contDiffOn_covDeriv2D hU g hB hD)) A hp,
      covDeriv2D_metric_compat hU g (contDiffOn_covDeriv2D hU g hB hC) hD hp,
      covDeriv2D_metric_compat hU g hC (contDiffOn_covDeriv2D hU g hB hD) hp]
    ring
  have hBA : vecDeriv B (vecDeriv A f) p =
      metricInner g p (covDeriv2D g B (covDeriv2D g A C) p) (D p) +
      metricInner g p (covDeriv2D g A C p) (covDeriv2D g B D p) +
      metricInner g p (covDeriv2D g B C p) (covDeriv2D g A D p) +
      metricInner g p (C p) (covDeriv2D g B (covDeriv2D g A D) p) := by
    rw [vecDeriv_congr_open hU hAf_eq B hp,
      vecDeriv_add hU (hmetric_sm _ _ (contDiffOn_covDeriv2D hU g hA hC) hD)
        (hmetric_sm _ _ hC (contDiffOn_covDeriv2D hU g hA hD)) B hp,
      covDeriv2D_metric_compat hU g (contDiffOn_covDeriv2D hU g hA hC) hD hp,
      covDeriv2D_metric_compat hU g hC (contDiffOn_covDeriv2D hU g hA hD) hp]
    ring
  have hbr : vecDeriv (lieBracket2D A B) f p =
      metricInner g p (covDeriv2D g (lieBracket2D A B) C p) (D p) +
      metricInner g p (C p) (covDeriv2D g (lieBracket2D A B) D p) :=
    covDeriv2D_metric_compat hU g hC hD hp
  rw [hAB, hBA, hbr] at hcomm
  unfold riemannOp2D
  rw [metricInner_sub_left, metricInner_sub_left, metricInner_sub_right, metricInner_sub_right]
  linarith

private lemma riemannOp2D_basis_e0_e1_e1 {U : Set (ℝ × ℝ)} (g : Metric2D U) (p : ℝ × ℝ) :
    riemannOp2D g (fun _ => (1, 0)) (fun _ => (0, 1)) (fun _ => (0, 1)) p =
      (riemann2D g 0 1 0 1 p, riemann2D g 1 1 0 1 p) := by
  have hbr : lieBracket2D (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => ((0 : ℝ), (1 : ℝ))) = fun _ => (0, 0) := by
    ext q <;> simp [lieBracket2D, vecDeriv_const]
  have hcov11 : covDeriv2D g (fun _ => ((0 : ℝ), (1 : ℝ))) (fun _ => ((0 : ℝ), (1 : ℝ))) =
      fun q => (christoffel g 0 1 1 q, christoffel g 1 1 1 q) := by
    ext q <;> simp [covDeriv2D, vecDeriv_const]
  have hcov01 : covDeriv2D g (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => ((0 : ℝ), (1 : ℝ))) =
      fun q => (christoffel g 0 0 1 q, christoffel g 1 0 1 q) := by
    ext q <;> simp [covDeriv2D, vecDeriv_const]
  unfold riemannOp2D
  rw [hbr, hcov11, hcov01]
  ext <;>
    (simp only [covDeriv2D, vecDeriv, riemann2D, partialCoord, Fin.sum_univ_two,
       Prod.fst_sub, Prod.snd_sub, zero_mul, one_mul, mul_zero, mul_one, add_zero, zero_add,
       sub_zero]
     ring)

private lemma metricInner_riemannOp2D_orthonormal {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {E1 E2 : ℝ × ℝ → ℝ × ℝ}
    (hE1 : ContDiffOn ℝ (⊤ : ℕ∞) E1 U) (hE2 : ContDiffOn ℝ (⊤ : ℕ∞) E2 U)
    {p : ℝ × ℝ} (hp : p ∈ U)
    (h11 : metricInner g p (E1 p) (E1 p) = 1)
    (h22 : metricInner g p (E2 p) (E2 p) = 1)
    (h12 : metricInner g p (E1 p) (E2 p) = 0) :
    metricInner g p (riemannOp2D g E1 E2 E2 p) (E1 p) = gaussianCurvature g p := by
  let e0 : ℝ × ℝ → ℝ × ℝ := fun _ => (1, 0)
  let e1 : ℝ × ℝ → ℝ × ℝ := fun _ => (0, 1)
  have he0 : ContDiffOn ℝ (⊤ : ℕ∞) e0 U := contDiffOn_const
  have he1 : ContDiffOn ℝ (⊤ : ℕ∞) e1 U := contDiffOn_const
  have hE1_1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E1 q).1) U := contDiffOn_fst_comp hE1
  have hE1_2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E1 q).2) U := contDiffOn_snd_comp hE1
  have hE2_1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E2 q).1) U := contDiffOn_fst_comp hE2
  have hE2_2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E2 q).2) U := contDiffOn_snd_comp hE2
  have hE1_1e0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E1 q).1 • e0 q) U := hE1_1.smul he0
  have hE1_2e1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E1 q).2 • e1 q) U := hE1_2.smul he1
  have hE2_1e0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E2 q).1 • e0 q) U := hE2_1.smul he0
  have hE2_2e1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E2 q).2 • e1 q) U := hE2_2.smul he1
  have hsplit : ∀ V : ℝ × ℝ → ℝ × ℝ, V = fun q => (V q).1 • e0 q + (V q).2 • e1 q := fun V => by
    ext q <;> simp [e0, e1]
  have hR_exp : riemannOp2D g E1 E2 E2 p =
      ((E1 p).1 * (E2 p).2 - (E1 p).2 * (E2 p).1) •
        ((E2 p).1 • riemannOp2D g e0 e1 e0 p + (E2 p).2 • riemannOp2D g e0 e1 e1 p) := by
    conv_lhs => rw [hsplit E1]
    rw [riemannOp2D_add_A hU g hE1_1e0 hE1_2e1 hE2 hE2 hp,
      riemannOp2D_smul_A hU g hE1_1 he0 hE2 hE2 hp,
      riemannOp2D_smul_A hU g hE1_2 he1 hE2 hE2 hp]
    have hexp_B : ∀ A : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ (⊤ : ℕ∞) A U →
        riemannOp2D g A E2 E2 p =
          (E2 p).1 • riemannOp2D g A e0 E2 p + (E2 p).2 • riemannOp2D g A e1 E2 p := by
      intro A hA
      nth_rw 1 [hsplit E2]
      rw [riemannOp2D_add_B hU g hA hE2_1e0 hE2_2e1 hE2 hp,
        riemannOp2D_smul_B hU g hE2_1 hA he0 hE2 hp,
        riemannOp2D_smul_B hU g hE2_2 hA he1 hE2 hp]
    rw [hexp_B e0 he0, hexp_B e1 he1, riemannOp2D_self_AB g e0 E2 p,
      riemannOp2D_self_AB g e1 E2 p, riemannOp2D_antisym_AB g e0 e1 E2 p]
    have hexp_C : riemannOp2D g e0 e1 E2 p =
        (E2 p).1 • riemannOp2D g e0 e1 e0 p + (E2 p).2 • riemannOp2D g e0 e1 e1 p := by
      conv_lhs => rw [hsplit E2]
      rw [riemannOp2D_add_C hU g he0 he1 hE2_1e0 hE2_2e1 hp,
        riemannOp2D_smul_C hU g hE2_1 he0 he1 he0 hp,
        riemannOp2D_smul_C hU g hE2_2 he0 he1 he1 hp]
    rw [hexp_C]
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul, mul_zero, add_zero, zero_add] <;> ring
  have hanti00 := metricInner_riemannOp2D_antisym hU g he0 he1 he0 he0 hp
  have hanti11 := metricInner_riemannOp2D_antisym hU g he0 he1 he1 he1 hp
  have hanti01 := metricInner_riemannOp2D_antisym hU g he0 he1 he0 he1 hp
  have h00_0 : metricInner g p (riemannOp2D g e0 e1 e0 p) (e0 p) = 0 := by
    rw [metricInner_symm g p (e0 p)] at hanti00; linarith
  have h11_0 : metricInner g p (riemannOp2D g e0 e1 e1 p) (e1 p) = 0 := by
    rw [metricInner_symm g p (e1 p)] at hanti11; linarith
  have h01_eq : metricInner g p (riemannOp2D g e0 e1 e0 p) (e1 p) =
      -metricInner g p (riemannOp2D g e0 e1 e1 p) (e0 p) := by
    rw [metricInner_symm g p (e0 p)] at hanti01; linarith
  have hR10 : metricInner g p (riemannOp2D g e0 e1 e1 p) (e0 p) =
      g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p := by
    dsimp only [e0, e1]
    rw [riemannOp2D_basis_e0_e1_e1 g p]
    simp only [metricInner]; ring
  have hE1_pt : E1 p = (E1 p).1 • e0 p + (E1 p).2 • e1 p := by ext <;> simp [e0, e1]
  have hinner_val : metricInner g p (riemannOp2D g E1 E2 E2 p) (E1 p) =
      ((E1 p).1 * (E2 p).2 - (E1 p).2 * (E2 p).1) ^ 2 *
        (g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p) := by
    have hstep : metricInner g p
        ((E2 p).1 • riemannOp2D g e0 e1 e0 p + (E2 p).2 • riemannOp2D g e0 e1 e1 p) (E1 p) =
        ((E1 p).1 * (E2 p).2 - (E1 p).2 * (E2 p).1) *
          (g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p) := by
      nth_rw 1 [hE1_pt]
      rw [metricInner_add_left, metricInner_add_right, metricInner_add_right,
        metricInner_smul_left, metricInner_smul_left, metricInner_smul_left, metricInner_smul_left,
        metricInner_smul_right, metricInner_smul_right, metricInner_smul_right, metricInner_smul_right,
        h00_0, h11_0, h01_eq, hR10]
      ring
    rw [hR_exp, metricInner_smul_left, hstep]
    ring
  rw [hinner_val]
  have hlag := metricInner_lagrange g p (E1 p) (E2 p)
  rw [h11, h22, h12] at hlag
  have hdet_ne : g.g00 p * g.g11 p - g.g01 p ^ 2 ≠ 0 := (g.posDet p hp).ne'
  dsimp only [gaussianCurvature]
  rw [eq_div_iff hdet_ne]
  have hprod1 : ((E1 p).1 * (E2 p).2 - (E1 p).2 * (E2 p).1) ^ 2 * (g.g00 p * g.g11 p - g.g01 p ^ 2) = 1 := by
    linarith
  calc ((E1 p).1 * (E2 p).2 - (E1 p).2 * (E2 p).1) ^ 2 *
          (g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p) *
        (g.g00 p * g.g11 p - g.g01 p ^ 2)
      = (((E1 p).1 * (E2 p).2 - (E1 p).2 * (E2 p).1) ^ 2 * (g.g00 p * g.g11 p - g.g01 p ^ 2)) *
          (g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p) := by ring
    _ = g.g00 p * riemann2D g 0 1 0 1 p + g.g01 p * riemann2D g 1 1 0 1 p := by rw [hprod1, one_mul]

private noncomputable def unitNormal2D {U : Set (ℝ × ℝ)} (g : Metric2D U)
    (X : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let e1 := unitTangent g X p
  let D := Real.sqrt (g.g00 p * g.g11 p - g.g01 p ^ 2)
  (-(g.g01 p * e1.1 + g.g11 p * e1.2) / D, (g.g00 p * e1.1 + g.g01 p * e1.2) / D)

private lemma orthonormal_frame_2D {U : Set (ℝ × ℝ)} (g : Metric2D U)
    {X : ℝ × ℝ → ℝ × ℝ} (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_ne : ∀ p ∈ U, X p ≠ (0, 0)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (unitTangent g X) U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (unitNormal2D g X) U ∧
    (∀ p ∈ U, metricInner g p (unitTangent g X p) (unitTangent g X p) = 1) ∧
    (∀ p ∈ U, metricInner g p (unitNormal2D g X p) (unitNormal2D g X p) = 1) ∧
    (∀ p ∈ U, metricInner g p (unitTangent g X p) (unitNormal2D g X p) = 0) := by
  have hX1 := contDiffOn_fst.comp hX_sm (Set.mapsTo_univ _ _)
  have hX2 := contDiffOn_snd.comp hX_sm (Set.mapsTo_univ _ _)
  have hXX_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => metricInner g p (X p) (X p)) U :=
    (((g.smooth00.mul hX1).mul hX1).add (g.smooth01.mul ((hX1.mul hX2).add (hX2.mul hX1)))).add
      ((g.smooth11.mul hX2).mul hX2)
  have hXX_pos : ∀ p ∈ U, 0 < metricInner g p (X p) (X p) :=
    fun p hp => metricInner_pos g hp (hX_ne p hp)
  have hspd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (metricInner g p (X p) (X p))) U :=
    fun p hp => (Real.contDiffAt_sqrt (hXX_pos p hp).ne').comp_contDiffWithinAt p (hXX_sm p hp)
  have hspd_ne : ∀ p ∈ U, Real.sqrt (metricInner g p (X p) (X p)) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (hXX_pos p hp)).ne'
  have hE1_sm : ContDiffOn ℝ (⊤ : ℕ∞) (unitTangent g X) U :=
    (hX1.div hspd_sm hspd_ne).prodMk (hX2.div hspd_sm hspd_ne)
  have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => g.g00 p * g.g11 p - g.g01 p ^ 2) U :=
    (g.smooth00.mul g.smooth11).sub (g.smooth01.pow 2)
  have hD_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => Real.sqrt (g.g00 p * g.g11 p - g.g01 p ^ 2)) U :=
    fun p hp => (Real.contDiffAt_sqrt (g.posDet p hp).ne').comp_contDiffWithinAt p (hdet_sm p hp)
  have hD_ne : ∀ p ∈ U, Real.sqrt (g.g00 p * g.g11 p - g.g01 p ^ 2) ≠ 0 :=
    fun p hp => (Real.sqrt_pos.mpr (g.posDet p hp)).ne'
  have hE1_1 := contDiffOn_fst.comp hE1_sm (Set.mapsTo_univ _ _)
  have hE1_2 := contDiffOn_snd.comp hE1_sm (Set.mapsTo_univ _ _)
  have hE2_sm : ContDiffOn ℝ (⊤ : ℕ∞) (unitNormal2D g X) U :=
    (((g.smooth01.mul hE1_1).add (g.smooth11.mul hE1_2)).neg.div hD_sm hD_ne).prodMk
      (((g.smooth00.mul hE1_1).add (g.smooth01.mul hE1_2)).div hD_sm hD_ne)
  have h11 : ∀ p ∈ U, metricInner g p (unitTangent g X p) (unitTangent g X p) = 1 := by
    intro p hp
    have hpos := hXX_pos p hp
    set spd := Real.sqrt (metricInner g p (X p) (X p))
    have hsq : spd ^ 2 = metricInner g p (X p) (X p) := Real.sq_sqrt hpos.le
    have hne : spd ≠ 0 := hspd_ne p hp
    have hrew : metricInner g p (unitTangent g X p) (unitTangent g X p) =
        metricInner g p (X p) (X p) / spd ^ 2 := by
      change metricInner g p ((X p).1 / spd, (X p).2 / spd) ((X p).1 / spd, (X p).2 / spd) =
        metricInner g p (X p) (X p) / spd ^ 2
      dsimp only [metricInner]
      field_simp [hne]
    rw [hrew, hsq, div_self hpos.ne']
  refine ⟨hE1_sm, hE2_sm, h11, ?_, ?_⟩
  · intro p hp
    have hdet_pos := g.posDet p hp
    set D := Real.sqrt (g.g00 p * g.g11 p - g.g01 p ^ 2)
    have hDsq : D ^ 2 = g.g00 p * g.g11 p - g.g01 p ^ 2 := Real.sq_sqrt hdet_pos.le
    have hne : D ≠ 0 := hD_ne p hp
    have he1 := h11 p hp
    have hrew : metricInner g p (unitNormal2D g X p) (unitNormal2D g X p) =
        (g.g00 p * g.g11 p - g.g01 p ^ 2) *
          metricInner g p (unitTangent g X p) (unitTangent g X p) / D ^ 2 := by
      dsimp only [unitNormal2D, metricInner]
      field_simp [hne]; ring
    rw [hrew, he1, mul_one, hDsq, div_self hdet_pos.ne']
  · intro p hp
    dsimp only [unitNormal2D, metricInner]
    field_simp [hD_ne p hp]; ring

private lemma vec_expand_orthonormal {U : Set (ℝ × ℝ)} (g : Metric2D U)
    {p e1 e2 w : ℝ × ℝ} (hp : p ∈ U)
    (h11 : metricInner g p e1 e1 = 1) (h22 : metricInner g p e2 e2 = 1)
    (h12 : metricInner g p e1 e2 = 0) :
    w = metricInner g p w e1 • e1 + metricInner g p w e2 • e2 := by
  let r : ℝ × ℝ := w - (metricInner g p w e1 • e1 + metricInner g p w e2 • e2)
  have hr1 : metricInner g p r e1 = 0 := by
    dsimp only [r]
    rw [metricInner_sub_left, metricInner_add_left, metricInner_smul_left, metricInner_smul_left,
      h11, metricInner_symm g p e2 e1, h12]; ring
  have hr2 : metricInner g p r e2 = 0 := by
    dsimp only [r]
    rw [metricInner_sub_left, metricInner_add_left, metricInner_smul_left, metricInner_smul_left,
      h12, h22]; ring
  have hlag := metricInner_lagrange g p e1 e2
  rw [h11, h22, h12] at hlag
  have hdet_e_ne : e1.1 * e2.2 - e1.2 * e2.1 ≠ 0 := by
    intro h0; rw [h0] at hlag; norm_num at hlag
  have hr_zero : r = (0, 0) := by
    -- Expand g(r, e1) = 0 and g(r, e2) = 0 as a nonsingular 2x2 system in (r.1, r.2)
    have hdet_g : g.g00 p * g.g11 p - g.g01 p ^ 2 ≠ 0 := (g.posDet p hp).ne'
    dsimp only [metricInner] at hr1 hr2
    have hr1_eq : (g.g00 p * e1.1 + g.g01 p * e1.2) * r.1 +
        (g.g01 p * e1.1 + g.g11 p * e1.2) * r.2 = 0 := by linarith
    have hr2_eq : (g.g00 p * e2.1 + g.g01 p * e2.2) * r.1 +
        (g.g01 p * e2.1 + g.g11 p * e2.2) * r.2 = 0 := by linarith
    have hdet_sys :
        (g.g00 p * e1.1 + g.g01 p * e1.2) * (g.g01 p * e2.1 + g.g11 p * e2.2) -
        (g.g01 p * e1.1 + g.g11 p * e1.2) * (g.g00 p * e2.1 + g.g01 p * e2.2) =
        (g.g00 p * g.g11 p - g.g01 p ^ 2) * (e1.1 * e2.2 - e1.2 * e2.1) := by ring
    have hdet_sys_ne :
        (g.g00 p * e1.1 + g.g01 p * e1.2) * (g.g01 p * e2.1 + g.g11 p * e2.2) -
        (g.g01 p * e1.1 + g.g11 p * e1.2) * (g.g00 p * e2.1 + g.g01 p * e2.2) ≠ 0 := by
      rw [hdet_sys]; exact mul_ne_zero hdet_g hdet_e_ne
    have hprod1 :
        ((g.g00 p * e1.1 + g.g01 p * e1.2) * (g.g01 p * e2.1 + g.g11 p * e2.2) -
         (g.g01 p * e1.1 + g.g11 p * e1.2) * (g.g00 p * e2.1 + g.g01 p * e2.2)) * r.1 = 0 := by
      linear_combination (g.g01 p * e2.1 + g.g11 p * e2.2) * hr1_eq -
        (g.g01 p * e1.1 + g.g11 p * e1.2) * hr2_eq
    have hprod2 :
        ((g.g00 p * e1.1 + g.g01 p * e1.2) * (g.g01 p * e2.1 + g.g11 p * e2.2) -
         (g.g01 p * e1.1 + g.g11 p * e1.2) * (g.g00 p * e2.1 + g.g01 p * e2.2)) * r.2 = 0 := by
      linear_combination (g.g00 p * e1.1 + g.g01 p * e1.2) * hr2_eq -
        (g.g00 p * e2.1 + g.g01 p * e2.2) * hr1_eq
    exact Prod.ext ((mul_eq_zero.mp hprod1).resolve_left hdet_sys_ne)
      ((mul_eq_zero.mp hprod2).resolve_left hdet_sys_ne)
  exact sub_eq_zero.mp hr_zero

/-- Universal 2D Cartan–Riccati identity: if all integral curves of a smooth non-vanishing vector
field $X$ on an open set $U \subseteq \mathbb{R}^2$ are unparametrized geodesics of $g$, then
$K_g = -(E_1(\kappa) + \kappa^2)$ everywhere on $U$, where $\kappa = g(\nabla_{E_2} E_1, E_2)$. -/
private lemma gaussianCurvature_eq_riccati {U : Set (ℝ × ℝ)} (hU : IsOpen U) (g : Metric2D U)
    {X : ℝ × ℝ → ℝ × ℝ} (hX_sm : ContDiffOn ℝ (⊤ : ℕ∞) X U) (hX_ne : ∀ p ∈ U, X p ≠ (0, 0))
    (hgeo : IsGeodesicField g X) :
    let E1 := unitTangent g X
    let E2 := unitNormal2D g X
    let κ : ℝ × ℝ → ℝ := fun q => metricInner g q (covDeriv2D g E2 E1 q) (E2 q)
    ContDiffOn ℝ (⊤ : ℕ∞) κ U ∧
    ∀ p ∈ U, gaussianCurvature g p = -(vecDeriv E1 κ p + κ p ^ 2) := by
  intro E1 E2 κ
  obtain ⟨hE1_sm, hE2_sm, h11, h22, h12⟩ := orthonormal_frame_2D g hX_sm hX_ne
  have hcov21_sm := contDiffOn_covDeriv2D hU g hE2_sm hE1_sm
  have hκ_sm : ContDiffOn ℝ (⊤ : ℕ∞) κ U := by
    have hA1 := contDiffOn_fst.comp hcov21_sm (Set.mapsTo_univ _ _)
    have hA2 := contDiffOn_snd.comp hcov21_sm (Set.mapsTo_univ _ _)
    have hB1 := contDiffOn_fst.comp hE2_sm (Set.mapsTo_univ _ _)
    have hB2 := contDiffOn_snd.comp hE2_sm (Set.mapsTo_univ _ _)
    exact (((g.smooth00.mul hA1).mul hB1).add (g.smooth01.mul ((hA1.mul hB2).add (hA2.mul hB1)))).add
      ((g.smooth11.mul hA2).mul hB2)
  refine ⟨hκ_sm, ?_⟩
  -- Covariant derivative identities on U: ∇_{E1} E2 = 0, ∇_{E2} E1 = κ E2, ∇_{E2} E2 = -κ E1
  have hcov12 : ∀ q ∈ U, covDeriv2D g E1 E2 q = (0, 0) := by
    intro q hq
    have h0_22 : vecDeriv E1 (fun r => metricInner g r (E2 r) (E2 r)) q = 0 := by
      rw [vecDeriv_congr_open hU h22 E1 hq, vecDeriv_const]
    rw [covDeriv2D_metric_compat hU g hE2_sm hE2_sm hq, metricInner_symm g q (E2 q)] at h0_22
    have hd2 : metricInner g q (covDeriv2D g E1 E2 q) (E2 q) = 0 := by linarith
    have h0_12 : vecDeriv E1 (fun r => metricInner g r (E1 r) (E2 r)) q = 0 := by
      rw [vecDeriv_congr_open hU h12 E1 hq, vecDeriv_const]
    rw [covDeriv2D_metric_compat hU g hE1_sm hE2_sm hq, hgeo q hq] at h0_12
    have h0_zero : metricInner g q (0, 0) (E2 q) = 0 := by simp [metricInner]
    rw [h0_zero, zero_add, metricInner_symm] at h0_12
    rw [vec_expand_orthonormal g hq (h11 q hq) (h22 q hq) (h12 q hq) (w := covDeriv2D g E1 E2 q),
      h0_12, hd2]
    ext <;> simp
  have hcov21 : ∀ q ∈ U, covDeriv2D g E2 E1 q = κ q • E2 q := by
    intro q hq
    have h0_11 : vecDeriv E2 (fun r => metricInner g r (E1 r) (E1 r)) q = 0 := by
      rw [vecDeriv_congr_open hU h11 E2 hq, vecDeriv_const]
    rw [covDeriv2D_metric_compat hU g hE1_sm hE1_sm hq, metricInner_symm g q (E1 q)] at h0_11
    have hd1 : metricInner g q (covDeriv2D g E2 E1 q) (E1 q) = 0 := by linarith
    rw [vec_expand_orthonormal g hq (h11 q hq) (h22 q hq) (h12 q hq) (w := covDeriv2D g E2 E1 q),
      hd1, zero_smul, zero_add]
  have hcov22 : ∀ q ∈ U, covDeriv2D g E2 E2 q = (-κ q) • E1 q := by
    intro q hq
    have h0_22 : vecDeriv E2 (fun r => metricInner g r (E2 r) (E2 r)) q = 0 := by
      rw [vecDeriv_congr_open hU h22 E2 hq, vecDeriv_const]
    rw [covDeriv2D_metric_compat hU g hE2_sm hE2_sm hq, metricInner_symm g q (E2 q)] at h0_22
    have hd2 : metricInner g q (covDeriv2D g E2 E2 q) (E2 q) = 0 := by linarith
    have h0_12 : vecDeriv E2 (fun r => metricInner g r (E1 r) (E2 r)) q = 0 := by
      rw [vecDeriv_congr_open hU h12 E2 hq, vecDeriv_const]
    rw [covDeriv2D_metric_compat hU g hE1_sm hE2_sm hq, metricInner_symm g q (E1 q)] at h0_12
    have hd1 : metricInner g q (covDeriv2D g E2 E2 q) (E1 q) = -κ q := by
      dsimp only [κ]; linarith
    rw [vec_expand_orthonormal g hq (h11 q hq) (h22 q hq) (h12 q hq) (w := covDeriv2D g E2 E2 q),
      hd1, hd2, zero_smul, add_zero]
  intro p hp
  have hK := metricInner_riemannOp2D_orthonormal hU g hE1_sm hE2_sm hp (h11 p hp) (h22 p hp) (h12 p hp)
  rw [← hK]
  unfold riemannOp2D
  -- Term 1: ∇_{E1}(∇_{E2} E2) = -(E1 κ) E1
  have ht1 : covDeriv2D g E1 (covDeriv2D g E2 E2) p = (-vecDeriv E1 κ p) • E1 p := by
    rw [covDeriv2D_congr_right hU g E1 (covDeriv2D g E2 E2) (fun q => (-κ q) • E1 q) hcov22 hp,
      covDeriv2D_leibniz_right hU g (fun q => -κ q) E1 E1 hκ_sm.neg hE1_sm hp, hgeo p hp]
    have hneg : vecDeriv E1 (fun q => -κ q) p = -vecDeriv E1 κ p := by
      have h0 : vecDeriv E1 (fun q => (0 : ℝ) - κ q) p = 0 - vecDeriv E1 κ p := by
        rw [vecDeriv_sub hU contDiffOn_const hκ_sm E1 hp, vecDeriv_const]
      simpa using h0
    rw [hneg]
    ext <;> simp
  -- Term 2: ∇_{E2}(∇_{E1} E2) = 0
  have ht2 : covDeriv2D g E2 (covDeriv2D g E1 E2) p = (0, 0) := by
    rw [covDeriv2D_congr_right hU g E2 (covDeriv2D g E1 E2) (fun _ => (0, 0)) hcov12 hp]
    simp [covDeriv2D, vecDeriv_const]
  -- Term 3: ∇_{[E1, E2]} E2 = κ² E1
  have hbr : lieBracket2D E1 E2 p = (-κ p) • E2 p := by
    rw [← covDeriv2D_torsion_free g E1 E2 p, hcov12 p hp, hcov21 p hp]
    ext <;> simp
  have ht3 : covDeriv2D g (lieBracket2D E1 E2) E2 p = (κ p ^ 2) • E1 p := by
    rw [covDeriv2D_pt_left g (lieBracket2D E1 E2) (fun q => (-κ q) • E2 q) E2 hbr,
      covDeriv2D_smul_left, hcov22 p hp, smul_smul]
    congr 1; ring
  rw [ht1, ht2, ht3]
  have hcomb : (-vecDeriv E1 κ p) • E1 p - (0, 0) - (κ p ^ 2) • E1 p =
      (-(vecDeriv E1 κ p + κ p ^ 2)) • E1 p := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  rw [hcomb, metricInner_smul_left, h11 p hp, mul_one]

private lemma part2_universal_2D :
    ∀ (U : Set (ℝ × ℝ)), IsOpen U →
      ∀ (X : ℝ × ℝ → ℝ × ℝ), ContDiffOn ℝ (⊤ : ℕ∞) X U → (∀ p ∈ U, X p ≠ (0, 0)) →
      ∀ (g : Metric2D U), IsGeodesicField g X →
        (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b →
          (∀ s ∈ Set.Icc a b, γ s ∈ U) →
          (∀ s ∈ Set.Icc a b, HasDerivAt γ (unitTangent g X (γ s)) s) →
          ∀ (y y' : ℝ → ℝ),
            (∀ s ∈ Set.Icc a b, HasDerivAt y (y' s) s) →
            (∀ s ∈ Set.Icc a b, HasDerivAt y' (-(gaussianCurvature g (γ s) * y s)) s) →
            y a = 0 → y b = 0 → ∀ s ∈ Set.Icc a b, y s = 0) ∧
        (∀ (L : ℝ) (γ : ℝ → ℝ × ℝ), 0 < L →
          (∀ s, γ s ∈ U) →
          (∀ s, γ (s + L) = γ s) →
          (∀ s, HasDerivAt γ (unitTangent g X (γ s)) s) →
          ∀ (y y' : ℝ → ℝ),
            ContinuousOn y' (Set.Icc 0 L) →
            (∀ s ∈ Set.Icc 0 L, HasDerivAt y (y' s) s) →
            y L = y 0 →
            0 ≤ ∫ s in (0 : ℝ)..L, (y' s ^ 2 - gaussianCurvature g (γ s) * y s ^ 2)) := by
  intro U hU X hX_sm hX_ne g hgeo
  obtain ⟨hκ_sm, hric⟩ := gaussianCurvature_eq_riccati hU g hX_sm hX_ne hgeo
  set E1 := unitTangent g X
  set κ : ℝ × ℝ → ℝ := fun q => metricInner g q (covDeriv2D g (unitNormal2D g X) E1 q) (unitNormal2D g X q)
  have hE1_sm := (orthonormal_frame_2D g hX_sm hX_ne).1
  constructor
  · -- Zero conjugate points on [a, b]
    intro a b γ hab hγ_mem hγ_deriv y y' hy_d hy'_d hya hyb
    let k : ℝ → ℝ := fun τ => κ (γ τ)
    have hk_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt k (vecDeriv E1 κ (γ s)) s := by
      intro s hs
      have hfd := (diffAt_of_contDiffOn hU hκ_sm (hγ_mem s hs)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt s (hγ_deriv s hs)
      rwa [← vecDeriv_eq_fderiv κ E1 (γ s)] at hc
    have hk_cont : ContinuousOn k (Set.Icc a b) :=
      fun s hs => (hk_deriv s hs).continuousAt.continuousWithinAt
    -- Globally continuous extension kExt of k outside [a, b]
    let clamp : ℝ → ℝ := fun τ => max a (min b τ)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_mem : ∀ τ, clamp τ ∈ Set.Icc a b := fun τ =>
      ⟨le_max_left a _, max_le hab.le (min_le_left b τ)⟩
    have hclamp_eq : ∀ τ ∈ Set.Icc a b, clamp τ = τ := fun τ hτ => by
      dsimp only [clamp]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
    let kExt : ℝ → ℝ := fun τ => k (clamp τ)
    have hkExt_cont : Continuous kExt := hk_cont.comp_continuous hclamp_cont hclamp_mem
    let F : ℝ → ℝ := fun s => ∫ τ in a..s, kExt τ
    let j : ℝ → ℝ := fun s => Real.exp (F s)
    let j' : ℝ → ℝ := fun s => k s * j s
    have hF_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt F (k s) s := by
      intro s hs
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hkExt_cont.intervalIntegrable a s)
        (hkExt_cont.stronglyMeasurableAtFilter volume (nhds s))
        hkExt_cont.continuousAt
      simpa only [kExt, hclamp_eq s hs] using hd
    have hj_pos : ∀ s ∈ Set.Icc a b, 0 < j s := fun s _ => Real.exp_pos _
    have hj_d : ∀ s ∈ Set.Icc a b, HasDerivAt j (j' s) s := by
      intro s hs
      have h := (hF_deriv s hs).exp
      have heq : Real.exp (F s) * k s = j' s := by dsimp only [j', j]; ring
      rwa [heq] at h
    have hj'_d : ∀ s ∈ Set.Icc a b, HasDerivAt j' (-(gaussianCurvature g (γ s) * j s)) s := by
      intro s hs
      have h := (hk_deriv s hs).fun_mul (hj_d s hs)
      have heq : vecDeriv E1 κ (γ s) * j s + k s * j' s = -(gaussianCurvature g (γ s) * j s) := by
        rw [hric (γ s) (hγ_mem s hs)]
        dsimp only [j', k]; ring
      rwa [heq] at h
    exact wronskian_zero_of_positive_sol hab hj_pos hy_d hy'_d hj_d hj'_d hya hyb
  · -- Zero closed-geodesic Morse index on [0, L]
    intro L γ hL hγ_mem hγ_per hγ_deriv y y' hy'_cont hy_d hy_per
    let k : ℝ → ℝ := fun s => κ (γ s)
    let k' : ℝ → ℝ := fun s => vecDeriv E1 κ (γ s)
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ_deriv s).continuousAt
    have hk_cont : ContinuousOn k (Set.Icc 0 L) :=
      hκ_sm.continuousOn.comp hγ_cont.continuousOn (fun s _ => hγ_mem s)
    have hk'_cont : ContinuousOn k' (Set.Icc 0 L) :=
      (contDiffOn_vecDeriv hU hE1_sm hκ_sm).continuousOn.comp hγ_cont.continuousOn (fun s _ => hγ_mem s)
    have hk_d : ∀ s ∈ Set.Icc 0 L, HasDerivAt k (k' s) s := by
      intro s _
      have hfd := (diffAt_of_contDiffOn hU hκ_sm (hγ_mem s)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt s (hγ_deriv s)
      rwa [← vecDeriv_eq_fderiv κ E1 (γ s)] at hc
    have hK_eq : ∀ s ∈ Set.Icc 0 L, gaussianCurvature g (γ s) = -(k' s + k s ^ 2) :=
      fun s _ => hric (γ s) (hγ_mem s)
    have hk_per : k L = k 0 := by
      dsimp only [k]
      have h0 : γ (0 + L) = γ 0 := hγ_per 0
      rw [zero_add] at h0
      rw [h0]
    exact picone_periodic_nonneg hL hk_cont hk'_cont hy'_cont hk_d hy_d hK_eq hk_per hy_per

end Part2_Universal2D

/-! ### Section 4: Explicit smooth metric for Van der Pol on $\mathbb{R}^2 \setminus \{0\}$ (Part 3) -/

section Part3_VanDerPol

private noncomputable def vdpU (p : ℝ × ℝ) : ℝ := p.1 * Real.exp (p.1 ^ 4)
private def vdpV (p : ℝ × ℝ) : ℝ := p.2 - p.1 ^ 3 + p.1
private noncomputable def vdpR2 (p : ℝ × ℝ) : ℝ := vdpU p ^ 2 + vdpV p ^ 2

private noncomputable def vdpAlpha (p : ℝ × ℝ) : ℝ :=
  Real.exp (p.1 ^ 4) * ((1 + 4 * p.1 ^ 4) * vdpV p + (3 * p.1 ^ 2 - 1) * p.1) / vdpR2 p

private noncomputable def vdpBeta (p : ℝ × ℝ) : ℝ :=
  -(vdpU p) / vdpR2 p

private lemma isOpen_puncturedPlane : IsOpen puncturedPlane :=
  isClosed_singleton.isOpen_compl

private lemma vdpR2_pos {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) : 0 < vdpR2 p := by
  have hne : p ≠ (0, 0) := hp
  dsimp only [vdpR2, vdpU, vdpV]
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := fun h => hne (Prod.ext hx h)
    rw [hx]; simp only [zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      sub_zero, add_zero, zero_add]
    exact sq_pos_of_ne_zero hy
  · have hu : p.1 * Real.exp (p.1 ^ 4) ≠ 0 := mul_ne_zero hx (Real.exp_pos _).ne'
    linarith [sq_pos_of_ne_zero hu, sq_nonneg (p.2 - p.1 ^ 3 + p.1)]

private lemma vdpOmegaV_pos {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) :
    0 < vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2 := by
  have hr2 := vdpR2_pos hp
  have hne : p ≠ (0, 0) := hp
  have hrew : vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2 =
      Real.exp (p.1 ^ 4) *
        ((1 + 4 * p.1 ^ 4) * vdpV p ^ 2 + (3 * p.1 ^ 2 - 1) * p.1 * vdpV p + p.1 ^ 2) / vdpR2 p := by
    dsimp only [vdpAlpha, vdpBeta, vdpU, vdpV, vanDerPol]
    field_simp [hr2.ne']; ring
  rw [hrew]
  refine div_pos (mul_pos (Real.exp_pos _) ?_) hr2
  -- Complete the square in v = vdpV p:
  -- 4 (1 + 4x⁴) Q = (2(1 + 4x⁴)v + (3x² - 1)x)² + x²(7x⁴ + 6x² + 3)
  have hfac : 0 < 4 * (1 + 4 * p.1 ^ 4) := by positivity
  have hsq_id : 4 * (1 + 4 * p.1 ^ 4) *
      ((1 + 4 * p.1 ^ 4) * vdpV p ^ 2 + (3 * p.1 ^ 2 - 1) * p.1 * vdpV p + p.1 ^ 2) =
      (2 * (1 + 4 * p.1 ^ 4) * vdpV p + (3 * p.1 ^ 2 - 1) * p.1) ^ 2 +
      p.1 ^ 2 * (7 * p.1 ^ 4 + 6 * p.1 ^ 2 + 3) := by ring
  have hprod_pos : 0 < 4 * (1 + 4 * p.1 ^ 4) *
      ((1 + 4 * p.1 ^ 4) * vdpV p ^ 2 + (3 * p.1 ^ 2 - 1) * p.1 * vdpV p + p.1 ^ 2) := by
    rw [hsq_id]
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := fun h => hne (Prod.ext hx h)
      have hv : vdpV p = p.2 := by simp [vdpV, hx]
      rw [hx, hv]
      have hterm : 2 * (1 + 4 * (0 : ℝ) ^ 4) * p.2 + (3 * (0 : ℝ) ^ 2 - 1) * 0 = 2 * p.2 := by ring
      rw [hterm]
      have h2y : 2 * p.2 ≠ 0 := mul_ne_zero (by norm_num) hy
      nlinarith [sq_pos_of_ne_zero h2y]
    · have hx2 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hx
      have hpoly : 3 ≤ 7 * p.1 ^ 4 + 6 * p.1 ^ 2 + 3 := by
        have h4 : 0 ≤ p.1 ^ 4 := by positivity
        nlinarith
      nlinarith [sq_nonneg (2 * (1 + 4 * p.1 ^ 4) * vdpV p + (3 * p.1 ^ 2 - 1) * p.1)]
  nlinarith

private lemma contDiffOn_vdpAlpha : ContDiffOn ℝ (⊤ : ℕ∞) vdpAlpha puncturedPlane := by
  have hx : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) puncturedPlane := contDiffOn_fst
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) puncturedPlane := contDiffOn_snd
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.exp (p.1 ^ 4)) puncturedPlane :=
    Real.contDiff_exp.comp_contDiffOn (hx.pow 4)
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) vdpU puncturedPlane := hx.mul hexp
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) vdpV puncturedPlane := (hy.sub (hx.pow 3)).add hx
  have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) vdpR2 puncturedPlane := (hu.pow 2).add (hv.pow 2)
  have hnum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => Real.exp (p.1 ^ 4) * ((1 + 4 * p.1 ^ 4) * vdpV p + (3 * p.1 ^ 2 - 1) * p.1))
      puncturedPlane :=
    hexp.mul (((contDiffOn_const.add (contDiffOn_const.mul (hx.pow 4))).mul hv).add
      (((contDiffOn_const.mul (hx.pow 2)).sub contDiffOn_const).mul hx))
  exact hnum.div hr2 (fun p hp => (vdpR2_pos hp).ne')

private lemma contDiffOn_vdpBeta : ContDiffOn ℝ (⊤ : ℕ∞) vdpBeta puncturedPlane := by
  have hx : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1) puncturedPlane := contDiffOn_fst
  have hy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2) puncturedPlane := contDiffOn_snd
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Real.exp (p.1 ^ 4)) puncturedPlane :=
    Real.contDiff_exp.comp_contDiffOn (hx.pow 4)
  have hu : ContDiffOn ℝ (⊤ : ℕ∞) vdpU puncturedPlane := hx.mul hexp
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) vdpV puncturedPlane := (hy.sub (hx.pow 3)).add hx
  have hr2 : ContDiffOn ℝ (⊤ : ℕ∞) vdpR2 puncturedPlane := (hu.pow 2).add (hv.pow 2)
  exact hu.neg.div hr2 (fun p hp => (vdpR2_pos hp).ne')

private lemma vdpOmega_closed {p : ℝ × ℝ} (hp : p ∈ puncturedPlane) :
    partialY vdpAlpha p = partialX vdpBeta p := by
  have hr2 := vdpR2_pos hp
  -- Compute partialY vdpAlpha p via 1D derivative along t ↦ (p.1, p.2 + t) at t = 0
  have hY : partialY vdpAlpha p =
      (Real.exp (p.1 ^ 4) * (1 + 4 * p.1 ^ 4) * (vdpU p ^ 2 - vdpV p ^ 2) +
        2 * vdpU p * vdpV p * (1 - 3 * p.1 ^ 2)) / vdpR2 p ^ 2 := by
    let cy : ℝ → ℝ × ℝ := fun t => (p.1, p.2 + t)
    have hcy : HasDerivAt cy (0, 1) 0 := by
      have h1 : HasDerivAt (fun _ : ℝ => p.1) 0 0 := hasDerivAt_const 0 p.1
      have h2 : HasDerivAt (fun t : ℝ => p.2 + t) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_add p.2
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun t => vdpAlpha (cy t)) (partialY vdpAlpha p) 0 := by
      have hfd := (diffAt_of_contDiffOn isOpen_puncturedPlane contDiffOn_vdpAlpha hp).hasFDerivAt
      have hfd' : HasFDerivAt vdpAlpha (fderiv ℝ vdpAlpha p) (cy 0) := by simpa [cy] using hfd
      exact hfd'.comp_hasDerivAt 0 hcy
    let ux : ℝ := Real.exp (p.1 ^ 4) * (1 + 4 * p.1 ^ 4)
    let vx : ℝ := 1 - 3 * p.1 ^ 2
    have hnum_d : HasDerivAt
        (fun t => Real.exp (p.1 ^ 4) * ((1 + 4 * p.1 ^ 4) * vdpV (cy t) + (3 * p.1 ^ 2 - 1) * p.1))
        ux 0 := by
      have hv_d : HasDerivAt (fun t => vdpV (cy t)) 1 0 := by
        have h : (fun t => vdpV (cy t)) = fun t => t + vdpV p := funext fun t => by
          simp only [vdpV, cy]; ring
        rw [h]; simpa using (hasDerivAt_id' (0 : ℝ)).add_const (vdpV p)
      have h1 := ((hv_d.const_mul (1 + 4 * p.1 ^ 4)).add_const ((3 * p.1 ^ 2 - 1) * p.1)).const_mul
        (Real.exp (p.1 ^ 4))
      have heq : Real.exp (p.1 ^ 4) * ((1 + 4 * p.1 ^ 4) * 1) = ux := by dsimp only [ux]; ring
      rwa [heq] at h1
    have hden_d : HasDerivAt (fun t => vdpR2 (cy t)) (2 * vdpV p) 0 := by
      have hv_d : HasDerivAt (fun t => vdpV (cy t)) 1 0 := by
        have h : (fun t => vdpV (cy t)) = fun t => t + vdpV p := funext fun t => by
          simp only [vdpV, cy]; ring
        rw [h]; simpa using (hasDerivAt_id' (0 : ℝ)).add_const (vdpV p)
      have hv2_d : HasDerivAt (fun t => vdpV (cy t) ^ 2) (2 * vdpV p) 0 := by
        have h := hv_d.fun_pow 2
        have hval : (2 : ℕ) * vdpV (cy 0) ^ (2 - 1) * 1 = 2 * vdpV p := by simp [vdpV, cy]
        rwa [hval] at h
      have h1 := hv2_d.const_add (vdpU p ^ 2)
      exact h1
    have hdiv := hnum_d.fun_div hden_d (by simpa [cy] using hr2.ne')
    have huniq := hcomp.unique hdiv
    rw [huniq]
    have hcy0 : cy 0 = p := by simp [cy]
    rw [hcy0]
    dsimp only [ux, vdpR2, vdpU, vdpV]
    field_simp [hr2.ne']; ring
  -- Compute partialX vdpBeta p via 1D derivative along t ↦ (p.1 + t, p.2) at t = 0
  have hX : partialX vdpBeta p =
      (Real.exp (p.1 ^ 4) * (1 + 4 * p.1 ^ 4) * (vdpU p ^ 2 - vdpV p ^ 2) +
        2 * vdpU p * vdpV p * (1 - 3 * p.1 ^ 2)) / vdpR2 p ^ 2 := by
    let cx : ℝ → ℝ × ℝ := fun t => (p.1 + t, p.2)
    have hcx : HasDerivAt cx (1, 0) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => p.1 + t) 1 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_add p.1
      have h2 : HasDerivAt (fun _ : ℝ => p.2) 0 0 := hasDerivAt_const 0 p.2
      exact h1.prodMk h2
    have hcomp : HasDerivAt (fun t => vdpBeta (cx t)) (partialX vdpBeta p) 0 := by
      have hfd := (diffAt_of_contDiffOn isOpen_puncturedPlane contDiffOn_vdpBeta hp).hasFDerivAt
      have hfd' : HasFDerivAt vdpBeta (fderiv ℝ vdpBeta p) (cx 0) := by simpa [cx] using hfd
      exact hfd'.comp_hasDerivAt 0 hcx
    let ux : ℝ := Real.exp (p.1 ^ 4) * (1 + 4 * p.1 ^ 4)
    let vx : ℝ := 1 - 3 * p.1 ^ 2
    have hx_d : HasDerivAt (fun t : ℝ => p.1 + t) 1 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_add p.1
    have hu_d : HasDerivAt (fun t => vdpU (cx t)) ux 0 := by
      have hx4 : HasDerivAt (fun t => (p.1 + t) ^ 4) (4 * p.1 ^ 3) 0 := by
        have h := hx_d.fun_pow 4
        have hval : (4 : ℕ) * (p.1 + 0) ^ (4 - 1) * 1 = 4 * p.1 ^ 3 := by ring
        rwa [hval] at h
      have hexp : HasDerivAt (fun t => Real.exp ((p.1 + t) ^ 4)) (Real.exp (p.1 ^ 4) * (4 * p.1 ^ 3)) 0 := by
        simpa using hx4.exp
      have hmul := hx_d.fun_mul hexp
      have heq : 1 * Real.exp ((p.1 + 0) ^ 4) + (p.1 + 0) * (Real.exp (p.1 ^ 4) * (4 * p.1 ^ 3)) = ux := by
        dsimp only [ux]; ring
      rwa [heq] at hmul
    have hv_d : HasDerivAt (fun t => vdpV (cx t)) vx 0 := by
      have hx3 : HasDerivAt (fun t => (p.1 + t) ^ 3) (3 * p.1 ^ 2) 0 := by
        have h := hx_d.fun_pow 3
        have hval : (3 : ℕ) * (p.1 + 0) ^ (3 - 1) * 1 = 3 * p.1 ^ 2 := by ring
        rwa [hval] at h
      have hsub := (hasDerivAt_const (0 : ℝ) p.2).fun_sub hx3
      have hadd := hsub.fun_add hx_d
      have heq : 0 - 3 * p.1 ^ 2 + 1 = vx := by dsimp only [vx]; ring
      rwa [heq] at hadd
    have hden_d : HasDerivAt (fun t => vdpR2 (cx t)) (2 * vdpU p * ux + 2 * vdpV p * vx) 0 := by
      have hu2 : HasDerivAt (fun t => vdpU (cx t) ^ 2) (2 * vdpU p * ux) 0 := by
        have h := hu_d.fun_pow 2
        have hval : (2 : ℕ) * vdpU (cx 0) ^ (2 - 1) * ux = 2 * vdpU p * ux := by simp [cx]
        rwa [hval] at h
      have hv2 : HasDerivAt (fun t => vdpV (cx t) ^ 2) (2 * vdpV p * vx) 0 := by
        have h := hv_d.fun_pow 2
        have hval : (2 : ℕ) * vdpV (cx 0) ^ (2 - 1) * vx = 2 * vdpV p * vx := by simp [cx]
        rwa [hval] at h
      exact hu2.fun_add hv2
    have hdiv := hu_d.fun_neg.fun_div hden_d (by simpa [cx] using hr2.ne')
    have huniq := hcomp.unique hdiv
    rw [huniq]
    have hcx0 : cx 0 = p := by simp [cx]
    rw [hcx0]
    dsimp only [ux, vx, vdpR2, vdpU, vdpV]
    field_simp [hr2.ne']; ring
  rw [hY, hX]

private noncomputable def vdpMetric : Metric2D puncturedPlane where
  g00 p := vdpAlpha p ^ 2 + p.1 ^ 2
  g01 p := vdpAlpha p * vdpBeta p + p.1 * vdpV p
  g11 p := vdpBeta p ^ 2 + vdpV p ^ 2
  smooth00 := (contDiffOn_vdpAlpha.pow 2).add (contDiffOn_fst.pow 2)
  smooth01 := (contDiffOn_vdpAlpha.mul contDiffOn_vdpBeta).add
    (contDiffOn_fst.mul ((contDiffOn_snd.sub (contDiffOn_fst.pow 3)).add contDiffOn_fst))
  smooth11 := (contDiffOn_vdpBeta.pow 2).add
    (((contDiffOn_snd.sub (contDiffOn_fst.pow 3)).add contDiffOn_fst).pow 2)
  pos00 p hp := by
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := fun h => hp (Prod.ext hx h)
      have ha : vdpAlpha p = 1 / p.2 := by
        dsimp only [vdpAlpha, vdpR2, vdpU, vdpV]
        rw [hx]
        simp only [zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
          zero_pow (by norm_num : 3 ≠ 0), Real.exp_zero, mul_zero, add_zero, sub_zero, one_mul]
        field_simp [hy]; ring
      rw [hx, ha]
      have h1 : (1 / p.2) ^ 2 > 0 := sq_pos_of_ne_zero (div_ne_zero one_ne_zero hy)
      linarith
    · linarith [sq_nonneg (vdpAlpha p), sq_pos_of_ne_zero hx]
  posDet p hp := by
    have hdet : (vdpAlpha p ^ 2 + p.1 ^ 2) * (vdpBeta p ^ 2 + vdpV p ^ 2) -
        (vdpAlpha p * vdpBeta p + p.1 * vdpV p) ^ 2 =
        (vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2) ^ 2 := by
      dsimp only [vdpV, vanDerPol]; ring
    rw [hdet]
    exact sq_pos_of_pos (vdpOmegaV_pos hp)

private lemma vdpMetric_isGeodesicField : IsGeodesicField vdpMetric vanDerPol := by
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) vanDerPol puncturedPlane :=
    (contDiffOn_snd.sub ((contDiffOn_fst.pow 3).sub contDiffOn_fst)).prodMk contDiffOn_fst.neg
  have hV_ne : ∀ p ∈ puncturedPlane, vanDerPol p ≠ (0, 0) := by
    intro p hp h0
    have h2 : -p.1 = 0 := congrArg Prod.snd h0
    have hx : p.1 = 0 := by linarith
    have h1 : p.2 - (p.1 ^ 3 - p.1) = 0 := congrArg Prod.fst h0
    have hy : p.2 = 0 := by rw [hx] at h1; linarith
    exact hp (Prod.ext hx hy)
  obtain ⟨hE1_sm, _, h11, _, _⟩ := orthonormal_frame_2D vdpMetric hV_sm hV_ne
  set E1 := unitTangent vdpMetric vanDerPol
  -- Key identity: g(E1, w) = ω(w) for all w ∈ ℝ² and all p ∈ puncturedPlane
  have hg_E1 : ∀ p ∈ puncturedPlane, ∀ w : ℝ × ℝ,
      metricInner vdpMetric p (E1 p) w = vdpAlpha p * w.1 + vdpBeta p * w.2 := by
    intro p hp w
    have hωV_pos := vdpOmegaV_pos hp
    have hVV : metricInner vdpMetric p (vanDerPol p) (vanDerPol p) =
        (vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2) ^ 2 := by
      dsimp only [metricInner, vdpMetric, vdpV, vanDerPol]; ring
    have hspd : Real.sqrt (metricInner vdpMetric p (vanDerPol p) (vanDerPol p)) =
        vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2 := by
      rw [hVV, Real.sqrt_sq hωV_pos.le]
    have hηV : p.1 * (vanDerPol p).1 + vdpV p * (vanDerPol p).2 = 0 := by
      dsimp only [vdpV, vanDerPol]; ring
    have hVw : metricInner vdpMetric p (vanDerPol p) w =
        (vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2) *
          (vdpAlpha p * w.1 + vdpBeta p * w.2) := by
      dsimp only [metricInner, vdpMetric]
      calc (vdpAlpha p ^ 2 + p.1 ^ 2) * (vanDerPol p).1 * w.1 +
            (vdpAlpha p * vdpBeta p + p.1 * vdpV p) *
              ((vanDerPol p).1 * w.2 + (vanDerPol p).2 * w.1) +
            (vdpBeta p ^ 2 + vdpV p ^ 2) * (vanDerPol p).2 * w.2
          = (vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2) *
              (vdpAlpha p * w.1 + vdpBeta p * w.2) +
            (p.1 * (vanDerPol p).1 + vdpV p * (vanDerPol p).2) * (p.1 * w.1 + vdpV p * w.2) := by ring
        _ = (vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2) *
              (vdpAlpha p * w.1 + vdpBeta p * w.2) := by rw [hηV, zero_mul, add_zero]
    have hE1_eq : E1 p = (vdpAlpha p * (vanDerPol p).1 + vdpBeta p * (vanDerPol p).2)⁻¹ • vanDerPol p := by
      ext <;> simp [E1, unitTangent, hspd, div_eq_inv_mul]
    rw [hE1_eq, metricInner_smul_left, hVw, ← mul_assoc, inv_mul_cancel₀ hωV_pos.ne', one_mul]
  -- ω(E1) = 1 everywhere on puncturedPlane
  have hωE1 : ∀ q ∈ puncturedPlane, vdpAlpha q * (E1 q).1 + vdpBeta q * (E1 q).2 = 1 := by
    intro q hq
    rw [← hg_E1 q hq (E1 q), h11 q hq]
  -- Check g(∇_{E1} E1, W) = 0 for W = (1, 0) and W = (0, 1)
  have hzero_const : ∀ (W : ℝ × ℝ → ℝ × ℝ), (∃ c : ℝ × ℝ, W = fun _ => c) →
      ∀ p ∈ puncturedPlane, metricInner vdpMetric p (covDeriv2D vdpMetric E1 E1 p) (W p) = 0 := by
    intro W ⟨c, hW⟩ p hp
    have hW_sm : ContDiffOn ℝ (⊤ : ℕ∞) W puncturedPlane := by rw [hW]; exact contDiffOn_const
    have hcompat := covDeriv2D_metric_compat isOpen_puncturedPlane vdpMetric hE1_sm hW_sm (A := E1) hp
    have hcompat2 := covDeriv2D_metric_compat isOpen_puncturedPlane vdpMetric hE1_sm hE1_sm (A := W) hp
    have hW11 : vecDeriv W (fun q => metricInner vdpMetric q (E1 q) (E1 q)) p = 0 := by
      rw [vecDeriv_congr_open isOpen_puncturedPlane h11 W hp, vecDeriv_const]
    rw [hW11, metricInner_symm vdpMetric p (E1 p)] at hcompat2
    have hW_E1 : metricInner vdpMetric p (E1 p) (covDeriv2D vdpMetric W E1 p) = 0 := by
      rw [metricInner_symm]; linarith
    have htors := covDeriv2D_torsion_free vdpMetric E1 W p
    have hcov_EW : covDeriv2D vdpMetric E1 W p = covDeriv2D vdpMetric W E1 p + lieBracket2D E1 W p :=
      sub_eq_iff_eq_add'.mp htors
    have hg_br : metricInner vdpMetric p (E1 p) (covDeriv2D vdpMetric E1 W p) =
        vdpAlpha p * (lieBracket2D E1 W p).1 + vdpBeta p * (lieBracket2D E1 W p).2 := by
      rw [hcov_EW, metricInner_add_right, hW_E1, zero_add, hg_E1 p hp]
    have hbr_eq : lieBracket2D E1 W p =
        (-vecDeriv W (fun q => (E1 q).1) p, -vecDeriv W (fun q => (E1 q).2) p) := by
      rw [hW]
      simp [lieBracket2D, vecDeriv_const]
    have hE1_1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E1 q).1) puncturedPlane := contDiffOn_fst_comp hE1_sm
    have hE1_2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (E1 q).2) puncturedPlane := contDiffOn_snd_comp hE1_sm
    have hWω : vecDeriv W (fun q => vdpAlpha q * (E1 q).1 + vdpBeta q * (E1 q).2) p = 0 := by
      rw [vecDeriv_congr_open isOpen_puncturedPlane hωE1 W hp, vecDeriv_const]
    rw [vecDeriv_add isOpen_puncturedPlane (contDiffOn_vdpAlpha.mul hE1_1)
        (contDiffOn_vdpBeta.mul hE1_2) W hp,
      vecDeriv_mul isOpen_puncturedPlane contDiffOn_vdpAlpha hE1_1 W hp,
      vecDeriv_mul isOpen_puncturedPlane contDiffOn_vdpBeta hE1_2 W hp] at hWω
    have hE1_gEW : vecDeriv E1 (fun q => metricInner vdpMetric q (E1 q) (W q)) p =
        c.1 * vecDeriv E1 vdpAlpha p + c.2 * vecDeriv E1 vdpBeta p := by
      rw [vecDeriv_congr_open isOpen_puncturedPlane (fun q hq => by rw [hg_E1 q hq (W q), hW]) E1 hp,
        vecDeriv_add isOpen_puncturedPlane (contDiffOn_vdpAlpha.mul contDiffOn_const)
          (contDiffOn_vdpBeta.mul contDiffOn_const) E1 hp,
        vecDeriv_mul isOpen_puncturedPlane contDiffOn_vdpAlpha contDiffOn_const E1 hp,
        vecDeriv_mul isOpen_puncturedPlane contDiffOn_vdpBeta contDiffOn_const E1 hp,
        vecDeriv_const, vecDeriv_const]
      ring
    have hcl := vdpOmega_closed hp
    have hcalc : metricInner vdpMetric p (covDeriv2D vdpMetric E1 E1 p) (W p) =
        c.1 * vecDeriv E1 vdpAlpha p + c.2 * vecDeriv E1 vdpBeta p -
        (vdpAlpha p * (-vecDeriv W (fun q => (E1 q).1) p) +
         vdpBeta p * (-vecDeriv W (fun q => (E1 q).2) p)) := by
      rw [← hE1_gEW, hcompat, hg_br, hbr_eq]; ring
    rw [hcalc]
    have hWα : vecDeriv W vdpAlpha p = c.1 * partialX vdpAlpha p + c.2 * partialY vdpAlpha p := by
      rw [hW]; rfl
    have hWβ : vecDeriv W vdpBeta p = c.1 * partialX vdpBeta p + c.2 * partialY vdpBeta p := by
      rw [hW]; rfl
    have hE1α : vecDeriv E1 vdpAlpha p = (E1 p).1 * partialX vdpAlpha p + (E1 p).2 * partialY vdpAlpha p := rfl
    have hE1β : vecDeriv E1 vdpBeta p = (E1 p).1 * partialX vdpBeta p + (E1 p).2 * partialY vdpBeta p := rfl
    rw [hWα, hWβ] at hWω
    rw [hE1α, hE1β, hcl]
    rw [hcl] at hWω
    linarith
  intro p hp
  have h0 := hzero_const (fun _ => (1, 0)) ⟨(1, 0), rfl⟩ p hp
  have h1 := hzero_const (fun _ => (0, 1)) ⟨(0, 1), rfl⟩ p hp
  dsimp only [metricInner] at h0 h1
  set w := covDeriv2D vdpMetric E1 E1 p
  have hw0 : vdpMetric.g00 p * w.1 + vdpMetric.g01 p * w.2 = 0 := by linarith
  have hw1 : vdpMetric.g01 p * w.1 + vdpMetric.g11 p * w.2 = 0 := by linarith
  have hdet_ne : vdpMetric.g00 p * vdpMetric.g11 p - vdpMetric.g01 p ^ 2 ≠ 0 :=
    (vdpMetric.posDet p hp).ne'
  have hp1 : (vdpMetric.g00 p * vdpMetric.g11 p - vdpMetric.g01 p ^ 2) * w.1 = 0 := by
    linear_combination vdpMetric.g11 p * hw0 - vdpMetric.g01 p * hw1
  have hp2 : (vdpMetric.g00 p * vdpMetric.g11 p - vdpMetric.g01 p ^ 2) * w.2 = 0 := by
    linear_combination vdpMetric.g00 p * hw1 - vdpMetric.g01 p * hw0
  exact Prod.ext ((mul_eq_zero.mp hp1).resolve_left hdet_ne)
    ((mul_eq_zero.mp hp2).resolve_left hdet_ne)

private lemma part3_vdp :
    ∃ g : Metric2D puncturedPlane,
      IsGeodesicField g vanDerPol ∧
      (∀ (a b : ℝ) (γ : ℝ → ℝ × ℝ), a < b →
        (∀ s ∈ Set.Icc a b, γ s ∈ puncturedPlane) →
        (∀ s ∈ Set.Icc a b, HasDerivAt γ (unitTangent g vanDerPol (γ s)) s) →
        ∀ (y y' : ℝ → ℝ),
          (∀ s ∈ Set.Icc a b, HasDerivAt y (y' s) s) →
          (∀ s ∈ Set.Icc a b, HasDerivAt y' (-(gaussianCurvature g (γ s) * y s)) s) →
          y a = 0 → y b = 0 → ∀ s ∈ Set.Icc a b, y s = 0) := by
  have hV_sm : ContDiffOn ℝ (⊤ : ℕ∞) vanDerPol puncturedPlane :=
    (contDiffOn_snd.sub ((contDiffOn_fst.pow 3).sub contDiffOn_fst)).prodMk contDiffOn_fst.neg
  have hV_ne : ∀ p ∈ puncturedPlane, vanDerPol p ≠ (0, 0) := by
    intro p hp h0
    have h2 : -p.1 = 0 := congrArg Prod.snd h0
    have hx : p.1 = 0 := by linarith
    have h1 : p.2 - (p.1 ^ 3 - p.1) = 0 := congrArg Prod.fst h0
    have hy : p.2 = 0 := by rw [hx] at h1; linarith
    exact hp (Prod.ext hx hy)
  exact ⟨vdpMetric, vdpMetric_isGeodesicField,
    (part2_universal_2D puncturedPlane isOpen_puncturedPlane vanDerPol hV_sm hV_ne
      vdpMetric vdpMetric_isGeodesicField).1⟩

end Part3_VanDerPol

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_439319.main :=
  ⟨OMA.part1_berger_S3, OMA.part2_universal_2D, OMA.part3_vdp⟩
