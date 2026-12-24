import OMAStatements.S_mo_479019
import Mathlib

-- Credit: @pankajarm
-- Proof: theta2^4, theta3^4, theta4^4 via jacobiTheta2; (theta2^8+theta3^8+theta4^8)/2 and
-- (theta3^4-theta2^4-theta4^4)^2 are level-one weight-4 modular forms, hence multiples of E4.

open Complex Real Filter Topology ModularForm SlashInvariantForm MatrixGroups
open UpperHalfPlane hiding I im

namespace X183A

noncomputable def t3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ
noncomputable def t4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ
noncomputable def t2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

lemma J_add_one (z τ : ℂ) : jacobiTheta₂ z (τ + 1) = jacobiTheta₂ (z + 1 / 2) τ := by
  refine tsum_congr (fun n ↦ ?_)
  simp only [jacobiTheta₂_term]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have h : (n : ℂ) ^ 2 = n + 2 * m := by
    have : n ^ 2 = n + 2 * m := by rw [sq]; linarith [hm]
    exact_mod_cast this
  have e1 : 2 * π * I * n * z + π * I * n ^ 2 * (τ + 1)
      = (2 * π * I * n * (z + 1 / 2) + π * I * n ^ 2 * τ) + (m : ℂ) * (2 * π * I) := by
    rw [mul_add (π * I * (n:ℂ) ^ 2), h]; ring
  rw [e1, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma t3_add_one (τ : ℂ) : t3 (τ + 1) = t4 τ := by
  simp [t3, t4, J_add_one]

lemma t4_add_one (τ : ℂ) : t4 (τ + 1) = t3 τ := by
  simp only [t3, t4, J_add_one]
  rw [show (1 / 2 + 1 / 2 : ℂ) = 0 + 1 by norm_num, jacobiTheta₂_add_left]

lemma t2_add_one (τ : ℂ) : t2 (τ + 1) = cexp (π * I / 4) * t2 τ := by
  simp only [t2, J_add_one]
  rw [show (τ + 1) / 2 + 1 / 2 = τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    show π * I * (τ + 1) / 4 = π * I / 4 + π * I * τ / 4 by ring, Complex.exp_add]
  ring

lemma t2_add_one_pow (τ : ℂ) : t2 (τ + 1) ^ 4 = - t2 τ ^ 4 := by
  rw [t2_add_one, mul_pow, ← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (π * I / 4) = π * I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]; ring

lemma s_pow (τ : ℂ) : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 4 = - τ ^ 2 := by
  have h : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
    rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow _ two_ne_zero
  rw [show 4 = 2 * 2 by rfl, pow_mul, h]; ring_nf; rw [I_sq]; ring

lemma s_ne (τ : ℂ) (hτ : τ ≠ 0) : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff, not_and_or]
  exact Or.inl <| mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ

lemma t3_S (τ : ℂ) (hτ : τ ≠ 0) : t3 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * t3 τ := by
  have h := jacobiTheta₂_functional_equation 0 τ
  simp only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Complex.exp_zero, mul_one] at h
  unfold t3; rw [h]; field_simp [s_ne τ hτ]

lemma t4_S (τ : ℂ) (hτ : τ ≠ 0) : t4 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * t2 τ := by
  have h := jacobiTheta₂_functional_equation (τ / 2) τ
  rw [show τ / 2 / τ = 1 / 2 by field_simp] at h
  unfold t4 t2; rw [h]
  have e : cexp (-π * I * (τ / 2) ^ 2 / τ) = (cexp (π * I * τ / 4))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; field_simp; ring
  rw [e]
  have h1 := s_ne τ hτ
  have h2 := Complex.exp_ne_zero (π * I * τ / 4)
  field_simp

lemma t2_S (τ : ℂ) (hτ : τ ≠ 0) : t2 (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * t4 τ := by
  have h := jacobiTheta₂_functional_equation (1 / 2) τ
  unfold t4 t2; rw [h]
  rw [show -1 / τ / 2 = -(1 / 2 / τ) by ring, jacobiTheta₂_neg_left]
  have e : cexp (π * I * (-1 / τ) / 4) = cexp (-π * I * (1 / 2) ^ 2 / τ) := by
    congr 1; field_simp; ring
  rw [e]; field_simp [s_ne τ hτ]

lemma t3_diff (τ : ℂ) (hτ : 0 < τ.im) : DifferentiableAt ℂ t3 τ :=
  differentiableAt_jacobiTheta₂_snd 0 hτ

lemma t4_diff (τ : ℂ) (hτ : 0 < τ.im) : DifferentiableAt ℂ t4 τ :=
  differentiableAt_jacobiTheta₂_snd _ hτ

lemma t2_diff (τ : ℂ) (hτ : 0 < τ.im) : DifferentiableAt ℂ t2 τ := by
  have h1 : DifferentiableAt ℂ (fun σ : ℂ => (σ / 2, σ)) τ :=
    (differentiableAt_id.div_const 2).prodMk differentiableAt_id
  have h2 : DifferentiableAt ℂ (fun σ : ℂ => jacobiTheta₂ (σ / 2) σ) τ :=
    DifferentiableAt.comp (f := fun σ : ℂ => (σ / 2, σ)) τ
      (hasFDerivAt_jacobiTheta₂ (τ / 2) hτ).differentiableAt h1
  have h3 : DifferentiableAt ℂ (fun σ : ℂ => cexp (π * I * σ / 4)) τ := by fun_prop
  exact h3.mul h2

lemma tendsto_im_coe : Tendsto (fun z : ℍ => (z : ℂ)) atImInfty (comap im atTop) := by
  rw [tendsto_comap_iff]; exact tendsto_comap

lemma tendsto_im_coe_add : Tendsto (fun z : ℍ => (z : ℂ) + 1) atImInfty (comap im atTop) := by
  rw [tendsto_comap_iff]
  have : (im ∘ fun z : ℍ => (z : ℂ) + 1) = fun z : ℍ => z.im := by
    funext z; simp
  rw [this]; exact tendsto_comap

lemma exp_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun z : ℍ => rexp (-c * z.im)) atImInfty (𝓝 0) := by
  have : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
  have h2 : Tendsto (fun y : ℝ => rexp (-c * y)) atTop (𝓝 0) := by
    have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
    simpa [Function.comp_def] using this
  exact h2.comp this

lemma theta_tendsto (g : ℍ → ℂ) (hg : Tendsto g atImInfty (comap im atTop)) :
    Tendsto (fun z => jacobiTheta (g z)) atImInfty (𝓝 1) := by
  have h := (isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto hg)
  have h2 : Tendsto (fun z : ℍ => rexp (-π * (g z).im)) atImInfty (𝓝 0) := by
    have : Tendsto (fun z : ℍ => (g z).im) atImInfty atTop := tendsto_comap_iff.mp hg
    have h3 : Tendsto (fun y : ℝ => rexp (-π * y)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr Real.pi_pos))
      simpa [Function.comp_def] using this
    exact h3.comp this
  have h4 := h.trans_tendsto h2
  simpa using h4.add_const 1

lemma t3_tendsto : Tendsto (fun z : ℍ => t3 z) atImInfty (𝓝 1) := by
  have := theta_tendsto _ tendsto_im_coe
  simpa [t3, jacobiTheta_eq_jacobiTheta₂] using this

lemma t3_add_one' (τ : ℂ) : jacobiTheta₂ 0 (τ + 1) = jacobiTheta₂ (1 / 2) τ := by
  refine tsum_congr (fun n ↦ ?_)
  simp only [jacobiTheta₂_term]
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have h : (n : ℂ) ^ 2 = n + 2 * m := by
    have : n ^ 2 = n + 2 * m := by rw [sq]; linarith [hm]
    exact_mod_cast this
  have e1 : 2 * π * I * n * 0 + π * I * n ^ 2 * (τ + 1)
      = (2 * π * I * n * (1 / 2) + π * I * n ^ 2 * τ) + (m : ℂ) * (2 * π * I) := by
    rw [mul_add (π * I * (n:ℂ) ^ 2), h]; ring
  rw [e1, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

lemma t4_tendsto : Tendsto (fun z : ℍ => t4 z) atImInfty (𝓝 1) := by
  have := theta_tendsto _ tendsto_im_coe_add
  simpa [t4, jacobiTheta_eq_jacobiTheta₂, t3_add_one'] using this

lemma norm_term_half (n : ℤ) (τ : ℂ) :
    ‖jacobiTheta₂_term n (τ / 2) τ‖ = rexp (-π * τ.im * ((n : ℝ) ^ 2 + n)) := by
  rw [norm_jacobiTheta₂_term]; congr 1; simp; ring

lemma nsq_nonneg (n : ℤ) : (0 : ℝ) ≤ (n : ℝ) ^ 2 + n := by
  have : (0 : ℤ) ≤ n ^ 2 + n := by nlinarith [sq_nonneg (2 * n + 1)]
  exact_mod_cast this

lemma J_half_bound (τ : ℂ) (hτ : 1 ≤ τ.im) :
    ‖jacobiTheta₂ (τ / 2) τ‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (I / 2) I‖ := by
  have hs : Summable (fun n : ℤ => ‖jacobiTheta₂_term n (I / 2) I‖) :=
    ((summable_jacobiTheta₂_term_iff _ _).mpr (by simp)).norm
  refine tsum_of_norm_bounded hs.hasSum (fun n => ?_)
  rw [norm_term_half, norm_term_half]
  apply Real.exp_le_exp.mpr
  have := nsq_nonneg n
  simp only [Complex.I_im]
  have hp := Real.pi_pos
  nlinarith [mul_le_mul_of_nonneg_left hτ (mul_nonneg hp.le this)]

lemma t2_tendsto : Tendsto (fun z : ℍ => t2 z) atImInfty (𝓝 0) := by
  set C := ∑' n : ℤ, ‖jacobiTheta₂_term n (I / 2) I‖
  have hb : ∀ᶠ z : ℍ in atImInfty, ‖t2 z‖ ≤ rexp (-(π / 4) * z.im) * C := by
    have : ∀ᶠ z : ℍ in atImInfty, 1 ≤ z.im := by
      have : Tendsto (fun z : ℍ => z.im) atImInfty atTop := tendsto_comap
      exact this.eventually_ge_atTop 1
    filter_upwards [this] with z hz
    rw [t2, norm_mul]
    gcongr
    · rw [Complex.norm_exp]; apply le_of_eq; congr 1
      simp; ring
    · exact J_half_bound _ hz
  have h0 : Tendsto (fun z : ℍ => rexp (-(π / 4) * z.im) * C) atImInfty (𝓝 0) := by
    simpa using (exp_tendsto (π / 4) (by positivity)).mul_const C
  exact squeeze_zero_norm' hb h0

end X183A
namespace X183B

lemma slash_S_of (P : ℂ → ℂ) (hS : ∀ τ : ℂ, τ ≠ 0 → P (-1 / τ) = τ ^ 4 * P τ) :
    ((fun z : ℍ => P z) ∣[(4 : ℤ)] ModularGroup.S) = (fun z : ℍ => P z) := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  show P ((-(z : ℂ))⁻¹) * _ = _
  rw [show (-(z : ℂ))⁻¹ = -1 / (z : ℂ) by field_simp, hS _ hz]
  rw [zpow_neg, show ((4 : ℤ)) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast]
  field_simp

lemma slash_T_of (P : ℂ → ℂ) (hT : ∀ τ : ℂ, P (τ + 1) = P τ) :
    ((fun z : ℍ => P z) ∣[(4 : ℤ)] ModularGroup.T) = (fun z : ℍ => P z) := by
  ext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have : denom ModularGroup.T z = 1 := by
    rw [denom]; simp [Matrix.SpecialLinearGroup.toGL]
  simp [this, UpperHalfPlane.coe_vadd, add_comm, hT]

noncomputable def mkMF (P : ℂ → ℂ) (hS : ∀ τ : ℂ, τ ≠ 0 → P (-1 / τ) = τ ^ 4 * P τ)
    (hT : ∀ τ : ℂ, P (τ + 1) = P τ) (hD : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ P τ)
    (hB : IsBoundedAtImInfty (fun z : ℍ => P z)) : ModularForm 𝒮ℒ 4 where
  toFun := fun z : ℍ => P z
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (slash_S_of P hS) (slash_T_of P hT) A
  holo' := by
    intro τ
    exact (hD τ τ.2).mdifferentiableAt.comp τ (mdifferentiable_coe τ)
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (slash_S_of P hS) (slash_T_of P hT)]
    exact hB

lemma mkMF_apply (P : ℂ → ℂ) hS hT hD hB (z : ℍ) : mkMF P hS hT hD hB z = P z := rfl

lemma eq_smul_E4 (f : ModularForm 𝒮ℒ 4) : ∃ c : ℂ, c • E₄ = f := by
  have h1 : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.finrank_eq_of_rank_eq levelOne_weight_four_rank_one
  exact (finrank_eq_one_iff_of_nonzero' E₄ (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩)).mp h1 f

end X183B

namespace X183B
open X183A

lemma E4_tendsto : Tendsto (fun z : ℍ => E₄ z) atImInfty (𝓝 1) := by
  have ha := ModularFormClass.analyticAt_cuspFunction_zero (f := E₄) one_pos
    one_mem_strictPeriods_SL
  have hc := UpperHalfPlane.qExpansion_coeff_zero one_pos ha
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
  rw [EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩] at hc
  obtain ⟨c, hc0, hO⟩ := ModularFormClass.exp_decay_sub_atImInfty' E₄
  have h2 := hO.trans_tendsto (exp_tendsto c hc0)
  rw [hc]
  simpa using h2.add_const (valueAtInfty (E₄ : ℍ → ℂ))

noncomputable def Ac (τ : ℂ) : ℂ := t2 τ ^ 4
noncomputable def Bc (τ : ℂ) : ℂ := t3 τ ^ 4
noncomputable def Cc (τ : ℂ) : ℂ := t4 τ ^ 4

noncomputable def Gc (τ : ℂ) : ℂ := (Ac τ ^ 2 + Bc τ ^ 2 + Cc τ ^ 2) / 2
noncomputable def Hc (τ : ℂ) : ℂ := (Bc τ - Ac τ - Cc τ) ^ 2

lemma A_S (τ : ℂ) (hτ : τ ≠ 0) : Ac (-1 / τ) = -τ ^ 2 * Cc τ := by
  rw [Ac, Cc, t2_S τ hτ, mul_pow, s_pow]
lemma B_S (τ : ℂ) (hτ : τ ≠ 0) : Bc (-1 / τ) = -τ ^ 2 * Bc τ := by
  rw [Bc, Bc, t3_S τ hτ, mul_pow, s_pow]
lemma C_S (τ : ℂ) (hτ : τ ≠ 0) : Cc (-1 / τ) = -τ ^ 2 * Ac τ := by
  rw [Ac, Cc, t4_S τ hτ, mul_pow, s_pow]

lemma Gc_S (τ : ℂ) (hτ : τ ≠ 0) : Gc (-1 / τ) = τ ^ 4 * Gc τ := by
  rw [Gc, Gc, A_S τ hτ, B_S τ hτ, C_S τ hτ]; ring
lemma Hc_S (τ : ℂ) (hτ : τ ≠ 0) : Hc (-1 / τ) = τ ^ 4 * Hc τ := by
  rw [Hc, Hc, A_S τ hτ, B_S τ hτ, C_S τ hτ]; ring

lemma Gc_T (τ : ℂ) : Gc (τ + 1) = Gc τ := by
  simp only [Gc, Ac, Bc, Cc, t2_add_one_pow, t3_add_one, t4_add_one]; ring
lemma Hc_T (τ : ℂ) : Hc (τ + 1) = Hc τ := by
  simp only [Hc, Ac, Bc, Cc, t2_add_one_pow, t3_add_one, t4_add_one]; ring

lemma Gc_D (τ : ℂ) (hτ : 0 < τ.im) : DifferentiableAt ℂ Gc τ := by
  have h2 := t2_diff τ hτ; have h3 := t3_diff τ hτ; have h4 := t4_diff τ hτ
  unfold Gc Ac Bc Cc; fun_prop
lemma Hc_D (τ : ℂ) (hτ : 0 < τ.im) : DifferentiableAt ℂ Hc τ := by
  have h2 := t2_diff τ hτ; have h3 := t3_diff τ hτ; have h4 := t4_diff τ hτ
  unfold Hc Ac Bc Cc; fun_prop

lemma Gc_lim : Tendsto (fun z : ℍ => Gc z) atImInfty (𝓝 1) := by
  have := ((((t2_tendsto.pow 4).pow 2).add ((t3_tendsto.pow 4).pow 2)).add
    ((t4_tendsto.pow 4).pow 2)).div_const 2
  simp only [Gc, Ac, Bc, Cc]; convert this using 2; norm_num
lemma Hc_lim : Tendsto (fun z : ℍ => Hc z) atImInfty (𝓝 0) := by
  have := (((t3_tendsto.pow 4).sub (t2_tendsto.pow 4)).sub (t4_tendsto.pow 4)).pow 2
  simp only [Hc, Ac, Bc, Cc]; convert this using 2; norm_num

lemma Gc_B : IsBoundedAtImInfty (fun z : ℍ => Gc z) := Gc_lim.isBigO_one ℝ
lemma Hc_B : IsBoundedAtImInfty (fun z : ℍ => Hc z) := Hc_lim.isBigO_one ℝ

lemma coeff_of_lim (P : ℂ → ℂ) (hS : ∀ τ : ℂ, τ ≠ 0 → P (-1 / τ) = τ ^ 4 * P τ)
    (hT : ∀ τ : ℂ, P (τ + 1) = P τ) (hD : ∀ τ : ℂ, 0 < τ.im → DifferentiableAt ℂ P τ)
    (hB : IsBoundedAtImInfty (fun z : ℍ => P z)) (L : ℂ) (hL : Tendsto (fun z : ℍ => P z) atImInfty (𝓝 L)) :
    ∀ z : ℍ, P z = L * E₄ z := by
  obtain ⟨c, hc⟩ := eq_smul_E4 (mkMF P hS hT hD hB)
  have hz : ∀ z : ℍ, P z = c * E₄ z := by
    intro z
    have := congrArg (fun f : ModularForm 𝒮ℒ 4 => f z) hc
    simp only [mkMF_apply] at this
    exact this.symm
  have h1 : Tendsto (fun z : ℍ => P z) atImInfty (𝓝 (c * 1)) := by
    simp_rw [hz]; exact E4_tendsto.const_mul c
  have : L = c := by rw [mul_one] at h1; exact tendsto_nhds_unique hL h1
  subst this; exact hz

lemma Gc_eq (z : ℍ) : Gc z = E₄ z := by
  simpa using coeff_of_lim Gc Gc_S Gc_T Gc_D Gc_B 1 Gc_lim z
lemma Hc_eq (z : ℍ) : Hc z = 0 := by
  simpa using coeff_of_lim Hc Hc_S Hc_T Hc_D Hc_B 0 Hc_lim z

lemma jacobi_id (z : ℍ) : Bc z = Ac z + Cc z := by
  have := Hc_eq z; rw [Hc, sq_eq_zero_iff] at this; linear_combination this

lemma key (z : ℍ) : Bc z ^ 2 - Bc z * Ac z + Ac z ^ 2 = E₄ z := by
  rw [← Gc_eq, Gc, jacobi_id]; ring

end X183B

namespace X183E
open X183A X183B
open scoped ArithmeticFunction.sigma

lemma tau_im (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    0 < (((-Real.log q / π : ℝ) : ℂ) * I).im := by
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_zero, add_zero, mul_one]
  have := Real.log_neg hq hq1
  have := Real.pi_pos
  apply div_pos <;> linarith

lemma pi_t (q : ℝ) : (π : ℂ) * ((-Real.log q / π : ℝ) : ℂ) = - (Real.log q : ℂ) := by
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp

lemma theta3_eq (q : ℝ) (hq : 0 < q) :
    ((OMA.S_mo_479019.theta3 q : ℝ) : ℂ) = t3 (((-Real.log q / π : ℝ) : ℂ) * I) := by
  rw [OMA.S_mo_479019.theta3, Complex.ofReal_tsum, t3, jacobiTheta₂]
  refine tsum_congr (fun n => ?_)
  rw [jacobiTheta₂_term, ← Real.rpow_intCast, Real.rpow_def_of_pos hq, Complex.ofReal_exp]
  congr 1
  have h := pi_t q
  have e : 2 * ↑π * I * ↑n * 0 + ↑π * I * ↑n ^ 2 * (↑(-Real.log q / π) * I)
      = (π * ((-Real.log q / π : ℝ) : ℂ)) * (I * I) * n ^ 2 := by ring
  rw [e, h, Complex.I_mul_I]; push_cast; ring

lemma theta2_eq (q : ℝ) (hq : 0 < q) :
    ((OMA.S_mo_479019.theta2 q : ℝ) : ℂ) = t2 (((-Real.log q / π : ℝ) : ℂ) * I) := by
  rw [OMA.S_mo_479019.theta2, Complex.ofReal_tsum, t2, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [jacobiTheta₂_term, Real.rpow_def_of_pos hq, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have h := pi_t q
  have e : ↑π * I * (↑(-Real.log q / π) * I) / 4 + (2 * ↑π * I * ↑n * (↑(-Real.log q / π) * I / 2)
      + ↑π * I * ↑n ^ 2 * (↑(-Real.log q / π) * I))
      = (π * ((-Real.log q / π : ℝ) : ℂ)) * (I * I) * ((n : ℂ) + 1 / 2) ^ 2 := by ring
  rw [e, h, Complex.I_mul_I]; push_cast; ring

lemma theta3_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1) : 0 < OMA.S_mo_479019.theta3 q := by
  have hs : Summable (fun n : ℤ => q ^ (n ^ 2)) := by
    have h1 := (summable_jacobiTheta₂_term_iff 0 (((-Real.log q / π : ℝ) : ℂ) * I)).mpr
      (tau_im q hq hq1)
    have h2 : Summable (fun n : ℤ => ((q ^ (n ^ 2) : ℝ) : ℂ)) := by
      refine h1.congr (fun n => ?_)
      rw [← Real.rpow_intCast, Real.rpow_def_of_pos hq, Complex.ofReal_exp, jacobiTheta₂_term]
      congr 1
      have e : 2 * ↑π * I * ↑n * 0 + ↑π * I * ↑n ^ 2 * (↑(-Real.log q / π) * I)
          = (π * ((-Real.log q / π : ℝ) : ℂ)) * (I * I) * n ^ 2 := by ring
      rw [e, pi_t q, Complex.I_mul_I]; push_cast; ring
    exact Complex.summable_ofReal.mp h2
  rw [OMA.S_mo_479019.theta3]
  exact hs.tsum_pos (fun n => zpow_nonneg hq.le _) 0 (by simp)

lemma E4_val (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    E₄ ⟨((-Real.log q / π : ℝ) : ℂ) * I, tau_im q hq hq1⟩ =
      1 + 240 * ∑' n : ℕ+, (σ 3 n : ℂ) * ((q : ℂ) ^ 2) ^ (n : ℕ) := by
  have h := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
    ⟨((-Real.log q / π : ℝ) : ℂ) * I, tau_im q hq hq1⟩
  have hb : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  have hexp : cexp (2 * π * I * (((-Real.log q / π : ℝ) : ℂ) * I)) = (q : ℂ) ^ 2 := by
    have e : 2 * π * I * (((-Real.log q / π : ℝ) : ℂ) * I)
        = 2 * ((π * ((-Real.log q / π : ℝ) : ℂ)) * (I * I)) := by ring
    rw [UpperHalfPlane.coe_mk] at *
    rw [e, pi_t q, Complex.I_mul_I, show (2 : ℂ) * (-(Real.log q : ℂ) * -1) = ((2 : ℕ) : ℂ) * Real.log q by push_cast; ring,
      Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]
  simp only [zpow_natCast] at h
  rw [hexp, hb] at h
  rw [show (E₄ : ℍ → ℂ) = E (by norm_num : 3 ≤ 4) from rfl, h]
  push_cast; ring

lemma rhs_eq (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (2 * (n + 1)) / (1 - q ^ (2 * (n + 1))) =
      ∑' n : ℕ+, (σ 3 n : ℝ) * (q ^ 2) ^ (n : ℕ) := by
  have hr : ‖q ^ 2‖ < 1 := by
    rw [norm_pow, Real.norm_of_nonneg hq.le]; nlinarith
  rw [← tsum_pow_div_one_sub_eq_tsum_sigma hr 3,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n : ℝ) ^ 3 * (q ^ 2) ^ n / (1 - (q ^ 2) ^ n))]
  refine tsum_congr (fun n => ?_)
  push_cast
  rw [← pow_mul]

end X183E

theorem OMA.solution : type_of% @OMA.S_mo_479019.main := by
  intro q hq hq1
  have h3 := X183E.theta3_pos q hq hq1
  have hk : OMA.S_mo_479019.theta3 q ^ 8 * (1 - OMA.S_mo_479019.kSq q + OMA.S_mo_479019.kSq q ^ 2)
      = (OMA.S_mo_479019.theta3 q ^ 4) ^ 2 - (OMA.S_mo_479019.theta3 q ^ 4) *
        (OMA.S_mo_479019.theta2 q ^ 4) + (OMA.S_mo_479019.theta2 q ^ 4) ^ 2 := by
    rw [OMA.S_mo_479019.kSq]; field_simp
  rw [hk, X183E.rhs_eq q hq hq1]
  apply Complex.ofReal_injective
  have key := X183B.key ⟨((-Real.log q / π : ℝ) : ℂ) * I, X183E.tau_im q hq hq1⟩
  simp only [X183B.Ac, X183B.Bc] at key
  rw [X183E.E4_val q hq hq1, ← X183E.theta3_eq q hq, ← X183E.theta2_eq q hq] at key
  push_cast
  rw [key]
