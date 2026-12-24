import OMAStatements.S_mo_418650
import Mathlib

open Real MeasureTheory OMA.S_mo_418650

private lemma integrable_sq_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(a * x ^ 2))) := by
  have hdom : Integrable (fun x : ℝ => (2 / a) * Real.exp (-(a / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a / 2)).const_mul (2 / a)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
  have h1 : (a / 2) * x ^ 2 ≤ Real.exp ((a / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((a / 2) * x ^ 2)]
  have h2 : x ^ 2 ≤ (2 / a) * Real.exp ((a / 2) * x ^ 2) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / a)
    have hl : (2 / a) * ((a / 2) * x ^ 2) = x ^ 2 := by field_simp [ha.ne']
    linarith
  calc x ^ 2 * Real.exp (-(a * x ^ 2))
      ≤ ((2 / a) * Real.exp ((a / 2) * x ^ 2)) * Real.exp (-(a * x ^ 2)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
    _ = (2 / a) * (Real.exp ((a / 2) * x ^ 2) * Real.exp (-(a * x ^ 2))) := by ring
    _ = (2 / a) * Real.exp (-(a / 2) * x ^ 2) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma gaussian_sq_moment (a : ℝ) (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-(a * x ^ 2)) = (1 / (2 * a)) * Real.sqrt (Real.pi / a) := by
  have hi : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(a * x ^ 2))) :=
    integrable_sq_exp_neg_mul_sq a ha
  have hneg : ∫ x in Set.Iio (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) := by
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
      (f := fun x : ℝ => -x) (f' := fun _ => (-1 : ℝ))
      (fun x _ => (hasDerivAt_id x).neg.hasDerivWithinAt)
      (fun x _ y _ h => neg_injective h)
      (fun x : ℝ => x ^ 2 * Real.exp (-(a * x ^ 2)))
    have himg : (fun x : ℝ => -x) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact Set.mem_Iio.mpr (neg_neg_of_pos (Set.mem_Ioi.mp hx))
      · intro hy; exact ⟨-y, Set.mem_Ioi.mpr (neg_pos.mpr (Set.mem_Iio.mp hy)), neg_neg y⟩
    rw [himg] at hchg
    simpa [neg_sq] using hchg
  have hadd := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hi
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by ext x; simp
  have hiio : ∫ x in Set.Iic (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) =
      ∫ x in Set.Iio (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) :=
    MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [hcompl, hiio, hneg] at hadd
  have hioi : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-a * x ^ (2 : ℝ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [Real.rpow_two, neg_mul]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := a)
    (by norm_num) (by norm_num) ha
  have hg : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
  have hval : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) =
      (1 / (4 * a)) * Real.sqrt (Real.pi / a) := by
    rw [hioi, hgam, hg, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [show a ^ (-((2 : ℝ) + 1) / 2) = a⁻¹ * a ^ (-(1 / 2 : ℝ)) by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]; norm_num]
    rw [Real.rpow_neg ha.le, div_eq_mul_inv]; ring
  have hdouble : (∫ x : ℝ, x ^ 2 * Real.exp (-(a * x ^ 2))) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-(a * x ^ 2)) := by linarith
  rw [hdouble, hval]; ring

private lemma gaussian_family_eval (a τ : ℝ) (ha : 0 < a) (hτ : 0 < τ) :
    let fa : ℝ → ℝ := fun x => a * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * a * τ)
    ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * ∫ x : ℝ, Real.exp (-(fa x)) = 1) ∧
    wEntropy1D 0 τ fa = (1 / 2 : ℝ) * (4 * a * τ - 1 - Real.log (4 * a * τ)) := by
  intro fa
  have h4aτ : 0 < 4 * a * τ := by positivity
  have h4πτ : 0 < 4 * Real.pi * τ := by positivity
  have hexp_fa : ∀ x : ℝ, Real.exp (-(fa x)) = Real.sqrt (4 * a * τ) * Real.exp (-(a * x ^ 2)) := by
    intro x
    dsimp only [fa]
    rw [show -(a * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * a * τ)) =
        (1 / 2 : ℝ) * Real.log (4 * a * τ) + -(a * x ^ 2) by ring, Real.exp_add]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h4aτ, mul_comm]
  have hcoef : (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (4 * a * τ) =
      (Real.sqrt (Real.pi / a))⁻¹ := by
    rw [Real.rpow_neg h4πτ.le, ← Real.sqrt_eq_rpow, Real.sqrt_div Real.pi_pos.le,
        ← div_eq_inv_mul, inv_div]
    field_simp [(Real.sqrt_pos.mpr h4πτ).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr ha).ne']
    have h1 : Real.sqrt (4 * a * τ) = Real.sqrt (4 * τ) * Real.sqrt a := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have h2 : Real.sqrt (4 * Real.pi * τ) = Real.sqrt (4 * τ) * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have h2' : Real.sqrt (4 * τ * Real.pi) = Real.sqrt (4 * τ) * Real.sqrt Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
    rw [h1, h2']; ring
  have hnorm : (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * ∫ x : ℝ, Real.exp (-(fa x)) = 1 := by
    simp_rw [hexp_fa, integral_const_mul]
    rw [show (fun x : ℝ => Real.exp (-(a * x ^ 2))) = fun x => Real.exp (-a * x ^ 2) by
      ext x; rw [neg_mul], integral_gaussian a, ← mul_assoc, hcoef,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
  refine ⟨hnorm, ?_⟩
  have hdfa : ∀ x : ℝ, deriv fa x = 2 * a * x := fun x =>
    ((((hasDerivAt_pow 2 x).const_mul a).sub_const _).congr_deriv (by norm_num; ring)).deriv
  
  unfold wEntropy1D wIntegrand1D
  have hpt : (fun x : ℝ => (τ * (0 + (deriv fa x) ^ 2) + fa x - 1) *
      ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(fa x)))) =
      fun x : ℝ => (Real.sqrt (Real.pi / a))⁻¹ *
        ((4 * a ^ 2 * τ + a) * (x ^ 2 * Real.exp (-(a * x ^ 2))) +
          (-(1 / 2 : ℝ) * Real.log (4 * a * τ) - 1) * Real.exp (-(a * x ^ 2))) := by
    ext x
    rw [hdfa x, hexp_fa x, ← mul_assoc _ (Real.sqrt _), hcoef]
    dsimp only [fa]; ring
  rw [hpt, integral_const_mul,
    integral_add
      ((integrable_sq_exp_neg_mul_sq a ha).const_mul _)
      ((by simpa [neg_mul] using integrable_exp_neg_mul_sq ha : Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)))).const_mul _),
    integral_const_mul, integral_const_mul, gaussian_sq_moment a ha,
    show (fun x : ℝ => Real.exp (-(a * x ^ 2))) = fun x => Real.exp (-a * x ^ 2) by
      ext x; rw [neg_mul],
    integral_gaussian a]
  have hsq_ne : Real.sqrt (Real.pi / a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq_ne, ha.ne']
  ring

theorem OMA.solution : type_of% @OMA.S_mo_418650.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Euclidean Gaussian normalization and zero entropy
    intro n τ hτ
    dsimp only
    obtain ⟨hnorm, hent⟩ := gaussian_family_eval (1 / (4 * τ)) τ (by positivity) hτ
    have hf_eq : (fun x : ℝ => 1 / (4 * τ) * x ^ 2 - (1 / 2 : ℝ) * Real.log (4 * (1 / (4 * τ)) * τ)) =
        fun x : ℝ => x ^ 2 / (4 * τ) := by
      ext x
      have : 4 * (1 / (4 * τ)) * τ = 1 := by field_simp [hτ.ne']
      rw [this, Real.log_one]; ring
    rw [hf_eq] at hnorm hent
    have h0 : wEntropy1D 0 τ (fun x => x ^ 2 / (4 * τ)) = 0 := by
      rw [hent]
      have : 4 * (1 / (4 * τ)) * τ = 1 := by field_simp [hτ.ne']
      rw [this, Real.log_one]; norm_num
    exact ⟨hnorm, h0, by simp [h0]⟩
  · -- (2) Exact scaling invariance
    intro n c τ R gSq f hc hτ
    have h4πτ : 0 < 4 * Real.pi * τ := by positivity
    have hpow : (4 * Real.pi * (c * τ)) ^ (-((n : ℝ) / 2)) * c ^ ((n : ℝ) / 2) =
        (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) := by
      rw [show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
          Real.mul_rpow hc.le h4πτ.le]
      calc c ^ (-((n : ℝ) / 2)) * (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) * c ^ ((n : ℝ) / 2)
          = (c ^ (-((n : ℝ) / 2)) * c ^ ((n : ℝ) / 2)) * (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) := by ring
        _ = (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) := by
            rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
    have hlin : c * τ * (c⁻¹ * R + c⁻¹ * gSq) = τ * (R + gSq) := by field_simp [hc.ne']
    rw [hlin]
    calc (τ * (R + gSq) + f - (n : ℝ)) * (4 * Real.pi * (c * τ)) ^ (-((n : ℝ) / 2)) *
            Real.exp (-f) * c ^ ((n : ℝ) / 2)
        = (τ * (R + gSq) + f - (n : ℝ)) *
            ((4 * Real.pi * (c * τ)) ^ (-((n : ℝ) / 2)) * c ^ ((n : ℝ) / 2)) * Real.exp (-f) := by ring
      _ = (τ * (R + gSq) + f - (n : ℝ)) * (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) * Real.exp (-f) := by
          rw [hpow]
  · -- (3) Exact 1D Gaussian family inequality & equality characterization
    intro a τ ha hτ
    dsimp only
    obtain ⟨hnorm, hent⟩ := gaussian_family_eval a τ ha hτ
    have hs_pos : 0 < 4 * a * τ := by positivity
    refine ⟨hnorm, hent, ?_, ?_⟩
    · rw [hent]; linarith [Real.log_le_sub_one_of_pos hs_pos]
    · rw [hent]
      constructor
      · intro h0
        have hlog : Real.log (4 * a * τ) = 4 * a * τ - 1 := by linarith
        have hs1 : 4 * a * τ = 1 := by
          by_contra hne
          have hlt := Real.log_lt_sub_one_of_pos hs_pos hne
          linarith
        field_simp [hτ.ne']
        linarith
      · intro haeq
        subst haeq
        have : 4 * (1 / (4 * τ)) * τ = 1 := by field_simp [hτ.ne']
        rw [this, Real.log_one]; norm_num
  · -- (4) Uniform lower bound on (0, τ₀] vs unboundedness on (0, ∞)
    intro Rmin C τ0 hC hτ0
    refine ⟨fun τ hτ s hs => ?_, fun hRneg B => ?_⟩
    · have hlog : 0 ≤ (1 / 2 : ℝ) * (s - 1 - Real.log s) := by
        linarith [Real.log_le_sub_one_of_pos hs]
      have hmin : τ0 * min (Rmin - C) 0 ≤ τ * (Rmin - C) := by
        calc τ0 * min (Rmin - C) 0
            ≤ τ * min (Rmin - C) 0 :=
                mul_le_mul_of_nonpos_right hτ.2 (min_le_right _ _)
          _ ≤ τ * (Rmin - C) := mul_le_mul_of_nonneg_left (min_le_left _ _) hτ.1.le
      linarith
    · refine ⟨max 1 ((B - 1) / Rmin), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
      simp only [Real.log_one, sub_self, mul_zero, add_zero]
      have hge : (B - 1) / Rmin ≤ max 1 ((B - 1) / Rmin) := le_max_right _ _
      have hmul := mul_le_mul_of_nonpos_right hge hRneg.le
      rw [div_mul_cancel₀ _ hRneg.ne] at hmul
      linarith
  · -- (5) Exact u-variable substitution identity
    intro R τ f x hτ hf
    dsimp only
    have h4πτ : 0 < 4 * Real.pi * τ := by positivity
    set u : ℝ → ℝ := fun y => (4 * Real.pi * τ) ^ (-(1 / 4 : ℝ)) * Real.exp (-(f y / 2))
    have hu_sq : (u x) ^ 2 = (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * Real.exp (-(f x)) := by
      dsimp only [u]
      rw [mul_pow, ← Real.rpow_natCast ((4 * Real.pi * τ) ^ (-(1 / 4 : ℝ))) 2,
          ← Real.rpow_mul h4πτ.le, ← Real.exp_nat_mul]
      push_cast
      have h1 : (-(1 / 4 : ℝ)) * 2 = -(1 / 2 : ℝ) := by norm_num
      have h2 : (2 : ℝ) * (-(f x / 2)) = -(f x) := by ring
      rw [h1, h2]
    have hu_pos : 0 < u x := mul_pos (Real.rpow_pos_of_pos h4πτ _) (Real.exp_pos _)
    have hdu : HasDerivAt u (-(deriv f x / 2) * u x) x := by
      have h1 : HasDerivAt (fun y => -(f y / 2)) (-(deriv f x / 2)) x :=
        (hf.hasDerivAt.div_const 2).neg
      exact (h1.exp.const_mul ((4 * Real.pi * τ) ^ (-(1 / 4 : ℝ)))).congr_deriv (by dsimp only [u]; ring)
    have hlog_u2 : Real.log ((u x) ^ 2) = -(1 / 2 : ℝ) * Real.log (4 * Real.pi * τ) - f x := by
      rw [hu_sq, Real.log_mul (Real.rpow_pos_of_pos h4πτ _).ne' (Real.exp_ne_zero _),
          Real.log_rpow h4πτ, Real.log_exp]
      ring
    refine ⟨hu_sq, ?_⟩
    unfold wIntegrand1D
    rw [← hu_sq, hdu.deriv, hlog_u2]
    ring
