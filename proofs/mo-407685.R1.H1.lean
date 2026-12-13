import OMAReductions.R_mo_407685_R1
import Mathlib

/-!
# Continuous equidistribution of the critical-line argument modulo π

Credit: @GearoidDC. Hypothesis H1 of @UlteriorAI's reduction of @jarrettbranch's statement.
The result is Corollary 4 of Özbek and Steuding (Uniform Distribution Theory, 2015).
Here the derivative of a finite Euler phase is estimated by a telescoping comparison
with logarithms. We pass secant bounds to the limit before counting full periods.
The countable set of zeta zeros has no effect on the time distribution.
-/

-- The following polar expansion is adapted from @thijsmissiaen, mo-209033 (PR #147337).
-- The unrelated terms have been omitted and the retained lemmas made accessible.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4319239f09d2499aaa81331b11d374c910a8baeb/proofs/mo-209033.lean (via LTS Wiki)
open scoped Topology BigOperators

namespace OMA_mo_209033

noncomputable def crit (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (t : ℂ) * Complex.I

noncomputable def chi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
    Complex.Gamma (1 - s)

lemma crit_re (t : ℝ) : (crit t).re = 1 / 2 := by
  simp [crit]

lemma crit_im (t : ℝ) : (crit t).im = t := by
  simp [crit]

lemma conj_crit (t : ℝ) : starRingEnd ℂ (crit t) = 1 - crit t := by
  apply Complex.ext
  · simp [crit]; norm_num
  · simp [crit]

lemma conj_ofReal_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) :
    starRingEnd ℂ ((a : ℂ) ^ z) = (a : ℂ) ^ (starRingEnd ℂ z) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero ha0]
  rw [← Complex.exp_conj, map_mul, ← Complex.ofReal_log ha.le, Complex.conj_ofReal]

lemma ofReal_cpow_eq_mul_exp {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    (a : ℂ) ^ ((x : ℂ) + (y : ℂ) * Complex.I) =
      (Real.exp (x * Real.log a) : ℂ) * Complex.exp ((y * Real.log a : ℝ) * Complex.I) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero ha0, ← Complex.ofReal_log ha.le]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma polar_of_re_pos {x y : ℝ} (hx : 0 < x) :
    (x : ℂ) + (y : ℂ) * Complex.I =
      (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℂ) *
        Complex.exp ((Real.arctan (y / x) : ℂ) * Complex.I) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnorm : ‖z‖ = x * Real.sqrt (1 + (y / x) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
    have hsq : x * x + y * y = x ^ 2 * (1 + (y / x) ^ 2) := by
      field_simp [hx.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hpos_sqrt : 0 < Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_arctan, Real.sin_arctan, hnorm]
  apply Complex.ext
  · simp only [z, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    field_simp [hpos_sqrt.ne']
  · simp only [z, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
    field_simp [hx.ne', hpos_sqrt.ne']
    ring

lemma sin_pi_crit_ne_zero (t : ℝ) : Complex.sin ((Real.pi : ℂ) * crit t) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzk : crit t = (k : ℂ) := by
    have : (Real.pi : ℂ) * crit t = (Real.pi : ℂ) * (k : ℂ) := by
      rw [mul_comm (Real.pi : ℂ) (k : ℂ)]
      exact hk
    exact mul_left_cancel₀ hpi this
  have hre := congr_arg Complex.re hzk
  simp only [crit_re, Complex.intCast_re] at hre
  have h2 : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

lemma norm_chi_crit (t : ℝ) : ‖chi (crit t)‖ = 1 := by
  set z := crit t
  have hconj_z : starRingEnd ℂ z = 1 - z := conj_crit t
  have hconj_chi : starRingEnd ℂ (chi z) = chi (1 - z) := by
    simp only [chi, map_mul]
    have h2 : starRingEnd ℂ ((2 : ℂ) ^ z) = (2 : ℂ) ^ (1 - z) := by
      have := conj_ofReal_cpow (by norm_num : (0 : ℝ) < 2) z
      simpa [hconj_z] using this
    have hpi : starRingEnd ℂ ((Real.pi : ℂ) ^ (z - 1)) = (Real.pi : ℂ) ^ (1 - z - 1) := by
      have := conj_ofReal_cpow Real.pi_pos (z - 1)
      simpa [map_sub, map_one, hconj_z] using this
    rw [h2, hpi, ← Complex.sin_conj, ← Complex.Gamma_conj]
    simp only [map_div₀, map_mul, map_sub, map_one, Complex.conj_ofReal, map_ofNat, hconj_z]
  have hprod : chi z * chi (1 - z) = 1 := by
    have h2 : (2 : ℂ) ^ z * (2 : ℂ) ^ (1 - z) = 2 := by
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      have : z + (1 - z) = 1 := by ring
      rw [this, Complex.cpow_one]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi : (Real.pi : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ (1 - z - 1) = (Real.pi : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hpi0]
      have : z - 1 + (1 - z - 1) = -1 := by ring
      rw [this, Complex.cpow_neg_one]
    have hsin1 : Complex.sin ((Real.pi : ℂ) * (1 - z) / 2) =
        Complex.cos ((Real.pi : ℂ) * z / 2) := by
      have : (Real.pi : ℂ) * (1 - z) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * z / 2 := by ring
      rw [this, Complex.sin_pi_div_two_sub]
    have hsin2 : 2 * Complex.sin ((Real.pi : ℂ) * z / 2) *
        Complex.cos ((Real.pi : ℂ) * z / 2) = Complex.sin ((Real.pi : ℂ) * z) := by
      have h := Complex.sin_two_mul ((Real.pi : ℂ) * z / 2)
      have harg : 2 * ((Real.pi : ℂ) * z / 2) = (Real.pi : ℂ) * z := by ring
      rw [harg] at h
      exact h.symm
    have hgam : Complex.Gamma (1 - z) * Complex.Gamma (1 - (1 - z)) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) := by
      have : 1 - (1 - z) = z := by ring
      rw [this, mul_comm, Complex.Gamma_mul_Gamma_one_sub]
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_crit_ne_zero t
    calc chi z * chi (1 - z)
        = ((2 : ℂ) ^ z * (2 : ℂ) ^ (1 - z)) *
          ((Real.pi : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ (1 - z - 1)) *
          (Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.sin ((Real.pi : ℂ) * (1 - z) / 2)) *
          (Complex.Gamma (1 - z) * Complex.Gamma (1 - (1 - z))) := by
            simp only [chi]
            ring
      _ = 2 * (Real.pi : ℂ)⁻¹ *
          (Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
            rw [h2, hpi, hsin1, hgam]
      _ = (Real.pi : ℂ)⁻¹ *
          (2 * Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by ring
      _ = (Real.pi : ℂ)⁻¹ * Complex.sin ((Real.pi : ℂ) * z) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by rw [hsin2]
      _ = 1 := by field_simp [hpi0, hsin_ne]
  have hns : (Complex.normSq (chi z) : ℂ) = 1 := by
    rw [← Complex.mul_conj, hconj_chi, hprod]
  have hns_real : Complex.normSq (chi z) = 1 := by exact_mod_cast hns
  rw [Complex.norm_def, hns_real, Real.sqrt_one]

noncomputable def theta3 (t : ℝ) : ℝ :=
  Real.arctan (Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2))

lemma continuous_theta3 : Continuous theta3 := by
  unfold theta3
  refine Real.continuous_arctan.comp (Continuous.div ?_ ?_ fun t => (Real.cosh_pos _).ne')
  · exact Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
  · exact Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const 2)

lemma sin_crit_eq_polar (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) * crit t / 2) =
      (‖Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ : ℂ) *
        Complex.exp ((theta3 t : ℂ) * Complex.I) := by
  set y : ℝ := Real.pi * t / 2
  have harg : (Real.pi : ℂ) * crit t / 2 =
      ((Real.pi / 4 : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by
    simp only [crit, y]
    push_cast
    ring
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * crit t / 2) =
      ((Real.sqrt 2 / 2 * Real.cosh y : ℝ) : ℂ) +
        ((Real.sqrt 2 / 2 * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [harg, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    push_cast
    ring
  have hx : 0 < Real.sqrt 2 / 2 * Real.cosh y := by
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) (Real.cosh_pos y)
  have hpol := polar_of_re_pos (y := Real.sqrt 2 / 2 * Real.sinh y) hx
  have hrat : (Real.sqrt 2 / 2 * Real.sinh y) / (Real.sqrt 2 / 2 * Real.cosh y) =
      Real.sinh y / Real.cosh y := by
    have hs2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
    exact mul_div_mul_left _ _ hs2
  rw [hrat] at hpol
  simpa only [← hsin_eq, theta3, y] using hpol

lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun u => u - Real.arctan u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact fun u _ => ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun v => v - Real.arctan v) (1 - 1 / (1 + u ^ 2)) u :=
        (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
      rw [hd.deriv]
      have h1 : 1 / (1 + u ^ 2) ≤ (1 : ℝ) := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.arctan_zero, sub_zero] at this
  linarith

lemma self_sub_arctan_le_cube {x : ℝ} (hx : 0 ≤ x) : x - Real.arctan x ≤ x ^ 3 := by
  have hmono : MonotoneOn (fun u => u ^ 3 - (u - Real.arctan u)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_pow 3).sub (continuous_id.sub Real.continuous_arctan)).continuousOn
    · intro u _
      have hd : HasDerivAt (fun v => v ^ 3 - (v - Real.arctan v))
          (3 * u ^ 2 - (1 - 1 / (1 + u ^ 2))) u :=
        ((hasDerivAt_pow 3 u).sub ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u))).congr_deriv
          (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun v => v ^ 3 - (v - Real.arctan v))
          (3 * u ^ 2 - (1 - 1 / (1 + u ^ 2))) u :=
        ((hasDerivAt_pow 3 u).sub ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u))).congr_deriv
          (by ring)
      rw [hd.deriv]
      have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
      have h1 : 1 - 1 / (1 + u ^ 2) = u ^ 2 / (1 + u ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [h1]
      have h2 : u ^ 2 / (1 + u ^ 2) ≤ u ^ 2 := by
        rw [div_le_iff₀ hpos]
        nlinarith
      nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [zero_pow (by norm_num : 3 ≠ 0), Real.arctan_zero, sub_zero] at this
  linarith

lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

noncomputable def PhiSeq (n : ℕ) (t : ℝ) : ℝ :=
  -t * Real.log (n + 1 : ℝ) +
    ∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ)))

lemma GammaSeq_crit_polar (n : ℕ) (t : ℝ) :
    Complex.GammaSeq (1 - crit t) (n + 1) =
      (‖Complex.GammaSeq (1 - crit t) (n + 1)‖ : ℂ) *
        Complex.exp ((PhiSeq n t : ℂ) * Complex.I) := by
  set m : ℝ := (n + 1 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hz : 1 - crit t = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    simp only [crit]
    push_cast
    ring
  have hpow : ((n + 1 : ℕ) : ℂ) ^ (1 - crit t) =
      (Real.exp (1 / 2 * Real.log m) : ℂ) *
        Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) := by
    have hcast : ((n + 1 : ℕ) : ℂ) = (m : ℂ) := by
      simp only [m]
      push_cast
      ring
    rw [hcast, hz]
    exact ofReal_cpow_eq_mul_exp hm_pos (1 / 2) (-t)
  have hfac : ∀ j : ℕ, (1 - crit t) + (j : ℂ) =
      (‖(1 - crit t) + (j : ℂ)‖ : ℂ) *
        Complex.exp ((-(Real.arctan (t / (1 / 2 + (j : ℝ)))) : ℂ) * Complex.I) := by
    intro j
    have hj : (1 - crit t) + (j : ℂ) =
        ((1 / 2 + (j : ℝ) : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp only [crit]
      push_cast
      ring
    have hx : 0 < 1 / 2 + (j : ℝ) := by positivity
    have hpol := polar_of_re_pos (y := -t) hx
    rw [neg_div, Real.arctan_neg] at hpol
    rw [hj]
    simpa only [Complex.ofReal_neg] using hpol
  have hprod : ∏ j ∈ Finset.range (n + 2), ((1 - crit t) + (j : ℂ)) =
      ((∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ : ℝ) : ℂ) *
        Complex.exp
          ((-(∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ))) : ℝ) : ℂ) *
            Complex.I) := by
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib]
    congr 1
    · push_cast
      rfl
    · rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, Complex.ofReal_sum]
  have hprod_pos : 0 < ∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ := by
    refine Finset.prod_pos fun j _ => norm_pos_iff.mpr ?_
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, crit_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith
  set R : ℝ := Real.exp (1 / 2 * Real.log m) * ((n + 1).factorial : ℝ) /
    ∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖
  have hR_pos : 0 < R := by
    refine div_pos (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hprod_pos
  have hgs : Complex.GammaSeq (1 - crit t) (n + 1) =
      (R : ℂ) * Complex.exp ((PhiSeq n t : ℂ) * Complex.I) := by
    rw [Complex.GammaSeq, hpow, hprod]
    have hden_ne : ((∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hprod_pos.ne'
    have hexp_ne : Complex.exp
        ((-(∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ))) : ℝ) : ℂ) *
          Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hRcast : (R : ℂ) = (Real.exp (1 / 2 * Real.log m) : ℂ) * (((n + 1).factorial : ℝ) : ℂ) /
        ((∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ : ℝ) : ℂ) := by
      simp only [R]
      push_cast
      rfl
    have hPhi_exp : Complex.exp ((PhiSeq n t : ℂ) * Complex.I) =
        Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) /
        Complex.exp
          ((-(∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ))) : ℝ) : ℂ) *
            Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      simp only [PhiSeq, m]
      push_cast
      ring
    rw [hRcast, hPhi_exp]
    simp only [Complex.ofReal_natCast]
    ring
  have hnorm : ‖Complex.GammaSeq (1 - crit t) (n + 1)‖ = R := by
    rw [hgs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm]
  exact hgs

noncomputable def PhiDiff (n : ℕ) (t : ℝ) : ℝ :=
  PhiSeq (n + 1) t - PhiSeq n t

lemma PhiDiff_eq (n : ℕ) (t : ℝ) :
    PhiDiff n t = Real.arctan (t / ((n + 1 : ℝ) + 3 / 2)) -
      t * Real.log (((n + 1 : ℝ) + 1) / (n + 1 : ℝ)) := by
  unfold PhiDiff PhiSeq
  have hsum : ∑ j ∈ Finset.range (n + 3), Real.arctan (t / (1 / 2 + (j : ℝ))) =
      (∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ)))) +
        Real.arctan (t / (1 / 2 + ((n + 2 : ℕ) : ℝ))) := Finset.sum_range_succ _ _
  have hlog : Real.log (((n + 1 : ℝ) + 1) / (n + 1 : ℝ)) =
      Real.log ((n + 1 : ℕ) + 1 : ℝ) - Real.log (n + 1 : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity)]
    push_cast
    ring_nf
  have harg : (1 / 2 + ((n + 2 : ℕ) : ℝ)) = (n + 1 : ℝ) + 3 / 2 := by
    push_cast
    ring
  rw [hsum, hlog, harg]
  push_cast
  ring

lemma continuous_PhiSeq (n : ℕ) : Continuous (PhiSeq n) := by
  unfold PhiSeq
  refine (continuous_id.neg.mul continuous_const).add ?_
  refine continuous_finsetSum _ fun j _ => ?_
  exact Real.continuous_arctan.comp (continuous_id.div_const _)

lemma continuous_PhiDiff (n : ℕ) : Continuous (PhiDiff n) :=
  (continuous_PhiSeq (n + 1)).sub (continuous_PhiSeq n)

lemma norm_PhiDiff_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖PhiDiff n t‖ ≤ (T ^ 3 + 3 * T) / ((n + 1 : ℝ) ^ 2) := by
  set m : ℝ := (n + 1 : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by
    simp only [m]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_pos : 0 < m := by linarith
  have hm32 : 0 < m + 3 / 2 := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  set x : ℝ := t / (m + 3 / 2)
  have hx0 : 0 ≤ x := div_nonneg ht0 hm32.le
  rw [PhiDiff_eq, Real.norm_eq_abs]
  have hsplit : Real.arctan x - t * Real.log ((m + 1) / m) =
      (Real.arctan x - x) + (x - t / m) + t * (1 / m - Real.log ((m + 1) / m)) := by ring
  rw [hsplit]
  have h1 : |Real.arctan x - x| ≤ T ^ 3 / m ^ 2 := by
    have ha1 : Real.arctan x ≤ x := arctan_le_self_of_nonneg hx0
    have ha2 : x - Real.arctan x ≤ x ^ 3 := self_sub_arctan_le_cube hx0
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha1)]
    have hx_le : x ≤ T / m := by
      calc t / (m + 3 / 2) ≤ T / (m + 3 / 2) := div_le_div_of_nonneg_right htT hm32.le
        _ ≤ T / m := div_le_div_of_nonneg_left hT hm_pos (by linarith)
    have hpow : x ^ 3 ≤ (T / m) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
    have hdiv : (T / m) ^ 3 ≤ T ^ 3 / m ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : m ^ 2 ≤ m ^ 3 := by nlinarith
      nlinarith [pow_nonneg hT 3]
    exact ha2.trans (hpow.trans hdiv)
  have h2 : |x - t / m| ≤ 2 * T / m ^ 2 := by
    have heq : x - t / m = -(t * (3 / 2) / (m * (m + 3 / 2))) := by
      simp only [x]
      field_simp [hm_pos.ne', hm32.ne']
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hden : m ^ 2 ≤ m * (m + 3 / 2) := by nlinarith
    calc t * (3 / 2) / (m * (m + 3 / 2))
        ≤ T * 2 / (m * (m + 3 / 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
      _ ≤ 2 * T / m ^ 2 := by
          rw [mul_comm T 2]
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
  have h3 : |t * (1 / m - Real.log ((m + 1) / m))| ≤ T / m ^ 2 := by
    have hlog_ub : Real.log ((m + 1) / m) ≤ 1 / m := by
      have := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have heq : (m + 1) / m - 1 = 1 / m := by
        field_simp [hm_pos.ne']
        ring
      linarith
    have hlog_lb : 1 / (m + 1) ≤ Real.log ((m + 1) / m) := by
      have := one_sub_inv_le_log (div_pos hm1_pos hm_pos)
      have heq : 1 - ((m + 1) / m)⁻¹ = 1 / (m + 1) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      linarith
    have hdiff_nonneg : 0 ≤ 1 / m - Real.log ((m + 1) / m) := by linarith
    rw [abs_of_nonneg (mul_nonneg ht0 hdiff_nonneg)]
    have hdiff_le : 1 / m - Real.log ((m + 1) / m) ≤ 1 / m ^ 2 := by
      have hsub : 1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      have hden : m ^ 2 ≤ m * (m + 1) := by nlinarith
      calc 1 / m - Real.log ((m + 1) / m)
          ≤ 1 / m - 1 / (m + 1) := by linarith
        _ = 1 / (m * (m + 1)) := hsub
        _ ≤ 1 / m ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    calc t * (1 / m - Real.log ((m + 1) / m))
        ≤ T * (1 / m ^ 2) := mul_le_mul htT hdiff_le hdiff_nonneg hT
      _ = T / m ^ 2 := by ring
  have htri1 := abs_add_le ((Real.arctan x - x) + (x - t / m))
    (t * (1 / m - Real.log ((m + 1) / m)))
  have htri2 := abs_add_le (Real.arctan x - x) (x - t / m)
  calc |(Real.arctan x - x) + (x - t / m) + t * (1 / m - Real.log ((m + 1) / m))|
      ≤ |Real.arctan x - x| + |x - t / m| + |t * (1 / m - Real.log ((m + 1) / m))| := by
        linarith
    _ ≤ T ^ 3 / m ^ 2 + 2 * T / m ^ 2 + T / m ^ 2 := by linarith
    _ = (T ^ 3 + 3 * T) / m ^ 2 := by ring

lemma summable_inv_succ_sq (C : ℝ) :
    Summable (fun n : ℕ => C / ((n + 1 : ℝ) ^ 2)) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    h0.comp_injective Nat.succ_injective
  have h2 : Summable (fun n : ℕ => C * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))) := h1.mul_left C
  refine h2.congr fun n => ?_
  push_cast
  ring

noncomputable def Phi (t : ℝ) : ℝ :=
  PhiSeq 0 t + ∑' n : ℕ, PhiDiff n t

lemma summable_PhiDiff {t : ℝ} (ht : 0 ≤ t) : Summable (fun n => PhiDiff n t) := by
  refine Summable.of_norm_bounded (summable_inv_succ_sq (t ^ 3 + 3 * t)) fun n => ?_
  exact norm_PhiDiff_le ht n ht le_rfl

lemma continuousOn_Phi_Icc {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn Phi (Set.Icc 0 T) := by
  unfold Phi
  refine (continuous_PhiSeq 0).continuousOn.add ?_
  exact continuousOn_tsum (fun n => (continuous_PhiDiff n).continuousOn)
    (summable_inv_succ_sq (T ^ 3 + 3 * T))
    (fun n t ht => norm_PhiDiff_le hT n ht.1 ht.2)

lemma continuousOn_Phi : ContinuousOn Phi (Set.Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hc := continuousOn_Phi_Icc hT t ⟨Set.mem_Ici.mp ht, by linarith⟩
  have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (t + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith), ?_⟩
    intro x ⟨hx1, hx2⟩
    exact ⟨Set.mem_Ici.mp hx2, (Set.mem_Iio.mp hx1).le⟩
  exact hc.mono_of_mem_nhdsWithin hnhds

lemma tendsto_PhiSeq {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun n => PhiSeq n t) Filter.atTop (𝓝 (Phi t)) := by
  have hsum : HasSum (fun n => PhiDiff n t) (∑' n, PhiDiff n t) :=
    (summable_PhiDiff ht).hasSum
  have htel : ∀ N : ℕ, PhiSeq N t = PhiSeq 0 t + ∑ n ∈ Finset.range N, PhiDiff n t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, PhiDiff]
      ring
  have h1 : Filter.Tendsto (fun N => PhiSeq 0 t + ∑ n ∈ Finset.range N, PhiDiff n t)
      Filter.atTop (𝓝 (PhiSeq 0 t + ∑' n, PhiDiff n t)) :=
    tendsto_const_nhds.add hsum.tendsto_sum_nat
  simpa only [← htel, Phi] using h1

lemma Gamma_crit_polar {t : ℝ} (ht : 0 ≤ t) :
    Complex.Gamma (1 - crit t) =
      (‖Complex.Gamma (1 - crit t)‖ : ℂ) * Complex.exp ((Phi t : ℂ) * Complex.I) := by
  have hlim_lhs : Filter.Tendsto (fun n : ℕ => Complex.GammaSeq (1 - crit t) (n + 1))
      Filter.atTop (𝓝 (Complex.Gamma (1 - crit t))) :=
    (Complex.GammaSeq_tendsto_Gamma (1 - crit t)).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_norm : Filter.Tendsto (fun n : ℕ => (‖Complex.GammaSeq (1 - crit t) (n + 1)‖ : ℂ))
      Filter.atTop (𝓝 ((‖Complex.Gamma (1 - crit t)‖ : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_lhs.norm
  have hlim_exp : Filter.Tendsto (fun n : ℕ => Complex.exp ((PhiSeq n t : ℂ) * Complex.I))
      Filter.atTop (𝓝 (Complex.exp ((Phi t : ℂ) * Complex.I))) := by
    have hc : Continuous (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact hc.continuousAt.tendsto.comp (tendsto_PhiSeq ht)
  have hlim_rhs := hlim_norm.mul hlim_exp
  have heq : (fun n : ℕ => Complex.GammaSeq (1 - crit t) (n + 1)) =
      (fun n : ℕ => (‖Complex.GammaSeq (1 - crit t) (n + 1)‖ : ℂ) *
        Complex.exp ((PhiSeq n t : ℂ) * Complex.I)) :=
    funext fun n => GammaSeq_crit_polar n t
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

noncomputable def psi (t : ℝ) : ℝ :=
  t * Real.log 2 + t * Real.log Real.pi + theta3 t + Phi t

lemma continuousOn_psi : ContinuousOn psi (Set.Ici 0) := by
  unfold psi
  refine (((continuous_id.mul continuous_const).add
    (continuous_id.mul continuous_const)).add continuous_theta3).continuousOn.add continuousOn_Phi

lemma chi_crit_eq_exp_psi {t : ℝ} (ht : 0 ≤ t) :
    chi (crit t) = Complex.exp ((psi t : ℂ) * Complex.I) := by
  have h2 : (2 : ℂ) ^ (crit t) =
      (Real.exp (1 / 2 * Real.log 2) : ℂ) *
        Complex.exp ((t * Real.log 2 : ℝ) * Complex.I) := by
    have hcrit : crit t = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by simp [crit]
    rw [hcrit]
    exact ofReal_cpow_eq_mul_exp (by norm_num : (0 : ℝ) < 2) (1 / 2) t
  have hpi : (Real.pi : ℂ) ^ (crit t - 1) =
      (Real.exp (-(1 / 2) * Real.log Real.pi) : ℂ) *
        Complex.exp ((t * Real.log Real.pi : ℝ) * Complex.I) := by
    have hcrit : crit t - 1 = ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      simp only [crit]
      push_cast
      ring
    rw [hcrit]
    exact ofReal_cpow_eq_mul_exp Real.pi_pos (-(1 / 2)) t
  have hsin := sin_crit_eq_polar t
  have hgam := Gamma_crit_polar ht
  set R : ℝ := Real.exp (1 / 2 * Real.log 2) * Real.exp (-(1 / 2) * Real.log Real.pi) *
    ‖Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ * ‖Complex.Gamma (1 - crit t)‖
  have hR_nonneg : 0 ≤ R := by positivity
  have hchi : chi (crit t) = (R : ℂ) * Complex.exp ((psi t : ℂ) * Complex.I) := by
    simp only [chi]
    rw [h2, hpi, hsin, hgam]
    have hRcast : (R : ℂ) =
        (Real.exp (1 / 2 * Real.log 2) : ℂ) * (Real.exp (-(1 / 2) * Real.log Real.pi) : ℂ) *
        (‖Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ : ℂ) *
        (‖Complex.Gamma (1 - crit t)‖ : ℂ) := by
      simp only [R]
      push_cast
      rfl
    have hexp : Complex.exp ((psi t : ℂ) * Complex.I) =
        Complex.exp ((t * Real.log 2 : ℝ) * Complex.I) *
        Complex.exp ((t * Real.log Real.pi : ℝ) * Complex.I) *
        Complex.exp ((theta3 t : ℂ) * Complex.I) *
        Complex.exp ((Phi t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [psi]
      push_cast
      ring
    rw [hRcast, hexp]
    ring
  have hR_eq : R = 1 := by
    have hnorm := norm_chi_crit t
    rw [hchi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_nonneg,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    exact hnorm
  rw [hchi, hR_eq, Complex.ofReal_one, one_mul]

end OMA_mo_209033

-- Continuous equidistribution proof by @GearoidDC.
namespace ZetaSpeed
open Real Finset Filter Topology
noncomputable section

def term (t u : ℝ) := u / (u^2 + t^2)
def err (t u : ℝ) := 5*t / (u+t)

lemma cell {t u : ℝ} (ht : 1 ≤ t) (hu : 0 < u) :
    |term t u - (log (u+1+t) - log (u+t))| ≤ err t u - err t (u+1) := by
  let w := u+t
  have hp : 0 < t := by linarith
  have hw : 1 ≤ w := by unfold w; linarith
  have hwp : 0 < w := by linarith
  have hq : 0 < u^2 + t^2 := by positivity
  have eq : u+1+t = w+1 := by unfold w;ring
  have hd : 0 ≤ 1/w - 1/(w+1) := sub_nonneg.mpr (one_div_le_one_div_of_le hwp (by linarith))
  have h₁ : |term t u - 1/w| ≤ 4*t*(1/w - 1/(w+1)) := by
    have e : term t u - 1/w = t*(u-t)/((u^2+t^2)*w) := by
      unfold term; field_simp; unfold w; ring
    rw [e,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (mul_pos hq hwp)]
    have hb : |u-t| ≤ w := by unfold w; rw [abs_le];constructor <;> linarith
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hp.le) (by positivity)).trans ?_
    have hw2 : w^2 ≤ 2*(u^2+t^2) := by unfold w; nlinarith [sq_nonneg (u-t)]
    have hw' : w*(w+1) ≤ 4*(u^2+t^2) := by nlinarith
    rw [show (1:ℝ)/w - 1/(w+1) = 1/(w*(w+1)) by field_simp;ring]
    field_simp
    nlinarith
  have h₂ : |1/w - (log (w+1) - log w)| ≤ 1/w - 1/(w+1) := by
    rw [← log_div (by positivity) hwp.ne']
    have h := log_le_sub_one_of_pos (by positivity : 0 < (w+1)/w)
    have h' := one_sub_inv_le_log_of_pos (by positivity : 0 < (w+1)/w)
    rw [show (w+1)/w-1 = 1/w by field_simp;ring] at h
    rw [show 1-((w+1)/w)⁻¹ = 1/(w+1) by field_simp;ring] at h'
    rw [abs_le]
    constructor <;> linarith
  unfold err
  rw [eq]
  refine (abs_sub_le _ (1/w) _).trans ((add_le_add h₁ h₂).trans ?_)
  change _ ≤ 5*t/w-5*t/(w+1)
  rw [show 5*t/w-5*t/(w+1) = 5*t*(1/w-1/(w+1)) by ring]
  linarith only [mul_le_mul_of_nonneg_right ht hd]

lemma telescope {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    |(∑ j ∈ range m, term t (1/2+j)) - (log (1/2+m+t) - log (1/2+t))| ≤
      err t (1/2) - err t (1/2+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := cell ht (by positivity : 0 < 1/2 + (m:ℝ))
    rw [sum_range_succ,Nat.cast_succ,← add_assoc]
    rw [show (∑ j ∈ range m, term t (1/2+j)) + term t (1/2+m) -
        (log (1/2+m+1+t) - log (1/2+t)) =
        ((∑ j ∈ range m, term t (1/2+j)) - (log (1/2+m+t) - log (1/2+t))) +
        (term t (1/2+m) - (log (1/2+m+1+t) - log (1/2+m+t))) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ih h).trans_eq (by ring))

lemma log_close {x y : ℝ} (h : 0 < x) (h₁ : x ≤ y) (h₂ : y ≤ 4*x) :
    0 ≤ log y - log x ∧ log y - log x ≤ 3 := by
  have hp := h.trans_le h₁
  refine ⟨sub_nonneg.mpr (log_le_log h h₁),?_⟩
  have h' := log_le_log hp h₂
  rw [log_mul (by norm_num) h.ne'] at h'
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

lemma finite_speed {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : t ≤ n) :
    |-log ((n:ℝ)+1) + (∑ j ∈ range (n+2), term t (1/2+j)) + log t| ≤ 8 := by
  have hp : 0 < t := by linarith
  have h := abs_le.mp (telescope ht (n+2))
  have he : err t (1/2) ≤ 5 := (div_le_iff₀ (by positivity : 0 < 1/2+t)).mpr (by linarith)
  have he' : 0 ≤ err t (1/2+((n+2:ℕ):ℝ)) := by unfold err; positivity
  have h₁ := log_close (by positivity : (0:ℝ)<n+1)
    (show (n:ℝ)+1 ≤ 1/2+((n+2:ℕ):ℝ)+t by push_cast;linarith) (by push_cast;linarith)
  have h₂ := log_close hp (show t ≤ 1/2+t by linarith) (by linarith)
  rw [abs_le];constructor <;> linarith only [h.1,h.2,he,he',h₁.1,h₁.2,h₂.1,h₂.2]
end
end ZetaSpeed
namespace ZetaSpeed
open Real Finset Filter Topology OMA_mo_209033 Set
noncomputable section

def vel (n : ℕ) (t : ℝ) :=
  -log ((n:ℝ)+1) + ∑ j ∈ range (n+2), term t (1/2+j)

lemma dPhi (n : ℕ) (t : ℝ) : HasDerivAt (PhiSeq n) (vel n t) t := by
  have hd (j : ℕ) : HasDerivAt (fun x : ℝ => arctan (x/(1/2+j))) (term t (1/2+j)) t := by
    have hu : (0:ℝ) < 1/2+j := by positivity
    have d := (Real.hasDerivAt_arctan (t/(1/2+j))).comp t ((hasDerivAt_id' t).div_const (1/2+j))
    rw [show term t (1/2+j) = 1/(1+(t/(1/2+(j:ℝ)))^2)*(1/(1/2+(j:ℝ))) by
      unfold term;field_simp]
    exact d
  have h := (hasDerivAt_id' t).neg.mul_const (log ((n:ℝ)+1))
  simp only [neg_mul,one_mul] at h
  exact h.add (HasDerivAt.fun_sum (u:=range (n+2)) (fun j _ => hd j))

lemma dtheta (t : ℝ) :
    ∃ d : ℝ, HasDerivAt theta3 d t ∧ 0 ≤ d ∧ d ≤ 2 := by
  let y := π*t/2
  have h : HasDerivAt (fun x : ℝ => π*x/2) (π/2) t := by
    simpa using ((hasDerivAt_id' t).const_mul π).div_const 2
  have ds : HasDerivAt (fun x : ℝ => sinh (π*x/2)) (cosh y * (π/2)) t :=
    h.sinh
  have dc : HasDerivAt (fun x : ℝ => cosh (π*x/2)) (sinh y * (π/2)) t :=
    h.cosh
  have h' := (Real.hasDerivAt_arctan (sinh y/cosh y)).comp t
    (ds.div dc (cosh_pos (π*t/2)).ne')
  let u := 1/(1+(sinh y/cosh y)^2) *
    ((cosh y * (π/2) * cosh y - sinh y * (sinh y * (π/2))) / cosh y^2)
  refine ⟨u,h',?_⟩
  unfold u
  have hp := cosh_pos y
  have eq : cosh y * (π/2) * cosh y - sinh y * (sinh y * (π/2)) = π/2 := by
    linarith only [congrArg (fun z : ℝ => z*(π/2)) (Real.cosh_sq_sub_sinh_sq y)]
  rw [eq]
  refine ⟨by positivity,?_⟩
  exact (mul_le_of_le_one_left (by positivity)
    ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg (sinh y/cosh y)]))).trans
      ((div_le_iff₀ (by positivity)).mpr (by nlinarith [Real.one_le_cosh y,Real.pi_lt_four]))

def angle (n : ℕ) (t : ℝ) :=
  t * log 2 + t * log π + theta3 t + PhiSeq n t

lemma dAngle (n : ℕ) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (angle n) d t ∧
      (1 ≤ t → t ≤ n → |d + log t| ≤ 15) := by
  obtain ⟨d,h,h₀,h₂⟩ := dtheta t
  refine ⟨_,((((hasDerivAt_id' t).mul_const (log 2)).add
    ((hasDerivAt_id' t).mul_const (log π))).add h).add (dPhi n t),?_⟩
  intro ht hn
  have ha : |vel n t + log t| ≤ 8 := finite_speed ht hn
  rw [abs_le] at ha ⊢
  constructor <;> linarith [Real.pi_gt_three,Real.pi_lt_four,log_nonneg (by norm_num : (1:ℝ) ≤ 2),
    log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ π),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),log_le_sub_one_of_pos Real.pi_pos]

lemma accel {u v : ℝ} (hu : 1 ≤ u) (hv : u < v) :
    (log u - 15)*(v-u) ≤ psi u - psi v ∧ psi u - psi v ≤ (log v + 15)*(v-u) := by
  have hu' : 0 < u := by linarith
  have lim (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n => angle n x) atTop (𝓝 (psi x)) :=
    tendsto_const_nhds.add (tendsto_PhiSeq hx)
  have both : ∀ᶠ n : ℕ in atTop, 
      (log u - 15)*(v-u) ≤ angle n u - angle n v ∧
      angle n u - angle n v ≤ (log v + 15)*(v-u) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop v)] with n hn
    choose D hD hb using dAngle n
    have hc : Continuous (angle n) := continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
    obtain ⟨c,⟨hc₁,hc₂⟩,he⟩ := exists_hasDerivAt_eq_slope (angle n) D hv hc.continuousOn (fun t _ => hD t)
    have h := abs_le.mp (hb c (by linarith) (hc₂.le.trans hn))
    have hlo := log_le_log hu' hc₁.le
    have hhi := log_le_log (hu'.trans hc₁) hc₂.le
    have hd := sub_pos.mpr hv
    have hm := (eq_div_iff hd.ne').mp he
    exact ⟨by linarith only [hm,mul_le_mul_of_nonneg_right (show D c ≤ 15 - log u by linarith) hd.le],by linarith only [hm,mul_le_mul_of_nonneg_right (show -(log v + 15) ≤ D c by linarith) hd.le]⟩
  have hh := (lim u hu'.le).sub (lim v (by linarith))
  exact ⟨ge_of_tendsto hh (both.mono fun _ h => h.1),le_of_tendsto hh (both.mono fun _ h => h.2)⟩
end
end ZetaSpeed

namespace ZetaSpeed
open OMA_mo_209033 Real Set Filter Topology MeasureTheory
noncomputable section

def phase (t : ℝ) := psi (2*π*t)/(2*π)
def point (t : ℝ) := crit (2*π*t)
def argval (t : ℝ) := 1/π * Complex.arg (riemannZeta (1/2+2*π*Complex.I*t))

lemma functional (t : ℝ) :
    riemannZeta (crit t) = chi (crit t) * (starRingEnd ℂ) (riemannZeta (crit t)) := by
  let s := crit t
  have hr : (1-s).re = 1/2 := by simp [s,crit_re];ring
  have h₁ : ∀ n : ℕ, 1-s ≠ -n := by
    intro n e
    rw [e,Complex.neg_re,Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h₂ : 1-s ≠ 1 := by intro e;rw [e,Complex.one_re] at hr;norm_num at hr
  have h := riemannZeta_one_sub h₁ h₂
  rw [sub_sub_cancel] at h
  have hs : (starRingEnd ℂ) (riemannZeta s) = riemannZeta (1-s) := by
    rw [← riemannZeta_conj]; exact congrArg riemannZeta (conj_crit t)
  change riemannZeta s = chi s * starRingEnd ℂ (riemannZeta s)
  rw [hs,h,chi,show -(1-s) = s-1 by ring,
    show (π:ℂ)*(1-s)/2 = (π:ℂ)/2 - (π:ℂ)*s/2 by ring,Complex.cos_pi_div_two_sub]
  have hp := Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ)≤2) pi_pos.le (s-1)
  push_cast at hp
  have htwo : (2:ℂ)^s = 2 * (2:ℂ)^(s-1) := by
    conv_lhs => rw [show s = 1+(s-1) by ring,Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0),Complex.cpow_one]
  rw [hp,htwo];ring

lemma arg_mod {z : ℂ} {w : ℝ} (hz : z ≠ 0)
    (h : z = Complex.exp (w*Complex.I) * starRingEnd ℂ z) :
    Int.fract (1/π * z.arg) = Int.fract (w/(2*π)) := by
  have hp := Complex.norm_mul_exp_arg_mul_I z
  have hc := congrArg (starRingEnd ℂ) hp
  simp only [map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,mul_neg] at hc
  have eq : Complex.exp ((z.arg:ℂ)*Complex.I) =
      Complex.exp ((w:ℂ)*Complex.I - (z.arg:ℂ)*Complex.I) := by
    apply mul_left_cancel₀ (show (‖z‖:ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hz)
    refine (hp.trans h).trans ?_
    rw [← hc,sub_eq_add_neg,Complex.exp_add]
    ring
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at hi
  refine Int.fract_eq_fract.mpr ⟨k,?_⟩
  field_simp
  linarith

lemma phase_identity : ∀ᵐ t : ℝ, 0 ≤ t → Int.fract (argval t) = Int.fract (phase t) := by
  have hcount : riemannZetaZeros.Countable :=
    (isLindelof_iff_lindelofSpace.mpr (by infer_instance : LindelofSpace riemannZetaZeros)).countable_of_isDiscrete
      isDiscrete_riemannZetaZeros
  have hinj : Function.Injective point := by
    intro a b e
    have hh := congrArg Complex.im e
    rw [point,point,crit_im,crit_im] at hh
    exact mul_left_cancel₀ (by positivity : 2*π ≠ 0) hh
  have hz : ∀ᵐ t : ℝ, riemannZeta (point t) ≠ 0 :=
    ae_iff.mpr (by simp only [not_not]; exact (hcount.preimage hinj).measure_zero volume)
  filter_upwards [hz] with t ht
  intro hp
  have id : (1/2+2*π*Complex.I*t:ℂ) = point t := by unfold point crit; push_cast;ring
  rw [argval,id,phase]
  have h := functional (2*π*t)
  rw [chi_crit_eq_exp_psi (by positivity)] at h
  exact arg_mod ht h
end
end ZetaSpeed

namespace ZetaSpeed
open Real Set Filter Topology MeasureTheory
noncomputable section

def windows (f : ℝ → ℝ) (a b : ℝ) := {t | Int.fract (f t) ∈ Ico a b}
def mass (f : ℝ → ℝ) (x a b : ℝ) := (volume.restrict (Ioc 0 x)).real (windows f a b)

def speeds (f : ℝ → ℝ) (y x L U : ℝ) :=
  ∀ s t : ℝ, y ≤ s → s < t → t ≤ x →
    L*(t-s) ≤ f s - f t ∧ f s - f t ≤ U*(t-s)

lemma pieces {f : ℝ → ℝ} {a b y x L U : ℝ} (hab : a ≤ b) (hL : 0 < L)
    (hs : speeds f y x L U) (k : ℤ) :
    (volume.restrict (Ioc 0 x)).real {t ∈ Icc y x | t ∈ windows f a b ∧ ⌊f t⌋ = k} ≤
      (b-a)/L := by
  let S := {t ∈ Icc y x | t ∈ windows f a b ∧ ⌊f t⌋ = k}
  have close : ∀ s ∈ S, ∀ t ∈ S, s ≤ t → t-s ≤ (b-a)/L := by
    rintro s ⟨⟨hs₁,hs₂⟩,⟨ha,hb⟩,he⟩ t ⟨⟨ht₁,ht₂⟩,⟨hc,hd⟩,hg⟩ hst
    rcases hst.eq_or_lt with h|h
    · rw [h,sub_self];exact div_nonneg (sub_nonneg.mpr hab) hL.le
    rw [le_div_iff₀ hL,mul_comm]
    refine (hs s t hs₁ h ht₂).1.trans ?_
    rw [Int.fract,he] at hb
    rw [Int.fract,hg] at hc
    linarith
  have hh : Metric.ediam S ≤ ENNReal.ofReal ((b-a)/L) := by
    apply Metric.ediam_le_of_forall_dist_le
    intro s h t h'
    rw [Real.dist_eq]
    rcases le_total s t with e|e
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
      exact close s h t h' e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      exact close t h' s h e
  have hl : (volume.restrict (Ioc 0 x)) S ≤ ENNReal.ofReal ((b-a)/L) :=
    (Measure.restrict_le_self S).trans ((Real.volume_le_diam S).trans hh)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hab) hL.le))

lemma finite_mass {f : ℝ → ℝ} {a b y x L U : ℝ} (hab : a ≤ b) (hy : 0 ≤ y)
    (hyx : y < x) (hL : 0 < L) (hU : 0 ≤ U) (hs : speeds f y x L U) :
    mass f x a b ≤ y + (U*x+2)*((b-a)/L) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 x)
  let _ : IsFiniteMeasure μ := by unfold μ;infer_instance
  let A := windows f a b
  let S (k : ℤ) := {t ∈ Icc y x | t ∈ A ∧ ⌊f t⌋ = k}
  let J := Finset.Icc ⌊f x⌋ ⌊f y⌋
  have mono : AntitoneOn f (Icc y x) := by
    intro s hs' t ht' hst
    rcases hst.eq_or_lt with e|e
    · rw [e]
    · exact sub_nonneg.mp ((mul_nonneg hL.le (sub_nonneg.mpr e.le)).trans
        (hs s t hs'.1 e ht'.2).1)
  have hc : (J.card:ℝ) ≤ U*x+2 := by
    have hm := mono (left_mem_Icc.mpr hyx.le) (right_mem_Icc.mpr hyx.le) hyx.le
    have hf := Int.floor_mono hm
    have hi : 0 ≤ ⌊f y⌋ + 1 - ⌊f x⌋ := by omega
    unfold J
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hi]
    push_cast
    linarith [Int.floor_le (f y), Int.lt_floor_add_one (f x),
      (hs y x le_rfl hyx le_rfl).2,mul_nonneg hU hy]
  have sub : A ∩ Ioc 0 x ⊆ Ioc 0 y ∪ ⋃ k ∈ J, S k := by
    rintro t ⟨ha,ht,htx⟩
    rcases le_or_gt t y with h|h
    · exact Or.inl ⟨ht,h⟩
    have hmem : t ∈ Icc y x := ⟨h.le,htx⟩
    refine Or.inr (mem_iUnion.mpr ⟨⌊f t⌋,mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,hmem,ha,rfl⟩⟩)
    · exact Int.floor_mono (mono hmem (right_mem_Icc.mpr hyx.le) htx)
    · exact Int.floor_mono (mono (left_mem_Icc.mpr hyx.le) hmem h.le)
  have hmass : mass f x a b = μ.real (A ∩ Ioc 0 x) := by
    unfold μ mass A
    rw [measureReal_restrict_apply' measurableSet_Ioc,measureReal_restrict_apply' measurableSet_Ioc,
      inter_assoc,inter_self]
  rw [hmass]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · unfold μ
    rw [measureReal_restrict_apply' measurableSet_Ioc]
    refine (measureReal_mono inter_subset_left (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).trans ?_
    rw [volume_real_Ioc_of_le hy,sub_zero]
  · refine (measureReal_biUnion_finset_le J S).trans ?_
    refine (Finset.sum_le_sum (fun k (_ : k ∈ J) => pieces hab hL hs k)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (div_nonneg (sub_nonneg.mpr hab) hL.le)

lemma cover_mass (f : ℝ → ℝ) (x a b : ℝ) (hx : 0 ≤ x) :
    x ≤ mass f x 0 a + (mass f x a b + mass f x b 1) := by
  let μ := volume.restrict (Ioc 0 x)
  have he : x = μ.real univ := by
    unfold μ
    rw [measureReal_restrict_apply_univ,volume_real_Ioc_of_le hx,sub_zero]
  have sub : (univ : Set ℝ) ⊆ windows f 0 a ∪ (windows f a b ∪ windows f b 1) := by
    intro t _
    rcases lt_or_ge (Int.fract (f t)) a with h|h
    · exact Or.inl ⟨Int.fract_nonneg _,h⟩
    rcases lt_or_ge (Int.fract (f t)) b with h'|h'
    · exact Or.inr (Or.inl ⟨h,h'⟩)
    exact Or.inr (Or.inr ⟨h',Int.fract_lt_one _⟩)
  let _ : IsFiniteMeasure μ := by unfold μ; infer_instance
  exact he.le.trans ((measureReal_mono sub).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))))
end
end ZetaSpeed

namespace ZetaSpeed
open OMA_mo_209033 Real Set Filter Topology MeasureTheory
noncomputable section

lemma phase_speed {d : ℝ} (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
    ∀ s t : ℝ, d*x ≤ s → s < t → t ≤ x →
      (log x - K)*(t-s) ≤ phase s - phase t ∧
        phase s - phase t ≤ (log x + K)*(t-s) := by
  let c := 2*π
  have hc : 0 < c := by unfold c;positivity
  let K := 16 + |log (c*d)| + |log c|
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [eventually_gt_atTop (1/(c*d))] with x hx
  have hx' := (div_lt_iff₀ (mul_pos hc hd)).mp hx
  have xp : 0 < x := (by positivity : 0 < 1/(c*d)).trans hx
  intro s t hs hst ht
  have hb : (c*d)*x ≤ c*s := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hc.le
  have h₁ : 1 ≤ c*s := by linarith
  have h₂ := mul_lt_mul_of_pos_left hst hc
  obtain ⟨hlo,hhi⟩ := accel h₁ h₂
  have low : log x - K ≤ log (c*s) - 15 := by
    have e := log_le_log (mul_pos (mul_pos hc hd) xp) hb
    rw [log_mul (mul_pos hc hd).ne' xp.ne'] at e
    unfold K
    linarith [neg_le_abs (log (c*d)),abs_nonneg (log c)]
  have high : log (c*t) + 15 ≤ log x + K := by
    have e := log_le_log (by linarith : 0 < c*t) (mul_le_mul_of_nonneg_left ht hc.le)
    rw [log_mul hc.ne' xp.ne'] at e
    unfold K
    linarith [le_abs_self (log c),abs_nonneg (log (c*d))]
  change _ ≤ psi (c*s)/c - psi (c*t)/c ∧ psi (c*s)/c - psi (c*t)/c ≤ _
  rw [← sub_div,le_div_iff₀ hc,div_le_iff₀ hc]
  constructor
  · linarith only [hlo,mul_le_mul_of_nonneg_right low (sub_nonneg.mpr h₂.le)]
  · linarith only [hhi,mul_le_mul_of_nonneg_right high (sub_nonneg.mpr h₂.le)]

lemma budget {d K x : ℝ} (hd : 0 < d) (hk : 0 < K) (hx : 1 ≤ x)
    (h : K + (2*K+2)/d < log x) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    d*x + ((log x + K)*x+2)*((b-a)/(log x - K)) ≤ (b-a+2*d)*x := by
  have hx0 : 0 < x := by linarith
  have hp : 0 < log x-K := by linarith [show 0 < (2*K+2)/d by positivity]
  have hlim : 2*K+2 ≤ (log x-K)*d := (div_le_iff₀ hd).mp (by linarith)
  have he : ((log x+K)*x+2) ≤ (1+d)*x*(log x-K) := by
    linarith only [hx,mul_le_mul_of_nonneg_right hlim hx0.le]
  have hc := mul_le_mul_of_nonneg_right he (div_nonneg (sub_nonneg.mpr hab) hp.le)
  refine (add_le_add le_rfl hc).trans ?_
  rw [mul_assoc ((1+d)*x),mul_div_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_right (show b-a ≤ 1 by linarith) (mul_pos hd hx0).le]
end
end ZetaSpeed

namespace ZetaSpeed
open Real Set Filter Topology MeasureTheory

lemma upper_mass {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ x : ℝ in atTop, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      mass phase x a b ≤ (b-a+2*d)*x := by
  obtain ⟨K,hK,hs⟩ := phase_speed hd
  filter_upwards [hs,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_gt_atTop (K + (2*K+2)/d))] with x h hx hlog
  intro a b ha hab hb
  have hp : 0 < x := by linarith
  have hL : 0 < log x - K := by linarith [show 0 < (2*K+2)/d by positivity]
  have hU : 0 ≤ log x + K := by linarith
  exact (finite_mass hab (mul_pos hd hp).le (mul_lt_of_lt_one_left hp hd') hL hU h).trans
    (budget hd hK hx hlog ha hb hab)

lemma uniform_phase (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    Tendsto (fun x : ℝ => mass phase x a b / x) atTop (𝓝 (b-a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := min (ε/8) (1/2)
  have hd : 0 < d := by unfold d;positivity
  have hde : 4*d < ε := by linarith [show d ≤ ε/8 from min_le_left _ _]
  have hd' : d < 1 := by linarith [show d ≤ 1/2 from min_le_right _ _]
  filter_upwards [upper_mass hd hd',eventually_gt_atTop (0:ℝ)] with x h hx
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hx,div_lt_iff₀ hx]
  have h₀ := h 0 a le_rfl ha (by linarith)
  have h₁ := h a b ha hab.le hb
  have h₂ := h b 1 (by linarith) hb le_rfl
  have h₃ := cover_mass phase x a b hx.le
  constructor <;> linarith only [h₀,h₁,h₂,h₃,mul_lt_mul_of_pos_right hde hx,mul_pos hd hx]

lemma transfer (a b x : ℝ) : mass argval x a b = mass phase x a b := by
  unfold mass
  rw [measureReal_restrict_apply' measurableSet_Ioc,measureReal_restrict_apply' measurableSet_Ioc]
  apply measureReal_congr
  filter_upwards [phase_identity] with t ht
  change (t ∈ windows argval a b ∩ Ioc 0 x) = (t ∈ windows phase a b ∩ Ioc 0 x)
  by_cases h : t ∈ Ioc 0 x
  · simp only [windows,mem_inter_iff,mem_ofPred_eq,ht h.1.le]
  · simp [h]
end ZetaSpeed

theorem OMA.solution : OMA.R_mo_407685_R1.H1 := by
  intro a b ha hab hb
  change Filter.Tendsto (fun x : ℝ => ZetaSpeed.mass ZetaSpeed.argval x a b / x) _ _
  simp_rw [ZetaSpeed.transfer]
  exact ZetaSpeed.uniform_phase a b ha hab hb
