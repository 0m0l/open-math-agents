import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Classical fourth moment upper bound of the Riemann zeta function on the critical line.
Adapts the balanced zeta-squared approximate functional equation (P90)
and off-diagonal Dirichlet polynomial mean-square estimate (ZetaMomentsH2Proof)
from open-math-agents main.
-/

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def critical (t : ℝ) : ℂ := (1 / 2 : ℂ) + I * t

noncomputable def gammaRatio (t : ℝ) : ℂ :=
  conj (Gammaℝ (critical t)) / Gammaℝ (critical t)

def divisorCoeff (n : ℕ) : ℕ := n.divisors.card

noncomputable def dirichletPoly (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N,
    (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t)

noncomputable def cutoff (t : ℝ) : ℕ := ⌊t / (2 * π)⌋₊

noncomputable def mainPoly (t : ℝ) : ℂ := dirichletPoly (cutoff t) t

noncomputable def error (t : ℝ) : ℂ :=
  riemannZeta (critical t) ^ 2 -
    (mainPoly t + gammaRatio t ^ 2 * conj (mainPoly t))

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

@[simp] lemma critical_re (t : ℝ) : (critical t).re = 1 / 2 := by
  simp [critical]

@[simp] lemma critical_im (t : ℝ) : (critical t).im = t := by
  simp [critical]

lemma critical_re_pos (t : ℝ) : 0 < (critical t).re := by
  rw [critical_re]
  norm_num

lemma critical_ne_zero (t : ℝ) : critical t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simpa using this

lemma critical_ne_one (t : ℝ) : critical t ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  norm_num at this

lemma critical_ne_neg_nat (t : ℝ) (n : ℕ) : critical t ≠ -(n : ℂ) := by
  intro h
  have := congrArg Complex.re h
  simp only [critical_re, neg_re, natCast_re] at this
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

@[simp] lemma conj_critical (t : ℝ) : conj (critical t) = critical (-t) := by
  apply Complex.ext <;> simp [critical]

lemma one_sub_critical (t : ℝ) : 1 - critical t = conj (critical t) := by
  apply Complex.ext <;> simp [critical] <;> ring

lemma critical_add_conj (t : ℝ) : critical t + conj (critical t) = 1 := by
  rw [← one_sub_critical]
  ring

lemma continuous_critical : Continuous critical := by
  exact continuous_const.add (continuous_const.mul Complex.continuous_ofReal)

lemma gamma_critical_ne_zero (t : ℝ) : Gammaℝ (critical t) ≠ 0 :=
  Gammaℝ_ne_zero_of_re_pos (critical_re_pos t)

lemma gamma_critical_conj_ne_zero (t : ℝ) : conj (Gammaℝ (critical t)) ≠ 0 := by
  simpa using (map_ne_zero (starRingEnd ℂ)).mpr (gamma_critical_ne_zero t)

lemma gammaRatio_ne_zero (t : ℝ) : gammaRatio t ≠ 0 := by
  exact div_ne_zero (gamma_critical_conj_ne_zero t) (gamma_critical_ne_zero t)

@[simp] lemma norm_gammaRatio (t : ℝ) : ‖gammaRatio t‖ = 1 := by
  rw [gammaRatio, norm_div, norm_conj, div_self]
  exact norm_ne_zero_iff.mpr (gamma_critical_ne_zero t)

@[simp] lemma norm_gammaRatio_pow (t : ℝ) (n : ℕ) : ‖gammaRatio t ^ n‖ = 1 := by
  rw [norm_pow, norm_gammaRatio, one_pow]

lemma norm_gammaRatio_pow_mul (t : ℝ) (n : ℕ) (z : ℂ) :
    ‖gammaRatio t ^ n * z‖ = ‖z‖ := by
  rw [norm_mul, norm_gammaRatio_pow, one_mul]

lemma norm_gammaRatio_pow_mul_conj (t : ℝ) (n : ℕ) (z : ℂ) :
    ‖gammaRatio t ^ n * conj z‖ = ‖z‖ := by
  rw [norm_gammaRatio_pow_mul, norm_conj]

lemma conj_gammaRatio (t : ℝ) : conj (gammaRatio t) = (gammaRatio t)⁻¹ := by
  simp [gammaRatio, inv_div]

lemma gammaRatio_mul_conj (t : ℝ) : gammaRatio t * conj (gammaRatio t) = 1 := by
  rw [conj_gammaRatio, mul_inv_cancel₀ (gammaRatio_ne_zero t)]

lemma conj_mul_gammaRatio (t : ℝ) : conj (gammaRatio t) * gammaRatio t = 1 := by
  rw [mul_comm, gammaRatio_mul_conj]

lemma differentiableAt_GammaReal_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℝ s := by
  have h := (differentiable_Gammaℝ_inv s).inv
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))
  have he : (fun z : ℂ => (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ := by
    funext z
    exact inv_inv (Gammaℝ z)
  rw [he] at h
  exact h

lemma continuousAt_GammaReal_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ContinuousAt Gammaℝ s :=
  (differentiableAt_GammaReal_of_re_pos hs).continuousAt

lemma continuous_gamma_critical : Continuous (fun t : ℝ => Gammaℝ (critical t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (continuousAt_GammaReal_of_re_pos (critical_re_pos t)).comp
    continuous_critical.continuousAt

lemma continuous_gammaRatio : Continuous gammaRatio := by
  exact (Complex.continuous_conj.comp continuous_gamma_critical).div
    continuous_gamma_critical gamma_critical_ne_zero

lemma continuous_gammaRatio_pow (n : ℕ) : Continuous (fun t : ℝ => gammaRatio t ^ n) :=
  continuous_gammaRatio.pow n

lemma continuous_zeta_critical : Continuous (fun t : ℝ => riemannZeta (critical t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (differentiableAt_riemannZeta (critical_ne_one t)).continuousAt.comp
    continuous_critical.continuousAt

lemma continuous_zeta_critical_pow (n : ℕ) :
    Continuous (fun t : ℝ => riemannZeta (critical t) ^ n) :=
  continuous_zeta_critical.pow n

lemma GammaReal_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : ((π : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have hexp : -conj s / 2 = conj (-s / 2) := by
    rw [map_div₀, map_neg, Complex.conj_ofNat]
  have hdiv : conj s / 2 = conj (s / 2) := by
    rw [map_div₀, Complex.conj_ofNat]
  rw [Gammaℝ_def, Gammaℝ_def, hexp, hdiv, Complex.cpow_conj _ _ harg,
    Complex.Gamma_conj, map_mul, Complex.conj_ofReal]

lemma gamma_critical_neg (t : ℝ) : Gammaℝ (critical (-t)) = conj (Gammaℝ (critical t)) := by
  rw [← conj_critical, GammaReal_conj]

lemma gammaRatio_neg (t : ℝ) : gammaRatio (-t) = conj (gammaRatio t) := by
  simp only [gammaRatio, gamma_critical_neg, map_div₀, conj_conj]

lemma gammaRatio_eq_reflected (t : ℝ) :
    gammaRatio t = Gammaℝ (1 - critical t) / Gammaℝ (critical t) := by
  rw [gammaRatio, one_sub_critical, GammaReal_conj]

lemma gammaRatio_mul_GammaReal (t : ℝ) :
    gammaRatio t * Gammaℝ (critical t) = conj (Gammaℝ (critical t)) := by
  exact div_mul_cancel₀ _ (gamma_critical_ne_zero t)

@[simp] lemma half_critical_re (t : ℝ) : (critical t / 2).re = 1 / 4 := by
  rw [Complex.div_ofNat_re, critical_re]
  norm_num

lemma half_critical_re_pos (t : ℝ) : 0 < (critical t / 2).re := by
  rw [half_critical_re]
  norm_num

lemma Gamma_half_critical_ne_zero (t : ℝ) : Gamma (critical t / 2) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (half_critical_re_pos t)

lemma pi_power_conjugate_quotient (t : ℝ) :
    conj ((π : ℂ) ^ (-critical t / 2)) / (π : ℂ) ^ (-critical t / 2) =
      (π : ℂ) ^ (I * t) := by
  have harg : ((π : ℝ) : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_ne_zero.symm
  have hc : conj ((π : ℂ) ^ (-critical t / 2)) =
      (π : ℂ) ^ conj (-critical t / 2) := by
    simpa only [Complex.conj_ofReal] using
      (Complex.cpow_conj (π : ℂ) (-critical t / 2) harg).symm
  rw [hc, ← Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  congr 1
  rw [map_div₀, map_neg, Complex.conj_ofNat, conj_critical]
  simp only [critical, ofReal_neg]
  ring

lemma gammaRatio_factor (t : ℝ) :
    gammaRatio t = (π : ℂ) ^ (I * t) *
      (conj (Gamma (critical t / 2)) / Gamma (critical t / 2)) := by
  unfold gammaRatio
  rw [Gammaℝ_def, map_mul]
  calc
    _ = (conj ((π : ℂ) ^ (-critical t / 2)) / (π : ℂ) ^ (-critical t / 2)) *
        (conj (Gamma (critical t / 2)) / Gamma (critical t / 2)) := by
      rw [div_mul_div_comm]
    _ = _ := by rw [pi_power_conjugate_quotient]

lemma GammaSeq_conjugate_quotient_tendsto (t : ℝ) :
    Tendsto (fun N : ℕ => conj (GammaSeq (critical t / 2) N) /
        GammaSeq (critical t / 2) N) atTop
      (𝓝 (conj (Gamma (critical t / 2)) / Gamma (critical t / 2))) := by
  have h := GammaSeq_tendsto_Gamma (critical t / 2)
  exact ((Complex.continuous_conj.tendsto _).comp h).div h
    (Gamma_half_critical_ne_zero t)

lemma gammaRatio_euler_limit (t : ℝ) :
    Tendsto (fun N : ℕ => (π : ℂ) ^ (I * t) *
        (conj (GammaSeq (critical t / 2) N) / GammaSeq (critical t / 2) N))
      atTop (𝓝 (gammaRatio t)) := by
  rw [gammaRatio_factor]
  exact tendsto_const_nhds.mul (GammaSeq_conjugate_quotient_tendsto t)

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma norm_Gamma_le_real_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs, Complex.GammaIntegral]
  calc
    _ ≤ ∫ x : ℝ in Ioi 0,
        ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ :=
      norm_integral_le_integral_norm _
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      simp

lemma norm_complex_sin_le_exp_abs_im (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h : 2 * ‖Complex.sin z‖ ≤ Real.exp z.im + Real.exp (-z.im) := by
    calc
      2 * ‖Complex.sin z‖ = ‖(2 : ℂ) * Complex.sin z‖ := by
        rw [norm_mul]
        norm_num
      _ = ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ := by
        rw [Complex.two_sin, norm_mul, Complex.norm_I, mul_one]
      _ ≤ Real.exp z.im + Real.exp (-z.im) := by
        simpa only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg] using
          norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  have h₁ : Real.exp z.im ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (le_abs_self z.im)
  have h₂ : Real.exp (-z.im) ≤ Real.exp |z.im| :=
    Real.exp_le_exp.mpr (neg_le_abs z.im)
  linarith

lemma Gamma_inverse_reflection {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    (Complex.Gamma s)⁻¹ =
      Complex.Gamma (1 - s) * Complex.sin ((π : ℂ) * s) / (π : ℂ) := by
  have hs1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hg : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hg' : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs1
  have he := Complex.Gamma_mul_Gamma_one_sub s
  have hsin : Complex.sin ((π : ℂ) * s) ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at he
    exact (mul_ne_zero hg hg') he
  have hprod : Complex.Gamma s * Complex.Gamma (1 - s) *
      Complex.sin ((π : ℂ) * s) = (π : ℂ) := (eq_div_iff hsin).mp he
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr
  conv_lhs => rw [← hprod]
  calc
    _ = ((Complex.Gamma s)⁻¹ * Complex.Gamma s) *
        (Complex.Gamma (1 - s) * Complex.sin ((π : ℂ) * s)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hg, one_mul]

lemma norm_inverse_Gamma_le {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1) :
    ‖(Complex.Gamma s)⁻¹‖ ≤
      (Real.Gamma (1 - s.re) / π) * Real.exp (π * |s.im|) := by
  have hs1 : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have hg := norm_Gamma_le_real_Gamma_of_re_pos hs1
  have hsin := norm_complex_sin_le_exp_abs_im ((π : ℂ) * s)
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, abs_mul,
    abs_of_pos Real.pi_pos] at hsin
  simp only [sub_re, one_re] at hg
  rw [Gamma_inverse_reflection hs hs', norm_div, norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ (Real.Gamma (1 - s.re) * Real.exp (π * |s.im|)) / π := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hg hsin (norm_nonneg _) (Real.Gamma_pos_of_pos (by linarith)).le)
        Real.pi_pos.le
    _ = _ := by ring

@[simp] lemma half_critical_im (t : ℝ) : (critical t / 2).im = t / 2 := by
  rw [Complex.div_ofNat_im, critical_im]

lemma norm_inverse_Gamma_half_critical_le (t : ℝ) :
    ‖(Complex.Gamma (critical t / 2))⁻¹‖ ≤
      (Real.Gamma (3 / 4) / π) * Real.exp (π * |t| / 2) := by
  have h := norm_inverse_Gamma_le (half_critical_re_pos t)
    (show (critical t / 2).re < 1 by rw [half_critical_re]; norm_num)
  simpa only [half_critical_re, half_critical_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, mul_div_assoc] using h

lemma norm_inverse_Gamma_half_critical_le_of_nonneg (t : ℝ) (ht : 0 ≤ t) :
    ‖(Complex.Gamma (critical t / 2))⁻¹‖ ≤
      (Real.Gamma (3 / 4) / π) * Real.exp (π * t / 2) := by
  simpa only [abs_of_nonneg ht] using norm_inverse_Gamma_half_critical_le t

lemma norm_GammaReal_le {s : ℂ} (hs : 0 < s.re) :
    ‖Gammaℝ s‖ ≤ π ^ (-s.re / 2) * Real.Gamma (s.re / 2) := by
  have hs2 : 0 < (s / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hs (by norm_num)
  have h := norm_Gamma_le_real_Gamma_of_re_pos hs2
  rw [Complex.div_ofNat_re] at h
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.div_ofNat_re, neg_re]
  exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg Real.pi_pos.le _)

lemma norm_inverse_GammaReal_eq (s : ℂ) :
    ‖(Gammaℝ s)⁻¹‖ = ‖(Complex.Gamma (s / 2))⁻¹‖ * π ^ (s.re / 2) := by
  rw [Gammaℝ_def, mul_inv_rev, norm_mul, ← Complex.cpow_neg]
  rw [show -(-s / 2) = s / 2 by ring]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Complex.div_ofNat_re]

lemma norm_inverse_GammaReal_critical_le (t : ℝ) :
    ‖(Gammaℝ (critical t))⁻¹‖ ≤
      (π ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) / π) * Real.exp (π * |t| / 2) := by
  rw [norm_inverse_GammaReal_eq, critical_re]
  have hpow : ((1 / 2 : ℝ) / 2) = 1 / 4 := by norm_num
  rw [hpow]
  calc
    _ ≤ ((Real.Gamma (3 / 4) / π) * Real.exp (π * |t| / 2)) * π ^ (1 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right (norm_inverse_Gamma_half_critical_le t)
        (Real.rpow_nonneg Real.pi_pos.le _)
    _ = _ := by ring

lemma norm_GammaReal_original_vertical_le (t v : ℝ) :
    ‖Gammaℝ (critical t + 2 + I * v)‖ ≤
      π ^ (-5 / 4 : ℝ) * Real.Gamma (5 / 4) := by
  have hre : (critical t + 2 + I * v).re = 5 / 2 := by
    norm_num [add_re, critical_re, mul_re]
  have h := norm_GammaReal_le (show 0 < (critical t + 2 + I * v).re by rw [hre]; norm_num)
  rw [hre] at h
  norm_num only [neg_div, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
  simpa only [neg_div] using h

noncomputable def gammaVerticalConstant : ℝ :=
  (π ^ (-5 / 4 : ℝ) * Real.Gamma (5 / 4)) *
    (π ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) / π)

lemma gammaVerticalConstant_nonneg : 0 ≤ gammaVerticalConstant := by
  have h₁ : 0 < Real.Gamma (5 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have h₂ : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  unfold gammaVerticalConstant
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) h₁.le)
    (div_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) h₂.le) Real.pi_pos.le)

lemma norm_GammaReal_original_vertical_ratio_le (t v : ℝ) :
    ‖Gammaℝ (critical t + 2 + I * v) / Gammaℝ (critical t)‖ ≤
      gammaVerticalConstant * Real.exp (π * |t| / 2) := by
  rw [div_eq_mul_inv, norm_mul]
  have hpos : 0 ≤ π ^ (-5 / 4 : ℝ) * Real.Gamma (5 / 4) :=
    mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
      (Real.Gamma_pos_of_pos (by norm_num)).le
  calc
    _ ≤ (π ^ (-5 / 4 : ℝ) * Real.Gamma (5 / 4)) *
        ((π ^ (1 / 4 : ℝ) * Real.Gamma (3 / 4) / π) * Real.exp (π * |t| / 2)) :=
      mul_le_mul (norm_GammaReal_original_vertical_le t v)
        (norm_inverse_GammaReal_critical_le t) (norm_nonneg _) hpos
    _ = _ := by unfold gammaVerticalConstant; ring

lemma norm_GammaReal_original_vertical_ratio_le_of_nonneg (t v : ℝ) (ht : 0 ≤ t) :
    ‖Gammaℝ (critical t + 2 + I * v) / Gammaℝ (critical t)‖ ≤
      gammaVerticalConstant * Real.exp (π * t / 2) := by
  simpa only [abs_of_nonneg ht] using norm_GammaReal_original_vertical_ratio_le t v

end P90

namespace P90

open Finset

lemma card_divisors_le_twice_small (n Y : ℕ) (hnY : n ≤ Y) :
    n.divisors.card ≤ 2 * (n.divisors.filter (· ≤ Nat.sqrt Y)).card := by
  by_cases hn : n = 0
  · simp [hn]
  have hlarge : (n.divisors.filter (fun d => ¬d ≤ Nat.sqrt Y)).card ≤
      (n.divisors.filter (fun d => d ≤ Nat.sqrt Y)).card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      obtain ⟨hdmem, hdlarge⟩ := Finset.mem_filter.mp hd
      have hdvd := Nat.dvd_of_mem_divisors hdmem
      have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hn⟩, ?_⟩
      change n / d ≤ Nat.sqrt Y
      by_contra hquot
      have hdlt : Nat.sqrt Y < d := by omega
      have hqlt : Nat.sqrt Y < n / d := by omega
      have hYlt := Nat.lt_succ_sqrt Y
      have hmul := Nat.mul_le_mul (Nat.succ_le_of_lt hdlt) (Nat.succ_le_of_lt hqlt)
      omega
    · intro a ha b hb hab
      change n / a = n / b at hab
      have ha' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
      have hb' := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hb).1
      calc
        a = n / (n / a) := (Nat.div_div_self ha' hn).symm
        _ = n / (n / b) := by rw [hab]
        _ = b := Nat.div_div_self hb' hn
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := n.divisors) (p := fun d => d ≤ Nat.sqrt Y)
  omega

lemma card_multiples_Ioc (N H d : ℕ) (hd : 0 < d) :
    ((Finset.Ioc N (N + H)).filter (fun n => d ∣ n)).card =
      (N + H) / d - N / d := by
  calc
    _ = (Finset.Ioc (N / d) ((N + H) / d)).card := by
      apply Finset.card_bij (fun n _ => n / d)
      · intro n hn
        obtain ⟨hnmem, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hNn, hnY⟩ := Finset.mem_Ioc.mp hnmem
        refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hnY⟩
        rw [Nat.div_lt_iff_lt_mul hd]
        simpa [Nat.div_mul_cancel hdvd] using hNn
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        calc
          a = (a / d) * d := (Nat.div_mul_cancel ha').symm
          _ = (b / d) * d := by rw [hab]
          _ = b := Nat.div_mul_cancel hb'
      · intro k hk
        obtain ⟨hNk, hkY⟩ := Finset.mem_Ioc.mp hk
        refine ⟨k * d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩,
          dvd_mul_left d k⟩, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul hd).mp hNk
        · exact (Nat.le_div_iff_mul_le hd).mp hkY
        · exact Nat.mul_div_cancel k hd
    _ = (N + H) / d - N / d := Nat.card_Ioc _ _

lemma cast_div_sub_div_le (N H d : ℕ) (hd : 0 < d) :
    (((N + H) / d - N / d : ℕ) : ℝ) ≤ (H : ℝ) / d + 1 := by
  have hmono : N / d ≤ (N + H) / d := Nat.div_le_div_right (Nat.le_add_right N H)
  rw [Nat.cast_sub hmono]
  have hdp : (0 : ℝ) < d := by exact_mod_cast hd
  have hupper : (((N + H) / d : ℕ) : ℝ) * d ≤ (N : ℝ) + H := by
    exact_mod_cast Nat.div_mul_le_self (N + H) d
  have hlower : (N : ℝ) < ((N / d : ℕ) + 1 : ℝ) * d := by
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (N / d)))
  have hdiv : ((H : ℝ) / d) * d = H := div_mul_cancel₀ _ hdp.ne'
  nlinarith

lemma small_divisors_eq (n R : ℕ) (hn : n ≠ 0) :
    n.divisors.filter (· ≤ R) = (Finset.Icc 1 R).filter (fun d => d ∣ n) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, hdR⟩
    exact ⟨⟨Nat.pos_of_mem_divisors hd, hdR⟩, Nat.dvd_of_mem_divisors hd⟩
  · rintro ⟨⟨_, hdR⟩, hd⟩
    exact ⟨Nat.mem_divisors.mpr ⟨hd, hn⟩, hdR⟩

lemma sum_small_divisors_eq_div (N H R : ℕ) :
    (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.filter (· ≤ R)).card) =
      ∑ d ∈ Finset.Icc 1 R, ((N + H) / d - N / d) := by
  calc
    _ = ∑ n ∈ Finset.Ioc N (N + H),
        ∑ d ∈ Finset.Icc 1 R, if d ∣ n then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
      rw [small_divisors_eq n R hn0, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ d ∈ Finset.Icc 1 R,
        ∑ n ∈ Finset.Ioc N (N + H), if d ∣ n then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
      simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using card_multiples_Ioc N H d hd0

lemma sum_card_divisors_Ioc_le_floor (N H : ℕ) :
    (∑ n ∈ Finset.Ioc N (N + H), n.divisors.card) ≤
      2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (N + H)), ((N + H) / d - N / d) := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc N (N + H),
        2 * (n.divisors.filter (· ≤ Nat.sqrt (N + H))).card := by
      apply Finset.sum_le_sum
      intro n hn
      exact card_divisors_le_twice_small n (N + H) (Finset.mem_Ioc.mp hn).2
    _ = 2 * ∑ n ∈ Finset.Ioc N (N + H),
        (n.divisors.filter (· ≤ Nat.sqrt (N + H))).card := (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [sum_small_divisors_eq_div]

lemma sum_card_divisors_Ioc_le_harmonic (N H : ℕ) :
    (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ)) ≤
      2 * (H : ℝ) * (harmonic (Nat.sqrt (N + H)) : ℝ) +
        2 * (Nat.sqrt (N + H) : ℝ) := by
  have hnat := sum_card_divisors_Ioc_le_floor N H
  have hcast : (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ)) ≤
      2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (N + H)),
        (((N + H) / d - N / d : ℕ) : ℝ) := by exact_mod_cast hnat
  calc
    _ ≤ 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (N + H)),
        (((N + H) / d - N / d : ℕ) : ℝ) := hcast
    _ ≤ 2 * ∑ d ∈ Finset.Icc 1 (Nat.sqrt (N + H)), ((H : ℝ) / d + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro d hd
      exact cast_div_sub_div_le N H d (Finset.mem_Icc.mp hd).1
    _ = _ := by
      have hsum : (∑ d ∈ Finset.Icc 1 (Nat.sqrt (N + H)), (H : ℝ) / d) =
          (H : ℝ) * (harmonic (Nat.sqrt (N + H)) : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
          div_eq_mul_inv, Finset.mul_sum]
      rw [Finset.sum_add_distrib, hsum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
      ring

lemma sum_card_divisors_Ioc_le_log (N H : ℕ) :
    (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ)) ≤
      2 * (H : ℝ) * (1 + Real.log (Nat.sqrt (N + H))) +
        2 * (Nat.sqrt (N + H) : ℝ) := by
  apply (sum_card_divisors_Ioc_le_harmonic N H).trans
  have hH : (0 : ℝ) ≤ 2 * (H : ℝ) := by positivity
  exact add_le_add
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hH) le_rfl

lemma sum_card_divisors_mul_le_log (N H : ℕ) (w : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hw : ∀ n ∈ Finset.Ioc N (N + H), w n ≤ B) :
    (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ) * w n) ≤
      B * (2 * (H : ℝ) * (1 + Real.log (Nat.sqrt (N + H))) +
        2 * (Nat.sqrt (N + H) : ℝ)) := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ) * B := by
      apply Finset.sum_le_sum
      intro n hn
      exact mul_le_mul_of_nonneg_left (hw n hn) (Nat.cast_nonneg _)
    _ = B * ∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ) := by
      simp only [Finset.mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_card_divisors_Ioc_le_log N H) hB

lemma sum_card_divisors_div_sqrt_Ioc_le (N H : ℕ) (hN : 0 < N) :
    (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ) / Real.sqrt n) ≤
      (2 * (H : ℝ) * (1 + Real.log (Nat.sqrt (N + H))) +
        2 * (Nat.sqrt (N + H) : ℝ)) / Real.sqrt N := by
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  calc
    _ ≤ ∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ) / Real.sqrt N := by
      apply Finset.sum_le_sum
      intro n hn
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.le
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsN (Real.sqrt_le_sqrt hNn)
    _ = (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ)) / Real.sqrt N :=
      (Finset.sum_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right (sum_card_divisors_Ioc_le_log N H) hsN.le

lemma sum_card_divisors_div_sqrt_short (N H : ℕ) (K : ℝ)
    (hN : 0 < N) (hHN : H ≤ N) (hH : (H : ℝ) ≤ K * Real.sqrt N) :
    (∑ n ∈ Finset.Ioc N (N + H), (n.divisors.card : ℝ) / Real.sqrt n) ≤
      (2 * K + 4) * (1 + Real.log (N + H : ℕ)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNR
  have hsN2 : Real.sqrt (N : ℝ) ^ 2 = N := Real.sq_sqrt hNR.le
  have hYpos : 0 < N + H := by omega
  have hYone : (1 : ℝ) ≤ (N + H : ℕ) := by exact_mod_cast hYpos
  have hYbound : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast (show N + H ≤ 2 * N by omega)
  have hRpos : (0 : ℝ) < Nat.sqrt (N + H) := by
    exact_mod_cast Nat.sqrt_pos.mpr hYpos
  have hRsq : (Nat.sqrt (N + H) : ℝ) ^ 2 ≤ (N + H : ℕ) := by
    exact_mod_cast Nat.sqrt_le' (N + H)
  have hRbound : (Nat.sqrt (N + H) : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    apply (Real.le_sqrt_of_sq_le hRsq).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), ?_⟩
    calc
      ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := hYbound
      _ ≤ 4 * (N : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hNR.le
      _ = (2 * Real.sqrt (N : ℝ)) ^ 2 := by rw [mul_pow, hsN2]; ring
  have hlog : Real.log (Nat.sqrt (N + H)) ≤ Real.log (N + H : ℕ) := by
    apply Real.log_le_log hRpos
    exact_mod_cast Nat.sqrt_le_self (N + H)
  have hlog0 : 0 ≤ Real.log (N + H : ℕ) := Real.log_nonneg hYone
  have hL0 : 0 ≤ 1 + Real.log (N + H : ℕ) := add_nonneg zero_le_one hlog0
  have hH2 : 2 * (H : ℝ) ≤ 2 * K * Real.sqrt N := by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hH (by norm_num : (0 : ℝ) ≤ 2)
  have hmain : 2 * (H : ℝ) * (1 + Real.log (Nat.sqrt (N + H))) ≤
      (2 * K * Real.sqrt N) * (1 + Real.log (N + H : ℕ)) := by
    calc
      _ ≤ 2 * (H : ℝ) * (1 + Real.log (N + H : ℕ)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog)
          (mul_nonneg (by norm_num) (Nat.cast_nonneg H))
      _ ≤ _ := mul_le_mul_of_nonneg_right hH2 hL0
  have hrem : 2 * (Nat.sqrt (N + H) : ℝ) ≤
      4 * Real.sqrt N * (1 + Real.log (N + H : ℕ)) := by
    calc
      _ ≤ 2 * (2 * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hRbound (by norm_num)
      _ = 4 * Real.sqrt N := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left
          (show 1 ≤ 1 + Real.log (N + H : ℕ) from le_add_of_nonneg_right hlog0)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg (N : ℝ)))
        simpa only [mul_one] using this
  apply (sum_card_divisors_div_sqrt_Ioc_le N H hN).trans
  apply (div_le_iff₀ hsN).mpr
  calc
    _ ≤ (2 * K * Real.sqrt N) * (1 + Real.log (N + H : ℕ)) +
        4 * Real.sqrt N * (1 + Real.log (N + H : ℕ)) := add_le_add hmain hrem
    _ = _ := by ring

end P90

namespace P90

open Complex Finset

lemma divisorCoeff_convolution :
    LSeries.convolution (1 : ℕ → ℂ) 1 = fun n => (divisorCoeff n : ℂ) := by
  funext n
  calc
    _ = ∑ p ∈ n.divisorsAntidiagonal, (1 : ℂ) := by
      simp [LSeries.convolution_def]
    _ = ∑ d ∈ n.divisors, (1 : ℂ) := Nat.sum_divisorsAntidiagonal (fun _ _ => (1 : ℂ))
    _ = _ := by simp [divisorCoeff]

lemma hasSum_divisor_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s))
      (riemannZeta s ^ 2) := by
  have h := (LSeriesHasSum_one hs).convolution (LSeriesHasSum_one hs)
  rw [divisorCoeff_convolution] at h
  have hzero : (divisorCoeff 0 : ℂ) = 0 := by simp [divisorCoeff]
  have hterm : LSeries.term (fun n => (divisorCoeff n : ℂ)) s =
      fun n => (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    exact LSeries.term_def₀ (f := fun k => (divisorCoeff k : ℂ)) hzero s n
  rw [LSeriesHasSum, hterm] at h
  simpa only [pow_two] using h

lemma summable_divisor_series {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)) :=
  (hasSum_divisor_series hs).summable

lemma summable_norm_divisor_series {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)‖) :=
  (summable_divisor_series hs).norm

lemma riemannZeta_sq_eq_tsum_divisor {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ^ 2 = ∑' n : ℕ, (divisorCoeff n : ℂ) * (n : ℂ) ^ (-s) :=
  (hasSum_divisor_series hs).tsum_eq.symm

lemma hasSum_divisor_series_succ {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))
      (riemannZeta s ^ 2) := by
  simpa only [Finset.sum_range_one, divisorCoeff, Nat.divisors_zero, Finset.card_empty,
    Nat.cast_zero, zero_mul, sub_zero] using
    (hasSum_nat_add_iff' 1).mpr (hasSum_divisor_series hs)

lemma summable_divisor_series_succ {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
  (hasSum_divisor_series_succ hs).summable

lemma riemannZeta_sq_eq_tsum_divisor_succ {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ^ 2 =
      ∑' n : ℕ, (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s) :=
  (hasSum_divisor_series_succ hs).tsum_eq.symm

lemma norm_divisor_series_term (n : ℕ) (s : ℂ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)‖ =
      (divisorCoeff n : ℝ) * (n : ℝ) ^ (-s.re) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorCoeff]
  · rw [norm_mul, Complex.norm_natCast,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]

lemma summable_divisor_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (divisorCoeff n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have h := summable_norm_divisor_series (s := (σ : ℂ)) hσ
  apply h.congr
  intro n
  simpa only [Complex.ofReal_re] using norm_divisor_series_term n (σ : ℂ)

lemma summable_divisor_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (divisorCoeff n : ℝ) / (n : ℝ) ^ σ) := by
  apply (summable_divisor_rpow hσ).congr
  intro n
  rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

lemma norm_divisor_series_term_le {σ : ℝ} {s : ℂ} (hs : σ ≤ s.re) (n : ℕ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-s)‖ ≤
      (divisorCoeff n : ℝ) * (n : ℝ) ^ (-σ) := by
  rw [norm_divisor_series_term]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorCoeff]
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    · exact neg_le_neg hs

end P90

open Complex Filter
open scoped Topology

namespace P90

lemma norm_log_one_add_sub_self_le_sq {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := by
  have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu (by norm_num)
  have hp : 0 < 1 - ‖u‖ := by linarith
  have hi : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).mpr
    linarith
  calc
    ‖Complex.log (1 + u) - u‖
        ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := Complex.norm_log_one_add_sub_self_le hu1
    _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
    _ = ‖u‖ ^ 2 := by ring

lemma one_add_ne_zero_of_norm_le_half {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    1 + u ≠ 0 := by
  intro h
  have he : u = -1 := by linear_combination h
  rw [he, norm_neg, norm_one] at hu
  norm_num at hu

lemma gammaSeq_ratio_product {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ Finset.range (N + 1), z + (j : ℂ) ≠ 0)
    (hzh : ∀ j ∈ Finset.range (N + 1), z + h + (j : ℂ) ≠ 0) :
    Complex.GammaSeq (z + h) N / Complex.GammaSeq z N =
      (N : ℂ) ^ h * ∏ j ∈ Finset.range (N + 1),
        (z + (j : ℂ)) / (z + h + (j : ℂ)) := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpow : (N : ℂ) ^ z ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hNC]
    exact Complex.exp_ne_zero _
  have hfact : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hprod : (∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hz
  have hprodh : (∏ j ∈ Finset.range (N + 1), (z + h + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hzh
  simp only [Complex.GammaSeq, Complex.cpow_add _ _ hNC, Finset.prod_div_distrib]
  field_simp

lemma gammaSeq_ratio_exp {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ Finset.range (N + 1), z + (j : ℂ) ≠ 0)
    (hsmall : ∀ j ∈ Finset.range (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    Complex.GammaSeq (z + h) N / Complex.GammaSeq z N =
      Complex.exp ((Complex.log (N : ℂ)) * h -
        ∑ j ∈ Finset.range (N + 1), Complex.log (1 + h / (z + (j : ℂ)))) := by
  have hzh : ∀ j ∈ Finset.range (N + 1), z + h + (j : ℂ) ≠ 0 := by
    intro j hj
    have hn := one_add_ne_zero_of_norm_le_half (hsmall j hj)
    have hd := hz j hj
    intro he
    apply hn
    field_simp
    linear_combination he
  rw [gammaSeq_ratio_product hN hz hzh]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      (z + (j : ℂ)) / (z + h + (j : ℂ)) =
        Complex.exp (-Complex.log (1 + h / (z + (j : ℂ)))) := by
    intro j hj
    rw [Complex.exp_neg, Complex.exp_log (one_add_ne_zero_of_norm_le_half (hsmall j hj))]
    have hd := hz j hj
    field_simp
    ring
  rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum]
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hN), ← Complex.exp_add]
  congr 1
  rw [Finset.sum_neg_distrib]
  ring

noncomputable def gammaHarmonicDefect (z : ℂ) (N : ℕ) : ℂ :=
  Complex.log (N : ℂ) - Complex.log z -
    ∑ j ∈ Finset.range (N + 1), (z + (j : ℂ))⁻¹

noncomputable def gammaReciprocalSquareSum (z : ℂ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), (‖z + (j : ℂ)‖ ^ 2)⁻¹

lemma gammaSeq_ratio_normalized_exp {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ Finset.range (N + 1), z + (j : ℂ) ≠ 0)
    (hsmall : ∀ j ∈ Finset.range (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    Complex.GammaSeq (z + h) N / Complex.GammaSeq z N *
        Complex.exp (-h * Complex.log z) =
      Complex.exp (h * gammaHarmonicDefect z N -
        ∑ j ∈ Finset.range (N + 1),
          (Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))) := by
  rw [gammaSeq_ratio_exp hN hz hsmall, ← Complex.exp_add]
  congr 1
  simp only [gammaHarmonicDefect, Finset.sum_sub_distrib, div_eq_mul_inv,
    ← Finset.mul_sum]
  ring

lemma gamma_log_remainder_sum_le {z h : ℂ} {N : ℕ}
    (hsmall : ∀ j ∈ Finset.range (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.range (N + 1),
        (Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖ ≤
      ‖h‖ ^ 2 * gammaReciprocalSquareSum z N := by
  calc
    ‖∑ j ∈ Finset.range (N + 1),
        (Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖
      ≤ ∑ j ∈ Finset.range (N + 1),
        ‖Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (N + 1), ‖h / (z + (j : ℂ))‖ ^ 2 :=
      Finset.sum_le_sum fun j hj => norm_log_one_add_sub_self_le_sq (hsmall j hj)
    _ = ‖h‖ ^ 2 * gammaReciprocalSquareSum z N := by
      simp only [div_eq_mul_inv, norm_mul, norm_inv, mul_pow, inv_pow,
        gammaReciprocalSquareSum, Finset.mul_sum]

lemma gammaSeq_ratio_normalized_norm_le {z h : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hz : ∀ j ∈ Finset.range (N + 1), z + (j : ℂ) ≠ 0)
    (hsmall : ∀ j ∈ Finset.range (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    ‖Complex.GammaSeq (z + h) N / Complex.GammaSeq z N *
        Complex.exp (-h * Complex.log z)‖ ≤
      Real.exp (‖h‖ * ‖gammaHarmonicDefect z N‖ +
        ‖h‖ ^ 2 * gammaReciprocalSquareSum z N) := by
  rw [gammaSeq_ratio_normalized_exp hN hz hsmall, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc
    (h * gammaHarmonicDefect z N -
        ∑ j ∈ Finset.range (N + 1),
          (Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))).re
      ≤ ‖h * gammaHarmonicDefect z N -
        ∑ j ∈ Finset.range (N + 1),
          (Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖ :=
        Complex.re_le_norm _
    _ ≤ ‖h * gammaHarmonicDefect z N‖ +
        ‖∑ j ∈ Finset.range (N + 1),
          (Complex.log (1 + h / (z + (j : ℂ))) - h / (z + (j : ℂ)))‖ :=
        norm_sub_le _ _
    _ ≤ ‖h‖ * ‖gammaHarmonicDefect z N‖ +
        ‖h‖ ^ 2 * gammaReciprocalSquareSum z N := by
      rw [norm_mul]
      exact add_le_add le_rfl (gamma_log_remainder_sum_le hsmall)

end P90

namespace P90

lemma inv_sq_le_twice_inverse_difference {x : ℝ} (hx : 1 ≤ x) :
    (x ^ 2)⁻¹ ≤ 2 * (x⁻¹ - (x + 1)⁻¹) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx1 : x + 1 ≠ 0 := by positivity
  have hid : 2 * (x⁻¹ - (x + 1)⁻¹) - (x ^ 2)⁻¹ =
      (x - 1) / (x ^ 2 * (x + 1)) := by
    field_simp
    ring
  have hn : 0 ≤ (x - 1) / (x ^ 2 * (x + 1)) := by positivity
  linarith

lemma inverse_square_tail_le (k m : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range m, (((k + j : ℕ) : ℝ) ^ 2)⁻¹) ≤ 2 / (k : ℝ) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  calc
    (∑ j ∈ Finset.range m, (((k + j : ℕ) : ℝ) ^ 2)⁻¹)
      ≤ ∑ j ∈ Finset.range m,
        2 * ((((k + j : ℕ) : ℝ))⁻¹ - (((k + j + 1 : ℕ) : ℝ))⁻¹) := by
          apply Finset.sum_le_sum
          intro j _
          have hj : (1 : ℝ) ≤ ((k + j : ℕ) : ℝ) := by
            exact_mod_cast (le_trans hk (Nat.le_add_right k j))
          simpa only [Nat.cast_add, Nat.cast_one] using inv_sq_le_twice_inverse_difference hj
    _ = 2 * ((k : ℝ)⁻¹ - ((k + m : ℕ) : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      let f : ℕ → ℝ := fun j => (((k + j : ℕ) : ℝ))⁻¹
      have ht := Finset.sum_range_sub f m
      have he : ∀ j : ℕ, f j - f (j + 1) = -(f (j + 1) - f j) := by
        intro j
        ring
      change 2 * (∑ j ∈ Finset.range m, (f j - f (j + 1))) = _
      simp_rw [he, Finset.sum_neg_distrib, ht]
      simp only [f, Nat.add_zero]
      ring
    _ ≤ 2 / (k : ℝ) := by
      have hm : 0 ≤ (((k + m : ℕ) : ℝ))⁻¹ := by positivity
      rw [div_eq_mul_inv]
      linarith

lemma reciprocal_sq_norm_le_im {z : ℂ} (hz : 0 < z.im) (j : ℕ) :
    (‖z + (j : ℂ)‖ ^ 2)⁻¹ ≤ (z.im ^ 2)⁻¹ := by
  have he : ‖z + (j : ℂ)‖ ^ 2 = (z.re + (j : ℝ)) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
  have hn : z.im ^ 2 ≤ ‖z + (j : ℂ)‖ ^ 2 := by
    rw [he]
    nlinarith [sq_nonneg (z.re + (j : ℝ))]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < z.im ^ 2) hn

lemma reciprocal_sq_norm_le_nat {z : ℂ} (hz : 0 ≤ z.re) {j : ℕ} (hj : 1 ≤ j) :
    (‖z + (j : ℂ)‖ ^ 2)⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hj)
  have he : ‖z + (j : ℂ)‖ ^ 2 = (z.re + (j : ℝ)) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
  have hn : (j : ℝ) ^ 2 ≤ ‖z + (j : ℂ)‖ ^ 2 := by
    rw [he]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, mul_nonneg hz hj0.le]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (j : ℝ) ^ 2) hn

lemma gammaReciprocalSquareSum_le {z : ℂ} (hzre : 0 ≤ z.re) (hzim : 1 ≤ z.im)
    (N : ℕ) : gammaReciprocalSquareSum z N ≤ 4 / z.im := by
  let k : ℕ := ⌈z.im⌉₊
  have hy : 0 < z.im := lt_of_lt_of_le zero_lt_one hzim
  have hky : z.im ≤ (k : ℝ) := Nat.le_ceil z.im
  have hk : 1 ≤ k := by
    exact_mod_cast (le_trans hzim hky)
  have hkup : (k : ℝ) ≤ 2 * z.im := by
    have hc : (k : ℝ) < z.im + 1 := Nat.ceil_lt_add_one hy.le
    linarith
  have hhead : (∑ j ∈ Finset.range k, (‖z + (j : ℂ)‖ ^ 2)⁻¹) ≤ 2 / z.im := by
    calc
      (∑ j ∈ Finset.range k, (‖z + (j : ℂ)‖ ^ 2)⁻¹)
        ≤ ∑ _j ∈ Finset.range k, (z.im ^ 2)⁻¹ :=
          Finset.sum_le_sum fun j _ => reciprocal_sq_norm_le_im hy j
      _ = (k : ℝ) / z.im ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ 2 / z.im := by
        apply (div_le_div_iff₀ (by positivity) hy).mpr
        nlinarith [mul_le_mul_of_nonneg_right hkup hy.le]
  have htail : (∑ j ∈ Finset.range (N + 1),
      (‖z + ((k + j : ℕ) : ℂ)‖ ^ 2)⁻¹) ≤ 2 / z.im := by
    calc
      (∑ j ∈ Finset.range (N + 1), (‖z + ((k + j : ℕ) : ℂ)‖ ^ 2)⁻¹)
        ≤ ∑ j ∈ Finset.range (N + 1), (((k + j : ℕ) : ℝ) ^ 2)⁻¹ := by
          apply Finset.sum_le_sum
          intro j _
          exact reciprocal_sq_norm_le_nat hzre (le_trans hk (Nat.le_add_right k j))
      _ ≤ 2 / (k : ℝ) := inverse_square_tail_le k (N + 1) hk
      _ ≤ 2 / z.im := div_le_div_of_nonneg_left (by norm_num) hy hky
  calc
    gammaReciprocalSquareSum z N
      ≤ ∑ j ∈ Finset.range (k + (N + 1)), (‖z + (j : ℂ)‖ ^ 2)⁻¹ := by
        unfold gammaReciprocalSquareSum
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_add_left (N + 1) k))
        intro j _ _
        positivity
    _ = (∑ j ∈ Finset.range k, (‖z + (j : ℂ)‖ ^ 2)⁻¹) +
        ∑ j ∈ Finset.range (N + 1), (‖z + ((k + j : ℕ) : ℂ)‖ ^ 2)⁻¹ := by
          rw [Finset.sum_range_add]
    _ ≤ 2 / z.im + 2 / z.im := add_le_add hhead htail
    _ = 4 / z.im := by ring

lemma gammaSeq_ratio_normalized_norm_le_of_re_im {z h : ℂ} {N : ℕ}
    (hN : N ≠ 0) (hzre : 0 ≤ z.re) (hzim : 1 ≤ z.im)
    (hsmall : ∀ j ∈ Finset.range (N + 1), ‖h / (z + (j : ℂ))‖ ≤ 1 / 2) :
    ‖Complex.GammaSeq (z + h) N / Complex.GammaSeq z N *
        Complex.exp (-h * Complex.log z)‖ ≤
      Real.exp (‖h‖ * ‖gammaHarmonicDefect z N‖ + ‖h‖ ^ 2 * (4 / z.im)) := by
  have hz : ∀ j ∈ Finset.range (N + 1), z + (j : ℂ) ≠ 0 := by
    intro j _ he
    have hi := congrArg Complex.im he
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at hi
    linarith
  calc
    _ ≤ Real.exp (‖h‖ * ‖gammaHarmonicDefect z N‖ +
        ‖h‖ ^ 2 * gammaReciprocalSquareSum z N) := gammaSeq_ratio_normalized_norm_le hN hz hsmall
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (gammaReciprocalSquareSum_le hzre hzim N) (sq_nonneg ‖h‖))

end P90

open Complex Filter
open scoped Topology

namespace P90

lemma complex_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  intro he
  rw [he, Complex.zero_re] at hz
  exact (lt_irrefl 0) hz

lemma log_mul_of_pos_re {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.log (u * v) = Complex.log u + Complex.log v := by
  apply Complex.log_mul (complex_ne_zero_of_re_pos hu) (complex_ne_zero_of_re_pos hv)
  have huL : -(Real.pi / 2) < u.arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hu)
  have huU : u.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hu)
  have hvL : -(Real.pi / 2) < v.arg := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hv)
  have hvU : v.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hv)
  exact ⟨by linarith, by linarith⟩

lemma log_add_one_sub_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    Complex.log (z + 1) - Complex.log z = Complex.log (1 + z⁻¹) := by
  have hz0 := complex_ne_zero_of_re_pos hz
  have hi : 0 ≤ (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg hz.le (Complex.normSq_nonneg z)
  have ha : 0 < (1 + z⁻¹).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hm : z * (1 + z⁻¹) = z + 1 := by
    rw [mul_add, mul_one, mul_inv_cancel₀ hz0]
  have hl := log_mul_of_pos_re hz ha
  rw [hm] at hl
  rw [hl]
  ring

lemma sum_log_one_add_inverse_eq {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), Complex.log (1 + (z + (j : ℂ))⁻¹)) =
      Complex.log (z + (N : ℂ) + 1) - Complex.log z := by
  have hjre (j : ℕ) : 0 < (z + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    (∑ j ∈ Finset.range (N + 1), Complex.log (1 + (z + (j : ℂ))⁻¹))
      = ∑ j ∈ Finset.range (N + 1),
        (Complex.log (z + ((j + 1 : ℕ) : ℂ)) - Complex.log (z + (j : ℂ))) := by
          apply Finset.sum_congr rfl
          intro j _
          simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
            (log_add_one_sub_of_re_pos (hjre j)).symm
    _ = Complex.log (z + ((N + 1 : ℕ) : ℂ)) - Complex.log (z + (0 : ℕ)) :=
      Finset.sum_range_sub (fun j => Complex.log (z + (j : ℂ))) (N + 1)
    _ = Complex.log (z + (N : ℂ) + 1) - Complex.log z := by
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
      rw [add_assoc]

lemma inverse_norm_le_half_of_im {z : ℂ} (hz : 2 ≤ z.im) (j : ℕ) :
    ‖(z + (j : ℂ))⁻¹‖ ≤ 1 / 2 := by
  have hn : 2 ≤ ‖z + (j : ℂ)‖ := by
    apply le_trans hz
    simpa only [Complex.add_im, Complex.natCast_im, add_zero] using
      Complex.im_le_norm (z + (j : ℂ))
  rw [norm_inv, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hn

lemma gammaHarmonicDefect_eq {z : ℂ} (hz : 0 < z.re) (N : ℕ) :
    gammaHarmonicDefect z N =
      Complex.log (N : ℂ) - Complex.log (z + (N : ℂ) + 1) +
        ∑ j ∈ Finset.range (N + 1),
          (Complex.log (1 + (z + (j : ℂ))⁻¹) - (z + (j : ℂ))⁻¹) := by
  rw [Finset.sum_sub_distrib, sum_log_one_add_inverse_eq hz]
  unfold gammaHarmonicDefect
  ring

lemma gammaHarmonicDefect_norm_le {z : ℂ} (hzre : 0 < z.re) (hzim : 2 ≤ z.im)
    (N : ℕ) :
    ‖gammaHarmonicDefect z N‖ ≤
      ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ) + 1)‖ + 4 / z.im := by
  have hs : ∀ j ∈ Finset.range (N + 1), ‖(1 : ℂ) / (z + (j : ℂ))‖ ≤ 1 / 2 := by
    intro j _
    simpa only [one_div] using inverse_norm_le_half_of_im hzim j
  have hr : ‖∑ j ∈ Finset.range (N + 1),
      (Complex.log (1 + (z + (j : ℂ))⁻¹) - (z + (j : ℂ))⁻¹)‖ ≤
        gammaReciprocalSquareSum z N := by
    simpa only [one_div, norm_one, one_pow, one_mul] using gamma_log_remainder_sum_le hs
  rw [gammaHarmonicDefect_eq hzre]
  apply (norm_add_le _ _).trans
  exact add_le_add le_rfl (hr.trans (gammaReciprocalSquareSum_le hzre.le (by linarith) N))

lemma gamma_log_tail_tendsto_zero (z : ℂ) :
    Tendsto (fun N : ℕ => ‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ) + 1)‖)
      atTop (𝓝 0) := by
  have hd : Tendsto (fun N : ℕ => (z + 1) / (N : ℂ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (z + 1)
  have hq : Tendsto (fun N : ℕ => 1 + (z + 1) / (N : ℂ)) atTop (𝓝 1) := by
    simpa only [add_zero] using hd.const_add (1 : ℂ)
  have hl : Tendsto (fun N : ℕ => ‖Complex.log (1 + (z + 1) / (N : ℂ))‖)
      atTop (𝓝 0) := by
    simpa only [Complex.log_one, norm_zero] using (hq.clog Complex.one_mem_slitPlane).norm
  have hn : Tendsto (fun N : ℕ => ‖(z + 1) / (N : ℂ)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using hd.norm
  have he : ∀ᶠ N : ℕ in atTop, ‖(z + 1) / (N : ℂ)‖ < 1 / 2 :=
    (tendsto_order.mp hn).2 (1 / 2) (by norm_num)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ), he] with N hN heN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hne : 1 + (z + 1) / (N : ℂ) ≠ 0 := one_add_ne_zero_of_norm_le_half heN.le
  have hm : (N : ℂ) * (1 + (z + 1) / (N : ℂ)) = z + (N : ℂ) + 1 := by
    field_simp
    ring
  have heq : Complex.log (z + (N : ℂ) + 1) =
      Complex.log (N : ℂ) + Complex.log (1 + (z + 1) / (N : ℂ)) := by
    have h := Complex.log_ofReal_mul hNr hne
    simpa only [Complex.ofReal_natCast, hm, Complex.natCast_log] using h
  rw [heq]
  simp

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma norm_shift_div_nat_le_half {z h : ℂ} (hzim : 0 < z.im)
    (hh : ‖h‖ ≤ z.im / 2) (j : ℕ) : ‖h / (z + (j : ℂ))‖ ≤ 1 / 2 := by
  have him : z.im ≤ ‖z + (j : ℂ)‖ := by
    simpa using Complex.im_le_norm (z + (j : ℂ))
  have hn : 0 < ‖z + (j : ℂ)‖ := hzim.trans_le him
  rw [norm_div]
  apply (div_le_iff₀ hn).mpr
  linarith

lemma gamma_ratio_normalized_norm_le {z h : ℂ} (hzre : 0 < z.re)
    (hzim : 2 ≤ z.im) (hh : ‖h‖ ≤ z.im / 2) :
    ‖Gamma (z + h) / Gamma z * Complex.exp (-h * Complex.log z)‖ ≤
      Real.exp (4 * (‖h‖ + ‖h‖ ^ 2) / z.im) := by
  have hz0 : Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hzre
  have hl : Tendsto (fun N : ℕ =>
      ‖GammaSeq (z + h) N / GammaSeq z N * Complex.exp (-h * Complex.log z)‖)
      atTop (𝓝 ‖Gamma (z + h) / Gamma z * Complex.exp (-h * Complex.log z)‖) :=
    (((GammaSeq_tendsto_Gamma (z + h)).div (GammaSeq_tendsto_Gamma z) hz0).mul
      tendsto_const_nhds).norm
  have hu : Tendsto (fun N : ℕ =>
      Real.exp (‖h‖ *
        (‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ) + 1)‖ + 4 / z.im) +
        ‖h‖ ^ 2 * (4 / z.im))) atTop
      (𝓝 (Real.exp (‖h‖ * (0 + 4 / z.im) + ‖h‖ ^ 2 * (4 / z.im)))) := by
    exact (Real.continuous_exp.tendsto _).comp
      ((((gamma_log_tail_tendsto_zero z).add_const (4 / z.im)).const_mul ‖h‖).add_const
        (‖h‖ ^ 2 * (4 / z.im)))
  have hb : (fun N : ℕ =>
      ‖GammaSeq (z + h) N / GammaSeq z N * Complex.exp (-h * Complex.log z)‖)
      ≤ᶠ[atTop] (fun N : ℕ =>
        Real.exp (‖h‖ *
          (‖Complex.log (N : ℂ) - Complex.log (z + (N : ℂ) + 1)‖ + 4 / z.im) +
          ‖h‖ ^ 2 * (4 / z.im))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : N ≠ 0 := Nat.ne_of_gt hN
    calc
      _ ≤ Real.exp (‖h‖ * ‖gammaHarmonicDefect z N‖ + ‖h‖ ^ 2 * (4 / z.im)) :=
        gammaSeq_ratio_normalized_norm_le_of_re_im hN0 hzre.le (by linarith)
          (fun j _ => norm_shift_div_nat_le_half (by linarith) hh j)
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        exact add_le_add
          (mul_le_mul_of_nonneg_left (gammaHarmonicDefect_norm_le hzre hzim N) (norm_nonneg _))
          le_rfl
  calc
    _ ≤ Real.exp (‖h‖ * (0 + 4 / z.im) + ‖h‖ ^ 2 * (4 / z.im)) :=
      le_of_tendsto_of_tendsto hl hu hb
    _ = _ := by congr 1; ring

lemma gamma_half_critical_ratio_normalized_norm_le {t : ℝ} (ht : 4 ≤ t)
    {w : ℂ} (hw : ‖w‖ ≤ t / 2) :
    ‖Gamma ((critical t + w) / 2) / Gamma (critical t / 2) *
      Complex.exp (-(w / 2) * Complex.log (critical t / 2))‖ ≤
      Real.exp ((4 * ‖w‖ + 2 * ‖w‖ ^ 2) / t) := by
  have hn : ‖w / (2 : ℂ)‖ = ‖w‖ / 2 := by norm_num [norm_div]
  have hi : (critical t / 2).im = t / 2 := by
    simp only [Complex.div_ofNat_im, critical_im]
  have h := gamma_ratio_normalized_norm_le (half_critical_re_pos t)
    (by rw [hi]; linarith : 2 ≤ (critical t / 2).im)
    (by rw [hn, hi]; linarith : ‖w / (2 : ℂ)‖ ≤ (critical t / 2).im / 2)
  rw [← add_div, hn, hi] at h
  convert h using 1
  congr 1
  ring

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def gaussianKernel (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (256 * w ^ 2 / (t : ℂ) - I * (π : ℂ) * w / 2)

lemma differentiable_gaussianKernel (t : ℝ) : Differentiable ℂ (gaussianKernel t) := by
  apply Differentiable.cexp
  exact (((differentiable_const (256 : ℂ)).mul (differentiable_id.pow 2)).div_const _).sub
    (((differentiable_const (I * (π : ℂ))).mul differentiable_id).div_const _)

lemma continuous_gaussianKernel (t : ℝ) : Continuous (gaussianKernel t) :=
  (differentiable_gaussianKernel t).continuous

@[simp] lemma gaussianKernel_zero (t : ℝ) : gaussianKernel t 0 = 1 := by
  simp [gaussianKernel]

lemma gaussianKernel_reflection (t : ℝ) (w : ℂ) :
    gaussianKernel t (-w) = conj (gaussianKernel t (conj w)) := by
  rw [gaussianKernel, gaussianKernel, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_div₀, map_mul, map_pow, Complex.conj_ofNat,
    Complex.conj_I, Complex.conj_ofReal, conj_conj]
  ring

lemma norm_gaussianKernel (t x y : ℝ) :
    ‖gaussianKernel t ((x : ℂ) + I * y)‖ =
      Real.exp (256 * (x ^ 2 - y ^ 2) / t + π * y / 2) := by
  rw [gaussianKernel, Complex.norm_exp]
  congr 1
  simp only [sub_re, Complex.div_ofReal_re, Complex.div_ofNat_re, pow_two,
    mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im,
    zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one,
    sub_zero, zero_sub]
  norm_num <;> ring

lemma norm_gaussianKernel_general (t : ℝ) (w : ℂ) :
    ‖gaussianKernel t w‖ =
      Real.exp (256 * (w.re ^ 2 - w.im ^ 2) / t + π * w.im / 2) := by
  have hw : ((w.re : ℂ) + I * w.im) = w := by
    rw [mul_comm, Complex.re_add_im]
  simpa only [hw] using norm_gaussianKernel t w.re w.im

lemma gaussian_exponent_le_quadratic {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    256 * (x ^ 2 - y ^ 2) / t + π * y / 2 ≤
      256 * x ^ 2 / t + π ^ 2 * t / 2048 + (-(128 / t) * y ^ 2) := by
  have hp : 256 * (x ^ 2 - y ^ 2) + π * y / 2 * t ≤
      256 * x ^ 2 + π ^ 2 * t / 2048 * t - 128 * y ^ 2 := by
    apply sub_nonneg.mp
    calc
      0 ≤ (512 * y - π * t) ^ 2 / 2048 :=
        div_nonneg (sq_nonneg _) (by norm_num)
      _ = (256 * x ^ 2 + π ^ 2 * t / 2048 * t - 128 * y ^ 2) -
          (256 * (x ^ 2 - y ^ 2) + π * y / 2 * t) := by ring
  have h := div_le_div_of_nonneg_right hp ht.le
  have hL : (256 * (x ^ 2 - y ^ 2) + π * y / 2 * t) / t =
      256 * (x ^ 2 - y ^ 2) / t + π * y / 2 := by
    rw [add_div, mul_div_cancel_right₀ _ ht.ne']
  have hR : (256 * x ^ 2 + π ^ 2 * t / 2048 * t - 128 * y ^ 2) / t =
      256 * x ^ 2 / t + π ^ 2 * t / 2048 - 128 * y ^ 2 / t := by
    rw [sub_div, add_div, mul_div_cancel_right₀ _ ht.ne']
  rw [hL, hR] at h
  calc
    _ ≤ 256 * x ^ 2 / t + π ^ 2 * t / 2048 - 128 * y ^ 2 / t := h
    _ = _ := by ring

lemma norm_gaussianKernel_le_quadratic {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖gaussianKernel t ((x : ℂ) + I * y)‖ ≤
      Real.exp (256 * x ^ 2 / t + π ^ 2 * t / 2048) *
        Real.exp (-(128 / t) * y ^ 2) := by
  rw [norm_gaussianKernel, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (gaussian_exponent_le_quadratic ht x y)

lemma continuous_gaussianKernel_vertical (t x : ℝ) :
    Continuous (fun y : ℝ => gaussianKernel t ((x : ℂ) + I * y)) :=
  (continuous_gaussianKernel t).comp
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))

lemma integrable_gaussianKernel_vertical {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y : ℝ => gaussianKernel t ((x : ℂ) + I * y)) := by
  have hg : Integrable (fun y : ℝ => Real.exp (-(128 / t) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (div_pos (by norm_num) ht)
  refine (hg.const_mul (Real.exp (256 * x ^ 2 / t + π ^ 2 * t / 2048))).mono'
    (continuous_gaussianKernel_vertical t x).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (norm_gaussianKernel_le_quadratic ht x)

lemma integrable_nat_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n * Real.exp (-b * y ^ 2)) := by
  have hn : (-1 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hn

lemma integrable_abs_nat_pow_mul_gaussian {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun y : ℝ => |y| ^ n * Real.exp (-b * y ^ 2)) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, Real.abs_exp] using
    (integrable_nat_pow_mul_gaussian hb n).norm

lemma integrable_pow_mul_gaussianKernel_vertical {t : ℝ} (ht : 0 < t) (x : ℝ) (n : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ n * gaussianKernel t ((x : ℂ) + I * y)) := by
  let C := Real.exp (256 * x ^ 2 / t + π ^ 2 * t / 2048)
  have hg := (integrable_abs_nat_pow_mul_gaussian (div_pos (by norm_num : (0 : ℝ) < 128) ht) n).const_mul C
  refine hg.mono'
    (((Complex.continuous_ofReal.pow n).mul
      (continuous_gaussianKernel_vertical t x)).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  calc
    _ = |y| ^ n * ‖gaussianKernel t ((x : ℂ) + I * y)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |y| ^ n * (C * Real.exp (-(128 / t) * y ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_gaussianKernel_le_quadratic ht x y)
        (pow_nonneg (abs_nonneg y) n)
    _ = _ := by ring

lemma gaussian_exponent_le_on_tail {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (hy : t / 4 ≤ |y|) :
    256 * (x ^ 2 - y ^ 2) / t + π * y / 2 ≤
      256 * x ^ 2 / t - (248 / t) * y ^ 2 := by
  have hpi : π * y / 2 ≤ 2 * |y| := by
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self y) Real.pi_pos.le
    have h₂ := mul_le_mul_of_nonneg_right (le_of_lt Real.pi_lt_four) (abs_nonneg y)
    linarith only [h₁, h₂]
  have hquad : 2 * |y| * t ≤ 8 * y ^ 2 := by
    calc
      2 * |y| * t = (8 * |y|) * (t / 4) := by ring
      _ ≤ (8 * |y|) * |y| :=
        mul_le_mul_of_nonneg_left hy (mul_nonneg (by norm_num) (abs_nonneg y))
      _ = 8 * |y| ^ 2 := by ring
      _ = 8 * y ^ 2 := by rw [sq_abs]
  have hmain : π * y / 2 ≤ 8 * y ^ 2 / t :=
    hpi.trans ((le_div_iff₀ ht).mpr hquad)
  convert add_le_add_left hmain (256 * (x ^ 2 - y ^ 2) / t) using 1 <;> ring

lemma norm_gaussianKernel_le_on_tail {t : ℝ} (ht : 0 < t) (x y : ℝ)
    (hy : t / 4 ≤ |y|) :
    ‖gaussianKernel t ((x : ℂ) + I * y)‖ ≤
      Real.exp (256 * x ^ 2 / t) * Real.exp (-(248 / t) * y ^ 2) := by
  rw [norm_gaussianKernel, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [sub_eq_add_neg, neg_mul] using gaussian_exponent_le_on_tail ht x y hy

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma integrable_abs_pow_mul_exp_neg_abs {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun y : ℝ => |y| ^ k * Real.exp (-b * |y|)) := by
  have hk : (-1 : ℝ) < (k : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  have hraw : IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-b * y)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1)
        hk (by norm_num) hb)
  have hpos : IntegrableOn (fun y : ℝ => |y| ^ k * Real.exp (-b * |y|)) (Ioi 0) := by
    apply hraw.congr_fun _ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [abs_of_pos (Set.mem_Ioi.mp hy)]
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Iio, neg_zero] using hpos

lemma integrable_polynomial_exp_neg_abs {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun y : ℝ => (1 + |y| ^ k) * Real.exp (-b * |y|)) := by
  have h0 := integrable_abs_pow_mul_exp_neg_abs hb 0
  have hk := integrable_abs_pow_mul_exp_neg_abs hb k
  simpa only [pow_zero, one_mul, add_mul, Pi.add_apply] using! h0.add hk

lemma gaussian_tail_exponent_le_linear {t y : ℝ} (ht : 0 < t)
    (hy : t / 4 ≤ |y|) :
    π * t - (248 / t) * y ^ 2 ≤ -t - 42 * |y| := by
  have ht4 : t ≤ 4 * |y| := by
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hy
    simpa only [mul_comm] using h
  have hmul : 62 * |y| * t ≤ 248 * y ^ 2 := by
    calc
      _ ≤ (62 * |y|) * (4 * |y|) :=
        mul_le_mul_of_nonneg_left ht4 (mul_nonneg (by norm_num) (abs_nonneg y))
      _ = 248 * |y| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have hquad : 62 * |y| ≤ (248 / t) * y ^ 2 := by
    calc
      _ ≤ 248 * y ^ 2 / t := (le_div_iff₀ ht).mpr hmul
      _ = _ := by ring
  have hpi : π * t ≤ 4 * t :=
    mul_le_mul_of_nonneg_right Real.pi_lt_four.le ht.le
  linarith only [ht4, hquad, hpi]

lemma gaussian_tail_exp_le {t y : ℝ} (ht : 0 < t) (hy : t / 4 ≤ |y|) :
    Real.exp (π * t) * Real.exp (-(248 / t) * y ^ 2) ≤
      Real.exp (-t) * Real.exp (-42 * |y|) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simpa only [sub_eq_add_neg, neg_mul] using gaussian_tail_exponent_le_linear ht hy

lemma gaussian_kernel_original_tail_le {t y : ℝ} (ht : 1 ≤ t)
    (hy : t / 4 ≤ |y|) :
    Real.exp (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖ ≤
      Real.exp 1024 * Real.exp (-t) * Real.exp (-42 * |y|) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hg := norm_gaussianKernel_le_on_tail ht0 2 y hy
  have hx : 256 * (2 : ℝ) ^ 2 / t ≤ 1024 := by
    apply (div_le_iff₀ ht0).mpr
    have h := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 1024)
    norm_num at h ⊢
    exact h
  calc
    _ ≤ Real.exp (π * t) *
        (Real.exp (256 * (2 : ℝ) ^ 2 / t) * Real.exp (-(248 / t) * y ^ 2)) :=
      mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le
    _ ≤ Real.exp (π * t) *
        (Real.exp 1024 * Real.exp (-(248 / t) * y ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) (Real.exp_pos _).le
    _ = Real.exp 1024 * (Real.exp (π * t) * Real.exp (-(248 / t) * y ^ 2)) := by ring
    _ ≤ Real.exp 1024 * (Real.exp (-t) * Real.exp (-42 * |y|)) :=
      mul_le_mul_of_nonneg_left (gaussian_tail_exp_le ht0 hy) (Real.exp_pos _).le
    _ = _ := by ring

noncomputable def gaussianTailConstant (k : ℕ) : ℝ :=
  Real.exp 1024 * ∫ y : ℝ, (1 + |y| ^ k) * Real.exp (-42 * |y|)

lemma gaussianTailConstant_nonneg (k : ℕ) : 0 ≤ gaussianTailConstant k := by
  apply mul_nonneg (Real.exp_pos _).le
  apply integral_nonneg
  intro y
  exact mul_nonneg (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) k))
    (Real.exp_pos _).le

lemma integral_gaussian_kernel_tail_le (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (∫ y : ℝ in {y : ℝ | t / 4 ≤ |y|},
      (1 + |y| ^ k) * (Real.exp (π * t) *
        ‖gaussianKernel t ((2 : ℂ) + I * y)‖)) ≤
      gaussianTailConstant k * Real.exp (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hbase : Integrable (fun y : ℝ =>
      ‖gaussianKernel t ((2 : ℂ) + I * y)‖) := by
    simpa only [Complex.ofReal_ofNat] using (integrable_gaussianKernel_vertical ht0 2).norm
  have hpow : Integrable (fun y : ℝ => |y| ^ k *
      ‖gaussianKernel t ((2 : ℂ) + I * y)‖) := by
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.ofReal_ofNat] using
      (integrable_pow_mul_gaussianKernel_vertical ht0 2 k).norm
  have hf : Integrable (fun y : ℝ => (1 + |y| ^ k) *
      (Real.exp (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖)) := by
    convert (hbase.add hpow).const_mul (Real.exp (π * t)) using 1
    funext y
    simp only [Pi.add_apply]
    ring
  have hg := integrable_polynomial_exp_neg_abs (by norm_num : (0 : ℝ) < 42) k
  have hs : MeasurableSet {y : ℝ | t / 4 ≤ |y|} :=
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hbound : (∫ y : ℝ in {y : ℝ | t / 4 ≤ |y|},
      (1 + |y| ^ k) * (Real.exp (π * t) *
        ‖gaussianKernel t ((2 : ℂ) + I * y)‖)) ≤
      ∫ y : ℝ in {y : ℝ | t / 4 ≤ |y|},
        (Real.exp 1024 * Real.exp (-t)) * ((1 + |y| ^ k) * Real.exp (-42 * |y|)) := by
    apply integral_mono_ae hf.integrableOn (hg.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem hs] with y hy
    calc
      _ ≤ (1 + |y| ^ k) * (Real.exp 1024 * Real.exp (-t) * Real.exp (-42 * |y|)) :=
        mul_le_mul_of_nonneg_left (gaussian_kernel_original_tail_le ht hy)
          (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) k))
      _ = _ := by ring
  apply hbound.trans
  rw [integral_const_mul]
  calc
    _ ≤ (Real.exp 1024 * Real.exp (-t)) *
        (∫ y : ℝ, (1 + |y| ^ k) * Real.exp (-42 * |y|)) := by
      apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      apply setIntegral_le_integral hg
      exact Filter.Eventually.of_forall fun y =>
        mul_nonneg (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) k))
          (Real.exp_pos _).le
    _ = _ := by unfold gaussianTailConstant; ring

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

lemma differentiable_xi : Differentiable ℂ xi := by
  exact ((differentiable_id.mul (differentiable_id.sub_const 1)).mul
    differentiable_completedZeta₀).add_const 1

lemma continuous_xi : Continuous xi := differentiable_xi.continuous

@[simp] lemma xi_zero : xi 0 = 1 := by simp [xi]

@[simp] lemma xi_one : xi 1 = 1 := by simp [xi]

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi
  rw [completedRiemannZeta₀_one_sub]
  ring

lemma xi_eq_mul_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  rw [xi, completedRiemannZeta_eq]
  have hs' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp
  ring

lemma completed_eq_GammaReal_mul_zeta {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  rw [riemannZeta_def_of_ne_zero hs0]
  exact (mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)).symm

lemma xi_eq_GammaReal_mul_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    xi s = (s * (s - 1) * Gammaℝ s) * riemannZeta s := by
  have hs0 : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  rw [xi_eq_mul_completed hs0 hs1, completed_eq_GammaReal_mul_zeta hs]
  ring

lemma xi_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    xi (conj s) = conj (xi s) := by
  by_cases hs1 : s = 1
  · simp [hs1]
  have hc1 : conj s ≠ 1 := by
    intro hc
    apply hs1
    simpa using congrArg (starRingEnd ℂ) hc
  rw [xi_eq_GammaReal_mul_zeta (by simpa using hs) hc1,
    xi_eq_GammaReal_mul_zeta hs hs1, GammaReal_conj, riemannZeta_conj]
  simp only [map_mul, map_sub, map_one]

lemma xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  by_cases hs : 0 < s.re
  · exact xi_conj_of_re_pos hs
  have hpos : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  calc
    xi (conj s) = xi (1 - conj s) := (xi_one_sub _).symm
    _ = xi (conj (1 - s)) := by simp
    _ = conj (xi (1 - s)) := xi_conj_of_re_pos hpos
    _ = conj (xi s) := by rw [xi_one_sub]

lemma critical_quadratic (t : ℝ) :
    critical t * (critical t - 1) = -((t ^ 2 + 1 / 4 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [critical, pow_two, Complex.mul_re, Complex.mul_im] <;> ring

lemma critical_quadratic_ne_zero (t : ℝ) : critical t * (critical t - 1) ≠ 0 :=
  mul_ne_zero (critical_ne_zero t) (sub_ne_zero.mpr (critical_ne_one t))

lemma conj_critical_quadratic (t : ℝ) :
    conj (critical t * (critical t - 1)) = critical t * (critical t - 1) := by
  rw [critical_quadratic]
  norm_num [map_ofNat]

noncomputable def criticalFactor (t : ℝ) : ℂ :=
  critical t * (critical t - 1) * Gammaℝ (critical t)

lemma criticalFactor_ne_zero (t : ℝ) : criticalFactor t ≠ 0 :=
  mul_ne_zero (critical_quadratic_ne_zero t) (gamma_critical_ne_zero t)

lemma xi_critical (t : ℝ) :
    xi (critical t) = criticalFactor t * riemannZeta (critical t) :=
  xi_eq_GammaReal_mul_zeta (critical_re_pos t) (critical_ne_one t)

lemma xi_critical_div (t : ℝ) :
    xi (critical t) / criticalFactor t = riemannZeta (critical t) := by
  rw [xi_critical, mul_div_cancel_left₀ _ (criticalFactor_ne_zero t)]

lemma criticalFactor_phase (t : ℝ) :
    conj (criticalFactor t) / criticalFactor t = gammaRatio t := by
  rw [criticalFactor, map_mul, conj_critical_quadratic, gammaRatio]
  exact mul_div_mul_left _ _ (critical_quadratic_ne_zero t)

noncomputable def normalizedXiSquare (t : ℝ) (w : ℂ) : ℂ :=
  (xi (critical t + w) / criticalFactor t) ^ 2

lemma differentiable_normalizedXiSquare (t : ℝ) :
    Differentiable ℂ (normalizedXiSquare t) := by
  exact ((differentiable_xi.comp (differentiable_id.const_add (critical t))).div_const
    (criticalFactor t)).pow 2

lemma normalizedXiSquare_zero (t : ℝ) :
    normalizedXiSquare t 0 = riemannZeta (critical t) ^ 2 := by
  simp only [normalizedXiSquare, add_zero, xi_critical_div]

lemma normalizedXiSquare_reflection (t : ℝ) (w : ℂ) :
    normalizedXiSquare t (-w) =
      (xi (conj (critical t) + w) / criticalFactor t) ^ 2 := by
  unfold normalizedXiSquare
  have h : critical t + -w = 1 - (conj (critical t) + w) := by
    rw [← one_sub_critical]
    ring
  rw [h, xi_one_sub]

lemma normalizedXiSquare_dual (t : ℝ) (w : ℂ) :
    normalizedXiSquare t (-w) =
      gammaRatio t ^ 2 * conj (normalizedXiSquare t (conj w)) := by
  rw [normalizedXiSquare_reflection]
  have hx : xi (conj (critical t) + w) = conj (xi (critical t + conj w)) := by
    rw [← xi_conj]
    simp
  rw [hx, normalizedXiSquare, map_pow, map_div₀, ← criticalFactor_phase]
  have hc : conj (criticalFactor t) ≠ 0 := by simpa using criticalFactor_ne_zero t
  field_simp [criticalFactor_ne_zero t, hc]

end P90

namespace P90

open Complex MeasureTheory Set

lemma rpow_le_add_rpow_endpoints {x a b c : ℝ} (hx : 0 < x)
    (hac : a ≤ c) (hcb : c ≤ b) :
    x ^ c ≤ x ^ a + x ^ b := by
  have hxa : 0 ≤ x ^ a := Real.rpow_nonneg hx.le _
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx.le _
  rcases le_total x 1 with hx1 | hx1
  · have h := Real.rpow_le_rpow_of_exponent_ge hx hx1 hac
    linarith
  · have h := Real.rpow_le_rpow_of_exponent_le hx1 hcb
    linarith

section Mellin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma norm_mellin_integrand_le (f : ℝ → E) {a b : ℝ} {s : ℂ}
    (ha : a ≤ s.re) (hb : s.re ≤ b) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) • f x‖ ≤
      ‖(x : ℂ) ^ ((a : ℂ) - 1) • f x‖ +
        ‖(x : ℂ) ^ ((b : ℂ) - 1) • f x‖ := by
  simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  calc
    _ ≤ (x ^ (a - 1) + x ^ (b - 1)) * ‖f x‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply rpow_le_add_rpow_endpoints hx <;> linarith
    _ = _ := add_mul _ _ _

lemma mellin_bounded_vertical_strip (f : ℝ → E) (a b : ℝ)
    (ha : MellinConvergent f (a : ℂ)) (hb : MellinConvergent f (b : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let g : ℝ → ℝ := fun x =>
    ‖(x : ℂ) ^ ((a : ℂ) - 1) • f x‖ + ‖(x : ℂ) ^ ((b : ℂ) - 1) • f x‖
  have ha' : Integrable (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) • f x)
      (volume.restrict (Ioi 0)) := ha
  have hb' : Integrable (fun x : ℝ => (x : ℂ) ^ ((b : ℂ) - 1) • f x)
      (volume.restrict (Ioi 0)) := hb
  have hg : Integrable g (volume.restrict (Ioi 0)) := ha'.norm.add hb'.norm
  refine ⟨∫ x, g x ∂volume.restrict (Ioi 0), ?_, ?_⟩
  · apply integral_nonneg
    intro x
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro s hsa hsb
    unfold mellin
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact norm_mellin_integrand_le f hsa hsb hx

lemma weakFEPair_Lambda0_bounded_strip (P : WeakFEPair E) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C := by
  apply mellin_bounded_vertical_strip P.f_modif a b
  · exact (P.isStrongFEPair_toStrongFEPair.hasMellin (a : ℂ)).1
  · exact (P.isStrongFEPair_toStrongFEPair.hasMellin (b : ℂ)).1

end Mellin

lemma completedRiemannZeta0_bounded_strip (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖completedRiemannZeta₀ s‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := weakFEPair_Lambda0_bounded_strip
    (HurwitzZeta.hurwitzEvenFEPair 0) (a / 2) (b / 2)
  refine ⟨C / 2, by positivity, ?_⟩
  intro s hsa hsb
  have ha : a / 2 ≤ (s / 2).re := by
    rw [Complex.div_ofNat_re]
    linarith
  have hb : (s / 2).re ≤ b / 2 := by
    rw [Complex.div_ofNat_re]
    linarith
  have h := hbound (s / 2) ha hb
  change ‖(HurwitzZeta.hurwitzEvenFEPair 0).Λ₀ (s / 2) / (2 : ℂ)‖ ≤ C / 2
  rw [norm_div]
  norm_num only [Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right h (by norm_num)

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def mellinNumerator (t : ℝ) (w : ℂ) : ℂ :=
  normalizedXiSquare t w * gaussianKernel t w

lemma differentiable_mellinNumerator (t : ℝ) :
    Differentiable ℂ (mellinNumerator t) :=
  (differentiable_normalizedXiSquare t).mul (differentiable_gaussianKernel t)

lemma continuous_mellinNumerator (t : ℝ) : Continuous (mellinNumerator t) :=
  (differentiable_mellinNumerator t).continuous

lemma mellinNumerator_zero (t : ℝ) :
    mellinNumerator t 0 = riemannZeta (critical t) ^ 2 := by
  rw [mellinNumerator, normalizedXiSquare_zero, gaussianKernel_zero, mul_one]

lemma mellinNumerator_reflection (t : ℝ) (w : ℂ) :
    mellinNumerator t (-w) =
      gammaRatio t ^ 2 * conj (mellinNumerator t (conj w)) := by
  rw [mellinNumerator, normalizedXiSquare_dual, gaussianKernel_reflection,
    mellinNumerator, map_mul, mul_assoc]

noncomputable def mellinIntegrand (t : ℝ) (w : ℂ) : ℂ :=
  mellinNumerator t w / w

lemma differentiableAt_mellinIntegrand (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (mellinIntegrand t) w :=
  (differentiable_mellinNumerator t w).div differentiableAt_id hw

lemma mellinIntegrand_residue (t : ℝ) :
    Tendsto (fun w : ℂ => w * mellinIntegrand t w) (𝓝[≠] 0)
      (𝓝 (riemannZeta (critical t) ^ 2)) := by
  have he : (fun w : ℂ => w * mellinIntegrand t w) =ᶠ[𝓝[≠] 0]
      mellinNumerator t := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : w ≠ 0 := by simpa using hw
    exact mul_div_cancel₀ _ hw'
  have hc : Tendsto (mellinNumerator t) (𝓝[≠] 0) (𝓝 (mellinNumerator t 0)) :=
    ((continuous_mellinNumerator t).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mellinNumerator_zero] at hc
  exact hc.congr' he.symm

lemma mellinIntegrand_reflection (t : ℝ) (w : ℂ) :
    mellinIntegrand t (-w) =
      -(gammaRatio t ^ 2) * conj (mellinIntegrand t (conj w)) := by
  rw [mellinIntegrand, mellinNumerator_reflection, mellinIntegrand,
    map_div₀, conj_conj, div_neg]
  ring

noncomputable def verticalIntegral (t c : ℝ) : ℂ :=
  ((1 / (2 * π) : ℝ) : ℂ) *
    ∫ y : ℝ, mellinIntegrand t ((c : ℂ) + I * y)

lemma verticalIntegral_neg (t c : ℝ) :
    verticalIntegral t (-c) =
      -(gammaRatio t ^ 2) * conj (verticalIntegral t c) := by
  have hpoint (y : ℝ) : mellinIntegrand t (((-c : ℝ) : ℂ) + I * y) =
      -(gammaRatio t ^ 2) * conj (mellinIntegrand t ((c : ℂ) + I * y)) := by
    have hw : (((-c : ℝ) : ℂ) + I * y) = -conj ((c : ℂ) + I * y) := by simp [add_comm]
    rw [hw, mellinIntegrand_reflection, conj_conj]
  unfold verticalIntegral
  simp_rw [hpoint]
  rw [integral_const_mul, integral_conj, map_mul, Complex.conj_ofReal]
  ring

lemma zeta_sq_eq_vertical_of_residue (t c : ℝ)
    (h : verticalIntegral t c - verticalIntegral t (-c) =
      riemannZeta (critical t) ^ 2) :
    riemannZeta (critical t) ^ 2 =
      verticalIntegral t c + gammaRatio t ^ 2 * conj (verticalIntegral t c) := by
  rw [verticalIntegral_neg, neg_mul, sub_neg_eq_add] at h
  exact h.symm

end P90

open Complex Real
open scoped ComplexConjugate

namespace P90

noncomputable def gammaWeightPolynomial (t : ℝ) (w : ℂ) : ℂ :=
  (((critical t + w) * (critical t + w - 1)) /
    (critical t * (critical t - 1))) ^ 2

noncomputable def gammaWeightKernel (t : ℝ) (w : ℂ) : ℂ :=
  gammaWeightPolynomial t w * (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
    Complex.exp (-I * (Real.pi : ℂ) * w / 2)

noncomputable def gammaWeightCorrection (t : ℝ) : ℂ :=
  1 - I / ((2 * t : ℝ) : ℂ)

noncomputable def gammaWeightLogError (t : ℝ) : ℂ := Complex.log (gammaWeightCorrection t)

noncomputable def gammaWeightNormalizedShift (t : ℝ) (w : ℂ) : ℂ :=
  Gamma ((critical t + w) / 2) / Gamma (critical t / 2) *
    Complex.exp (-(w / 2) * Complex.log (critical t / 2))

lemma norm_critical_sub_one (t : ℝ) : ‖critical t - 1‖ = ‖critical t‖ := by
  have he : critical t - 1 = -conj (critical t) := by
    rw [← one_sub_critical]
    ring
  rw [he, norm_neg, Complex.norm_conj]

lemma norm_add_div_le_three_halves {z w : ℂ} (hz : z ≠ 0)
    (hw : ‖w‖ ≤ ‖z‖ / 2) : ‖(z + w) / z‖ ≤ 3 / 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_div]
  apply (div_le_iff₀ hn).mpr
  have htri := norm_add_le z w
  linarith

lemma gammaWeightPolynomial_norm_le {t : ℝ} (_ht : 0 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ t / 2) : ‖gammaWeightPolynomial t w‖ ≤ 6 := by
  have htn : t ≤ ‖critical t‖ := by simpa only [critical_im] using Complex.im_le_norm (critical t)
  have hs : ‖w‖ ≤ ‖critical t‖ / 2 := hw.trans (by linarith)
  have hA := norm_add_div_le_three_halves (critical_ne_zero t) hs
  have hsm : critical t - 1 ≠ 0 := sub_ne_zero.mpr (critical_ne_one t)
  have hwm : ‖w‖ ≤ ‖critical t - 1‖ / 2 := by rw [norm_critical_sub_one]; exact hs
  have hB := norm_add_div_le_three_halves hsm hwm
  have he : critical t + w - 1 = critical t - 1 + w := by ring
  rw [← he] at hB
  have hp : ‖(critical t + w) / critical t‖ *
      ‖(critical t + w - 1) / (critical t - 1)‖ ≤ (3 / 2 : ℝ) * (3 / 2) :=
    mul_le_mul hA hB (norm_nonneg _) (by norm_num)
  have hp0 : 0 ≤ ‖(critical t + w) / critical t‖ *
      ‖(critical t + w - 1) / (critical t - 1)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    ‖gammaWeightPolynomial t w‖
      = (‖(critical t + w) / critical t‖ *
          ‖(critical t + w - 1) / (critical t - 1)‖) ^ 2 := by
        rw [gammaWeightPolynomial, ← div_mul_div_comm, norm_pow, norm_mul]
    _ ≤ ((3 / 2 : ℝ) * (3 / 2)) ^ 2 := pow_le_pow_left₀ hp0 hp 2
    _ ≤ 6 := by norm_num

lemma gammaWeightCorrection_re (t : ℝ) : (gammaWeightCorrection t).re = 1 := by
  simp only [gammaWeightCorrection, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re,
    Complex.I_re, zero_div, sub_zero]

lemma gammaWeightCorrection_ne_zero (t : ℝ) : gammaWeightCorrection t ≠ 0 := by
  apply complex_ne_zero_of_re_pos
  rw [gammaWeightCorrection_re]
  norm_num

lemma critical_half_factor {t : ℝ} (ht : 0 < t) :
    critical t / 2 = (((t / 2 : ℝ) : ℂ) * I) * gammaWeightCorrection t := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  simp only [critical, gammaWeightCorrection, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp
  ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

lemma log_half_critical_factor {t : ℝ} (ht : 0 < t) :
    Complex.log (critical t / 2) =
      (Real.log (t / 2) : ℂ) + (Real.pi : ℂ) / 2 * I + gammaWeightLogError t := by
  have ht2 : 0 < t / 2 := by positivity
  have hu0 : (((t / 2 : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ht2.ne') Complex.I_ne_zero
  have huarg : ((((t / 2 : ℝ) : ℂ) * I)).arg = Real.pi / 2 := by
    rw [Complex.arg_real_mul I ht2, Complex.arg_I]
  have hvre : 0 < (gammaWeightCorrection t).re := by rw [gammaWeightCorrection_re]; norm_num
  have hvlo : -(Real.pi / 2) < (gammaWeightCorrection t).arg :=
    Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hvre)
  have hvhi : (gammaWeightCorrection t).arg < Real.pi / 2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hvre)
  have hargs : ((((t / 2 : ℝ) : ℂ) * I)).arg + (gammaWeightCorrection t).arg ∈
      Set.Ioc (-Real.pi) Real.pi := by
    rw [huarg]
    constructor
    · linarith [Real.pi_pos]
    · linarith
  rw [critical_half_factor ht, Complex.log_mul hu0 (gammaWeightCorrection_ne_zero t) hargs,
    Complex.log_ofReal_mul ht2 Complex.I_ne_zero, Complex.log_I]
  rfl

lemma log_half_critical_correction {t : ℝ} (ht : 0 < t) :
    Complex.log (critical t / 2) - (Real.log Real.pi : ℂ) - I * (Real.pi : ℂ) / 2 =
      (Real.log (t / (2 * Real.pi)) : ℂ) + gammaWeightLogError t := by
  have ht2 : t / 2 ≠ 0 := ne_of_gt (by positivity : 0 < t / 2)
  have hq : t / 2 / Real.pi = t / (2 * Real.pi) := by ring
  have hl : Real.log (t / 2) - Real.log Real.pi = Real.log (t / (2 * Real.pi)) := by
    rw [← Real.log_div ht2 Real.pi_ne_zero, hq]
  rw [log_half_critical_factor ht]
  have hlC := congrArg (fun x : ℝ => (x : ℂ)) hl
  simp only [Complex.ofReal_sub] at hlC
  linear_combination hlC

lemma norm_gammaWeightLogError_le {t : ℝ} (ht : 4 ≤ t) :
    ‖gammaWeightLogError t‖ ≤ 1 / t := by
  have ht0 : 0 < t := by linarith
  have hn : ‖-I / ((2 * t : ℝ) : ℂ)‖ = 1 / (2 * t) := by
    rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_of_nonneg (by positivity)]
  have hsmall : ‖-I / ((2 * t : ℝ) : ℂ)‖ ≤ 1 / 2 := by
    rw [hn]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hlog := Complex.norm_log_one_add_half_le_self hsmall
  have he : gammaWeightCorrection t = 1 + -I / ((2 * t : ℝ) : ℂ) := by
    rw [gammaWeightCorrection, neg_div]
    ring
  rw [← he, hn] at hlog
  calc
    ‖gammaWeightLogError t‖ ≤ (3 / 2) * (1 / (2 * t)) := hlog
    _ = (3 / 4 : ℝ) / t := by ring
    _ ≤ 1 / t := div_le_div_of_nonneg_right (by norm_num) ht0.le

lemma gammaReal_shift_factor (t : ℝ) (w : ℂ) :
    Gammaℝ (critical t + w) / Gammaℝ (critical t) =
      (Real.pi : ℂ) ^ (-w / 2) *
        (Gamma ((critical t + w) / 2) / Gamma (critical t / 2)) := by
  have hp0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [Gammaℝ_def, Gammaℝ_def]
  calc
    _ = ((Real.pi : ℂ) ^ (-(critical t + w) / 2) /
        (Real.pi : ℂ) ^ (-critical t / 2)) *
        (Gamma ((critical t + w) / 2) / Gamma (critical t / 2)) := by
      rw [div_mul_div_comm]
    _ = _ := by
      rw [← Complex.cpow_sub _ _ hp0]
      congr 2
      ring

lemma gammaReal_shift_normalized_factor (t : ℝ) (w : ℂ) :
    Gammaℝ (critical t + w) / Gammaℝ (critical t) =
      gammaWeightNormalizedShift t w *
        Complex.exp ((w / 2) *
          (Complex.log (critical t / 2) - (Real.log Real.pi : ℂ))) := by
  rw [gammaReal_shift_factor, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  rw [← Complex.ofReal_log Real.pi_pos.le]
  unfold gammaWeightNormalizedShift
  rw [mul_assoc, ← Complex.exp_add]
  have he : -(w / 2) * Complex.log (critical t / 2) +
      (w / 2) * (Complex.log (critical t / 2) - (Real.log Real.pi : ℂ)) =
      (Real.log Real.pi : ℂ) * (-w / 2) := by ring
  rw [he, mul_comm]

lemma gammaReal_squared_phase_factor {t : ℝ} (ht : 0 < t) (w : ℂ) :
    (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
        Complex.exp (-I * (Real.pi : ℂ) * w / 2) =
      gammaWeightNormalizedShift t w ^ 2 *
        Complex.exp (w * (Real.log (t / (2 * Real.pi)) : ℂ)) *
        Complex.exp (w * gammaWeightLogError t) := by
  rw [gammaReal_shift_normalized_factor]
  let A : ℂ := (w / 2) * (Complex.log (critical t / 2) - (Real.log Real.pi : ℂ))
  let B : ℂ := -I * (Real.pi : ℂ) * w / 2
  have he : A + A + B =
      w * (Real.log (t / (2 * Real.pi)) : ℂ) + w * gammaWeightLogError t := by
    have h := log_half_critical_correction ht
    dsimp [A, B]
    linear_combination w * h
  calc
    (gammaWeightNormalizedShift t w * Complex.exp A) ^ 2 * Complex.exp B =
        gammaWeightNormalizedShift t w ^ 2 *
          (Complex.exp A * Complex.exp A * Complex.exp B) := by ring
    _ = gammaWeightNormalizedShift t w ^ 2 * Complex.exp (A + A + B) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
    _ = _ := by rw [he, Complex.exp_add, mul_assoc]

lemma norm_exp_mul_real_log {q : ℝ} (hq : 0 < q) (w : ℂ) :
    ‖Complex.exp (w * (Real.log q : ℂ))‖ = q ^ w.re := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos hq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [mul_comm]

lemma gammaReal_squared_phase_norm_le {t : ℝ} (ht : 4 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ t / 2) :
    ‖(Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
        Complex.exp (-I * (Real.pi : ℂ) * w / 2)‖ ≤
      (t / (2 * Real.pi)) ^ w.re *
        Real.exp ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t) := by
  have ht0 : 0 < t := by linarith
  have hq : 0 < t / (2 * Real.pi) := div_pos ht0 (mul_pos (by norm_num) Real.pi_pos)
  have hq0 : 0 ≤ (t / (2 * Real.pi)) ^ w.re := Real.rpow_nonneg hq.le _
  let A : ℝ := (4 * ‖w‖ + 2 * ‖w‖ ^ 2) / t
  have hG : ‖gammaWeightNormalizedShift t w‖ ≤ Real.exp A :=
    gamma_half_critical_ratio_normalized_norm_le ht hw
  have hG2 : ‖gammaWeightNormalizedShift t w‖ ^ 2 ≤ Real.exp A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hG 2
  have he : (w * gammaWeightLogError t).re ≤ ‖w‖ / t := by
    calc
      _ ≤ ‖w * gammaWeightLogError t‖ := Complex.re_le_norm _
      _ = ‖w‖ * ‖gammaWeightLogError t‖ := norm_mul _ _
      _ ≤ ‖w‖ * (1 / t) := mul_le_mul_of_nonneg_left
        (norm_gammaWeightLogError_le ht) (norm_nonneg _)
      _ = ‖w‖ / t := by ring
  have hE : ‖Complex.exp (w * gammaWeightLogError t)‖ ≤ Real.exp (‖w‖ / t) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr he
  rw [gammaReal_squared_phase_factor ht0, norm_mul, norm_mul, norm_pow,
    norm_exp_mul_real_log hq]
  calc
    ‖gammaWeightNormalizedShift t w‖ ^ 2 * (t / (2 * Real.pi)) ^ w.re *
        ‖Complex.exp (w * gammaWeightLogError t)‖
      ≤ Real.exp A ^ 2 * (t / (2 * Real.pi)) ^ w.re *
        ‖Complex.exp (w * gammaWeightLogError t)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG2 hq0) (norm_nonneg _)
    _ ≤ Real.exp A ^ 2 * (t / (2 * Real.pi)) ^ w.re * Real.exp (‖w‖ / t) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg (sq_nonneg _) hq0)
    _ = (t / (2 * Real.pi)) ^ w.re *
        (Real.exp A * Real.exp A * Real.exp (‖w‖ / t)) := by ring
    _ = (t / (2 * Real.pi)) ^ w.re * Real.exp (A + A + ‖w‖ / t) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ = _ := by
      congr 2
      dsimp [A]
      ring

lemma gammaWeightKernel_norm_le {t : ℝ} (ht : 4 ≤ t) {w : ℂ}
    (hw : ‖w‖ ≤ t / 2) :
    ‖gammaWeightKernel t w‖ ≤
      6 * (t / (2 * Real.pi)) ^ w.re *
        Real.exp ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t) := by
  rw [gammaWeightKernel, mul_assoc, norm_mul]
  have hp := gammaWeightPolynomial_norm_le (by linarith : 0 ≤ t) hw
  have hg := gammaReal_squared_phase_norm_le ht hw
  calc
    _ ≤ 6 * ((t / (2 * Real.pi)) ^ w.re *
        Real.exp ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t)) :=
      mul_le_mul hp hg (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end P90

open Complex Real

namespace P90

noncomputable def gammaWeightSmoothedKernel (t : ℝ) (w : ℂ) : ℂ :=
  gammaWeightKernel t w * Complex.exp (256 * w ^ 2 / (t : ℂ))

lemma gammaWeightPolynomial_zero (t : ℝ) : gammaWeightPolynomial t 0 = 1 := by
  have hd : critical t * (critical t - 1) ≠ 0 :=
    mul_ne_zero (critical_ne_zero t) (sub_ne_zero.mpr (critical_ne_one t))
  simp only [gammaWeightPolynomial, add_zero, div_self hd, one_pow]

lemma gammaWeightKernel_zero (t : ℝ) : gammaWeightKernel t 0 = 1 := by
  simp only [gammaWeightKernel, gammaWeightPolynomial_zero, add_zero,
    div_self (gamma_critical_ne_zero t), one_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one]

lemma gammaWeightSmoothedKernel_zero (t : ℝ) : gammaWeightSmoothedKernel t 0 = 1 := by
  simp only [gammaWeightSmoothedKernel, gammaWeightKernel_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div, Complex.exp_zero, mul_one]

lemma gammaReal_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
  apply hz
  rw [hn]
  simp

lemma differentiableAt_GammaReal_of_ne_zero {z : ℂ} (hz : Gammaℝ z ≠ 0) :
    DifferentiableAt ℂ Gammaℝ z := by
  have h := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero hz)
  have he : (fun u : ℂ => (Gammaℝ u)⁻¹)⁻¹ = Gammaℝ := by
    funext u
    exact inv_inv (Gammaℝ u)
  rw [he] at h
  exact h

lemma differentiable_gammaWeightPolynomial (t : ℝ) :
    Differentiable ℂ (gammaWeightPolynomial t) := by
  have hL : Differentiable ℂ (fun w : ℂ => critical t + w) :=
    (differentiable_const (critical t)).add differentiable_id
  exact ((hL.mul (hL.sub_const 1)).div_const (critical t * (critical t - 1))).pow 2

lemma differentiableAt_gammaWeightKernel (t : ℝ) {w : ℂ} (hw : 0 < t + w.im) :
    DifferentiableAt ℂ (gammaWeightKernel t) w := by
  have him : (critical t + w).im ≠ 0 := by
    rw [Complex.add_im, critical_im]
    exact ne_of_gt hw
  have hg : DifferentiableAt ℂ (fun u : ℂ => Gammaℝ (critical t + u)) w :=
    (differentiableAt_GammaReal_of_ne_zero (gammaReal_ne_zero_of_im_ne_zero him)).comp w
      ((differentiableAt_const (critical t)).add differentiableAt_id)
  have he : Differentiable ℂ (fun u : ℂ => Complex.exp (-I * (Real.pi : ℂ) * u / 2)) :=
    (((differentiable_const (-I * (Real.pi : ℂ))).mul differentiable_id).div_const 2).cexp
  exact ((differentiable_gammaWeightPolynomial t w).mul
    ((hg.div_const (Gammaℝ (critical t))).pow 2)).mul (he w)

lemma differentiableAt_gammaWeightSmoothedKernel (t : ℝ) {w : ℂ}
    (hw : 0 < t + w.im) : DifferentiableAt ℂ (gammaWeightSmoothedKernel t) w := by
  have he : Differentiable ℂ (fun u : ℂ => Complex.exp (256 * u ^ 2 / (t : ℂ))) :=
    (((differentiable_const (256 : ℂ)).mul (differentiable_id.pow 2)).div_const (t : ℂ)).cexp
  exact (differentiableAt_gammaWeightKernel t hw).mul (he w)

lemma gammaWeightSmoothedKernel_eq (t : ℝ) (w : ℂ) :
    gammaWeightSmoothedKernel t w = gammaWeightPolynomial t w *
      (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 * gaussianKernel t w := by
  unfold gammaWeightSmoothedKernel gammaWeightKernel gaussianKernel
  have he : -I * (Real.pi : ℂ) * w / 2 + 256 * w ^ 2 / (t : ℂ) =
      256 * w ^ 2 / (t : ℂ) - I * (Real.pi : ℂ) * w / 2 := by ring
  rw [mul_assoc, ← Complex.exp_add, he]

lemma weight_norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma weight_rect_re_square_le {t : ℝ} (ht : 0 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ Real.sqrt t / 64) : w.re ^ 2 ≤ t / 4096 := by
  have h := pow_le_pow_left₀ (abs_nonneg w.re) hx 2
  simpa only [sq_abs, div_pow, Real.sq_sqrt ht,
    show (64 : ℝ) ^ 2 = 4096 by norm_num] using h

lemma weight_rect_im_square_le {t : ℝ} {w : ℂ}
    (hy : |w.im| ≤ t / 4) : w.im ^ 2 ≤ t ^ 2 / 16 := by
  have h := pow_le_pow_left₀ (abs_nonneg w.im) hy 2
  simpa only [sq_abs, div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using h

lemma weight_rect_norm_le_half {t : ℝ} (ht : 1 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ Real.sqrt t / 64) (hy : |w.im| ≤ t / 4) : ‖w‖ ≤ t / 2 := by
  have ht0 : 0 ≤ t := le_trans (by norm_num) ht
  have hxsq := weight_rect_re_square_le ht0 hx
  have hysq := weight_rect_im_square_le hy
  have htsq : t ≤ t ^ 2 := by
    have h := mul_nonneg ht0 (sub_nonneg.mpr ht)
    nlinarith only [h]
  have hnorm := weight_norm_sq_re_im w
  have hs : ‖w‖ ^ 2 ≤ (t / 2) ^ 2 := by
    nlinarith only [hxsq, hysq, htsq, hnorm]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

lemma norm_exp_gaussian_quadratic (t : ℝ) (w : ℂ) :
    ‖Complex.exp (256 * w ^ 2 / (t : ℂ))‖ =
      Real.exp (256 * (w.re ^ 2 - w.im ^ 2) / t) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.div_ofReal_re, pow_two, Complex.mul_re, Complex.mul_im]
  norm_num

lemma gammaWeight_central_exponent_le {t : ℝ} (ht : 25 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ Real.sqrt t / 64) :
    (9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t + 256 * (w.re ^ 2 - w.im ^ 2) / t ≤
      2 + (-(251 / t) * w.im ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hlin : 9 * ‖w‖ ≤ ‖w‖ ^ 2 + t := by
    nlinarith only [sq_nonneg (‖w‖ - (9 / 2 : ℝ)), ht]
  have hxsq := weight_rect_re_square_le ht0.le hx
  have h261 : 261 * w.re ^ 2 ≤ t := by
    linarith only [hxsq, sq_nonneg w.re]
  have hnorm := weight_norm_sq_re_im w
  have hnum : 9 * ‖w‖ + 4 * ‖w‖ ^ 2 + 256 * (w.re ^ 2 - w.im ^ 2) ≤
      2 * t - 251 * w.im ^ 2 := by
    linarith only [hlin, h261, hnorm]
  calc
    _ = (9 * ‖w‖ + 4 * ‖w‖ ^ 2 + 256 * (w.re ^ 2 - w.im ^ 2)) / t := by ring
    _ ≤ (2 * t - 251 * w.im ^ 2) / t := div_le_div_of_nonneg_right hnum ht0.le
    _ = _ := by field_simp; ring

lemma gammaWeightSmoothedKernel_norm_le_central {t : ℝ} (ht : 25 ≤ t) {w : ℂ}
    (hx : |w.re| ≤ Real.sqrt t / 64) (hy : |w.im| ≤ t / 4) :
    ‖gammaWeightSmoothedKernel t w‖ ≤
      6 * Real.exp 2 * (t / (2 * Real.pi)) ^ w.re *
        Real.exp (-(251 / t) * w.im ^ 2) := by
  have ht0 : 0 < t := by linarith
  have hw := weight_rect_norm_le_half (by linarith : 1 ≤ t) hx hy
  have hk := gammaWeightKernel_norm_le (by linarith : 4 ≤ t) hw
  have hc : 0 ≤ 6 * (t / (2 * Real.pi)) ^ w.re := by positivity
  rw [gammaWeightSmoothedKernel, norm_mul, norm_exp_gaussian_quadratic]
  calc
    _ ≤ (6 * (t / (2 * Real.pi)) ^ w.re *
        Real.exp ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t)) *
          Real.exp (256 * (w.re ^ 2 - w.im ^ 2) / t) :=
      mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
    _ = 6 * (t / (2 * Real.pi)) ^ w.re *
        Real.exp ((9 * ‖w‖ + 4 * ‖w‖ ^ 2) / t +
          256 * (w.re ^ 2 - w.im ^ 2) / t) := by
      rw [mul_assoc, ← Real.exp_add]
    _ ≤ 6 * (t / (2 * Real.pi)) ^ w.re *
        Real.exp (2 + (-(251 / t) * w.im ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (gammaWeight_central_exponent_le ht hx)) hc
    _ = _ := by rw [Real.exp_add]; ring

lemma gammaWeightSmoothedKernel_norm_le_central_xy {t x y : ℝ} (ht : 25 ≤ t)
    (hx : |x| ≤ Real.sqrt t / 64) (hy : |y| ≤ t / 4) :
    ‖gammaWeightSmoothedKernel t ((x : ℂ) + I * y)‖ ≤
      6 * Real.exp 2 * (t / (2 * Real.pi)) ^ x * Real.exp (-(251 / t) * y ^ 2) := by
  have hre : (((x : ℂ) + I * y) : ℂ).re = x := by simp
  have him : (((x : ℂ) + I * y) : ℂ).im = y := by simp
  simpa only [hre, him] using gammaWeightSmoothedKernel_norm_le_central ht
    (show |(((x : ℂ) + I * y) : ℂ).re| ≤ Real.sqrt t / 64 by rw [hre]; exact hx)
    (show |(((x : ℂ) + I * y) : ℂ).im| ≤ t / 4 by rw [him]; exact hy)

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

noncomputable def rectangleBoundaryIntegral (f : ℂ → ℂ) (a T : ℝ) : ℂ :=
  (∫ x : ℝ in -a..a, f ((x : ℂ) + I * (-T))) -
    (∫ x : ℝ in -a..a, f ((x : ℂ) + I * T)) +
    I * (∫ y : ℝ in -T..T, f ((a : ℂ) + I * y)) -
    I * (∫ y : ℝ in -T..T, f (((-a : ℝ) : ℂ) + I * y))

def RectangleIntegrable (f : ℂ → ℂ) (a T : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + I * (-T))) volume (-a) a ∧
  IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + I * T)) volume (-a) a ∧
  IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + I * y)) volume (-T) T ∧
  IntervalIntegrable (fun y : ℝ => f (((-a : ℝ) : ℂ) + I * y)) volume (-T) T

lemma rectangle_horizontal_ne_zero (x b : ℝ) (hb : b ≠ 0) :
    (x : ℂ) + I * b ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  have : b = 0 := by simpa using hi
  exact hb this

lemma rectangle_vertical_ne_zero (c y : ℝ) (hc : c ≠ 0) :
    (c : ℂ) + I * y ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have : c = 0 := by simpa using hr
  exact hc this

lemma rectangle_continuous_horizontal_div {f : ℂ → ℂ} (hf : Continuous f)
    (b : ℝ) (hb : b ≠ 0) :
    Continuous (fun x : ℝ => f ((x : ℂ) + I * b) / ((x : ℂ) + I * b)) := by
  have hl : Continuous (fun x : ℝ => (x : ℂ) + I * b) :=
    Complex.continuous_ofReal.add continuous_const
  exact (hf.comp hl).div hl (fun x => rectangle_horizontal_ne_zero x b hb)

lemma rectangle_continuous_vertical_div {f : ℂ → ℂ} (hf : Continuous f)
    (c : ℝ) (hc : c ≠ 0) :
    Continuous (fun y : ℝ => f ((c : ℂ) + I * y) / ((c : ℂ) + I * y)) := by
  have hl : Continuous (fun y : ℝ => (c : ℂ) + I * y) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  exact (hf.comp hl).div hl (fun y => rectangle_vertical_ne_zero c y hc)

lemma rectangleIntegrable_div {f : ℂ → ℂ} (hf : Continuous f)
    {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    RectangleIntegrable (fun w => f w / w) a T :=
  ⟨by simpa only [ofReal_neg] using
      (rectangle_continuous_horizontal_div hf (-T) (neg_ne_zero.mpr hT)).intervalIntegrable (-a) a,
    (rectangle_continuous_horizontal_div hf T hT).intervalIntegrable _ _,
    (rectangle_continuous_vertical_div hf a ha).intervalIntegrable _ _,
    (rectangle_continuous_vertical_div hf (-a) (neg_ne_zero.mpr ha)).intervalIntegrable _ _⟩

lemma rectangleIntegrable_inv {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    RectangleIntegrable (fun w : ℂ => w⁻¹) a T := by
  simpa only [one_div] using
    rectangleIntegrable_div (f := fun _ : ℂ => (1 : ℂ)) continuous_const ha hT

lemma RectangleIntegrable.const_mul {f : ℂ → ℂ} {a T : ℝ}
    (hf : RectangleIntegrable f a T) (c : ℂ) :
    RectangleIntegrable (fun w => c * f w) a T :=
  ⟨hf.1.const_mul c, hf.2.1.const_mul c, hf.2.2.1.const_mul c, hf.2.2.2.const_mul c⟩

lemma rectangleBoundaryIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a T : ℝ) :
    rectangleBoundaryIntegral (fun w => c * f w) a T =
      c * rectangleBoundaryIntegral f a T := by
  simp only [rectangleBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectangleBoundaryIntegral_sub {f g : ℂ → ℂ} {a T : ℝ}
    (hf : RectangleIntegrable f a T) (hg : RectangleIntegrable g a T) :
    rectangleBoundaryIntegral (fun w => f w - g w) a T =
      rectangleBoundaryIntegral f a T - rectangleBoundaryIntegral g a T := by
  simp only [rectangleBoundaryIntegral,
    intervalIntegral.integral_sub hf.1 hg.1,
    intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1,
    intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

lemma rectangleBoundaryIntegral_congr_off_zero {f g : ℂ → ℂ} {a T : ℝ}
    (ha : a ≠ 0) (hT : T ≠ 0) (hfg : ∀ w : ℂ, w ≠ 0 → f w = g w) :
    rectangleBoundaryIntegral f a T = rectangleBoundaryIntegral g a T := by
  have hb : (∫ x : ℝ in -a..a, f ((x : ℂ) + I * (-T))) =
      ∫ x : ℝ in -a..a, g ((x : ℂ) + I * (-T)) := by
    apply intervalIntegral.integral_congr
    intro x _
    apply hfg
    simpa only [ofReal_neg] using rectangle_horizontal_ne_zero x (-T) (neg_ne_zero.mpr hT)
  have hu : (∫ x : ℝ in -a..a, f ((x : ℂ) + I * T)) =
      ∫ x : ℝ in -a..a, g ((x : ℂ) + I * T) := by
    apply intervalIntegral.integral_congr
    intro x _
    exact hfg _ (rectangle_horizontal_ne_zero x T hT)
  have hr : (∫ y : ℝ in -T..T, f ((a : ℂ) + I * y)) =
      ∫ y : ℝ in -T..T, g ((a : ℂ) + I * y) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hfg _ (rectangle_vertical_ne_zero a y ha)
  have hl : (∫ y : ℝ in -T..T, f (((-a : ℝ) : ℂ) + I * y)) =
      ∫ y : ℝ in -T..T, g (((-a : ℝ) : ℂ) + I * y) := by
    apply intervalIntegral.integral_congr
    intro y _
    exact hfg _ (rectangle_vertical_ne_zero (-a) y (neg_ne_zero.mpr ha))
  simp only [rectangleBoundaryIntegral, hb, hu, hr, hl]

lemma rectangleBoundaryIntegral_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a T : ℝ) : rectangleBoundaryIntegral f a T = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (((-a : ℝ) : ℂ) + I * (-T)) ((a : ℂ) + I * T) hf.differentiableOn
  simpa only [rectangleBoundaryIntegral, add_re, add_im, ofReal_re, ofReal_im,
    ofReal_neg, neg_re, neg_im, neg_zero, mul_re, mul_im, I_re, I_im, zero_mul,
    mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, smul_eq_mul, mul_comm] using h

lemma rectangle_inv_horizontal_difference (x T : ℝ) :
    ((x : ℂ) + I * (-T))⁻¹ - ((x : ℂ) + I * T)⁻¹ =
      (2 * I) * ((T / (T ^ 2 + x ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [sub_re, sub_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im,
      I_re, I_im, re_ofNat, im_ofNat, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, pow_two] <;> ring

lemma rectangle_inv_vertical_difference (a y : ℝ) :
    ((a : ℂ) + I * y)⁻¹ - (((-a : ℝ) : ℂ) + I * y)⁻¹ =
      (2 : ℂ) * ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [sub_re, sub_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, neg_re, neg_im,
      I_re, I_im, re_ofNat, im_ofNat, zero_mul, mul_zero, one_mul, mul_one,
      zero_add, add_zero, sub_zero, zero_sub, neg_zero, neg_neg, pow_two] <;> ring

lemma rectangle_inv_horizontal_integrals {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    (∫ x : ℝ in -a..a, ((x : ℂ) + I * (-T))⁻¹) -
        (∫ x : ℝ in -a..a, ((x : ℂ) + I * T)⁻¹) =
      4 * I * (Real.arctan (a / T) : ℂ) := by
  have hi := rectangleIntegrable_inv ha hT
  rw [← intervalIntegral.integral_sub hi.1 hi.2.1]
  calc
    _ = ∫ x : ℝ in -a..a, (2 * I) * ((T / (T ^ 2 + x ^ 2) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      exact rectangle_inv_horizontal_difference x T
    _ = (2 * I) * ((Real.arctan (a / T) - Real.arctan (-a / T) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_div_sq_add_sq]
    _ = _ := by
      rw [neg_div, Real.arctan_neg, ofReal_sub, ofReal_neg]
      ring

lemma rectangle_inv_vertical_integrals {a T : ℝ} (ha : a ≠ 0) (hT : T ≠ 0) :
    (∫ y : ℝ in -T..T, ((a : ℂ) + I * y)⁻¹) -
        (∫ y : ℝ in -T..T, (((-a : ℝ) : ℂ) + I * y)⁻¹) =
      4 * (Real.arctan (T / a) : ℂ) := by
  have hi := rectangleIntegrable_inv ha hT
  rw [← intervalIntegral.integral_sub hi.2.2.1 hi.2.2.2]
  calc
    _ = ∫ y : ℝ in -T..T, (2 : ℂ) * ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      apply intervalIntegral.integral_congr
      intro y _
      exact rectangle_inv_vertical_difference a y
    _ = (2 : ℂ) * ((Real.arctan (T / a) - Real.arctan (-T / a) : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_div_sq_add_sq]
    _ = _ := by
      rw [neg_div, Real.arctan_neg, ofReal_sub, ofReal_neg]
      ring

lemma rectangleBoundaryIntegral_inv {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    rectangleBoundaryIntegral (fun w : ℂ => w⁻¹) a T = 2 * π * I := by
  have hatan : Real.arctan (a / T) + Real.arctan (T / a) = π / 2 := by
    rw [show a / T = (T / a)⁻¹ by rw [inv_div],
      Real.arctan_inv_of_pos (div_pos hT ha)]
    ring
  calc
    _ = ((∫ x : ℝ in -a..a, ((x : ℂ) + I * (-T))⁻¹) -
        (∫ x : ℝ in -a..a, ((x : ℂ) + I * T)⁻¹)) +
        I * ((∫ y : ℝ in -T..T, ((a : ℂ) + I * y)⁻¹) -
          (∫ y : ℝ in -T..T, (((-a : ℝ) : ℂ) + I * y)⁻¹)) := by
      unfold rectangleBoundaryIntegral
      ring
    _ = 4 * I * (Real.arctan (a / T) : ℂ) + I * (4 * (Real.arctan (T / a) : ℂ)) := by
      rw [rectangle_inv_horizontal_integrals ha.ne' hT.ne',
        rectangle_inv_vertical_integrals ha.ne' hT.ne']
    _ = (4 * I) * ((Real.arctan (a / T) + Real.arctan (T / a) : ℝ) : ℂ) := by
      rw [ofReal_add]
      ring
    _ = (4 * I) * ((π / 2 : ℝ) : ℂ) := by rw [hatan]
    _ = _ := by push_cast; ring

lemma differentiable_rectangle_dslope {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (dslope F 0) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope (s := Set.univ) (c := (0 : ℂ))
    Filter.univ_mem).mpr hF.differentiableOn

lemma rectangle_dslope_eq {F : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) :
    dslope F 0 w = F w / w - F 0 * w⁻¹ := by
  rw [dslope_of_ne F hw, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (F 0)]

lemma rectangleBoundaryIntegral_div {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    rectangleBoundaryIntegral (fun w : ℂ => F w / w) a T = (2 * π * I) * F 0 := by
  have hid : rectangleBoundaryIntegral (dslope F 0) a T =
      rectangleBoundaryIntegral (fun w : ℂ => F w / w - F 0 * w⁻¹) a T :=
    rectangleBoundaryIntegral_congr_off_zero ha.ne' hT.ne'
      (fun _ hw => rectangle_dslope_eq hw)
  have hzero := rectangleBoundaryIntegral_eq_zero (differentiable_rectangle_dslope hF) a T
  rw [hid, rectangleBoundaryIntegral_sub
    (rectangleIntegrable_div hF.continuous ha.ne' hT.ne')
    ((rectangleIntegrable_inv ha.ne' hT.ne').const_mul (F 0)),
    rectangleBoundaryIntegral_const_mul, rectangleBoundaryIntegral_inv ha hT] at hzero
  exact (sub_eq_zero.mp hzero).trans (mul_comm _ _)

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma abs_le_abs_endpoints {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    |x| ≤ |a| + |b| := by
  apply abs_le.mpr
  constructor
  · linarith only [neg_abs_le a, abs_nonneg b, ha]
  · linarith only [le_abs_self b, abs_nonneg a, hb]

lemma norm_xi_le_quadratic_strip (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖xi s‖ ≤ C * (1 + s.im ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := completedRiemannZeta0_bounded_strip a b
  let A : ℝ := |a| + |b| + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith only [abs_nonneg a, abs_nonneg b]
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hA2 : 1 ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 1)]
  have hC : 0 ≤ 2 * C₀ * A ^ 2 + 1 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀) (sq_nonneg A)) zero_le_one
  refine ⟨2 * C₀ * A ^ 2 + 1, hC, ?_⟩
  intro s hsa hsb
  have hre := abs_le_abs_endpoints hsa hsb
  have hs : ‖s‖ ≤ A + |s.im| := by
    have hnorm := Complex.norm_le_abs_re_add_abs_im s
    dsimp [A]
    linarith only [hnorm, hre]
  have hs1 : ‖s - 1‖ ≤ A + |s.im| := by
    have hnorm := norm_sub_le s (1 : ℂ)
    rw [norm_one] at hnorm
    have hs' := Complex.norm_le_abs_re_add_abs_im s
    dsimp [A]
    linarith only [hnorm, hs', hre]
  have hB0 : 0 ≤ A + |s.im| := add_nonneg hA0 (abs_nonneg _)
  have hp : ‖s‖ * ‖s - 1‖ ≤ (A + |s.im|) ^ 2 := by
    simpa only [pow_two] using mul_le_mul hs hs1 (norm_nonneg _) hB0
  have hB2 : (A + |s.im|) ^ 2 ≤ 2 * A ^ 2 * (1 + s.im ^ 2) := by
    have hm := mul_nonneg (sub_nonneg.mpr hA2) (sq_nonneg s.im)
    nlinarith only [sq_nonneg (A - |s.im|), sq_abs s.im, hm]
  have hc := hbound s hsa hsb
  have hprod : ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ ≤
      2 * A ^ 2 * (1 + s.im ^ 2) * C₀ := by
    calc
      _ ≤ ‖s‖ * ‖s - 1‖ * C₀ :=
        mul_le_mul_of_nonneg_left hc (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp.trans hB2) hC₀
  calc
    ‖xi s‖ ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + ‖(1 : ℂ)‖ :=
      norm_add_le _ _
    _ = ‖s‖ * ‖s - 1‖ * ‖completedRiemannZeta₀ s‖ + 1 := by
      rw [norm_mul, norm_mul, norm_one]
    _ ≤ 2 * A ^ 2 * (1 + s.im ^ 2) * C₀ + 1 := add_le_add hprod le_rfl
    _ ≤ (2 * C₀ * A ^ 2 + 1) * (1 + s.im ^ 2) := by
      nlinarith only [sq_nonneg s.im]

lemma one_add_add_sq_le (u v : ℝ) :
    1 + (u + v) ^ 2 ≤ 2 * (1 + u ^ 2) * (1 + v ^ 2) := by
  have hp := mul_nonneg (sq_nonneg u) (sq_nonneg v)
  nlinarith only [sq_nonneg (u - v), hp]

lemma vertical_re (x y : ℝ) : ((x : ℂ) + I * y).re = x := by
  simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_self, add_zero]

lemma vertical_im (x y : ℝ) : ((x : ℂ) + I * y).im = y := by
  simp only [add_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, zero_mul,
    one_mul, zero_add]

lemma norm_normalizedXiSquare_le_quartic (t a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, a ≤ x → x ≤ b → ∀ y : ℝ,
      ‖normalizedXiSquare t ((x : ℂ) + I * y)‖ ≤ C * (1 + y ^ 4) := by
  obtain ⟨C₀, hC₀, hxi⟩ := norm_xi_le_quadratic_strip (1 / 2 + a) (1 / 2 + b)
  let D : ℝ := C₀ * (2 * (1 + t ^ 2))
  have hD : 0 ≤ D := mul_nonneg hC₀
    (mul_nonneg (by norm_num) (add_nonneg zero_le_one (sq_nonneg t)))
  have hd : 0 < ‖criticalFactor t‖ := norm_pos_iff.mpr (criticalFactor_ne_zero t)
  have hd2 : 0 < ‖criticalFactor t‖ ^ 2 := sq_pos_of_pos hd
  refine ⟨2 * D ^ 2 / ‖criticalFactor t‖ ^ 2,
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) hd2.le, ?_⟩
  intro x hax hxb y
  have hre : (critical t + ((x : ℂ) + I * y)).re = 1 / 2 + x := by
    rw [add_re, critical_re, vertical_re]
  have him : (critical t + ((x : ℂ) + I * y)).im = t + y := by
    rw [add_im, critical_im, vertical_im]
  have hξ := hxi (critical t + ((x : ℂ) + I * y))
    (by rw [hre]; linarith only [hax]) (by rw [hre]; linarith only [hxb])
  rw [him] at hξ
  have hξ' : ‖xi (critical t + ((x : ℂ) + I * y))‖ ≤ D * (1 + y ^ 2) := by
    calc
      _ ≤ C₀ * (1 + (t + y) ^ 2) := hξ
      _ ≤ C₀ * (2 * (1 + t ^ 2) * (1 + y ^ 2)) :=
        mul_le_mul_of_nonneg_left (one_add_add_sq_le t y) hC₀
      _ = _ := by dsimp [D]; ring
  have hsquare : ‖xi (critical t + ((x : ℂ) + I * y))‖ ^ 2 ≤
      (D * (1 + y ^ 2)) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) hξ'
  have hy : (1 + y ^ 2) ^ 2 ≤ 2 * (1 + y ^ 4) := by
    nlinarith only [sq_nonneg (y ^ 2 - 1)]
  have hnum : ‖xi (critical t + ((x : ℂ) + I * y))‖ ^ 2 ≤
      2 * D ^ 2 * (1 + y ^ 4) := by
    calc
      _ ≤ (D * (1 + y ^ 2)) ^ 2 := hsquare
      _ = D ^ 2 * (1 + y ^ 2) ^ 2 := mul_pow _ _ _
      _ ≤ D ^ 2 * (2 * (1 + y ^ 4)) := mul_le_mul_of_nonneg_left hy (sq_nonneg D)
      _ = _ := by ring
  rw [normalizedXiSquare, norm_pow, norm_div, div_pow]
  calc
    _ ≤ (2 * D ^ 2 * (1 + y ^ 4)) / ‖criticalFactor t‖ ^ 2 :=
      div_le_div_of_nonneg_right hnum hd2.le
    _ = _ := by ring

lemma norm_mellinNumerator_le_gaussian_strip {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, a ≤ x → x ≤ b → ∀ y : ℝ,
      ‖mellinNumerator t ((x : ℂ) + I * y)‖ ≤
        C * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2) := by
  obtain ⟨C₀, hC₀, hnorm⟩ := norm_normalizedXiSquare_le_quartic t a b
  let D : ℝ := |a| + |b|
  let E : ℝ := Real.exp (256 * D ^ 2 / t + Real.pi ^ 2 * t / 2048)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨C₀ * E, mul_nonneg hC₀ hE, ?_⟩
  intro x hax hxb y
  have hx : |x| ≤ D := abs_le_abs_endpoints hax hxb
  have hx2 : x ^ 2 ≤ D ^ 2 := by
    have h := mul_self_le_mul_self (abs_nonneg x) hx
    simpa only [← pow_two, sq_abs] using h
  have he : Real.exp (256 * x ^ 2 / t + Real.pi ^ 2 * t / 2048) ≤ E := by
    apply Real.exp_le_exp.mpr
    exact add_le_add
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx2 (by norm_num)) ht.le) le_rfl
  have hg : ‖gaussianKernel t ((x : ℂ) + I * y)‖ ≤
      E * Real.exp (-(128 / t) * y ^ 2) :=
    (norm_gaussianKernel_le_quadratic ht x y).trans
      (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  have hp : 0 ≤ C₀ * (1 + y ^ 4) :=
    mul_nonneg hC₀ (add_nonneg zero_le_one (by nlinarith only [sq_nonneg (y ^ 2)] : (0 : ℝ) ≤ y ^ 4))
  rw [mellinNumerator, norm_mul]
  calc
    _ ≤ (C₀ * (1 + y ^ 4)) * (E * Real.exp (-(128 / t) * y ^ 2)) :=
      mul_le_mul (hnorm x hax hxb y) hg (norm_nonneg _) hp
    _ = _ := by ring

lemma continuous_vertical (c : ℝ) : Continuous (fun y : ℝ => (c : ℂ) + I * y) :=
  continuous_const.add (continuous_const.mul Complex.continuous_ofReal)

lemma norm_vertical_ge_re (c y : ℝ) : |c| ≤ ‖(c : ℂ) + I * y‖ := by
  simpa only [vertical_re] using Complex.abs_re_le_norm ((c : ℂ) + I * y)

lemma norm_vertical_ge_im (c y : ℝ) : |y| ≤ ‖(c : ℂ) + I * y‖ := by
  simpa only [vertical_im] using Complex.abs_im_le_norm ((c : ℂ) + I * y)

lemma vertical_ne_zero {c : ℝ} (hc : c ≠ 0) (y : ℝ) : (c : ℂ) + I * y ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [vertical_re, zero_re] at hr
  exact hc hr

lemma continuous_mellinIntegrand_vertical (t c : ℝ) (hc : c ≠ 0) :
    Continuous (fun y : ℝ => mellinIntegrand t ((c : ℂ) + I * y)) := by
  exact ((continuous_mellinNumerator t).comp (continuous_vertical c)).div
    (continuous_vertical c) (vertical_ne_zero hc)

lemma integrable_quartic_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ => (1 + y ^ 4) * Real.exp (-b * y ^ 2)) := by
  simpa only [add_mul, one_mul, Pi.add_apply] using!
    (integrable_exp_neg_mul_sq hb).add (integrable_nat_pow_mul_gaussian hb 4)

lemma integrable_mellinNumerator_vertical {t : ℝ} (ht : 0 < t) (c : ℝ) :
    Integrable (fun y : ℝ => mellinNumerator t ((c : ℂ) + I * y)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinNumerator_le_gaussian_strip ht c c
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  refine ((integrable_quartic_gaussian hb).const_mul C).mono'
    ((continuous_mellinNumerator t).comp (continuous_vertical c)).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro y
  simpa only [mul_assoc] using hbound c le_rfl le_rfl y

lemma integrable_mellinIntegrand_vertical {t : ℝ} (ht : 0 < t) (c : ℝ) (hc : c ≠ 0) :
    Integrable (fun y : ℝ => mellinIntegrand t ((c : ℂ) + I * y)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinNumerator_le_gaussian_strip ht c c
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hcpos : 0 < |c| := abs_pos.mpr hc
  refine ((integrable_quartic_gaussian hb).const_mul (C / |c|)).mono'
    (continuous_mellinIntegrand_vertical t c hc).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro y
  rw [mellinIntegrand, norm_div]
  calc
    _ ≤ ‖mellinNumerator t ((c : ℂ) + I * y)‖ / |c| :=
      div_le_div_of_nonneg_left (norm_nonneg _) hcpos (norm_vertical_ge_re c y)
    _ ≤ (C * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2)) / |c| :=
      div_le_div_of_nonneg_right (hbound c le_rfl le_rfl y) hcpos.le
    _ = _ := by ring

lemma tendsto_quartic_gaussian_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y : ℝ => (1 + y ^ 4) * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
  have hsquare : Tendsto (fun y : ℝ => y ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hzero : Tendsto (fun y : ℝ => Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_zero, one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 b hb).comp hsquare
  have hfour : Tendsto (fun y : ℝ => y ^ 4 * Real.exp (-b * y ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_two, ← pow_mul, Nat.reduceMul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hsquare
  simpa only [add_mul, one_mul, zero_add] using hzero.add hfour

lemma norm_mellinIntegrand_horizontal_le {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ |y| →
      ‖∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * y)‖ ≤
        C * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2) := by
  obtain ⟨C₀, hC₀, hbound⟩ := norm_mellinNumerator_le_gaussian_strip ht (-a) a
  refine ⟨C₀ * |a - -a|, mul_nonneg hC₀ (abs_nonneg _), ?_⟩
  intro y hy
  have hab : -a ≤ a := by linarith only [ha]
  have hline : ‖∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * y)‖ ≤
      (C₀ * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2)) * |a - -a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    have hw : 1 ≤ ‖(x : ℂ) + I * y‖ := hy.trans (norm_vertical_ge_im x y)
    rw [mellinIntegrand, norm_div]
    calc
      _ ≤ ‖mellinNumerator t ((x : ℂ) + I * y)‖ := by
        simpa only [div_one] using
          div_le_div_of_nonneg_left (norm_nonneg (mellinNumerator t ((x : ℂ) + I * y)))
            (by norm_num : (0 : ℝ) < 1) hw
      _ ≤ _ := hbound x hx.1.le hx.2 y
  calc
    _ ≤ (C₀ * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2)) * |a - -a| := hline
    _ = _ := by ring

lemma tendsto_mellinIntegrand_horizontal_top {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ => ∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * T))
      atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinIntegrand_horizontal_le ht a ha
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hlim : Tendsto (fun T : ℝ => C * (1 + T ^ 4) * Real.exp (-(128 / t) * T ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_quartic_gaussian_atTop hb).const_mul C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  exact hbound T (hT.trans (le_abs_self T))

lemma tendsto_mellinIntegrand_horizontal_bottom {t : ℝ} (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun T : ℝ => ∫ x in -a..a, mellinIntegrand t ((x : ℂ) + I * (-T)))
      atTop (𝓝 (0 : ℂ)) := by
  obtain ⟨C, hC, hbound⟩ := norm_mellinIntegrand_horizontal_le ht a ha
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hlim : Tendsto (fun T : ℝ => C * (1 + T ^ 4) * Real.exp (-(128 / t) * T ^ 2))
      atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero] using (tendsto_quartic_gaussian_atTop hb).const_mul C
  apply squeeze_zero_norm' _ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT' : 1 ≤ |-T| := by rw [abs_neg]; exact hT.trans (le_abs_self T)
  have htwo : (-T) ^ 2 = T ^ 2 := by ring
  have hfour : (-T) ^ 4 = T ^ 4 := by ring
  simpa only [htwo, hfour, Complex.ofReal_neg] using hbound (-T) hT'

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma vertical_contour_difference {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a : ℝ} (ha : 0 < a)
    (hplus : Integrable (fun y : ℝ => F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)))
    (hminus : Integrable (fun y : ℝ => F (((-a : ℝ) : ℂ) + I * y) /
      (((-a : ℝ) : ℂ) + I * y)))
    (hbottom : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * (-T)) / ((x : ℂ) + I * (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * T) / ((x : ℂ) + I * T)) atTop (𝓝 0)) :
    (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
      (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)) =
        (2 * π : ℂ) * F 0 := by
  have hp := intervalIntegral_tendsto_integral hplus tendsto_neg_atTop_atBot tendsto_id
  have hm := intervalIntegral_tendsto_integral hminus tendsto_neg_atTop_atBot tendsto_id
  have hl : Tendsto (fun T : ℝ => rectangleBoundaryIntegral (fun w => F w / w) a T)
      atTop (𝓝 (I * (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
        I * (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)))) := by
    simpa only [rectangleBoundaryIntegral, sub_self, zero_add, id_eq] using!
      ((hbottom.sub htop).add (hp.const_mul I)).sub (hm.const_mul I)
  have hr : Tendsto (fun T : ℝ => rectangleBoundaryIntegral (fun w => F w / w) a T)
      atTop (𝓝 ((2 * π * I) * F 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact (rectangleBoundaryIntegral_div hF ha hT).symm
  have he := tendsto_nhds_unique hl hr
  apply mul_left_cancel₀ I_ne_zero
  calc
    I * ((∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
        (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y))) =
        I * (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
          I * (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)) :=
      mul_sub _ _ _
    _ = (2 * π * I) * F 0 := he
    _ = I * ((2 * π : ℂ) * F 0) := by ring

lemma normalized_vertical_contour_difference {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {a : ℝ} (ha : 0 < a)
    (hplus : Integrable (fun y : ℝ => F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)))
    (hminus : Integrable (fun y : ℝ => F (((-a : ℝ) : ℂ) + I * y) /
      (((-a : ℝ) : ℂ) + I * y)))
    (hbottom : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * (-T)) / ((x : ℂ) + I * (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x : ℝ in -a..a,
      F ((x : ℂ) + I * T) / ((x : ℂ) + I * T)) atTop (𝓝 0)) :
    ((1 / (2 * π) : ℝ) : ℂ) *
      (∫ y : ℝ, F ((a : ℂ) + I * y) / ((a : ℂ) + I * y)) -
      ((1 / (2 * π) : ℝ) : ℂ) *
      (∫ y : ℝ, F (((-a : ℝ) : ℂ) + I * y) / (((-a : ℝ) : ℂ) + I * y)) = F 0 := by
  rw [← mul_sub, vertical_contour_difference hF ha hplus hminus hbottom htop]
  have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hc : ((1 / (2 * π) : ℝ) : ℂ) * (2 * π : ℂ) = 1 := by
    norm_cast
    exact one_div_mul_cancel hpi
  rw [← mul_assoc, hc, one_mul]

end P90

open Complex Filter Real MeasureTheory Set Topology
open scoped ComplexConjugate

namespace P90

lemma verticalIntegral_difference {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    verticalIntegral t a - verticalIntegral t (-a) = riemannZeta (critical t) ^ 2 := by
  have h := normalized_vertical_contour_difference (differentiable_mellinNumerator t) ha
    (integrable_mellinIntegrand_vertical ht a ha.ne')
    (integrable_mellinIntegrand_vertical ht (-a) (neg_ne_zero.mpr ha.ne'))
    (tendsto_mellinIntegrand_horizontal_bottom ht a ha.le)
    (tendsto_mellinIntegrand_horizontal_top ht a ha.le)
  simpa only [verticalIntegral, mellinIntegrand, mellinNumerator_zero] using h

lemma mellin_smoothed_exact {t : ℝ} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    riemannZeta (critical t) ^ 2 =
      verticalIntegral t a + gammaRatio t ^ 2 * conj (verticalIntegral t a) :=
  zeta_sq_eq_vertical_of_residue t a (verticalIntegral_difference ht ha)

lemma mellin_smoothed_exact_at_two {t : ℝ} (ht : 0 < t) :
    riemannZeta (critical t) ^ 2 =
      verticalIntegral t 2 + gammaRatio t ^ 2 * conj (verticalIntegral t 2) :=
  mellin_smoothed_exact ht (by norm_num)

end P90

open Complex Real MeasureTheory Filter Topology

namespace P90

noncomputable def weightIntegrand (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  gammaWeightSmoothedKernel t w * (n : ℂ) ^ (-w) / w

noncomputable def smoothingWeight (t : ℝ) (n : ℕ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ y : ℝ, weightIntegrand t n ((2 : ℂ) + I * y)

lemma normalizedXiSquare_eq_gammaWeightPolynomial {t : ℝ} {w : ℂ}
    (hre : 0 < (critical t + w).re) (hne : critical t + w ≠ 1) :
    normalizedXiSquare t w = gammaWeightPolynomial t w *
      (Gammaℝ (critical t + w) / Gammaℝ (critical t)) ^ 2 *
        riemannZeta (critical t + w) ^ 2 := by
  rw [normalizedXiSquare, xi_eq_GammaReal_mul_zeta hre hne]
  unfold criticalFactor gammaWeightPolynomial
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma mellinIntegrand_eq_weight_base {t : ℝ} {w : ℂ}
    (hre : 0 < (critical t + w).re) (hne : critical t + w ≠ 1) :
    mellinIntegrand t w = (gammaWeightSmoothedKernel t w / w) *
      riemannZeta (critical t + w) ^ 2 := by
  rw [mellinIntegrand, mellinNumerator,
    normalizedXiSquare_eq_gammaWeightPolynomial hre hne, gammaWeightSmoothedKernel_eq]
  ring

lemma weight_original_re (t y : ℝ) :
    (critical t + ((2 : ℂ) + I * y)).re = 5 / 2 := by
  simp only [Complex.add_re, critical_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, zero_mul, one_mul, sub_zero]
  norm_num

lemma weight_original_ne_one (t y : ℝ) : critical t + ((2 : ℂ) + I * y) ≠ 1 := by
  intro h
  have h' := congrArg Complex.re h
  rw [weight_original_re] at h'
  norm_num at h'

lemma weight_original_ne_zero (y : ℝ) : (2 : ℂ) + I * y ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'

lemma weight_original_norm_ge_two (y : ℝ) : 2 ≤ ‖(2 : ℂ) + I * y‖ := by
  have h := Complex.re_le_norm ((2 : ℂ) + I * y)
  simpa using h

lemma weight_norm_add_imaginary_sq_le (a : ℂ) (y : ℝ) :
    ‖a + I * y‖ ^ 2 ≤ 2 * (1 + ‖a‖ ^ 2) * (1 + y ^ 2) := by
  have h := norm_add_le a (I * (y : ℂ))
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
  have hs := pow_le_pow_left₀ (norm_nonneg (a + I * (y : ℂ))) h 2
  have hp := mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg y)
  nlinarith only [hs, sq_nonneg (‖a‖ - |y|), sq_abs y, hp]

lemma gammaWeightPolynomial_original_norm_le_quartic (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖gammaWeightPolynomial t ((2 : ℂ) + I * y)‖ ≤ C * (1 + y ^ 4) := by
  let A : ℝ := 1 + ‖critical t + 2‖ ^ 2
  let B : ℝ := 1 + ‖critical t + 1‖ ^ 2
  let D : ℝ := ‖critical t * (critical t - 1)‖ ^ 2
  have hA : 0 ≤ A := add_nonneg zero_le_one (sq_nonneg _)
  have hB : 0 ≤ B := add_nonneg zero_le_one (sq_nonneg _)
  have hD : 0 ≤ D := sq_nonneg _
  refine ⟨8 * A * B / D, by positivity, ?_⟩
  intro y
  have h₁ := weight_norm_add_imaginary_sq_le (critical t + 2) y
  have h₂ := weight_norm_add_imaginary_sq_le (critical t + 1) y
  have hy : 0 ≤ 1 + y ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  have hp : ‖critical t + 2 + I * y‖ ^ 2 * ‖critical t + 1 + I * y‖ ^ 2 ≤
      (2 * A * (1 + y ^ 2)) * (2 * B * (1 + y ^ 2)) :=
    mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hA) hy)
  have hy4 : (1 + y ^ 2) ^ 2 ≤ 2 * (1 + y ^ 4) := by
    nlinarith only [sq_nonneg (y ^ 2 - 1)]
  have hp' : ‖critical t + 2 + I * y‖ ^ 2 * ‖critical t + 1 + I * y‖ ^ 2 ≤
      8 * A * B * (1 + y ^ 4) := by
    calc
      _ ≤ (2 * A * (1 + y ^ 2)) * (2 * B * (1 + y ^ 2)) := hp
      _ = 4 * A * B * (1 + y ^ 2) ^ 2 := by ring
      _ ≤ 4 * A * B * (2 * (1 + y ^ 4)) :=
        mul_le_mul_of_nonneg_left hy4 (by positivity)
      _ = _ := by ring
  have hfirst : critical t + ((2 : ℂ) + I * y) = critical t + 2 + I * y := by ring
  have hsecond : critical t + ((2 : ℂ) + I * y) - 1 = critical t + 1 + I * y := by ring
  rw [gammaWeightPolynomial, norm_pow, norm_div, norm_mul, div_pow, mul_pow,
    hsecond, hfirst]
  calc
    _ ≤ (8 * A * B * (1 + y ^ 4)) / D := div_le_div_of_nonneg_right hp' hD
    _ = _ := by ring

lemma continuous_weightBase_originalVertical (t : ℝ) :
    Continuous (fun y : ℝ => gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) /
      ((2 : ℂ) + I * y)) := by
  have hv : Continuous (fun y : ℝ => (2 : ℂ) + I * y) := by fun_prop
  have hg : Continuous (fun y : ℝ => Gammaℝ (critical t + ((2 : ℂ) + I * y))) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (continuousAt_GammaReal_of_re_pos (by rw [weight_original_re]; norm_num)).comp
      (by fun_prop)
  have hp := (differentiable_gammaWeightPolynomial t).continuous.comp hv
  have hgauss := continuous_gaussianKernel_vertical t 2
  have hsm : Continuous (fun y : ℝ => gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)) := by
    simp_rw [gammaWeightSmoothedKernel_eq]
    exact (hp.mul ((hg.div_const _).pow 2)).mul hgauss
  exact hsm.div hv weight_original_ne_zero

lemma norm_weightBase_originalVertical_le_gaussian {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ ≤
        C * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2) := by
  obtain ⟨C, hC, hP⟩ := gammaWeightPolynomial_original_norm_le_quartic t
  let G : ℝ := gammaVerticalConstant * Real.exp (Real.pi * t / 2)
  have hG : 0 ≤ G := mul_nonneg gammaVerticalConstant_nonneg (Real.exp_pos _).le
  let E : ℝ := Real.exp (256 * (2 : ℝ) ^ 2 / t + Real.pi ^ 2 * t / 2048)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨C * G ^ 2 * E, by positivity, ?_⟩
  intro y
  have hr : ‖Gammaℝ (critical t + ((2 : ℂ) + I * y)) / Gammaℝ (critical t)‖ ≤ G := by
    simpa only [add_assoc] using norm_GammaReal_original_vertical_ratio_le_of_nonneg t y ht.le
  have hr2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hpg : ‖gammaWeightPolynomial t ((2 : ℂ) + I * y)‖ *
      ‖Gammaℝ (critical t + ((2 : ℂ) + I * y)) / Gammaℝ (critical t)‖ ^ 2 ≤
      C * (1 + y ^ 4) * G ^ 2 :=
    mul_le_mul (hP y) hr2 (sq_nonneg _) (by positivity)
  have hnorm : ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ ≤
      C * (1 + y ^ 4) * G ^ 2 * (E * Real.exp (-(128 / t) * y ^ 2)) := by
    rw [gammaWeightSmoothedKernel_eq, norm_mul, norm_mul, norm_pow]
    exact mul_le_mul hpg (norm_gaussianKernel_le_quadratic ht 2 y) (norm_nonneg _) (by positivity)
  have hdiv : ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ ≤
      ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (le_trans (by norm_num) (weight_original_norm_ge_two y))
  exact hdiv.trans (hnorm.trans_eq (by ring))

lemma integrable_weightBase_originalVertical {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : ℝ => gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) /
      ((2 : ℂ) + I * y)) := by
  obtain ⟨C, hC, hbound⟩ := norm_weightBase_originalVertical_le_gaussian ht
  have hb : 0 < 128 / t := div_pos (by norm_num) ht
  have hI := ((integrable_nat_pow_mul_gaussian hb 0).add
    (integrable_nat_pow_mul_gaussian hb 4)).const_mul C
  have hI' : Integrable (fun y : ℝ => C * (1 + y ^ 4) * Real.exp (-(128 / t) * y ^ 2)) := by
    convert hI using 1
    ext y
    simp only [Pi.add_apply, pow_zero, one_mul]
    ring
  exact hI'.mono' (continuous_weightBase_originalVertical t).aestronglyMeasurable
    (ae_of_all _ hbound)

lemma continuous_weightIntegrand_originalVertical (t : ℝ) {n : ℕ} (hn : 0 < n) :
    Continuous (fun y : ℝ => weightIntegrand t n ((2 : ℂ) + I * y)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hc : Continuous (fun y : ℝ => (n : ℂ) ^ (-((2 : ℂ) + I * y))) :=
    (show Continuous (fun y : ℝ => -((2 : ℂ) + I * y)) by fun_prop).const_cpow (Or.inl hn0)
  have h := (continuous_weightBase_originalVertical t).mul hc
  convert h using 1
  ext y
  dsimp [weightIntegrand]
  ring

lemma norm_weightIntegrand_originalVertical (t : ℝ) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    ‖weightIntegrand t n ((2 : ℂ) + I * y)‖ =
      (n : ℝ) ^ (-(2 : ℝ)) *
        ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ := by
  rw [weightIntegrand, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-((2 : ℂ) + I * y)).re = -2 := by simp
  rw [hre, norm_div]
  ring

lemma integrable_weightIntegrand_originalVertical {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun y : ℝ => weightIntegrand t n ((2 : ℂ) + I * y)) := by
  have h := (integrable_weightBase_originalVertical ht).norm.const_mul ((n : ℝ) ^ (-(2 : ℝ)))
  exact h.mono' (continuous_weightIntegrand_originalVertical t hn).aestronglyMeasurable
    (ae_of_all _ (fun y => le_of_eq (norm_weightIntegrand_originalVertical t hn y)))

lemma hasSum_integral_of_separable_bound {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    {a : ℕ → ℝ} {B : ℝ → ℝ} (ha : Summable a) (hB : Integrable B)
    (hF : ∀ n, AEStronglyMeasurable (F n))
    (hbound : ∀ n y, ‖F n y‖ ≤ a n * B y)
    (hsum : ∀ y, HasSum (fun n => F n y) (f y)) :
    HasSum (fun n => ∫ y : ℝ, F n y) (∫ y : ℝ, f y) := by
  apply MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n y => a n * B y) hF
  · exact fun n => ae_of_all _ (hbound n)
  · exact ae_of_all _ (fun y => ha.mul_right (B y))
  · simpa only [tsum_mul_right] using hB.const_mul (∑' n, a n)
  · exact ae_of_all _ hsum

noncomputable def weightSeriesIntegrand (t : ℝ) (n : ℕ) (y : ℝ) : ℂ :=
  (gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)) *
    ((divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^
      (-(critical t + ((2 : ℂ) + I * y))))

lemma continuous_weightSeriesIntegrand (t : ℝ) (n : ℕ) :
    Continuous (weightSeriesIntegrand t n) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc : Continuous (fun y : ℝ => ((n + 1 : ℕ) : ℂ) ^
      (-(critical t + ((2 : ℂ) + I * y)))) :=
    (show Continuous (fun y : ℝ => -(critical t + ((2 : ℂ) + I * y))) by
      fun_prop).const_cpow (Or.inl hn)
  exact (continuous_weightBase_originalVertical t).mul (continuous_const.mul hc)

lemma norm_weightSeriesIntegrand (t : ℝ) (n : ℕ) (y : ℝ) :
    ‖weightSeriesIntegrand t n y‖ =
      ((divisorCoeff (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) *
        ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) / ((2 : ℂ) + I * y)‖ := by
  rw [weightSeriesIntegrand, norm_mul, norm_divisor_series_term, weight_original_re]
  ring

lemma hasSum_weightSeriesIntegrand (t y : ℝ) :
    HasSum (fun n : ℕ => weightSeriesIntegrand t n y)
      (mellinIntegrand t ((2 : ℂ) + I * y)) := by
  have hre : 0 < (critical t + ((2 : ℂ) + I * y)).re := by
    rw [weight_original_re]; norm_num
  rw [mellinIntegrand_eq_weight_base hre (weight_original_ne_one t y)]
  exact (hasSum_divisor_series_succ (s := critical t + ((2 : ℂ) + I * y))
    (by rw [weight_original_re]; norm_num)).mul_left _

lemma weightSeriesIntegrand_eq_const_mul (t : ℝ) (n : ℕ) (y : ℝ) :
    weightSeriesIntegrand t n y =
      ((divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t)) *
        weightIntegrand t (n + 1) ((2 : ℂ) + I * y) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [weightSeriesIntegrand, weightIntegrand, neg_add, Complex.cpow_add _ _ hn]
  ring

lemma summable_weight_series_majorant :
    Summable (fun n : ℕ => (divisorCoeff (n + 1) : ℝ) *
      ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))) := by
  exact (summable_divisor_rpow (by norm_num : (1 : ℝ) < 5 / 2)).comp_injective
    (fun a b h => Nat.add_right_cancel h)

lemma hasSum_integral_weightSeriesIntegrand {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => ∫ y : ℝ, weightSeriesIntegrand t n y)
      (∫ y : ℝ, mellinIntegrand t ((2 : ℂ) + I * y)) := by
  apply hasSum_integral_of_separable_bound summable_weight_series_majorant
    (integrable_weightBase_originalVertical ht).norm
    (fun n => (continuous_weightSeriesIntegrand t n).aestronglyMeasurable)
  · exact fun n y => le_of_eq (norm_weightSeriesIntegrand t n y)
  · exact hasSum_weightSeriesIntegrand t

lemma hasSum_smoothing_weights {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ =>
      (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        smoothingWeight t (n + 1)) (verticalIntegral t 2) := by
  have h := (hasSum_integral_weightSeriesIntegrand ht).mul_left
    (((1 / (2 * Real.pi) : ℝ) : ℂ))
  apply h.congr_fun
  intro n
  simp_rw [weightSeriesIntegrand_eq_const_mul]
  rw [integral_const_mul, smoothingWeight]
  ring

lemma verticalIntegral_eq_tsum_weights {t : ℝ} (ht : 0 < t) :
    verticalIntegral t 2 =
      ∑' n : ℕ,
        (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
          smoothingWeight t (n + 1) :=
  (hasSum_smoothing_weights ht).tsum_eq.symm

lemma summable_smoothing_weights {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        smoothingWeight t (n + 1)) :=
  (hasSum_smoothing_weights ht).summable

lemma summable_norm_smoothing_weights {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      ‖(divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        smoothingWeight t (n + 1)‖) :=
  (summable_smoothing_weights ht).norm

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma norm_shift_div_le_one_add {z : ℂ} (hz : 1 ≤ ‖z‖) (w : ℂ) :
    ‖(z + w) / z‖ ≤ 1 + ‖w‖ := by
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  rw [norm_div]
  calc
    _ ≤ (‖z‖ + ‖w‖) / ‖z‖ :=
      div_le_div_of_nonneg_right (norm_add_le z w) hz0.le
    _ = 1 + ‖w‖ / ‖z‖ := by rw [add_div, div_self hz0.ne']
    _ ≤ _ := add_le_add le_rfl (div_le_self (norm_nonneg w) hz)

lemma gammaWeightPolynomial_norm_le_global {t : ℝ} (ht : 1 ≤ t) (w : ℂ) :
    ‖gammaWeightPolynomial t w‖ ≤ (1 + ‖w‖) ^ 4 := by
  have htn : t ≤ ‖critical t‖ := by
    simpa only [critical_im] using Complex.im_le_norm (critical t)
  have hs : 1 ≤ ‖critical t‖ := ht.trans htn
  have hm : 1 ≤ ‖critical t - 1‖ := by rw [norm_critical_sub_one]; exact hs
  have hA := norm_shift_div_le_one_add hs w
  have hB := norm_shift_div_le_one_add hm w
  have he : critical t - 1 + w = critical t + w - 1 := by ring
  rw [he] at hB
  have hp := mul_le_mul hA hB (norm_nonneg _)
    (add_nonneg zero_le_one (norm_nonneg w))
  calc
    _ = (‖(critical t + w) / critical t‖ *
        ‖(critical t + w - 1) / (critical t - 1)‖) ^ 2 := by
      rw [gammaWeightPolynomial, ← div_mul_div_comm, norm_pow, norm_mul]
    _ ≤ ((1 + ‖w‖) * (1 + ‖w‖)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp 2
    _ = _ := by ring

lemma quartic_three_add_le {u : ℝ} (hu : 0 ≤ u) :
    (3 + u) ^ 4 ≤ 648 * (1 + u ^ 4) := by
  have hfirst : (3 + u) ^ 2 ≤ 2 * (9 + u ^ 2) := by
    nlinarith only [sq_nonneg (3 - u)]
  have hsecond : (9 + u ^ 2) ^ 2 ≤ 2 * (81 + u ^ 4) := by
    nlinarith only [sq_nonneg (9 - u ^ 2)]
  calc
    _ = ((3 + u) ^ 2) ^ 2 := by ring
    _ ≤ (2 * (9 + u ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ = 4 * (9 + u ^ 2) ^ 2 := by ring
    _ ≤ 4 * (2 * (81 + u ^ 4)) :=
      mul_le_mul_of_nonneg_left hsecond (by norm_num)
    _ ≤ _ := by nlinarith only [pow_nonneg hu 4]

lemma gammaWeightPolynomial_original_norm_le_uniform {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    ‖gammaWeightPolynomial t ((2 : ℂ) + I * y)‖ ≤ 648 * (1 + y ^ 4) := by
  have hw : ‖(2 : ℂ) + I * y‖ ≤ 2 + |y| := by
    simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_ofNat] using norm_add_le (2 : ℂ) (I * (y : ℂ))
  have hadd : 1 + ‖(2 : ℂ) + I * y‖ ≤ 3 + |y| := by linarith only [hw]
  calc
    _ ≤ (1 + ‖(2 : ℂ) + I * y‖) ^ 4 := gammaWeightPolynomial_norm_le_global ht _
    _ ≤ (3 + |y|) ^ 4 :=
      pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) hadd 4
    _ ≤ 648 * (1 + |y| ^ 4) := quartic_three_add_le (abs_nonneg y)
    _ = _ := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]

lemma gammaReal_original_ratio_sq_le {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ‖Gammaℝ (critical t + ((2 : ℂ) + I * y)) / Gammaℝ (critical t)‖ ^ 2 ≤
      gammaVerticalConstant ^ 2 * Real.exp (π * t) := by
  have h := norm_GammaReal_original_vertical_ratio_le_of_nonneg t y ht
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  have he : (Real.exp (π * t / 2)) ^ 2 = Real.exp (π * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simpa only [add_assoc, mul_pow, he] using hs

lemma gammaWeightSmoothedKernel_original_norm_le_uniform {t : ℝ} (ht : 1 ≤ t) (y : ℝ) :
    ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ ≤
      (648 * gammaVerticalConstant ^ 2) * (1 + y ^ 4) *
        (Real.exp (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖) := by
  have hp := gammaWeightPolynomial_original_norm_le_uniform ht y
  have hg := gammaReal_original_ratio_sq_le (le_trans (by norm_num) ht) y
  rw [gammaWeightSmoothedKernel_eq, norm_mul, norm_mul, norm_pow]
  calc
    _ ≤ (648 * (1 + y ^ 4) * (gammaVerticalConstant ^ 2 * Real.exp (π * t))) *
        ‖gaussianKernel t ((2 : ℂ) + I * y)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul hp hg (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma gammaWeightSmoothedKernel_original_tail_le {t y : ℝ} (ht : 1 ≤ t)
    (hy : t / 4 ≤ |y|) :
    ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ ≤
      (648 * gammaVerticalConstant ^ 2 * Real.exp 1024) * Real.exp (-t) *
        ((1 + y ^ 4) * Real.exp (-42 * |y|)) := by
  calc
    _ ≤ (648 * gammaVerticalConstant ^ 2) * (1 + y ^ 4) *
        (Real.exp (π * t) * ‖gaussianKernel t ((2 : ℂ) + I * y)‖) :=
      gammaWeightSmoothedKernel_original_norm_le_uniform ht y
    _ ≤ (648 * gammaVerticalConstant ^ 2) * (1 + y ^ 4) *
        (Real.exp 1024 * Real.exp (-t) * Real.exp (-42 * |y|)) := by
      exact mul_le_mul_of_nonneg_left (gaussian_kernel_original_tail_le ht hy) (by positivity)
    _ = _ := by ring

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma norm_integral_sub_interval_le {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hf : Integrable f) (hg : Integrable g) (hg0 : ∀ y, 0 ≤ g y)
    {T : ℝ} (hT : 0 ≤ T) (hbound : ∀ y, T ≤ |y| → ‖f y‖ ≤ g y) :
    ‖(∫ y : ℝ, f y) - ∫ y : ℝ in -T..T, f y‖ ≤ ∫ y : ℝ, g y := by
  have hTT : -T ≤ T := by linarith only [hT]
  rw [intervalIntegral.integral_of_le hTT, ← setIntegral_compl measurableSet_Ioc hf]
  calc
    _ ≤ ∫ y : ℝ in (Ioc (-T) T)ᶜ, ‖f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ in (Ioc (-T) T)ᶜ, g y := by
      apply setIntegral_mono_on hf.norm.integrableOn hg.integrableOn measurableSet_Ioc.compl
      intro y hy
      apply hbound y
      by_contra h
      have hy' := abs_lt.mp (lt_of_not_ge h)
      exact hy ⟨hy'.1, hy'.2.le⟩
    _ ≤ _ := setIntegral_le_integral hg (Filter.Eventually.of_forall hg0)

noncomputable def truncatedSmoothingWeight (t : ℝ) (n : ℕ) (T : ℝ) : ℂ :=
  ((1 / (2 * π) : ℝ) : ℂ) *
    ∫ y : ℝ in -T..T, weightIntegrand t n ((2 : ℂ) + I * y)

noncomputable def originalWeightTailConstant : ℝ :=
  (1 / (2 * π)) * (648 * gammaVerticalConstant ^ 2 * Real.exp 1024) *
    ∫ y : ℝ, (1 + |y| ^ 4) * Real.exp (-42 * |y|)

lemma originalWeightTailConstant_nonneg : 0 ≤ originalWeightTailConstant := by
  unfold originalWeightTailConstant
  apply mul_nonneg
  · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg (by norm_num) Real.pi_pos.le))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le)
  · apply integral_nonneg
    intro y
    exact mul_nonneg (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) 4)) (Real.exp_pos _).le

lemma weightIntegrand_original_tail_bound {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy : t / 4 ≤ |y|) :
    ‖weightIntegrand t n ((2 : ℂ) + I * y)‖ ≤
      ((n : ℝ) ^ (-(2 : ℝ)) *
        (648 * gammaVerticalConstant ^ 2 * Real.exp 1024) * Real.exp (-t)) *
          ((1 + |y| ^ 4) * Real.exp (-42 * |y|)) := by
  have hn0 : 0 ≤ (n : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hdiv : ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y) /
      ((2 : ℂ) + I * y)‖ ≤ ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ := by
    rw [norm_div]
    apply div_le_self (norm_nonneg _)
    exact le_trans (by norm_num) (weight_original_norm_ge_two y)
  rw [norm_weightIntegrand_originalVertical t hn y]
  calc
    _ ≤ (n : ℝ) ^ (-(2 : ℝ)) * ‖gammaWeightSmoothedKernel t ((2 : ℂ) + I * y)‖ :=
      mul_le_mul_of_nonneg_left hdiv hn0
    _ ≤ (n : ℝ) ^ (-(2 : ℝ)) *
        ((648 * gammaVerticalConstant ^ 2 * Real.exp 1024) * Real.exp (-t) *
          ((1 + y ^ 4) * Real.exp (-42 * |y|))) :=
      mul_le_mul_of_nonneg_left (gammaWeightSmoothedKernel_original_tail_le ht hy) hn0
    _ = _ := by
      have hfour : |y| ^ 4 = y ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
      rw [hfour]
      ring

lemma smoothingWeight_sub_truncated_le {t : ℝ} (ht : 1 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)‖ ≤
      originalWeightTailConstant * Real.exp (-t) * (n : ℝ) ^ (-(2 : ℝ)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  let B : ℝ := (n : ℝ) ^ (-(2 : ℝ)) *
    (648 * gammaVerticalConstant ^ 2 * Real.exp 1024) * Real.exp (-t)
  have hB : 0 ≤ B := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_pos _).le))
        (Real.exp_pos _).le
  have hg := (integrable_polynomial_exp_neg_abs (by norm_num : (0 : ℝ) < 42) 4).const_mul B
  have hg0 (y : ℝ) : 0 ≤ B * ((1 + |y| ^ 4) * Real.exp (-42 * |y|)) :=
    mul_nonneg hB (mul_nonneg
      (add_nonneg zero_le_one (pow_nonneg (abs_nonneg y) 4)) (Real.exp_pos _).le)
  have h := norm_integral_sub_interval_le (integrable_weightIntegrand_originalVertical ht0 hn)
    hg hg0 (div_nonneg ht0.le (by norm_num))
    (fun y hy => weightIntegrand_original_tail_bound ht hn hy)
  rw [smoothingWeight, truncatedSmoothingWeight, ← mul_sub, norm_mul]
  have hpi : 0 ≤ (1 : ℝ) / (2 * π) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) Real.pi_pos.le)
  rw [Complex.norm_of_nonneg hpi]
  calc
    _ ≤ (1 / (2 * π)) *
        (∫ y : ℝ, B * ((1 + |y| ^ 4) * Real.exp (-42 * |y|))) :=
      mul_le_mul_of_nonneg_left h hpi
    _ = _ := by
      rw [integral_const_mul]
      unfold originalWeightTailConstant B
      ring

end P90

namespace P90

open Finset Filter Real Topology

lemma card_divisors_le_two_sqrt (n : ℕ) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n := by
  have hsmall : (n.divisors.filter (· ≤ Nat.sqrt n)).card ≤ Nat.sqrt n := by
    calc
      _ ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
        apply Finset.card_le_card
        intro d hd
        obtain ⟨hd, hdle⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdle⟩
      _ = Nat.sqrt n := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
  have hnat := (card_divisors_le_twice_small n n le_rfl).trans
    (Nat.mul_le_mul_left 2 hsmall)
  have hcast : (n.divisors.card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by exact_mod_cast hnat
  apply hcast.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.le_sqrt_of_sq_le
  exact_mod_cast Nat.sqrt_le' n

lemma card_divisors_div_sqrt_le_two (n : ℕ) :
    (n.divisors.card : ℝ) / Real.sqrt n ≤ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))).mpr
      (card_divisors_le_two_sqrt n)

lemma sum_card_divisors_subset_Ioc_le_log (s : Finset ℕ) (N Y : ℕ)
    (hNY : N ≤ Y) (hs : s ⊆ Finset.Ioc N Y) :
    (∑ n ∈ s, (n.divisors.card : ℝ)) ≤
      2 * (Y - N : ℕ) * (1 + Real.log (Nat.sqrt Y)) + 2 * (Nat.sqrt Y : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Finset.Ioc N Y, (n.divisors.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => Nat.cast_nonneg _)
    _ ≤ _ := by
      simpa only [Nat.add_sub_of_le hNY] using sum_card_divisors_Ioc_le_log N (Y - N)

lemma sum_card_divisors_div_sqrt_le_unweighted (s : Finset ℕ) {q : ℝ}
    (hq : 0 < q) (hs : ∀ n ∈ s, q / 2 ≤ (n : ℝ)) :
    (∑ n ∈ s, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      (2 / Real.sqrt q) * ∑ n ∈ s, (n.divisors.card : ℝ) := by
  have hR : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (half_pos hq) (hs n hn)
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hq4 : q ≤ 4 * (n : ℝ) := by
    have hq2 : q ≤ 2 * (n : ℝ) := by linarith only [hs n hn]
    exact hq2.trans (mul_le_mul_of_nonneg_right (by norm_num) hnpos.le)
  have hroot : Real.sqrt q ≤ 2 * Real.sqrt (n : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (by norm_num) hsn.le, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hnpos.le, show (2 : ℝ) ^ 2 = 4 by norm_num] using hq4
  apply (div_le_iff₀ hsn).mpr
  have hratio : 1 ≤ (2 / Real.sqrt q) * Real.sqrt (n : ℝ) := by
    have hratio' : 1 ≤ (2 * Real.sqrt (n : ℝ)) / Real.sqrt q :=
      (le_div_iff₀ hR).mpr (by simpa only [one_mul] using hroot)
    simpa only [div_mul_eq_mul_div] using hratio'
  calc
    (n.divisors.card : ℝ) = (n.divisors.card : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n.divisors.card : ℝ) * ((2 / Real.sqrt q) * Real.sqrt (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = _ := by ring

lemma sum_card_divisors_div_sqrt_window (s : Finset ℕ) {q : ℝ} (hq : 1 ≤ q)
    (k : ℕ) (hslo : ∀ n ∈ s, q / 2 ≤ (n : ℝ))
    (hswin : ∀ n ∈ s, |(n : ℝ) - q| < ((k : ℝ) + 1) * Real.sqrt q) :
    (∑ n ∈ s, (n.divisors.card : ℝ) / Real.sqrt n) ≤
      32 * ((k : ℝ) + 2) ^ 2 * (1 + Real.log q) := by
  let R := Real.sqrt q
  let r := ((k : ℝ) + 1) * R
  let N := ⌊q - r⌋₊
  let Y := ⌊q + r⌋₊
  let B := (k : ℝ) + 2
  let L := 1 + Real.log q
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hRpos : 0 < R := Real.sqrt_pos.mpr hqpos
  have hRone : 1 ≤ R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq
  have hRle : R ≤ q := Real.sqrt_le_self_iff.mpr (Or.inr hq)
  have hRsq : R ^ 2 = q := Real.sq_sqrt hqpos.le
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hB : 2 ≤ B := by dsimp [B]; linarith only [hk]
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hr : 0 ≤ r := mul_nonneg (by linarith only [hk]) hRpos.le
  have hNle : N ≤ Y := Nat.floor_mono (by linarith only [hr])
  have hY : (Y : ℝ) ≤ q + r := Nat.floor_le (add_nonneg hqpos.le hr)
  have hN : q - r - 1 < (N : ℝ) := Nat.sub_one_lt_floor (q - r)
  have hYone : 1 ≤ Y := Nat.le_floor (by simpa only [Nat.cast_one] using
    (hq.trans (le_add_of_nonneg_right hr)))
  have hs : s ⊆ Finset.Ioc N Y := by
    intro n hn
    have hnpos : n ≠ 0 := by
      have hp := lt_of_lt_of_le (half_pos hqpos) (hslo n hn)
      exact Nat.ne_of_gt (Nat.cast_pos.mp hp)
    obtain ⟨hl, hu⟩ := abs_lt.mp (hswin n hn)
    refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt' hnpos).mpr ?_, Nat.le_floor ?_⟩
    · dsimp [N, r]
      linarith only [hl]
    · dsimp [Y, r]
      linarith only [hu]
  have hH : ((Y - N : ℕ) : ℝ) ≤ 3 * B * R := by
    rw [Nat.cast_sub hNle]
    have hraw : (Y : ℝ) - N < 2 * r + 1 := by linarith only [hY, hN]
    have hrB : 2 * r + 1 ≤ 3 * B * R := by
      have hBR : 0 ≤ ((k : ℝ) + 4) * R := mul_nonneg (by linarith only [hk]) hRpos.le
      dsimp [r, B]
      nlinarith only [hRone, hBR]
    exact hraw.le.trans hrB
  have hYB : (Y : ℝ) ≤ B * q := by
    have hmul := mul_le_mul_of_nonneg_left hRle (show 0 ≤ (k : ℝ) + 1 by linarith only [hk])
    dsimp [r, B] at *
    linarith only [hY, hmul]
  have hSpos : (0 : ℝ) < Nat.sqrt Y := by
    exact_mod_cast Nat.sqrt_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hYone)
  have hSsq : (Nat.sqrt Y : ℝ) ^ 2 ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le' Y
  have hS : (Nat.sqrt Y : ℝ) ≤ B * R := by
    apply (Real.le_sqrt_of_sq_le hSsq).trans
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg hBpos.le hRpos.le, ?_⟩
    have hBsq : B ≤ B ^ 2 := by nlinarith only [hB]
    calc
      (Y : ℝ) ≤ B * q := hYB
      _ ≤ B ^ 2 * q := mul_le_mul_of_nonneg_right hBsq hqpos.le
      _ = (B * R) ^ 2 := by rw [mul_pow, hRsq]
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hL : 1 ≤ L := by dsimp [L]; linarith only [hlogq]
  have hlog : 1 + Real.log (Nat.sqrt Y) ≤ 2 * B * L := by
    have hSY : (Nat.sqrt Y : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sqrt_le_self Y
    have hlogS := Real.log_le_log hSpos (hSY.trans hYB)
    have hlogB := Real.log_le_sub_one_of_pos hBpos
    rw [Real.log_mul hBpos.ne' hqpos.ne'] at hlogS
    have hBL := mul_nonneg (show 0 ≤ 2 * B - 1 by linarith only [hB]) hlogq
    dsimp [L]
    nlinarith only [hlogS, hlogB, hB, hBL]
  have hnum : (∑ n ∈ s, (n.divisors.card : ℝ)) ≤ 14 * B ^ 2 * R * L := by
    apply (sum_card_divisors_subset_Ioc_le_log s N Y hNle hs).trans
    have hfirst : 2 * ((Y - N : ℕ) : ℝ) * (1 + Real.log (Nat.sqrt Y)) ≤
        12 * B ^ 2 * R * L := by
      calc
        _ ≤ 2 * ((Y - N : ℕ) : ℝ) * (2 * B * L) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
        _ ≤ 2 * (3 * B * R) * (2 * B * L) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH (by norm_num))
          exact mul_nonneg (mul_nonneg (by norm_num) hBpos.le) (le_trans zero_le_one hL)
        _ = _ := by ring
    have hsecond : 2 * (Nat.sqrt Y : ℝ) ≤ 2 * B ^ 2 * R * L := by
      have hBsq : B ≤ B ^ 2 := by nlinarith only [hB]
      calc
        _ ≤ 2 * (B * R) := mul_le_mul_of_nonneg_left hS (by norm_num)
        _ ≤ 2 * B ^ 2 * R := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBsq (by norm_num : (0 : ℝ) ≤ 2)) hRpos.le
        _ ≤ _ := le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg B)) hRpos.le) hL
    linarith only [hfirst, hsecond]
  calc
    _ ≤ (2 / R) * ∑ n ∈ s, (n.divisors.card : ℝ) :=
      sum_card_divisors_div_sqrt_le_unweighted s hqpos hslo
    _ ≤ (2 / R) * (14 * B ^ 2 * R * L) :=
      mul_le_mul_of_nonneg_left hnum (div_nonneg (by norm_num) hRpos.le)
    _ = 28 * B ^ 2 * L := by field_simp [hRpos.ne']; ring
    _ ≤ 32 * B ^ 2 * L :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg B))
        (le_trans zero_le_one hL)

lemma abs_sub_one_le_two_abs_log {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) :
    |x - 1| ≤ 2 * |Real.log x| := by
  rcases le_total x 1 with hx1 | hx1
  · have hlog := Real.log_le_sub_one_of_pos hx
    have hlog0 : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    rw [abs_of_nonpos (sub_nonpos.mpr hx1), abs_of_nonpos hlog0]
    linarith only [hlog, hlog0]
  · have hlog := Real.one_sub_inv_le_log_of_pos hx
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hmul : x - 1 ≤ x * Real.log x := by
      have h := mul_le_mul_of_nonneg_left hlog hx.le
      simpa only [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] using h
    have hbound := mul_le_mul_of_nonneg_right hx2 hlog0
    rw [abs_of_nonneg (sub_nonneg.mpr hx1), abs_of_nonneg hlog0]
    exact hmul.trans hbound

lemma abs_sub_le_two_mul_log_ratio {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hx2 : x ≤ 2 * q) :
    |x - q| ≤ 2 * q * |Real.log (x / q)| := by
  have h := abs_sub_one_le_two_abs_log (div_pos hx hq)
    ((div_le_iff₀ hq).mpr hx2)
  rw [div_sub_one hq.ne', abs_div, abs_of_pos hq] at h
  have hm := (div_le_iff₀ hq).mp h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hm

lemma log_weight_le_additive_weight {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hx2 : x ≤ 2 * q) :
    Real.exp (-Real.sqrt q * |Real.log (x / q)| / 64) ≤
      Real.exp (-(|x - q| / Real.sqrt q) / 128) := by
  have hR := Real.sqrt_pos.mpr hq
  have hRsq := Real.sq_sqrt hq.le
  have hlog := abs_sub_le_two_mul_log_ratio hq hx hx2
  have hdiv : |x - q| / Real.sqrt q ≤ 2 * Real.sqrt q * |Real.log (x / q)| := by
    apply (div_le_iff₀ hR).mpr
    calc
      |x - q| ≤ 2 * q * |Real.log (x / q)| := hlog
      _ = (2 * Real.sqrt q * |Real.log (x / q)|) * Real.sqrt q := by
        calc
          _ = 2 * (Real.sqrt q) ^ 2 * |Real.log (x / q)| := by rw [hRsq]
          _ = _ := by ring
  apply Real.exp_le_exp.mpr
  linarith only [hdiv]

lemma summable_log_weight_shell_majorant :
    Summable (fun k : ℕ => 32 * ((k : ℝ) + 2) ^ 2 * Real.exp (-(k : ℝ) / 128)) := by
  have h0 := (Real.summable_pow_mul_exp_neg_nat_mul 0 (r := 1 / 128) (by norm_num)).mul_left 128
  have h1 := (Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1 / 128) (by norm_num)).mul_left 128
  have h2 := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1 / 128) (by norm_num)).mul_left 32
  apply ((h2.add h1).add h0).congr
  intro k
  have he : -(1 / 128 : ℝ) * (k : ℝ) = -(k : ℝ) / 128 := by ring
  simp only [he, pow_zero, pow_one]
  ring

lemma sum_log_weight_central_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℝ), 1 ≤ q → ∀ (s : Finset ℕ),
      (∀ n ∈ s, q / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * q) →
      (∑ n ∈ s, (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) ≤
      C * (1 + Real.log q) := by
  let b : ℕ → ℝ := fun k => 32 * ((k : ℝ) + 2) ^ 2 * Real.exp (-(k : ℝ) / 128)
  have hb : Summable b := summable_log_weight_shell_majorant
  have hb0 : ∀ k, 0 ≤ b k := by
    intro k
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Real.exp_nonneg _)
  refine ⟨∑' k, b k, tsum_nonneg hb0, ?_⟩
  intro q hq s hs
  let g : ℕ → ℕ := fun n => ⌊|(n : ℝ) - q| / Real.sqrt q⌋₊
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hR : 0 < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hL : 0 ≤ 1 + Real.log q := add_nonneg zero_le_one (Real.log_nonneg hq)
  have hfiber : ∀ k : ℕ,
      (∑ n ∈ s with g n = k, (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) ≤
      b k * (1 + Real.log q) := by
    intro k
    have hmass := sum_card_divisors_div_sqrt_window (s.filter (fun n => g n = k)) hq k
      (fun n hn => (hs n (Finset.mem_filter.mp hn).1).1) (by
        intro n hn
        have hg : g n = k := (Finset.mem_filter.mp hn).2
        have hfloor := Nat.lt_floor_add_one (|(n : ℝ) - q| / Real.sqrt q)
        change |(n : ℝ) - q| / Real.sqrt q < (g n : ℝ) + 1 at hfloor
        rw [hg] at hfloor
        exact (div_lt_iff₀ hR).mp hfloor)
    have hw : ∀ n ∈ s.filter (fun n => g n = k),
        Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64) ≤
          Real.exp (-(k : ℝ) / 128) := by
      intro n hn
      obtain ⟨hnmem, hg⟩ := Finset.mem_filter.mp hn
      have hnpos := lt_of_lt_of_le (half_pos hqpos) (hs n hnmem).1
      apply (log_weight_le_additive_weight hqpos hnpos (hs n hnmem).2).trans
      have hfloor := Nat.floor_le (div_nonneg (abs_nonneg ((n : ℝ) - q)) hR.le)
      change (g n : ℝ) ≤ |(n : ℝ) - q| / Real.sqrt q at hfloor
      rw [hg] at hfloor
      apply Real.exp_le_exp.mpr
      linarith only [hfloor]
    calc
      _ ≤ ∑ n ∈ s with g n = k,
          (n.divisors.card : ℝ) / Real.sqrt n * Real.exp (-(k : ℝ) / 128) := by
        apply Finset.sum_le_sum
        intro n hn
        exact mul_le_mul_of_nonneg_left (hw n hn)
          (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      _ = (∑ n ∈ s with g n = k, (n.divisors.card : ℝ) / Real.sqrt n) *
          Real.exp (-(k : ℝ) / 128) := (Finset.sum_mul _ _ _).symm
      _ ≤ (32 * ((k : ℝ) + 2) ^ 2 * (1 + Real.log q)) *
          Real.exp (-(k : ℝ) / 128) :=
        mul_le_mul_of_nonneg_right hmass (Real.exp_nonneg _)
      _ = _ := by dsimp [b]; ring
  calc
    _ = ∑ k ∈ s.image g, ∑ n ∈ s with g n = k,
        (n.divisors.card : ℝ) / Real.sqrt n *
          Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64) :=
      (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem g hn) _).symm
    _ ≤ ∑ k ∈ s.image g, b k * (1 + Real.log q) :=
      Finset.sum_le_sum (fun k _ => hfiber k)
    _ = (∑ k ∈ s.image g, b k) * (1 + Real.log q) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' k, b k) * (1 + Real.log q) :=
      mul_le_mul_of_nonneg_right (Summable.sum_le_tsum (s.image g) (fun k _ => hb0 k) hb) hL

end P90

namespace P90

open Finset Filter Real Topology

lemma log_ratio_far {q x : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hfar : x ≤ q / 2 ∨ 2 * q ≤ x) :
    Real.log 2 ≤ |Real.log (x / q)| := by
  rcases hfar with hlo | hhi
  · have hratio : 2 ≤ q / x := (le_div_iff₀ hx).mpr (by linarith only [hlo])
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hratio
    have heq : Real.log (q / x) = -Real.log (x / q) := by
      rw [Real.log_div hq.ne' hx.ne', Real.log_div hx.ne' hq.ne']
      ring
    rw [heq] at hlog
    exact hlog.trans (neg_le_abs _)
  · have hratio : 2 ≤ x / q := (le_div_iff₀ hq).mpr hhi
    exact (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hratio).trans (le_abs_self _)

lemma log_weight_far_le_inverse_square {q x u : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hu : 4 ≤ u) (hfar : x ≤ q / 2 ∨ 2 * q ≤ x) :
    Real.exp (-u * |Real.log (x / q)|) ≤
      Real.exp (-(u / 2) * Real.log 2) * (q / x) ^ 2 := by
  have hu0 : 0 ≤ u / 2 := by linarith only [hu]
  have hdist := log_ratio_far hq hx hfar
  have hfirst := mul_le_mul_of_nonneg_left hdist hu0
  have hsecond : 2 * Real.log (x / q) ≤ (u / 2) * |Real.log (x / q)| := by
    calc
      _ ≤ 2 * |Real.log (x / q)| := mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hu]) (abs_nonneg _)
  have hexp : -u * |Real.log (x / q)| ≤
      -(u / 2) * Real.log 2 + (-2 * Real.log (x / q)) := by
    linarith only [hfirst, hsecond]
  have hinv : Real.exp (-2 * Real.log (x / q)) = (q / x) ^ 2 := by
    have hlog : -2 * Real.log (x / q) = 2 * Real.log (q / x) := by
      rw [Real.log_div hx.ne' hq.ne', Real.log_div hq.ne' hx.ne']
      ring
    rw [hlog]
    calc
      Real.exp (2 * Real.log (q / x)) = Real.exp (Real.log (q / x) + Real.log (q / x)) := by
        congr 1
        ring
      _ = Real.exp (Real.log (q / x)) * Real.exp (Real.log (q / x)) := Real.exp_add _ _
      _ = (q / x) ^ 2 := by rw [Real.exp_log (div_pos hq hx)]; ring
  calc
    _ ≤ Real.exp (-(u / 2) * Real.log 2 + (-2 * Real.log (x / q))) := Real.exp_le_exp.mpr hexp
    _ = _ := by rw [Real.exp_add, hinv]

lemma divisor_log_weight_far_le {q : ℝ} (hq : 0 < q) (hR : 256 ≤ Real.sqrt q)
    (n : ℕ) (hfar : (n : ℝ) ≤ q / 2 ∨ 2 * q ≤ (n : ℝ)) :
    (n.divisors.card : ℝ) / Real.sqrt n *
      Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64) ≤
    (2 * q ^ 2 * Real.exp (-Real.sqrt q * Real.log 2 / 128)) * (1 / (n : ℝ) ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul,
      zero_pow (by decide : 2 ≠ 0), div_zero, mul_zero, le_refl]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hu : (4 : ℝ) ≤ Real.sqrt q / 64 := by linarith only [hR]
  have hweight := log_weight_far_le_inverse_square hq hnpos hu hfar
  have hexp : -(Real.sqrt q / 64) * |Real.log ((n : ℝ) / q)| =
      -Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64 := by ring
  rw [hexp] at hweight
  calc
    _ ≤ 2 * Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64) :=
      mul_le_mul_of_nonneg_right (card_divisors_div_sqrt_le_two n) (Real.exp_nonneg _)
    _ ≤ 2 * (Real.exp (-(Real.sqrt q / 64 / 2) * Real.log 2) * (q / (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hweight (by norm_num)
    _ = _ := by
      have he : -(Real.sqrt q / 64 / 2) * Real.log 2 =
          -Real.sqrt q * Real.log 2 / 128 := by ring
      rw [he]
      field_simp [hnpos.ne']

lemma tendsto_log_weight_tail_factor :
    Tendsto (fun q : ℝ => 2 * q ^ 2 * Real.exp (-Real.sqrt q * Real.log 2 / 128))
      atTop (𝓝 0) := by
  have hb : 0 < Real.log 2 / 128 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 (Real.log 2 / 128) hb).comp
    Real.tendsto_sqrt_atTop
  have hnat : Tendsto (fun q : ℝ => (Real.sqrt q) ^ 4 *
      Real.exp (-(Real.log 2 / 128) * Real.sqrt q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_ofNat] using h
  have htwo := hnat.const_mul 2
  simp only [mul_zero] at htwo
  apply htwo.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with q hq
  have hs : (Real.sqrt q) ^ 4 = q ^ 2 := by
    calc
      (Real.sqrt q) ^ 4 = ((Real.sqrt q) ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [Real.sq_sqrt hq]
  have he : -(Real.log 2 / 128) * Real.sqrt q =
      -Real.sqrt q * Real.log 2 / 128 := by ring
  rw [hs, he]
  ring

lemma sum_divisor_log_weight_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in atTop, ∀ s : Finset ℕ,
      (∑ n ∈ s, (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) ≤
      C * (1 + Real.log q) := by
  classical
  obtain ⟨C, hC0, hC⟩ := sum_log_weight_central_le
  let D := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hseries : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hD0 : 0 ≤ D := tsum_nonneg (fun n => div_nonneg zero_le_one (sq_nonneg _))
  have hfactor := (tendsto_log_weight_tail_factor.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hR := Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (256 : ℝ))
  refine ⟨C + D, add_nonneg hC0 hD0, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), hfactor, hR] with q hq hfac hroot
  intro s
  let p : ℕ → Prop := fun n => q / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * q
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hL : 1 ≤ 1 + Real.log q := le_add_of_nonneg_right (Real.log_nonneg hq)
  have hcentral := hC q hq (s.filter p) (fun n hn => (Finset.mem_filter.mp hn).2)
  have htail : (∑ n ∈ s with ¬p n, (n.divisors.card : ℝ) / Real.sqrt n *
      Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) ≤ D := by
    calc
      _ ≤ ∑ n ∈ s with ¬p n, 1 / (n : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hnot := (Finset.mem_filter.mp hn).2
        have hfar : (n : ℝ) ≤ q / 2 ∨ 2 * q ≤ (n : ℝ) := by
          dsimp [p] at hnot
          rcases not_and_or.mp hnot with hlo | hhi
          · exact Or.inl (le_of_lt (not_le.mp hlo))
          · exact Or.inr (le_of_lt (not_le.mp hhi))
        apply (divisor_log_weight_far_le hqpos hroot n hfar).trans
        have hm := mul_le_mul_of_nonneg_right hfac.le
          (div_nonneg zero_le_one (sq_nonneg (n : ℝ)))
        simpa only [one_mul] using hm
      _ ≤ D := Summable.sum_le_tsum _ (fun n _ => div_nonneg zero_le_one (sq_nonneg _)) hseries
  calc
    _ = (∑ n ∈ s with p n, (n.divisors.card : ℝ) / Real.sqrt n *
          Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) +
        (∑ n ∈ s with ¬p n, (n.divisors.card : ℝ) / Real.sqrt n *
          Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) :=
      (Finset.sum_filter_add_sum_filter_not s p _).symm
    _ ≤ C * (1 + Real.log q) + D := add_le_add hcentral htail
    _ ≤ C * (1 + Real.log q) + D * (1 + Real.log q) :=
      add_le_add le_rfl (le_mul_of_one_le_right hD0 hL)
    _ = _ := by ring

lemma tsum_divisor_log_weight_eventually_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q : ℝ in atTop,
      Summable (fun n : ℕ => (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) ∧
      (∑' n : ℕ, (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) ≤
      C * (1 + Real.log q) := by
  obtain ⟨C, hC, hbound⟩ := sum_divisor_log_weight_eventually_le
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound] with q hq
  have hnonneg : 0 ≤ (fun n : ℕ => (n.divisors.card : ℝ) / Real.sqrt n *
      Real.exp (-Real.sqrt q * |Real.log ((n : ℝ) / q)| / 64)) := by
    intro n
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  exact ⟨summable_of_sum_le hnonneg hq, Real.tsum_le_of_sum_le hnonneg hq⟩

lemma tsum_divisor_log_weight_critical_cutoff_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      Summable (fun n : ℕ => (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) ∧
      (∑' n : ℕ, (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) ≤
      C * (1 + Real.log t) := by
  obtain ⟨C, hC, hgeneric⟩ := sum_divisor_log_weight_eventually_le
  have hqfun : Tendsto (fun t : ℝ => t / (2 * Real.pi)) atTop atTop :=
    Filter.Tendsto.atTop_div_const Real.two_pi_pos tendsto_id
  refine ⟨C, hC, ?_⟩
  filter_upwards [hqfun.eventually hgeneric, eventually_ge_atTop (1 : ℝ)] with t hbound ht
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hqpos : 0 < t / (2 * Real.pi) := div_pos htpos Real.two_pi_pos
  have hden : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hqt : t / (2 * Real.pi) ≤ t := div_le_self htpos.le hden
  have hR := Real.sqrt_le_sqrt hqt
  have hterm : ∀ n : ℕ,
      (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64) ≤
      (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt (t / (2 * Real.pi)) *
          |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64) := by
    intro n
    apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hR
      (abs_nonneg (Real.log ((n : ℝ) / (t / (2 * Real.pi)))))
    linarith only [hm]
  have hfinite : ∀ s : Finset ℕ,
      (∑ n ∈ s, (n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) ≤
      C * (1 + Real.log t) := by
    intro s
    calc
      _ ≤ ∑ n ∈ s, (n.divisors.card : ℝ) / Real.sqrt n *
          Real.exp (-Real.sqrt (t / (2 * Real.pi)) *
            |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64) :=
        Finset.sum_le_sum (fun n _ => hterm n)
      _ ≤ C * (1 + Real.log (t / (2 * Real.pi))) := hbound s
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.log_le_log hqpos hqt)) hC
  have hnonneg : 0 ≤ (fun n : ℕ => (n.divisors.card : ℝ) / Real.sqrt n *
      Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) := by
    intro n
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

end P90

open Complex Real MeasureTheory Set

namespace P90

lemma weight_scale_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    0 < (t / (2 * Real.pi)) / (n : ℝ) := by
  exact div_pos (div_pos ht (mul_pos (by norm_num) Real.pi_pos)) (Nat.cast_pos.mpr hn)

lemma norm_weightIntegrand_central_of_norm_ge {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {x y d : ℝ} (hd : 0 < d)
    (hdw : d ≤ ‖(x : ℂ) + I * y‖)
    (hx : |x| ≤ Real.sqrt t / 64) (hy : |y| ≤ t / 4) :
    ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (6 * Real.exp 2 / d) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ x *
        Real.exp (-(251 / t) * y ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq0 : 0 < t / (2 * Real.pi) := div_pos ht0 (mul_pos (by norm_num) Real.pi_pos)
  have hre : (-((x : ℂ) + I * y)).re = -x := by simp
  have hN : 0 ≤ (n : ℝ) ^ (-x) := (Real.rpow_pos_of_pos hn0 _).le
  rw [weightIntegrand, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hn, hre]
  calc
    _ ≤ (‖gammaWeightSmoothedKernel t ((x : ℂ) + I * y)‖ * (n : ℝ) ^ (-x)) / d :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hN) hd hdw
    _ ≤ ((6 * Real.exp 2 * (t / (2 * Real.pi)) ^ x *
        Real.exp (-(251 / t) * y ^ 2)) * (n : ℝ) ^ (-x)) / d :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (gammaWeightSmoothedKernel_norm_le_central_xy ht hx hy) hN)
        hd.le
    _ = _ := by
      rw [Real.div_rpow hq0.le hn0.le, Real.rpow_neg hn0.le]
      ring

lemma norm_weightIntegrand_central_vertical {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ Real.sqrt t / 64) (hy : |y| ≤ t / 4) :
    ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (6 * Real.exp 2 / |x|) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ x *
        Real.exp (-(251 / t) * y ^ 2) := by
  apply norm_weightIntegrand_central_of_norm_ge ht hn (abs_pos.mpr hx0) _ hx hy
  simpa using Complex.abs_re_le_norm ((x : ℂ) + I * y)

lemma weight_gaussian_integral_le_sqrt {t : ℝ} (ht : 0 < t) :
    (∫ y : ℝ, Real.exp (-(251 / t) * y ^ 2)) ≤ Real.sqrt t := by
  rw [integral_gaussian]
  apply Real.sqrt_le_sqrt
  have hpi : Real.pi ≤ (251 : ℝ) := (le_of_lt Real.pi_lt_four).trans (by norm_num)
  calc
    Real.pi / (251 / t) = Real.pi * t / 251 := div_div_eq_mul_div _ _ _
    _ ≤ 251 * t / 251 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi ht.le) (by norm_num)
    _ = t := by ring

lemma weight_central_vertical_integral_norm_le {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : |c| = Real.sqrt t / 64) :
    ‖∫ y in -(t / 4)..(t / 4), weightIntegrand t n ((c : ℂ) + I * y)‖ ≤
      (384 * Real.exp 2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ c := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hc0 : c ≠ 0 := by
    have h := div_pos hsq (by norm_num : (0 : ℝ) < 64)
    rw [← hc] at h
    exact abs_pos.mp h
  let A : ℝ := (6 * Real.exp 2 / |c|) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ c
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let g : ℝ → ℝ := fun y => A * Real.exp (-(251 / t) * y ^ 2)
  have hgi : Integrable g :=
    (integrable_exp_neg_mul_sq (div_pos (by norm_num : (0 : ℝ) < 251) ht0)).const_mul A
  have hgn : ∀ y, 0 ≤ g y := fun y => mul_nonneg hA (Real.exp_pos _).le
  have hab : -(t / 4) ≤ t / 4 := by linarith
  have hpoint : ∀ y ∈ Ioc (-(t / 4)) (t / 4),
      ‖weightIntegrand t n ((c : ℂ) + I * y)‖ ≤ g y := by
    intro y hy
    exact norm_weightIntegrand_central_vertical ht hn hc0 hc.le
      (abs_le.mpr ⟨hy.1.le, hy.2⟩)
  calc
    _ ≤ ∫ y in -(t / 4)..(t / 4), g y :=
      intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ hpoint) hgi.intervalIntegrable
    _ ≤ ∫ y : ℝ, g y := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_le_integral hgi (ae_of_all _ hgn)
    _ = A * ∫ y : ℝ, Real.exp (-(251 / t) * y ^ 2) := integral_const_mul _ _
    _ ≤ A * Real.sqrt t := mul_le_mul_of_nonneg_left (weight_gaussian_integral_le_sqrt ht0) hA
    _ = _ := by
      dsimp [A]
      rw [hc]
      field_simp [ne_of_gt hsq]
      ring

lemma norm_weightIntegrand_central_horizontal {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : |x| ≤ Real.sqrt t / 64) (hy : |y| = t / 4) :
    ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * Real.exp 2 / t) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ x *
        Real.exp (-(251 * t / 16)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hdw : t / 4 ≤ ‖(x : ℂ) + I * y‖ := by
    rw [← hy]
    simpa using Complex.abs_im_le_norm ((x : ℂ) + I * y)
  have hy2 : y ^ 2 = t ^ 2 / 16 := by
    have h := congrArg (fun z : ℝ => z ^ 2) hy
    simpa only [sq_abs, div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using h
  have he : -(251 / t) * y ^ 2 = -(251 * t / 16) := by
    rw [hy2]
    field_simp [ht0.ne']
  have hc : 6 * Real.exp 2 / (t / 4) = 24 * Real.exp 2 / t := by
    rw [div_div_eq_mul_div]
    ring
  simpa only [he, hc] using norm_weightIntegrand_central_of_norm_ge ht hn
    (div_pos ht0 (by norm_num)) hdw hx hy.le

lemma weight_central_horizontal_integral_norm_le {t : ℝ} (ht : 25 ≤ t)
    {n : ℕ} (hn : 0 < n) {a b y : ℝ} (hy : |y| = t / 4)
    (hwidth : |b - a| ≤ t)
    (hstrip : ∀ x ∈ uIcc a b, |x| ≤ Real.sqrt t / 64)
    (hpower : ∀ x ∈ uIcc a b,
      ((t / (2 * Real.pi)) / (n : ℝ)) ^ x ≤ ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ)) :
    ‖∫ x in a..b, weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * Real.exp 2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hq := weight_scale_pos ht0 hn
  let M : ℝ := (24 * Real.exp 2 / t) *
    ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-(251 * t / 16))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint : ∀ x ∈ uIoc a b, ‖weightIntegrand t n ((x : ℂ) + I * y)‖ ≤ M := by
    intro x hx
    have hx' : x ∈ uIcc a b := uIoc_subset_uIcc hx
    apply (norm_weightIntegrand_central_horizontal ht hn (hstrip x hx') hy).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpower x hx') (by positivity)) (Real.exp_pos _).le
  have he : Real.exp (-(251 * t / 16)) ≤ Real.exp (-t) := by
    apply Real.exp_le_exp.mpr
    linarith only [ht0]
  calc
    _ ≤ M * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
    _ ≤ M * t := mul_le_mul_of_nonneg_left hwidth hM
    _ = (24 * Real.exp 2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) *
        Real.exp (-(251 * t / 16)) := by
      dsimp [M]
      field_simp [ht0.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma weight_shift_ge_two {t : ℝ} (ht : 16384 ≤ t) : 2 ≤ Real.sqrt t / 64 := by
  have h : (128 : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by norm_num; exact ht)
  linarith only [h]

lemma weight_shift_interval_width {t c : ℝ} (ht : 16384 ≤ t)
    (hc : |c| = Real.sqrt t / 64) : |2 - c| ≤ t := by
  have ht1 : 1 ≤ t := le_trans (by norm_num) ht
  have hs : Real.sqrt t ≤ t := Real.sqrt_le_self_iff.mpr (Or.inr ht1)
  have hca := abs_le.mp hc.le
  apply abs_le.mpr
  constructor <;> linarith only [hca.1, hca.2, hs, ht]

lemma weight_horizontal_integral_norm_le_left {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hnq : (n : ℝ) ≤ t / (2 * Real.pi))
    {y : ℝ} (hy : |y| = t / 4) :
    ‖∫ x in -(Real.sqrt t / 64)..2, weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * Real.exp 2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
  have ha := weight_shift_ge_two ht
  have ha0 : 0 ≤ Real.sqrt t / 64 := le_trans (by norm_num) ha
  have hc : -(Real.sqrt t / 64) ≤ (2 : ℝ) := by linarith only [ha0]
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio : 1 ≤ (t / (2 * Real.pi)) / (n : ℝ) := (one_le_div hn0).mpr hnq
  apply weight_central_horizontal_integral_norm_le (le_trans (by norm_num) ht) hn hy
    (weight_shift_interval_width ht (by rw [abs_neg, abs_of_nonneg ha0]))
  · intro x hx
    rw [uIcc_of_le hc] at hx
    exact abs_le.mpr ⟨hx.1, hx.2.trans ha⟩
  · intro x hx
    rw [uIcc_of_le hc] at hx
    exact Real.rpow_le_rpow_of_exponent_le hratio hx.2

lemma weight_horizontal_integral_norm_le_right {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hqn : t / (2 * Real.pi) ≤ (n : ℝ))
    {y : ℝ} (hy : |y| = t / 4) :
    ‖∫ x in (Real.sqrt t / 64)..2, weightIntegrand t n ((x : ℂ) + I * y)‖ ≤
      (24 * Real.exp 2) * ((t / (2 * Real.pi)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
  have ha := weight_shift_ge_two ht
  have ha0 : 0 ≤ Real.sqrt t / 64 := le_trans (by norm_num) ha
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hratio0 := weight_scale_pos (lt_of_lt_of_le (by norm_num) ht) hn
  have hratio : (t / (2 * Real.pi)) / (n : ℝ) ≤ 1 := (div_le_one hn0).mpr hqn
  apply weight_central_horizontal_integral_norm_le (le_trans (by norm_num) ht) hn hy
    (weight_shift_interval_width ht (abs_of_nonneg ha0))
  · intro x hx
    rw [uIcc_of_ge ha] at hx
    have hx0 : 0 ≤ x := le_trans (by norm_num) hx.1
    rw [abs_of_nonneg hx0]
    exact hx.2
  · intro x hx
    rw [uIcc_of_ge ha] at hx
    exact Real.rpow_le_rpow_of_exponent_ge hratio0 hratio hx.1

end P90

open Complex Filter Real MeasureTheory Set Topology
open scoped Interval

namespace P90

noncomputable def rectangleBoundaryIntegralBetween (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + I * (-T))) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + I * T)) +
    I * (∫ y : ℝ in -T..T, f ((b : ℂ) + I * y)) -
    I * (∫ y : ℝ in -T..T, f ((a : ℂ) + I * y))

lemma rectangleBoundaryIntegralBetween_centered (f : ℂ → ℂ) (a T : ℝ) :
    rectangleBoundaryIntegralBetween f (-a) a T = rectangleBoundaryIntegral f a T := rfl

lemma rectangleBoundaryIntegralBetween_eq_zero_on {f : ℂ → ℂ} {a b T : ℝ}
    (hf : ∀ w : ℂ, w.re ∈ uIcc a b → w.im ∈ uIcc (-T) T →
      DifferentiableAt ℂ f w) :
    rectangleBoundaryIntegralBetween f a b T = 0 := by
  have hd : DifferentiableOn ℂ f
      ([[((⟨a, -T⟩ : ℂ).re), (⟨b, T⟩ : ℂ).re]] ×ℂ
        [[((⟨a, -T⟩ : ℂ).im), (⟨b, T⟩ : ℂ).im]]) := by
    intro w hw
    exact (hf w hw.1 hw.2).differentiableWithinAt
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) hd
  simpa only [rectangleBoundaryIntegralBetween, ofReal_neg, smul_eq_mul, mul_comm] using h

lemma rectangle_im_lower {T : ℝ} (hT : 0 ≤ T) {y : ℝ}
    (hy : y ∈ uIcc (-T) T) : -T ≤ y := by
  have hy' : y ∈ Icc (-T) T := by
    simpa only [uIcc_of_le (neg_le_self hT)] using hy
  exact hy'.1

lemma rectangleBoundaryIntegralBetween_eq_zero_strip {F : ℂ → ℂ} {t T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hT : 0 ≤ T) (hTt : T < t) (a b : ℝ) :
    rectangleBoundaryIntegralBetween F a b T = 0 := by
  apply rectangleBoundaryIntegralBetween_eq_zero_on
  intro w _ hw
  apply hF
  have hl := rectangle_im_lower hT hw
  linarith

lemma strip_continuous_horizontal {F : ℂ → ℂ} {t b : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hb : 0 < t + b) : Continuous (fun x : ℝ => F ((x : ℂ) + I * b)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : 0 < t + ((x : ℂ) + I * b).im := by simpa using hb
  have hl : ContinuousAt (fun u : ℝ => (u : ℂ) + I * b) x :=
    (Complex.continuous_ofReal.add continuous_const).continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => (u : ℂ) + I * b) (g := F) (x := x)
    (hF _ hh).continuousAt hl

lemma strip_continuous_horizontal_div {F : ℂ → ℂ} {t b : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hb : 0 < t + b) (hb0 : b ≠ 0) :
    Continuous (fun x : ℝ => F ((x : ℂ) + I * b) / ((x : ℂ) + I * b)) := by
  exact (strip_continuous_horizontal hF hb).div
    (Complex.continuous_ofReal.add continuous_const)
    (fun x => rectangle_horizontal_ne_zero x b hb0)

lemma strip_continuousOn_vertical {F : ℂ → ℂ} {t T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hT : 0 ≤ T) (hTt : T < t) (c : ℝ) :
    ContinuousOn (fun y : ℝ => F ((c : ℂ) + I * y)) (uIcc (-T) T) := by
  intro y hy
  have hl := rectangle_im_lower hT hy
  have hh : 0 < t + ((c : ℂ) + I * y).im := by
    simp only [add_im, ofReal_im, ofReal_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    linarith
  have hline : ContinuousAt (fun u : ℝ => (c : ℂ) + I * u) y :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  exact (ContinuousAt.comp (f := fun u : ℝ => (c : ℂ) + I * u) (g := F) (x := y)
    (hF _ hh).continuousAt hline).continuousWithinAt

lemma strip_continuousOn_vertical_div {F : ℂ → ℂ} {t T c : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (hT : 0 ≤ T) (hTt : T < t) (hc : c ≠ 0) :
    ContinuousOn (fun y : ℝ => F ((c : ℂ) + I * y) / ((c : ℂ) + I * y))
      (uIcc (-T) T) := by
  exact (strip_continuousOn_vertical hF hT hTt c).div
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    (fun y _ => rectangle_vertical_ne_zero c y hc)

lemma rectangleIntegrable_div_strip {F : ℂ → ℂ} {t a T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : a ≠ 0) (hT : 0 < T) (hTt : T < t) :
    RectangleIntegrable (fun w : ℂ => F w / w) a T := by
  have hb := strip_continuous_horizontal_div hF
    (show 0 < t + (-T) by linarith) (neg_ne_zero.mpr hT.ne')
  have hu := strip_continuous_horizontal_div hF
    (show 0 < t + T by linarith) hT.ne'
  refine ⟨?_, hu.intervalIntegrable _ _,
    (strip_continuousOn_vertical_div hF hT.le hTt ha).intervalIntegrable,
    (strip_continuousOn_vertical_div hF hT.le hTt (neg_ne_zero.mpr ha)).intervalIntegrable⟩
  simpa only [ofReal_neg] using hb.intervalIntegrable (-a) a

lemma differentiableAt_strip_dslope {F : ℂ → ℂ} {t : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ht : 0 < t) {z : ℂ} (hz : 0 < t + z.im) :
    DifferentiableAt ℂ (dslope F 0) z := by
  let U : Set ℂ := {w : ℂ | 0 < t + w.im}
  have hU : IsOpen U := isOpen_lt continuous_const
    (continuous_const.add Complex.continuous_im)
  have h0 : U ∈ 𝓝 (0 : ℂ) := hU.mem_nhds (by simpa only [U, mem_setOf_eq, zero_im, add_zero] using ht)
  have hd : DifferentiableOn ℂ F U := fun w hw => (hF w hw).differentiableWithinAt
  have hg : DifferentiableOn ℂ (dslope F 0) U :=
    (Complex.differentiableOn_dslope h0).mpr hd
  exact (hg z hz).differentiableAt (hU.mem_nhds hz)

lemma rectangleBoundaryIntegral_div_strip {F : ℂ → ℂ} {t a T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : 0 < a) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegral (fun w : ℂ => F w / w) a T = (2 * π * I) * F 0 := by
  have hg : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ (dslope F 0) w :=
    fun _ hw => differentiableAt_strip_dslope hF (hT.trans hTt) hw
  have hzero : rectangleBoundaryIntegral (dslope F 0) a T = 0 := by
    rw [← rectangleBoundaryIntegralBetween_centered]
    exact rectangleBoundaryIntegralBetween_eq_zero_strip hg hT.le hTt (-a) a
  have hid : rectangleBoundaryIntegral (dslope F 0) a T =
      rectangleBoundaryIntegral (fun w : ℂ => F w / w - F 0 * w⁻¹) a T :=
    rectangleBoundaryIntegral_congr_off_zero ha.ne' hT.ne' (fun _ hw => rectangle_dslope_eq hw)
  rw [hid, rectangleBoundaryIntegral_sub
    (rectangleIntegrable_div_strip hF ha.ne' hT hTt)
    ((rectangleIntegrable_inv ha.ne' hT.ne').const_mul (F 0)),
    rectangleBoundaryIntegral_const_mul, rectangleBoundaryIntegral_inv ha hT] at hzero
  exact (sub_eq_zero.mp hzero).trans (mul_comm _ _)

lemma rectangleBoundaryIntegralBetween_div_eq_zero_pos {F : ℂ → ℂ} {t a b T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : 0 < a) (hb : 0 < b) (hT : 0 ≤ T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (fun w : ℂ => F w / w) a b T = 0 := by
  apply rectangleBoundaryIntegralBetween_eq_zero_on
  intro w hr hi
  have hl := rectangle_im_lower hT hi
  have hre : 0 < w.re := (lt_min ha hb).trans_le hr.1
  have hw0 : w ≠ 0 := Complex.ne_zero_of_re_pos hre
  exact (hF w (by linarith)).div differentiableAt_id hw0

lemma rectangleBoundaryIntegralBetween_add (f : ℂ → ℂ) (a b c T : ℝ)
    (hb : Continuous (fun x : ℝ => f ((x : ℂ) + I * (-T))))
    (hu : Continuous (fun x : ℝ => f ((x : ℂ) + I * T))) :
    rectangleBoundaryIntegralBetween f a c T =
      rectangleBoundaryIntegralBetween f a b T + rectangleBoundaryIntegralBetween f b c T := by
  have hbot := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hb.intervalIntegrable a b) (hb.intervalIntegrable b c)
  have htop := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hu.intervalIntegrable a b) (hu.intervalIntegrable b c)
  unfold rectangleBoundaryIntegralBetween
  rw [← hbot, ← htop]
  ring

lemma rectangleBoundaryIntegralBetween_div_neg_pos {F : ℂ → ℂ} {t a b T : ℝ}
    (hF : ∀ w : ℂ, 0 < t + w.im → DifferentiableAt ℂ F w)
    (ha : a < 0) (hb : 0 < b) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (fun w : ℂ => F w / w) a b T =
      (2 * π * I) * F 0 := by
  have hbot : Continuous (fun x : ℝ => F ((x : ℂ) + I * (-T)) /
      ((x : ℂ) + I * (-T))) := by
    simpa only [ofReal_neg] using strip_continuous_horizontal_div hF
      (show 0 < t + (-T) by linarith) (neg_ne_zero.mpr hT.ne')
  have htop := strip_continuous_horizontal_div hF
    (show 0 < t + T by linarith) hT.ne'
  rw [rectangleBoundaryIntegralBetween_add (fun w : ℂ => F w / w) a (-a) b T hbot htop,
    rectangleBoundaryIntegralBetween_div_eq_zero_pos hF (neg_pos.mpr ha) hb hT.le hTt,
    add_zero]
  have h := rectangleBoundaryIntegral_div_strip hF (neg_pos.mpr ha) hT hTt
  simpa only [← rectangleBoundaryIntegralBetween_centered, neg_neg] using h

noncomputable def weightContourNumerator (t : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  gammaWeightSmoothedKernel t w * (n : ℂ) ^ (-w)

lemma weightContourNumerator_zero (t : ℝ) (n : ℕ) : weightContourNumerator t n 0 = 1 := by
  simp only [weightContourNumerator, gammaWeightSmoothedKernel_zero, neg_zero,
    Complex.cpow_zero, mul_one]

lemma differentiableAt_weightContourNumerator (t : ℝ) {n : ℕ} (hn : 0 < n)
    {w : ℂ} (hw : 0 < t + w.im) :
    DifferentiableAt ℂ (weightContourNumerator t n) w := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : Differentiable ℂ (fun u : ℂ => (n : ℂ) ^ (-u)) :=
    differentiable_neg.const_cpow (Or.inl hn0)
  exact (differentiableAt_gammaWeightSmoothedKernel t hw).mul (hp w)

lemma weightIntegrand_eq_contourNumerator (t : ℝ) (n : ℕ) (w : ℂ) :
    weightIntegrand t n w = weightContourNumerator t n w / w := rfl

lemma weight_rectangle_pos {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 0 < c) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T = 0 := by
  change rectangleBoundaryIntegralBetween (fun w : ℂ => weightContourNumerator t n w / w) c 2 T = 0
  exact rectangleBoundaryIntegralBetween_div_eq_zero_pos
    (fun _ hw => differentiableAt_weightContourNumerator t hn hw) hc (by norm_num) hT.le hTt

lemma weight_rectangle_neg {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : c < 0) (hT : 0 < T) (hTt : T < t) :
    rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T = 2 * π * I := by
  change rectangleBoundaryIntegralBetween (fun w : ℂ => weightContourNumerator t n w / w) c 2 T = _
  have h := rectangleBoundaryIntegralBetween_div_neg_pos
    (fun _ hw => differentiableAt_weightContourNumerator t hn hw) hc
    (by norm_num : (0 : ℝ) < 2) hT hTt
  simpa only [weightContourNumerator_zero, mul_one] using h

lemma weight_vertical_shift_pos {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 0 < c) (hT : 0 < T) (hTt : T < t) :
    I * ((∫ y : ℝ in -T..T, weightIntegrand t n ((2 : ℂ) + I * y)) -
      (∫ y : ℝ in -T..T, weightIntegrand t n ((c : ℂ) + I * y))) =
    0 - ((∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * (-T))) -
      (∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * T))) := by
  apply (eq_sub_iff_add_eq).mpr
  calc
    _ = rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T := by
      unfold rectangleBoundaryIntegralBetween
      push_cast
      ring
    _ = 0 := weight_rectangle_pos hn hc hT hTt

lemma weight_vertical_shift_neg {t c T : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : c < 0) (hT : 0 < T) (hTt : T < t) :
    I * ((∫ y : ℝ in -T..T, weightIntegrand t n ((2 : ℂ) + I * y)) -
      (∫ y : ℝ in -T..T, weightIntegrand t n ((c : ℂ) + I * y))) =
    (2 * π * I) - ((∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * (-T))) -
      (∫ x : ℝ in c..2, weightIntegrand t n ((x : ℂ) + I * T))) := by
  apply (eq_sub_iff_add_eq).mpr
  calc
    _ = rectangleBoundaryIntegralBetween (weightIntegrand t n) c 2 T := by
      unfold rectangleBoundaryIntegralBetween
      push_cast
      ring
    _ = _ := weight_rectangle_neg hn hc hT hTt

end P90

open Complex Filter Real MeasureTheory Set Topology

namespace P90

lemma normalized_weight_shift_norm (V M B U r : ℂ)
    (h : I * (V - M) = (2 * π * I) * r - (B - U)) :
    ‖((1 / (2 * π) : ℝ) : ℂ) * V - r‖ ≤ ‖M‖ + ‖B‖ + ‖U‖ := by
  have hv : V = M + (2 * π : ℂ) * r + I * (B - U) := by
    apply mul_left_cancel₀ I_ne_zero
    calc
      I * V = I * (V - M) + I * M := by ring
      _ = ((2 * π * I) * r - (B - U)) + I * M := by rw [h]
      _ = I * (M + (2 * π : ℂ) * r + I * (B - U)) := by
        rw [mul_add, mul_add, ← mul_assoc I I, I_mul_I]
        ring
  have hpi : 0 < 2 * π := Real.two_pi_pos
  have hcancel : ((1 / (2 * π) : ℝ) : ℂ) * (2 * π : ℂ) = 1 := by
    norm_cast
    exact one_div_mul_cancel hpi.ne'
  have he : ((1 / (2 * π) : ℝ) : ℂ) * V - r =
      ((1 / (2 * π) : ℝ) : ℂ) * (M + I * (B - U)) := by
    rw [hv, mul_add, mul_add, ← mul_assoc _ (2 * π : ℂ), hcancel, one_mul]
    ring
  have hscale : ‖((1 / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (div_nonneg zero_le_one hpi.le)]
    apply (div_le_one hpi).mpr
    linarith only [Real.two_le_pi]
  rw [he, norm_mul]
  calc
    _ ≤ 1 * ‖M + I * (B - U)‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ = ‖M + I * (B - U)‖ := one_mul _
    _ ≤ ‖M‖ + ‖I * (B - U)‖ := norm_add_le _ _
    _ = ‖M‖ + ‖B - U‖ := by rw [norm_mul, norm_I, one_mul]
    _ ≤ ‖M‖ + (‖B‖ + ‖U‖) := add_le_add le_rfl (norm_sub_le B U)
    _ = _ := by ring

lemma truncated_weight_left_error_le {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hnq : (n : ℝ) ≤ t / (2 * π)) :
    ‖truncatedSmoothingWeight t n (t / 4) - 1‖ ≤
      (384 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (-(Real.sqrt t / 64)) +
      (48 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ha : 0 < Real.sqrt t / 64 := div_pos (Real.sqrt_pos.mpr ht0) (by norm_num)
  have hT : 0 < t / 4 := div_pos ht0 (by norm_num)
  have hTt : t / 4 < t := by linarith only [ht0]
  let V : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n ((2 : ℂ) + I * y)
  let M : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n (((-(Real.sqrt t / 64) : ℝ) : ℂ) + I * y)
  let B : ℂ := ∫ x : ℝ in -(Real.sqrt t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (-(t / 4) : ℝ))
  let U : ℂ := ∫ x : ℝ in -(Real.sqrt t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (t / 4 : ℝ))
  have hs : I * (V - M) = (2 * π * I) * 1 - (B - U) := by
    simpa only [V, M, B, U, Complex.ofReal_neg, mul_one] using
      weight_vertical_shift_neg hn (neg_neg_of_pos ha) hT hTt
  have hm : ‖M‖ ≤ (384 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (-(Real.sqrt t / 64)) := by
    simpa only [M] using weight_central_vertical_integral_norm_le
      (le_trans (by norm_num : (25 : ℝ) ≤ 16384) ht) hn (show |-(Real.sqrt t / 64)| = Real.sqrt t / 64 by rw [abs_neg, abs_of_pos ha])
  have hb : ‖B‖ ≤ (24 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
    simpa only [B, Complex.ofReal_neg] using weight_horizontal_integral_norm_le_left ht hn hnq
      (show |-(t / 4)| = t / 4 by rw [abs_neg, abs_of_pos hT])
  have hu : ‖U‖ ≤ (24 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
    simpa only [U] using weight_horizontal_integral_norm_le_left ht hn hnq (abs_of_pos hT)
  have hsum := add_le_add (add_le_add hm hb) hu
  have hraw := normalized_weight_shift_norm V M B U 1 hs
  have hfinal := hraw.trans hsum
  change ‖((1 / (2 * π) : ℝ) : ℂ) * V - 1‖ ≤ _
  exact hfinal.trans_eq (by ring)

lemma truncated_weight_right_error_le {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) (hqn : t / (2 * π) ≤ (n : ℝ)) :
    ‖truncatedSmoothingWeight t n (t / 4)‖ ≤
      (384 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (Real.sqrt t / 64) +
      (48 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have ha : 0 < Real.sqrt t / 64 := div_pos (Real.sqrt_pos.mpr ht0) (by norm_num)
  have hT : 0 < t / 4 := div_pos ht0 (by norm_num)
  have hTt : t / 4 < t := by linarith only [ht0]
  let V : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n ((2 : ℂ) + I * y)
  let M : ℂ := ∫ y : ℝ in -(t / 4)..(t / 4), weightIntegrand t n ((((Real.sqrt t / 64) : ℝ) : ℂ) + I * y)
  let B : ℂ := ∫ x : ℝ in (Real.sqrt t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (-(t / 4) : ℝ))
  let U : ℂ := ∫ x : ℝ in (Real.sqrt t / 64)..2, weightIntegrand t n ((x : ℂ) + I * (t / 4 : ℝ))
  have hs : I * (V - M) = (2 * π * I) * 0 - (B - U) := by
    simpa only [V, M, B, U, Complex.ofReal_neg, mul_zero] using
      weight_vertical_shift_pos hn ha hT hTt
  have hm : ‖M‖ ≤ (384 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (Real.sqrt t / 64) := by
    simpa only [M] using weight_central_vertical_integral_norm_le
      (le_trans (by norm_num : (25 : ℝ) ≤ 16384) ht) hn (abs_of_pos ha)
  have hb : ‖B‖ ≤ (24 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
    simpa only [B, Complex.ofReal_neg] using weight_horizontal_integral_norm_le_right ht hn hqn
      (show |-(t / 4)| = t / 4 by rw [abs_neg, abs_of_pos hT])
  have hu : ‖U‖ ≤ (24 * Real.exp 2) * ((t / (2 * π)) / (n : ℝ)) ^ (2 : ℝ) * Real.exp (-t) := by
    simpa only [U] using weight_horizontal_integral_norm_le_right ht hn hqn (abs_of_pos hT)
  have hsum := add_le_add (add_le_add hm hb) hu
  have hraw := normalized_weight_shift_norm V M B U 0 hs
  have hfinal := hraw.trans hsum
  simp only [sub_zero] at hfinal
  change ‖((1 / (2 * π) : ℝ) : ℂ) * V‖ ≤ _
  exact hfinal.trans_eq (by ring)

lemma shifted_power_left_eq {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hxq : x ≤ q)
    (a : ℝ) : (q / x) ^ (-a) = Real.exp (-a * |Real.log (x / q)|) := by
  have hlog : Real.log (x / q) ≤ 0 :=
    Real.log_nonpos (div_nonneg hx.le hq.le) ((div_le_one hq).mpr hxq)
  have hratio : Real.log (q / x) = -Real.log (x / q) := by
    rw [Real.log_div hq.ne' hx.ne', Real.log_div hx.ne' hq.ne']
    ring
  rw [Real.rpow_def_of_pos (div_pos hq hx), hratio, abs_of_nonpos hlog]
  congr 1
  ring

lemma shifted_power_right_eq {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (hqx : q ≤ x)
    (a : ℝ) : (q / x) ^ a = Real.exp (-a * |Real.log (x / q)|) := by
  have hlog : 0 ≤ Real.log (x / q) := Real.log_nonneg ((one_le_div hq).mpr hqx)
  have hratio : Real.log (q / x) = -Real.log (x / q) := by
    rw [Real.log_div hq.ne' hx.ne', Real.log_div hx.ne' hq.ne']
    ring
  rw [Real.rpow_def_of_pos (div_pos hq hx), hratio, abs_of_nonneg hlog]
  congr 1
  ring

lemma truncated_weight_transition_le {t : ℝ} (ht : 16384 ≤ t)
    {n : ℕ} (hn : 0 < n) :
    ‖truncatedSmoothingWeight t n (t / 4) -
      (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0)‖ ≤
      (384 * Real.exp 2) * Real.exp
        (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * π)))| / 64) +
      (48 * Real.exp 2) * Real.exp (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hq : 0 < t / (2 * π) := div_pos ht0 Real.two_pi_pos
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he : -(Real.sqrt t / 64) * |Real.log ((n : ℝ) / (t / (2 * π)))| =
      -Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * π)))| / 64 := by ring
  by_cases hnq : (n : ℝ) ≤ t / (2 * π)
  · rw [if_pos hnq]
    have h := truncated_weight_left_error_le ht hn hnq
    rw [shifted_power_left_eq hq hn0 hnq, he, Real.rpow_two] at h
    exact h.trans_eq (by ring)
  · rw [if_neg hnq, sub_zero]
    have hqn : t / (2 * π) ≤ (n : ℝ) := (lt_of_not_ge hnq).le
    have h := truncated_weight_right_error_le ht hn hqn
    rw [shifted_power_right_eq hq hn0 hqn, he, Real.rpow_two] at h
    exact h.trans_eq (by ring)

lemma weight_original_tail_to_ratio {t : ℝ} (ht : 16384 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)‖ ≤
      originalWeightTailConstant * Real.exp (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 1 ≤ t / (2 * π) := by
    apply (one_le_div Real.two_pi_pos).mpr
    linarith only [Real.pi_lt_four, ht]
  have hp : (n : ℝ) ^ (-(2 : ℝ)) ≤ ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
    have hdiv : 1 / (n : ℝ) ≤ (t / (2 * π)) / (n : ℝ) :=
      div_le_div_of_nonneg_right hq hn0.le
    have h := pow_le_pow_left₀ (div_nonneg zero_le_one hn0.le) hdiv 2
    simpa only [Real.rpow_neg hn0.le, Real.rpow_two, div_pow, one_pow, one_div, inv_pow] using h
  apply (smoothingWeight_sub_truncated_le (le_trans (by norm_num) ht) hn).trans
  exact mul_le_mul_of_nonneg_left hp
    (mul_nonneg originalWeightTailConstant_nonneg (Real.exp_pos _).le)

noncomputable def weightTransitionConstant : ℝ :=
  originalWeightTailConstant + 384 * Real.exp 2 + 48 * Real.exp 2

lemma weightTransitionConstant_nonneg : 0 ≤ weightTransitionConstant := by
  exact add_nonneg (add_nonneg originalWeightTailConstant_nonneg
    (mul_nonneg (by norm_num) (Real.exp_pos _).le))
      (mul_nonneg (by norm_num) (Real.exp_pos _).le)

lemma smoothingWeight_transition_le {t : ℝ} (ht : 16384 ≤ t) {n : ℕ} (hn : 0 < n) :
    ‖smoothingWeight t n - (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0)‖ ≤
      weightTransitionConstant * Real.exp
        (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * π)))| / 64) +
      weightTransitionConstant * Real.exp (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2 := by
  classical
  let E := Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * π)))| / 64)
  let B := Real.exp (-t) * ((t / (2 * π)) / (n : ℝ)) ^ 2
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : 0 ≤ B := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hC1 : 384 * Real.exp 2 ≤ weightTransitionConstant := by
    unfold weightTransitionConstant
    linarith only [originalWeightTailConstant_nonneg, Real.exp_pos 2]
  have hC2 : originalWeightTailConstant + 48 * Real.exp 2 ≤ weightTransitionConstant := by
    unfold weightTransitionConstant
    linarith only [Real.exp_pos 2]
  calc
    _ = ‖(smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)) +
        (truncatedSmoothingWeight t n (t / 4) -
          (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0))‖ := by congr 1; ring
    _ ≤ ‖smoothingWeight t n - truncatedSmoothingWeight t n (t / 4)‖ +
        ‖truncatedSmoothingWeight t n (t / 4) -
          (if (n : ℝ) ≤ t / (2 * π) then (1 : ℂ) else 0)‖ := norm_add_le _ _
    _ ≤ originalWeightTailConstant * B + ((384 * Real.exp 2) * E + (48 * Real.exp 2) * B) := by
      simpa only [E, B, mul_assoc] using
        add_le_add (weight_original_tail_to_ratio ht hn) (truncated_weight_transition_le ht hn)
    _ = (384 * Real.exp 2) * E + (originalWeightTailConstant + 48 * Real.exp 2) * B := by ring
    _ ≤ weightTransitionConstant * E + weightTransitionConstant * B :=
      add_le_add (mul_le_mul_of_nonneg_right hC1 hE) (mul_le_mul_of_nonneg_right hC2 hB)
    _ = _ := by dsimp only [E, B]; ring

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

noncomputable def coeffMass (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, (divisorCoeff (n + 1) : ℝ)

lemma coeffMass_nonneg (N : ℕ) : 0 ≤ coeffMass N := by
  exact Finset.sum_nonneg fun n _ => Nat.cast_nonneg _

lemma coeffMass_mono : Monotone coeffMass := by
  intro N M hNM
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
  intro n hn hn'
  exact Nat.cast_nonneg _

lemma norm_positive_nat_critical_power (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-critical t)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp only [neg_re, critical_re]

lemma norm_positive_nat_critical_power_le_one (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-critical t)‖ ≤ 1 := by
  rw [norm_positive_nat_critical_power n hn t]
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hn
  · norm_num

lemma norm_divisor_term_le (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-critical t)‖ ≤ (divisorCoeff n : ℝ) := by
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (norm_positive_nat_critical_power_le_one n hn t)

lemma norm_dirichletPoly_le (N : ℕ) (t : ℝ) :
    ‖dirichletPoly N t‖ ≤ coeffMass N := by
  unfold dirichletPoly coeffMass
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum fun n _ => norm_divisor_term_le (n + 1) (Nat.succ_pos n) t

lemma continuous_dirichletPoly (N : ℕ) : Continuous (dirichletPoly N) := by
  unfold dirichletPoly
  apply continuous_finsetSum
  intro n hn
  apply continuous_const.mul
  exact continuous_critical.neg.const_cpow
    (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))

lemma cutoff_mono : Monotone cutoff := by
  intro t u htu
  exact Nat.floor_mono (div_le_div_of_nonneg_right htu (by positivity))

lemma norm_mainPoly_le_of_le {t T : ℝ} (ht : t ≤ T) :
    ‖mainPoly t‖ ≤ coeffMass (cutoff T) := by
  exact (norm_dirichletPoly_le _ _).trans (coeffMass_mono (cutoff_mono ht))

lemma error_norm_le (t : ℝ) :
    ‖error t‖ ≤ ‖riemannZeta (critical t) ^ 2‖ + 2 * ‖mainPoly t‖ := by
  calc
    ‖error t‖ ≤ ‖riemannZeta (critical t) ^ 2‖ +
        ‖mainPoly t + gammaRatio t ^ 2 * conj (mainPoly t)‖ := norm_sub_le _ _
    _ ≤ ‖riemannZeta (critical t) ^ 2‖ +
        (‖mainPoly t‖ + ‖gammaRatio t ^ 2 * conj (mainPoly t)‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ = _ := by rw [norm_gammaRatio_pow_mul_conj]; ring

lemma error_bounded_on_compact (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc 0 T, ‖error t‖ ≤ B := by
  have hc : Continuous (fun t : ℝ => ‖riemannZeta (critical t) ^ 2‖) :=
    (continuous_zeta_critical_pow 2).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  refine ⟨max M 0 + 2 * coeffMass (cutoff T), ?_, ?_⟩
  · exact add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) (coeffMass_nonneg _))
  · intro t ht
    have hz : ‖riemannZeta (critical t) ^ 2‖ ≤ max M 0 :=
      (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hd := norm_mainPoly_le_of_le ht.2
    exact (error_norm_le t).trans (add_le_add hz (mul_le_mul_of_nonneg_left hd (by norm_num)))

lemma error_change_approximation (t : ℝ) (A : ℂ) :
    ‖error t‖ ≤
      ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ +
      2 * ‖A - mainPoly t‖ := by
  have heq : error t =
      (riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)) +
      ((A - mainPoly t) + gammaRatio t ^ 2 * conj (A - mainPoly t)) := by
    simp only [error, map_sub]
    ring
  rw [heq]
  calc
    _ ≤ ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ +
        ‖(A - mainPoly t) + gammaRatio t ^ 2 * conj (A - mainPoly t)‖ :=
      norm_add_le _ _
    _ ≤ ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ +
        (‖A - mainPoly t‖ + ‖gammaRatio t ^ 2 * conj (A - mainPoly t)‖) :=
      add_le_add le_rfl (norm_add_le _ _)
    _ = _ := by rw [norm_gammaRatio_pow_mul_conj]; ring

lemma error_change_approximation_bound (t : ℝ) (A : ℂ) (U V : ℝ)
    (hU : ‖riemannZeta (critical t) ^ 2 - (A + gammaRatio t ^ 2 * conj A)‖ ≤ U)
    (hV : ‖A - mainPoly t‖ ≤ V) : ‖error t‖ ≤ U + 2 * V := by
  exact (error_change_approximation t A).trans
    (add_le_add hU (mul_le_mul_of_nonneg_left hV (by norm_num)))

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

def GlobalBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖error t‖ ≤ C * Real.log (max 3 t)

lemma log_three_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)

lemma log_max_three_ge (t : ℝ) : Real.log (3 : ℝ) ≤ Real.log (max 3 t) :=
  Real.log_le_log (by norm_num) (le_max_left _ _)

lemma log_max_three_pos (t : ℝ) : 0 < Real.log (max 3 t) :=
  log_three_pos.trans_le (log_max_three_ge t)

lemma globalBound_of_eventually_bound
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, ‖error t‖ ≤ C * Real.log t) :
    GlobalBound := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  obtain ⟨B, hB, hb⟩ := error_bounded_on_compact (max 3 T)
  let C' := max C (B / Real.log 3)
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  have hCsmall : B ≤ C' * Real.log 3 := by
    exact (div_le_iff₀ log_three_pos).mp (le_max_right _ _)
  refine ⟨C', hC', ?_⟩
  intro t ht
  by_cases hlarge : max 3 T ≤ t
  · have hTt : T ≤ t := (le_max_right _ _).trans hlarge
    have h3t : 3 ≤ t := (le_max_left _ _).trans hlarge
    have hlog : 0 ≤ Real.log t :=
      (Real.log_pos (lt_of_lt_of_le (by norm_num) h3t)).le
    rw [max_eq_right h3t]
    exact (hT t hTt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
  · have hsmall : t ∈ Set.Icc 0 (max 3 T) := ⟨ht, (not_le.mp hlarge).le⟩
    exact (hb t hsmall).trans (hCsmall.trans
      (mul_le_mul_of_nonneg_left (log_max_three_ge t) hC'))

lemma globalBound_of_isBigO (h : error =O[atTop] (fun t : ℝ => Real.log t)) :
    GlobalBound := by
  obtain ⟨C, hC, h⟩ := isBigO_iff'.mp h
  apply globalBound_of_eventually_bound
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [h, eventually_ge_atTop (3 : ℝ)] with t ht h3
  have hlog : 0 ≤ Real.log t :=
    (Real.log_pos (lt_of_lt_of_le (by norm_num) h3)).le
  simpa only [Real.norm_eq_abs, abs_of_nonneg hlog] using ht

lemma isBigO_of_globalBound (h : GlobalBound) :
    error =O[atTop] (fun t : ℝ => Real.log t) := by
  obtain ⟨C, hC, h⟩ := h
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with t h3
  have ht : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 3).trans h3
  have hlog : 0 ≤ Real.log t :=
    (Real.log_pos (lt_of_lt_of_le (by norm_num) h3)).le
  simpa only [max_eq_right h3, Real.norm_eq_abs, abs_of_nonneg hlog] using h t ht

lemma globalBound_iff_isBigO :
    GlobalBound ↔ error =O[atTop] (fun t : ℝ => Real.log t) :=
  ⟨isBigO_of_globalBound, globalBound_of_isBigO⟩

lemma isBigO_error_of_approximation (A : ℝ → ℂ)
    (hfunctional :
      (fun t => riemannZeta (critical t) ^ 2 -
        (A t + gammaRatio t ^ 2 * conj (A t))) =O[atTop] (fun t : ℝ => Real.log t))
    (hcutoff : (fun t => A t - mainPoly t) =O[atTop] (fun t : ℝ => Real.log t)) :
    error =O[atTop] (fun t : ℝ => Real.log t) := by
  obtain ⟨C, hC⟩ := hfunctional.bound
  obtain ⟨D, hD⟩ := hcutoff.bound
  apply IsBigO.of_bound (C + 2 * D)
  filter_upwards [hC, hD] with t htC htD
  calc
    ‖error t‖ ≤ C * ‖Real.log t‖ + 2 * (D * ‖Real.log t‖) :=
      error_change_approximation_bound t (A t) _ _ htC htD
    _ = (C + 2 * D) * ‖Real.log t‖ := by ring

lemma globalBound_of_approximation (A : ℝ → ℂ)
    (hfunctional :
      (fun t => riemannZeta (critical t) ^ 2 -
        (A t + gammaRatio t ^ 2 * conj (A t))) =O[atTop] (fun t : ℝ => Real.log t))
    (hcutoff : (fun t => A t - mainPoly t) =O[atTop] (fun t : ℝ => Real.log t)) :
    GlobalBound :=
  globalBound_of_isBigO (isBigO_error_of_approximation A hfunctional hcutoff)

end P90

open Complex Filter Real MeasureTheory Set Asymptotics Topology
open scoped ComplexConjugate

namespace P90

lemma error_norm_le_smoothed_difference {t : ℝ} (ht : 0 < t) :
    ‖error t‖ ≤ 2 * ‖verticalIntegral t 2 - mainPoly t‖ := by
  have hz : ‖riemannZeta (critical t) ^ 2 -
      (verticalIntegral t 2 + gammaRatio t ^ 2 * conj (verticalIntegral t 2))‖ ≤ 0 := by
    rw [mellin_smoothed_exact_at_two ht, sub_self, norm_zero]
  simpa only [zero_add] using
    error_change_approximation_bound t (verticalIntegral t 2) 0
      ‖verticalIntegral t 2 - mainPoly t‖ hz le_rfl

lemma globalBound_of_smoothed_cutoff
    (hcutoff : (fun t : ℝ => verticalIntegral t 2 - mainPoly t) =O[atTop]
      (fun t : ℝ => Real.log t)) :
    GlobalBound := by
  apply globalBound_of_approximation (fun t => verticalIntegral t 2) _ hcutoff
  apply IsBigO.of_bound 0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [mellin_smoothed_exact_at_two ht, sub_self, norm_zero, zero_mul]

end P90

open Complex Filter Real Asymptotics Topology

namespace P90

lemma weightError_mem_cutoff (t : ℝ) (n : ℕ) :
    n ∈ Finset.range (cutoff t) ↔ ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) := by
  rw [Finset.mem_range, Nat.lt_iff_add_one_le]
  exact Nat.le_floor_iff' (Nat.add_one_ne_zero n)

lemma weightError_hasSum_sharpCutoff (t : ℝ) :
    HasSum (fun n : ℕ => (divisorCoeff (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0))
      (mainPoly t) := by
  classical
  have hzero : ∀ n ∉ Finset.range (cutoff t),
      (divisorCoeff (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0) = 0 := by
    intro n hn
    have hnot : ¬ ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) :=
      mt (weightError_mem_cutoff t n).mpr hn
    rw [if_neg hnot, mul_zero]
  have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hzero
  have hsum : (∑ n ∈ Finset.range (cutoff t), (divisorCoeff (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)) =
      mainPoly t := by
    unfold mainPoly dirichletPoly
    apply Finset.sum_congr rfl
    intro n hn
    rw [if_pos ((weightError_mem_cutoff t n).mp hn), mul_one]
  exact hsum ▸ h

lemma weightError_norm_coefficient (t : ℝ) (n : ℕ) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-critical t)‖ =
      (n.divisors.card : ℝ) / Real.sqrt n := by
  rw [norm_divisor_series_term, critical_re, Real.rpow_neg (Nat.cast_nonneg n),
    ← Real.sqrt_eq_rpow, divisorCoeff, div_eq_mul_inv]

lemma weightError_hasSum_difference {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (divisorCoeff (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-critical t) *
        (smoothingWeight t (n + 1) -
          (if ((n + 1 : ℕ) : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)))
      (verticalIntegral t 2 - mainPoly t) := by
  simpa only [Pi.sub_apply, mul_sub] using
    (hasSum_smoothing_weights ht).sub (weightError_hasSum_sharpCutoff t)

lemma weightError_tsum_succ_le {f : ℕ → ℝ} (hf : Summable f) (hzero : 0 ≤ f 0) :
    (∑' n : ℕ, f (n + 1)) ≤ ∑' n : ℕ, f n := by
  rw [hf.tsum_eq_zero_add]
  exact le_add_of_nonneg_left hzero

lemma weightError_term_le {t C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hw : ‖smoothingWeight t n -
        (if (n : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)‖ ≤
      C * Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64) +
        C * Real.exp (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) :
    ‖(divisorCoeff n : ℂ) * (n : ℂ) ^ (-critical t) *
      (smoothingWeight t n -
        (if (n : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0))‖ ≤
      C * ((n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) +
      (2 * C * ((t / (2 * Real.pi)) ^ 2 * Real.exp (-t))) * (1 / (n : ℝ) ^ 2) := by
  rw [norm_mul, weightError_norm_coefficient]
  have ha : 0 ≤ (n.divisors.card : ℝ) / Real.sqrt n :=
    div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have htail0 : 0 ≤ C * Real.exp (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2 :=
    mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (sq_nonneg _)
  have htail := mul_le_mul_of_nonneg_right (card_divisors_div_sqrt_le_two n) htail0
  have heq : 2 * (C * Real.exp (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) =
      (2 * C * ((t / (2 * Real.pi)) ^ 2 * Real.exp (-t))) * (1 / (n : ℝ) ^ 2) := by
    rw [div_pow, div_eq_mul_inv, one_div]
    ring
  calc
    _ ≤ ((n.divisors.card : ℝ) / Real.sqrt n) *
        (C * Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64) +
          C * Real.exp (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left hw ha
    _ = C * ((n.divisors.card : ℝ) / Real.sqrt n *
        Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)) +
        ((n.divisors.card : ℝ) / Real.sqrt n) *
          (C * Real.exp (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) := by ring
    _ ≤ _ := add_le_add le_rfl (htail.trans_eq heq)

lemma weightError_tail_factor_eventually_le_one :
    ∀ᶠ t : ℝ in atTop, (t / (2 * Real.pi)) ^ 2 * Real.exp (-t) ≤ 1 := by
  have hlim : Tendsto (fun t : ℝ => t ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [Real.rpow_two, neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 (by norm_num)
  have hbound := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop (0 : ℝ), hbound] with t ht hle
  have hden : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hq0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht Real.two_pi_pos.le
  have hqt : t / (2 * Real.pi) ≤ t := div_le_self ht hden
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hqt 2)
    (Real.exp_nonneg _)).trans hle.le

lemma globalBound_of_weight_transition
    (htransition : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ n : ℕ, 0 < n →
      ‖smoothingWeight t n -
        (if (n : ℝ) ≤ t / (2 * Real.pi) then (1 : ℂ) else 0)‖ ≤
      C * Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64) +
        C * Real.exp (-t) * (t / (2 * Real.pi) / (n : ℝ)) ^ 2) :
    GlobalBound := by
  apply globalBound_of_smoothed_cutoff
  obtain ⟨C, hC, htransition⟩ := htransition
  obtain ⟨A, hA, harithmetic⟩ := tsum_divisor_log_weight_critical_cutoff_le
  let D : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hinv : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hD : 0 ≤ D := tsum_nonneg (fun n => div_nonneg zero_le_one (sq_nonneg _))
  apply Asymptotics.IsBigO.of_bound (2 * C * A + 2 * C * D)
  filter_upwards [htransition, harithmetic, weightError_tail_factor_eventually_le_one,
    eventually_ge_atTop (Real.exp 1)] with t hweight hsum htail ht
  have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) ht
  have hlog : 1 ≤ Real.log t := (Real.le_log_iff_exp_le htpos).mpr ht
  have hlog0 : 0 ≤ Real.log t := le_trans zero_le_one hlog
  let w : ℕ → ℝ := fun n => (n.divisors.card : ℝ) / Real.sqrt n *
    Real.exp (-Real.sqrt t * |Real.log ((n : ℝ) / (t / (2 * Real.pi)))| / 64)
  let K : ℝ := 2 * C * ((t / (2 * Real.pi)) ^ 2 * Real.exp (-t))
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hK : K ≤ 2 * C := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left htail (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC)
  have hw : Summable w := hsum.1
  have hws : Summable (fun n : ℕ => w (n + 1)) :=
    hw.comp_injective (fun a b h => Nat.add_right_cancel h)
  have his : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    hinv.comp_injective (fun a b h => Nat.add_right_cancel h)
  have hmajor : Summable (fun n : ℕ => C * w (n + 1) + K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (hws.mul_left C).add (his.mul_left K)
  have hnorm : ‖verticalIntegral t 2 - mainPoly t‖ ≤
      ∑' n : ℕ, (C * w (n + 1) + K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    apply (weightError_hasSum_difference htpos).norm_le_of_bounded hmajor.hasSum
    intro n
    exact weightError_term_le hC (n + 1) (hweight (n + 1) (Nat.succ_pos n))
  have hwtotal : (∑' n : ℕ, w (n + 1)) ≤ A * (1 + Real.log t) := by
    apply (weightError_tsum_succ_le hw ?_).trans hsum.2
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  have hitotal : (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ D := by
    exact weightError_tsum_succ_le hinv (by norm_num)
  have htotal : (∑' n : ℕ, (C * w (n + 1) + K * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))) ≤
      C * (A * (1 + Real.log t)) + 2 * C * D := by
    rw [Summable.tsum_add (hws.mul_left C) (his.mul_left K), tsum_mul_left, tsum_mul_left]
    apply add_le_add (mul_le_mul_of_nonneg_left hwtotal hC)
    exact (mul_le_mul_of_nonneg_left hitotal hK0).trans
      (mul_le_mul_of_nonneg_right hK hD)
  rw [Real.norm_eq_abs, abs_of_nonneg hlog0]
  apply hnorm.trans (htotal.trans ?_)
  have hmain : C * (A * (1 + Real.log t)) ≤ 2 * C * A * Real.log t := by
    have hlog2 : 1 + Real.log t ≤ 2 * Real.log t := by linarith only [hlog]
    have hm := mul_le_mul_of_nonneg_left hlog2 (mul_nonneg hC hA)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
  have hrem : 2 * C * D ≤ 2 * C * D * Real.log t :=
    le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hC) hD) hlog
  calc
    _ ≤ 2 * C * A * Real.log t + 2 * C * D * Real.log t := add_le_add hmain hrem
    _ = _ := by ring

end P90

namespace ZetaMomentsH2Proof

open Complex Filter Real Asymptotics MeasureTheory ArithmeticFunction Finset Set
open scoped BigOperators Topology ComplexConjugate

private abbrev divFn (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ)

private lemma divFn_nonneg (n : ℕ) : 0 ≤ divFn n := Nat.cast_nonneg _

private lemma divFn_eq_card_divisors (n : ℕ) : divFn n = (n.divisors.card : ℝ) := by
  simp [divFn, ArithmeticFunction.sigma_apply]

private lemma harmonic_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hexp : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
        have heq : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have hlog := Real.log_le_log (div_pos hm_pos hm1_pos) hexp
      rw [Real.log_div hm_pos.ne' hm1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    linarith

private lemma harmonic_Icc_le_max (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ Real.log (max (M : ℝ) 1) + 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hmax : max (M : ℝ) 1 = (M : ℝ) := max_eq_left (by exact_mod_cast hM)
    rw [hmax]
    exact harmonic_Icc_le M hM

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · suffices h : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) by
      have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
      linarith
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hm_pos.ne' hm1_pos.ne', div_le_div_iff₀ (sq_pos_of_pos hm1_pos)
          (mul_pos hm_pos hm1_pos)]
        push_cast
        nlinarith
      linarith

private lemma inv_sqrt_sum_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (M : ℝ) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm1_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : (0 : ℝ) < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := by positivity
    have hsq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
      have h1 : Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2 = ((m + 1 : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt (by positivity)
      push_cast at h1 ⊢
      nlinarith
    have hle_sqrt : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
      rw [div_le_iff₀ hm1_pos]
      have h2 : (2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 2 := by linarith
      have h3 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤
          2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by linarith
      have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) := sub_nonneg.mpr hle_sqrt
      nlinarith
    linarith

private lemma sum_divFn_eq_double_sum {N : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, divFn n * f n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), f (a * b) := by
  have h1 : ∀ n ∈ Finset.Icc 1 N,
      divFn n * f n = ∑ a ∈ n.divisors, f n := by
    intro n _
    rw [divFn_eq_card_divisors, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnN⟩, ⟨ha_dvd, hn0⟩⟩
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
    have haN : a ≤ N := le_trans (Nat.le_of_dvd (by omega) ha_dvd) hnN
    have hb1 : 1 ≤ n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha1
    have hbN : n / a ≤ N / a := Nat.div_le_div_right hnN
    exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
  · intro ⟨n₁, a₁⟩ hp₁ ⟨n₂, a₂⟩ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨ha, hdiv⟩
    subst ha
    have hmul₁ : a₁ * (n₁ / a₁) = n₁ := Nat.mul_div_cancel' hp₁.2.1
    have hmul₂ : a₁ * (n₂ / a₁) = n₂ := Nat.mul_div_cancel' hp₂.2.1
    have hn : n₁ = n₂ := by rw [← hmul₁, ← hmul₂, hdiv]
    subst hn
    rfl
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
    have hab1 : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
    have habN : a * b ≤ N := by
      calc a * b ≤ a * (N / a) := Nat.mul_le_mul_left a hbN
        _ ≤ N := Nat.mul_div_le N a
    refine ⟨⟨a * b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hab1, habN⟩, ⟨dvd_mul_right a b, by omega⟩⟩
    · simp [Nat.mul_div_cancel_left b (by omega : 0 < a)]
  · intro ⟨n, a⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    dsimp only
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_divFn_div_sqrt_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * ((Real.sqrt (n : ℝ))⁻¹) := by
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw, sum_divFn_eq_double_sum]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), (Real.sqrt ((a * b : ℕ) : ℝ))⁻¹
      = ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / Real.sqrt (b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
        ring
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N / a : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        exact mul_le_mul_of_nonneg_left (inv_sqrt_sum_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (1 / Real.sqrt (a : ℝ)) * (2 * Real.sqrt ((N : ℝ) / (a : ℝ))) := by
        refine Finset.sum_le_sum fun a _ => ?_
        gcongr
        exact Nat.cast_div_le
    _ = 2 * Real.sqrt (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by exact (Finset.mem_Icc.mp ha).1)
        rw [Real.sqrt_div (Nat.cast_nonneg N)]
        have hsq : Real.sqrt (a : ℝ) ^ 2 = (a : ℝ) := Real.sq_sqrt ha_pos.le
        have hne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        field_simp [hne, ha_pos.ne']
        exact hsq.symm
    _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (harmonic_Icc_le N hN) (by positivity)

private lemma divFn_le_two_mul_small_divisors {x R : ℕ} (hx : 1 ≤ x) (hR : Nat.sqrt x ≤ R) :
    divFn x ≤ 2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
  rw [divFn_eq_card_divisors]
  set sLo := x.divisors.filter (fun a => a ≤ Nat.sqrt x)
  set sHi := x.divisors.filter (fun a => ¬ (a ≤ Nat.sqrt x))
  have hcard_add : x.divisors.card = sLo.card + sHi.card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun a => a ≤ Nat.sqrt x)]
  have hhi_le : sHi.card ≤ sLo.card := by
    refine Finset.card_le_card_of_injOn (fun a => x / a) ?_ ?_
    · intro a ha
      simp only [Finset.mem_coe, sHi, sLo, Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      rcases ha with ⟨⟨ha_dvd, hx0⟩, hgt⟩
      have hgt' : Nat.sqrt x < a := Nat.lt_of_not_ge hgt
      have hdiv_dvd : x / a ∣ x := Nat.div_dvd_of_dvd ha_dvd
      refine ⟨⟨hdiv_dvd, hx0⟩, ?_⟩
      by_contra hle
      have hgt2 : Nat.sqrt x < x / a := Nat.lt_of_not_ge hle
      have hprod : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ a * (x / a) :=
        Nat.mul_le_mul hgt' hgt2
      rw [Nat.mul_div_cancel' ha_dvd] at hprod
      have hlt := Nat.lt_succ_sqrt x
      rw [Nat.succ_eq_add_one] at hlt
      omega
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, sHi, Finset.mem_filter, Nat.mem_divisors] at ha₁ ha₂
      have h1 : a₁ * (x / a₁) = x := Nat.mul_div_cancel' ha₁.1.1
      have h2 : a₂ * (x / a₂) = x := Nat.mul_div_cancel' ha₂.1.1
      have hpos : 0 < x / a₁ := Nat.div_pos (Nat.le_of_dvd (by omega) ha₁.1.1)
        (Nat.pos_of_dvd_of_pos ha₁.1.1 (by omega))
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < x / a₂) (h1.trans h2.symm)
  have hlo_sub : sLo ⊆ (Finset.Icc 1 R).filter (fun a => a ∣ x) := by
    intro a ha
    simp only [sLo, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2.trans hR⟩, ha.1.1⟩
  have hcard_le : x.divisors.card ≤ 2 * ((Finset.Icc 1 R).filter (fun a => a ∣ x)).card := by
    have hsub := Finset.card_le_card hlo_sub
    omega
  have hrw : (((Finset.Icc 1 R).filter (fun a => a ∣ x)).card : ℝ) =
      ∑ a ∈ Finset.Icc 1 R, if a ∣ x then (1 : ℝ) else 0 := by
    simp [Finset.sum_boole]
  rw [← hrw]
  exact_mod_cast hcard_le

private lemma card_shifted_congruence_le {N k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0 := by
  set S := (Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)
  by_cases hg : Nat.gcd a b ∣ k
  · rw [if_pos hg]
    by_cases hS : S.Nonempty
    · set m₀ := S.min' hS
      have hm₀ : m₀ ∈ S := Finset.min'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm₀
      set L := Nat.lcm a b
      have hL_pos : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hcard : S.card ≤ N / L + 1 := by
        have hcard_range : (Finset.range (N / L + 1)).card = N / L + 1 := Finset.card_range _
        rw [← hcard_range]
        refine Finset.card_le_card_of_injOn (fun m => (m - m₀) / L) ?_ ?_
        · intro m hm
          have hm' := hm
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hm'
          have hle : m₀ ≤ m := Finset.min'_le S m (Finset.mem_coe.mp hm)
          simp only [Finset.mem_coe, Finset.mem_range]
          have hsub_le : m - m₀ ≤ N := by omega
          exact Nat.lt_succ_of_le (Nat.div_le_div_right hsub_le)
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := hm₁; have h2 := hm₂
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at h1 h2
          have hle₁ : m₀ ≤ m₁ := Finset.min'_le S m₁ (Finset.mem_coe.mp hm₁)
          have hle₂ : m₀ ≤ m₂ := Finset.min'_le S m₂ (Finset.mem_coe.mp hm₂)
          have hdvd₁ : L ∣ m₁ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h1.2.1 hm₀.2.1) ?_
            have hsub : m₁ + k - (m₀ + k) = m₁ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h1.2.2 hm₀.2.2
          have hdvd₂ : L ∣ m₂ - m₀ := by
            refine Nat.lcm_dvd (Nat.dvd_sub h2.2.1 hm₀.2.1) ?_
            have hsub : m₂ + k - (m₀ + k) = m₂ - m₀ := by omega
            rw [← hsub]
            exact Nat.dvd_sub h2.2.2 hm₀.2.2
          have hmul₁ : L * ((m₁ - m₀) / L) = m₁ - m₀ := Nat.mul_div_cancel' hdvd₁
          have hmul₂ : L * ((m₂ - m₀) / L) = m₂ - m₀ := Nat.mul_div_cancel' hdvd₂
          dsimp only at heq
          have hdiff : m₁ - m₀ = m₂ - m₀ := by rw [← hmul₁, ← hmul₂, heq]
          omega
      have hgl : (Nat.gcd a b : ℝ) * (L : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
        calc ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
          _ = (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) := by
              rw [← hgl]
              field_simp [hL_posR.ne', (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left b (by omega))).ne']
      have hcast : (S.card : ℝ) ≤ ((N / L : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp
      positivity
  · rw [if_neg hg]
    have hempty : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      have h1 : Nat.gcd a b ∣ m := dvd_trans (Nat.gcd_dvd_left a b) hm.2.1
      have h2 : Nat.gcd a b ∣ m + k := dvd_trans (Nat.gcd_dvd_right a b) hm.2.2
      exact hg ((Nat.dvd_add_right h1).mp h2)
    rw [hempty]
    simp

private lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (he_maps : ∀ a ∈ s, f a ≠ 0 → e a ∈ t)
    (he_inj : ∀ a₁ ∈ s, f a₁ ≠ 0 → ∀ a₂ ∈ s, f a₂ ≠ 0 → e a₁ = e a₂ → a₁ = a₂)
    (hg_nn : ∀ b ∈ t, 0 ≤ g b)
    (hfg : ∀ a ∈ s, f a ≠ 0 → f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  set s' := s.filter (fun a => f a ≠ 0)
  have h1 : ∑ a ∈ s, f a = ∑ a ∈ s', f a :=
    (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
  rw [h1]
  have h2 : ∑ a ∈ s', f a ≤ ∑ a ∈ s', g (e a) :=
    Finset.sum_le_sum fun a ha => hfg a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have h3 : ∑ a ∈ s', g (e a) = ∑ b ∈ s'.image e, g b := by
    rw [Finset.sum_image]
    intro a₁ ha₁ a₂ ha₂ heq
    exact he_inj a₁ (Finset.mem_filter.mp ha₁).1 (Finset.mem_filter.mp ha₁).2
      a₂ (Finset.mem_filter.mp ha₂).1 (Finset.mem_filter.mp ha₂).2 heq
  have hsub : s'.image e ⊆ t := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact he_maps a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  exact h2.trans (h3.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hg_nn b hb))

private lemma shifted_divFn_fixed_k_le {N k : ℕ} (hN : 1 ≤ N) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
        ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
  set R := Nat.sqrt (2 * N)
  have h1 : ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    refine mul_le_mul ?_ ?_ (divFn_nonneg _) (by positivity)
    · exact divFn_le_two_mul_small_divisors hm1 (Nat.sqrt_le_sqrt (by omega))
    · exact divFn_le_two_mul_small_divisors (by omega) (Nat.sqrt_le_sqrt (by omega))
  have h2 : ∑ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
      4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) := by
    have hre : ∀ m ∈ Finset.Icc 1 N,
        (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
        (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
        4 * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          if a ∣ m ∧ b ∣ m + k then (1 : ℝ) else 0 := by
      intro m _
      rw [show (2 * ∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
          (2 * ∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0) =
          4 * ((∑ a ∈ Finset.Icc 1 R, if a ∣ m then (1 : ℝ) else 0) *
            (∑ b ∈ Finset.Icc 1 R, if b ∣ m + k then (1 : ℝ) else 0)) by ring]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∣ m <;> by_cases hb : b ∣ m + k <;> simp [ha, hb]
    rw [Finset.sum_congr rfl hre, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finset.sum_boole]
  have h3 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ) ≤
      2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
    calc ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (((Finset.Icc 1 N).filter (fun m => a ∣ m ∧ b ∣ m + k)).card : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            (if Nat.gcd a b ∣ k then (N : ℝ) * (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) + 1 else 0) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          exact card_shifted_congruence_le (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
      _ ≤ ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            ((1 : ℝ) + (N : ℝ) * (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0)) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · ring_nf; exact le_rfl
          · norm_num
      _ = (R : ℝ) ^ 2 + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]
          simp [sq]
      _ ≤ 2 * (N : ℝ) + (N : ℝ) * ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
            if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0 := by
          gcongr
          have hRsq : R * R ≤ 2 * N := Nat.sqrt_le (2 * N)
          have hRsq' : (R : ℝ) ^ 2 ≤ 2 * (N : ℝ) := by
            rw [sq]; exact_mod_cast hRsq
          exact hRsq'
  have h4 : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
        (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) ≤
      (Real.log (2 * (N : ℝ)) + 1) ^ 2 * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
    set P := ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R)).filter (fun p => Nat.gcd p.1 p.2 ∣ k)
    set Q := k.divisors ×ˢ ((Finset.Icc 1 R) ×ˢ (Finset.Icc 1 R))
    have hLHS : ∑ a ∈ Finset.Icc 1 R, ∑ b ∈ Finset.Icc 1 R,
          (if Nat.gcd a b ∣ k then (Nat.gcd a b : ℝ) / ((a : ℝ) * (b : ℝ)) else 0) =
        ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    have hRHS : ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) =
        (∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ)) ^ 2 *
          ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) := by
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hinj : ∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ)) ≤
        ∑ q ∈ Q, ((1 : ℝ) / (q.1 : ℝ)) * ((1 : ℝ) / (q.2.1 : ℝ)) * ((1 : ℝ) / (q.2.2 : ℝ)) := by
      refine sum_le_sum_of_injOn (fun p => (Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2))) ?_ ?_ ?_ ?_
      · intro p hp _
        simp only [P, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨⟨ha1, haR⟩, ⟨hb1, hbR⟩⟩, hgk⟩
        have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
        have ha_div1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)) hg_pos
        have hb_div1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)) hg_pos
        exact ⟨⟨hgk, by omega⟩, ⟨⟨ha_div1, Nat.div_le_self p.1 _ |>.trans haR⟩,
          ⟨hb_div1, Nat.div_le_self p.2 _ |>.trans hbR⟩⟩⟩
      · intro p₁ hp₁ _ p₂ hp₂ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hg, ha', hb'⟩
        have h1a : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
        have h2a : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
        have h1b : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
        have h2b : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
        ext
        · rw [← h1a, ← h2a, ha', hg]
        · rw [← h1b, ← h2b, hb', hg]
      · intro q _
        positivity
      · intro p hp _
        simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
        have hg_pos : (0 : ℝ) < (Nat.gcd p.1 p.2 : ℝ) :=
          Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left p.2 (by omega))
        have ha_eq : (p.1 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)).symm
        have hb_eq : (p.2 : ℝ) = (Nat.gcd p.1 p.2 : ℝ) * ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)).symm
        have ha'_ne : ((p.1 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.1 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        have hb'_ne : ((p.2 / Nat.gcd p.1 p.2 : ℕ) : ℝ) ≠ 0 := by
          have : 0 < p.2 / Nat.gcd p.1 p.2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2))
              (Nat.gcd_pos_of_pos_left p.2 (by omega))
          positivity
        dsimp only
        rw [ha_eq, hb_eq]
        field_simp [hg_pos.ne', ha'_ne, hb'_ne]
        exact le_rfl
    rw [hLHS]
    refine hinj.trans ?_
    rw [hRHS]
    have hH_le : ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) ≤ Real.log (2 * (N : ℝ)) + 1 := by
      refine (harmonic_Icc_le_max R).trans ?_
      have hR_le : max (R : ℝ) 1 ≤ 2 * (N : ℝ) := by
        apply max_le
        · exact_mod_cast Nat.sqrt_le_self (2 * N)
        · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
      have hmax_pos : (0 : ℝ) < max (R : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      linarith [Real.log_le_log hmax_pos hR_le]
    have hH_nn : 0 ≤ ∑ a' ∈ Finset.Icc 1 R, (1 : ℝ) / (a' : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hg_nn : 0 ≤ ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH_nn hH_le 2) hg_nn
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma sum_inv_divisors_weighted_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) ≤
      2 * (Real.log (N : ℝ) + 1) := by
  have h1 : ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ) =
      ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
        ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hg_dvd, hk0⟩⟩
      have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hg_dvd (by omega)
      have hgN : g ≤ N := le_trans (Nat.le_of_dvd (by omega) hg_dvd) hkN
      exact ⟨⟨hg1, hgN⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd) hg1, Nat.div_le_div_right hkN⟩⟩
    · intro ⟨k₁, g₁⟩ hp₁ ⟨k₂, g₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hg, hdiv⟩
      subst hg
      have hk : k₁ = k₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hk
      rfl
    · intro ⟨g, r⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hg1, hgN⟩, ⟨hr1, hrN⟩⟩
      have hgr1 : 1 ≤ g * r := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have hgrN : g * r ≤ N := (Nat.mul_le_mul_left g hrN).trans (Nat.mul_div_le N g)
      refine ⟨⟨g * r, g⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hgr1, hgrN⟩, ⟨dvd_mul_right g r, by omega⟩⟩
      · simp [Nat.mul_div_cancel_left r (by omega : 0 < g)]
    · intro ⟨k, g⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      dsimp only
      rw [Nat.mul_div_cancel' hp.2.1]
  rw [h1]
  calc ∑ g ∈ Finset.Icc 1 N, ∑ r ∈ Finset.Icc 1 (N / g),
          ((1 : ℝ) / ((g * r : ℕ) : ℝ)) * ((1 : ℝ) / (g : ℝ))
      = ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 (N / g), (1 : ℝ) / (r : ℝ) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Nat.cast_mul]; ring
    _ ≤ ∑ g ∈ Finset.Icc 1 N, ((1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        refine Finset.sum_le_sum fun g hg => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (harmonic_Icc_le_max (N / g)).trans ?_
        have hle : max ((N / g : ℕ) : ℝ) 1 ≤ (N : ℝ) := by
          apply max_le
          · exact_mod_cast Nat.div_le_self N g
          · exact_mod_cast hN
        have hpos : (0 : ℝ) < max ((N / g : ℕ) : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        linarith [Real.log_le_log hpos hle]
    _ = (∑ g ∈ Finset.Icc 1 N, (1 : ℝ) / (g : ℝ) ^ 2) * (Real.log (N : ℝ) + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (Real.log (N : ℝ) + 1) := by
        have hlog_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
          have := Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN)
          linarith
        exact mul_le_mul_of_nonneg_right (inv_sq_sum_le_two N) hlog_nn

private lemma shifted_divFn_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) ≤
      16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  calc ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)
      ≤ ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
          (8 * (N : ℝ) + 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
            ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := Finset.mem_Icc.mp hk
        exact mul_le_mul_of_nonneg_left (shifted_divFn_fixed_k_le hN hk'.1 hk'.2) (by positivity)
    _ = 8 * (N : ℝ) * (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 *
          (∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ g ∈ k.divisors, (1 : ℝ) / (g : ℝ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) +
        4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 * (2 * (Real.log (N : ℝ) + 1)) := by
        gcongr
        · exact harmonic_Icc_le N hN
        · exact sum_inv_divisors_weighted_le hN
    _ ≤ 16 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        set L := Real.log (2 * (N : ℝ)) + 1
        have hL_ge1 : 1 ≤ L := hlog_ge1
        have hL_sq : 1 ≤ L ^ 2 := by nlinarith
        have hL_le3 : L ≤ L ^ 3 := by nlinarith
        have hA : 8 * (N : ℝ) * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : Real.log (N : ℝ) + 1 ≤ L ^ 3 := hlogN_le.trans hL_le3
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
        have hB : 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) ≤ 8 * (N : ℝ) * L ^ 3 := by
          have h1 : 8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) ≤ 8 * (N : ℝ) * L ^ 2 * L :=
            mul_le_mul_of_nonneg_left hlogN_le (by positivity)
          linarith [show 4 * (N : ℝ) * L ^ 2 * (2 * (Real.log (N : ℝ) + 1)) =
            8 * (N : ℝ) * L ^ 2 * (Real.log (N : ℝ) + 1) by ring,
            show 8 * (N : ℝ) * L ^ 2 * L = 8 * (N : ℝ) * L ^ 3 by ring]
        linarith

private noncomputable def dirTerm (n : ℕ) (t : ℝ) : ℂ :=
  ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (t : ℂ))

private lemma dirTerm_eq_exp {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    dirTerm n t = ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) := by
  unfold dirTerm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [Complex.cpow_def_of_ne_zero hn_ne, hlogn]
  have hexp_arg : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
      (((-(1 / 2 : ℝ) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (-(1 / 2 : ℝ) * Real.log (n : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
    congr 1; ring
  rw [hsqrt]
  push_cast
  ring

private lemma continuous_dirTerm {n : ℕ} (hn : 1 ≤ n) : Continuous (dirTerm n) := by
  have heq : dirTerm n = fun t : ℝ => ((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) :=
    funext (dirTerm_eq_exp hn)
  rw [heq]
  fun_prop

private lemma dirTerm_mul_star {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℝ) :
    dirTerm m t * star (dirTerm n t) =
      ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
  rw [dirTerm_eq_exp hm, dirTerm_eq_exp hn, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hexp : Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  rw [show ((divFn m / Real.sqrt (m : ℝ) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
      (((divFn n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) =
      (((divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * ((Real.log (m : ℝ) * t : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((Real.log (n : ℝ) * t : ℝ) : ℂ))) by push_cast; ring]
  rw [hexp, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m)]
  congr 1; push_cast; ring

private lemma norm_integral_cexp_linear_le {a b ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in a..b, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))‖ ≤ 2 / |ω| := by
  let F : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) / (Complex.I * (ω : ℂ))
  have hIω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hF : ∀ t ∈ Set.uIcc a b, HasDerivAt F (Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * ((ω * u : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have hmul : HasDerivAt (fun u : ℝ => ((ω * u : ℝ) : ℂ)) (ω : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul ω).ofReal_comp
      exact hmul.const_mul Complex.I
    have h2 := h1.cexp.div_const (Complex.I * (ω : ℂ))
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hIω]
  have hcont : Continuous (fun t : ℝ => Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable a b)]
  dsimp [F]
  rw [← sub_div, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have hnorm1 : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
    intro r
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp
  calc ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ)) - Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖
      ≤ ‖Complex.exp (Complex.I * ((ω * b : ℝ) : ℂ))‖ +
        ‖Complex.exp (Complex.I * ((ω * a : ℝ) : ℂ))‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm1, hnorm1]; norm_num

private lemma offDiag_sum_bound {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    let N := ⌊T / (2 * Real.pi)⌋₊
    |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0| ≤
      200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 := by
  intro N
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.floor_eq_zero.mp h0
    have : (1 : ℝ) ≤ T / (2 * Real.pi) := (one_le_div h2pi).mpr hT
    linarith)
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  
  have hsym : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| =
      |∫ t in (max (2 * Real.pi * (n : ℝ)) (2 * Real.pi * (m : ℝ)))..T,
        (dirTerm n t * star (dirTerm m t)).re| := by
    intro m n _ _
    rw [max_comm]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hconj : (dirTerm m t * star (dirTerm n t)).re =
        (star (dirTerm m t * star (dirTerm n t))).re := by
      simp
    rw [hconj, star_mul', star_star, mul_comm]
  have htri : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      if m ≠ n then
        ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
          (dirTerm m t * star (dirTerm n t)).re
      else 0| ≤
      2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m < n then
          |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re|
        else 0 := by
    have h1 : |∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _)
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          |if m ≠ n then
            ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re
          else 0| =
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if n < m then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · simp [hlt, hlt.ne, hlt.not_gt]
      · simp
      · simp [hgt, hgt.ne', hgt.not_gt]
    have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if n < m then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      by_cases h : m < n
      · simp only [if_pos h]
        exact hsym n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1
      · simp [h]
    linarith
  
  have hpair : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, m < n →
      |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| ≤
      (if 2 * m ≤ n then 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) else 0) +
      (if n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
    intro m hm n hn hlt
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) - Real.log (m : ℝ) :=
      sub_pos.mpr (Real.log_lt_log hm_pos (by exact_mod_cast hlt))
    have hre_le : |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
        (dirTerm m t * star (dirTerm n t)).re| ≤
        (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
          (2 / (Real.log (n : ℝ) - Real.log (m : ℝ))) := by
      set a := max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ))
      have hC : ∫ t in a..T, (dirTerm m t * star (dirTerm n t)).re =
          (∫ t in a..T, dirTerm m t * star (dirTerm n t)).re := by
        have hcont : Continuous (fun t => dirTerm m t * star (dirTerm n t)) :=
          (continuous_dirTerm hm1).mul (continuous_star.comp (continuous_dirTerm hn1))
        exact Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable a T)
      rw [hC]
      refine (Complex.abs_re_le_norm _).trans ?_
      have heq : (fun t => dirTerm m t * star (dirTerm n t)) =
          fun t => ((divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((Real.log (n : ℝ) - Real.log (m : ℝ)) * t : ℝ) : ℂ)) :=
        funext (dirTerm_mul_star hm1 hn1)
      rw [heq, intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb := norm_integral_cexp_linear_le (a := a) (b := T) hlog_pos.ne'
      rwa [abs_of_pos hlog_pos] at hb
    refine hre_le.trans ?_
    by_cases h2m : 2 * m ≤ n
    · simp only [if_pos h2m, if_neg (by omega : ¬ n < 2 * m), add_zero]
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne']
        have h1 : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; exact_mod_cast h2m
        linarith [Real.log_le_log two_pos h1, Real.log_two_gt_d9]
      have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 := by
        rw [div_le_iff₀ hlog_pos]; linarith
      rw [Nat.cast_mul, Real.sqrt_mul hm_pos.le]
      calc (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) *
            (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
          ≤ (divFn m * divFn n / (Real.sqrt (m : ℝ) * Real.sqrt (n : ℝ))) * 4 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = 4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) := by ring
    · have hlt2m : n < 2 * m := by omega
      simp only [if_neg h2m, if_pos hlt2m, zero_add]
      set k : ℕ := n - m
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm : k < m := by omega
      have hn_eq : (n : ℝ) = (m : ℝ) + (k : ℝ) := by
        have : n = m + k := by omega
        exact_mod_cast this
      have hlog_ge : (k : ℝ) / (2 * (m : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div hn_pos.ne' hm_pos.ne', hn_eq, add_div, div_self hm_pos.ne']
        set x : ℝ := (k : ℝ) / (m : ℝ)
        have hx_le1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hm_pos]; exact_mod_cast hkm.le
        have hx_nn : 0 ≤ x := by positivity
        have hexp : 1 / (1 + x) ≤ Real.exp (-(x / (1 + x))) := by
          have h := Real.add_one_le_exp (-(x / (1 + x)))
          have heq : -(x / (1 + x)) + 1 = 1 / (1 + x) := by
            field_simp [show (1 + x) ≠ 0 by linarith]; ring
          linarith
        have hlog := Real.log_le_log (by positivity : 0 < 1 / (1 + x)) hexp
        rw [Real.log_div one_ne_zero (by linarith : 1 + x ≠ 0), Real.log_one, zero_sub,
          Real.log_exp] at hlog
        have h2 : x / 2 ≤ x / (1 + x) := by
          rw [div_le_div_iff₀ two_pos (by linarith : 0 < 1 + x)]; nlinarith
        dsimp [x] at h2 ⊢
        linarith [show (k : ℝ) / (m : ℝ) / 2 = (k : ℝ) / (2 * (m : ℝ)) by ring]
      have hfrac : 2 / (Real.log (n : ℝ) - Real.log (m : ℝ)) ≤ 4 * (m : ℝ) / (k : ℝ) := by
        calc 2 / (Real.log (n : ℝ) - Real.log (m : ℝ))
            ≤ 2 / ((k : ℝ) / (2 * (m : ℝ))) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) hlog_ge
          _ = 4 * (m : ℝ) / (k : ℝ) := by field_simp [hk_pos.ne', hm_pos.ne']; ring
      have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((m * n : ℕ) : ℝ) := by
        rw [Real.le_sqrt hm_pos.le (by positivity)]
        have : m * m ≤ m * n := Nat.mul_le_mul_left m hlt.le
        rw [sq]; exact_mod_cast this
      calc (divFn m * divFn n / Real.sqrt ((m * n : ℕ) : ℝ)) *
            (2 / (Real.log (n : ℝ) - Real.log (m : ℝ)))
          ≤ (divFn m * divFn n / (m : ℝ)) * (4 * (m : ℝ) / (k : ℝ)) := by
            refine mul_le_mul ?_ hfrac (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (mul_nonneg (divFn_nonneg m) (divFn_nonneg n))
              hm_pos hsqrt_ge
        _ = 4 * divFn m * divFn n / (k : ℝ) := by field_simp [hm_pos.ne', hk_pos.ne']
  
  have hsum_le : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m < n then
          |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
            (dirTerm m t * star (dirTerm n t)).re|
        else 0) ≤
      (4 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2) +
      (4 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k)) := by
    have hstep1 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (if m < n then
            |∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..T,
              (dirTerm m t * star (dirTerm n t)).re|
          else 0) ≤
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ))) +
        (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m < n ∧ n < 2 * m then 4 * divFn m * divFn n / ((n - m : ℕ) : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      by_cases hlt : m < n
      · rw [if_pos hlt]
        refine (hpair m hm n hn hlt).trans ?_
        apply add_le_add
        · split_ifs
          · exact le_rfl
          · positivity
        · by_cases h2 : n < 2 * m
          · simp [hlt, h2]
          · simp [hlt, h2]
      · rw [if_neg hlt]
        have hnot : ¬ (m < n ∧ n < 2 * m) := fun h => hlt h.1
        rw [if_neg hnot, add_zero]
        positivity
    refine hstep1.trans (add_le_add ?_ ?_)
    · have heq : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          4 * (divFn m / Real.sqrt (m : ℝ)) * (divFn n / Real.sqrt (n : ℝ)) =
          4 * (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      exact le_of_eq heq
    · 
      rw [← Finset.sum_product']
      have hRHS : 4 * ∑ k ∈ Finset.Icc 1 N, ((1 : ℝ) / (k : ℝ)) *
            ∑ m ∈ Finset.Icc 1 N, divFn m * divFn (m + k) =
          ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
            4 * divFn p.2 * divFn (p.2 + p.1) / (p.1 : ℝ) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hRHS]
      refine sum_le_sum_of_injOn (fun p => (p.2 - p.1, p.1)) ?_ ?_ ?_ ?_
      · intro p hp hne
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        have hcond : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        exact ⟨⟨by omega, by omega⟩, hp.1⟩
      · intro p₁ _ hne₁ p₂ _ hne₂ heq
        have hc₁ : p₁.1 < p₁.2 ∧ p₁.2 < 2 * p₁.1 := by
          by_contra hc; simp [hc] at hne₁
        have hc₂ : p₂.1 < p₂.2 ∧ p₂.2 < 2 * p₂.1 := by
          by_contra hc; simp [hc] at hne₂
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro p _
        positivity
      · intro p _ hne
        have hc : p.1 < p.2 ∧ p.2 < 2 * p.1 := by
          by_contra hc; simp [hc] at hne
        rw [if_pos hc]
        dsimp only
        rw [Nat.add_sub_of_le hc.1.le]
  have hlog_ge1 : 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    linarith [Real.log_nonneg this]
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ Real.log (2 * (N : ℝ)) + 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [Real.log_le_log hN_pos (show (N : ℝ) ≤ 2 * (N : ℝ) by linarith)]
  have hb1 : (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2 ≤
      4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by
    have h1 := sum_divFn_div_sqrt_le hN1
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h2 : ∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ) ≤
        2 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) := by
      refine h1.trans (mul_le_mul_of_nonneg_left hlogN_le (by positivity))
    calc (∑ n ∈ Finset.Icc 1 N, divFn n / Real.sqrt (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1)) ^ 2 :=
          pow_le_pow_left₀ hnn h2 2
      _ = 4 * (Real.sqrt (N : ℝ) ^ 2) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by ring
      _ = 4 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 2 := by rw [Real.sq_sqrt hN_nn]
  have hb2 := shifted_divFn_sum_le hN1
  nlinarith
section DiagAndIntegral

open scoped Pointwise

private lemma divFn_mul_le (a b : ℕ) : divFn (a * b) ≤ divFn a * divFn b := by
  have h : (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
    rw [Nat.divisors_mul]
    exact Finset.card_mul_le
  rw [divFn_eq_card_divisors, divFn_eq_card_divisors, divFn_eq_card_divisors]
  exact_mod_cast h

private lemma sum_divFn_div_self_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, divFn n / (n : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 2 := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, divFn n / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * ((1 : ℝ) / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, sum_divFn_eq_double_sum (fun n => (1 : ℝ) / (n : ℝ))]
  have hsub : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / ((a * b : ℕ) : ℝ) ≤
        ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) := by
    intro a _
    have h1 : ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / ((a * b : ℕ) : ℝ) ≤
        ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((a * b : ℕ) : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro b hb
      rw [Finset.mem_Icc] at hb ⊢
      exact ⟨hb.1, hb.2.trans (Nat.div_le_self N a)⟩
    refine h1.trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Nat.cast_mul, one_div, mul_inv]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / ((a * b : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) :=
        Finset.sum_le_sum hsub
    _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, sq]
    _ ≤ (Real.log (N : ℝ) + 1) ^ 2 := by
        have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact pow_le_pow_left₀ hnn (harmonic_Icc_le N hN) 2

private lemma sum_divFn_sq_div_self_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divFn n) ^ 2 / (n : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ 4 := by
  have hrw : ∑ n ∈ Finset.Icc 1 N, (divFn n) ^ 2 / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, divFn n * (divFn n / (n : ℝ)) := by
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, sum_divFn_eq_double_sum (fun n => divFn n / (n : ℝ))]
  have hsub : ∀ a ∈ Finset.Icc 1 N,
      ∑ b ∈ Finset.Icc 1 (N / a), divFn (a * b) / ((a * b : ℕ) : ℝ) ≤
        (divFn a / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 N, divFn b / (b : ℝ) := by
    intro a _
    have h1 : ∑ b ∈ Finset.Icc 1 (N / a), divFn (a * b) / ((a * b : ℕ) : ℝ) ≤
        ∑ b ∈ Finset.Icc 1 (N / a), (divFn a / (a : ℝ)) * (divFn b / (b : ℝ)) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hmul := divFn_mul_le a b
      have hden : (0 : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_nonneg _
      calc divFn (a * b) / ((a * b : ℕ) : ℝ)
          ≤ (divFn a * divFn b) / ((a * b : ℕ) : ℝ) := div_le_div_of_nonneg_right hmul hden
        _ = (divFn a / (a : ℝ)) * (divFn b / (b : ℝ)) := by
            simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
            ring
    have h2 : ∑ b ∈ Finset.Icc 1 (N / a), (divFn a / (a : ℝ)) * (divFn b / (b : ℝ)) ≤
        ∑ b ∈ Finset.Icc 1 N, (divFn a / (a : ℝ)) * (divFn b / (b : ℝ)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ =>
        mul_nonneg (div_nonneg (divFn_nonneg a) (Nat.cast_nonneg a))
          (div_nonneg (divFn_nonneg b) (Nat.cast_nonneg b)))
      intro b hb
      rw [Finset.mem_Icc] at hb ⊢
      exact ⟨hb.1, hb.2.trans (Nat.div_le_self N a)⟩
    exact h1.trans (h2.trans_eq (Finset.mul_sum _ _ _).symm)
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), divFn (a * b) / ((a * b : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divFn a / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 N, divFn b / (b : ℝ) :=
        Finset.sum_le_sum hsub
    _ = (∑ a ∈ Finset.Icc 1 N, divFn a / (a : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, sq]
    _ ≤ ((Real.log (N : ℝ) + 1) ^ 2) ^ 2 := by
        have hnn : 0 ≤ ∑ a ∈ Finset.Icc 1 N, divFn a / (a : ℝ) :=
          Finset.sum_nonneg fun a _ => div_nonneg (divFn_nonneg a) (Nat.cast_nonneg a)
        exact pow_le_pow_left₀ hnn (sum_divFn_div_self_le hN) 2
    _ = (Real.log (N : ℝ) + 1) ^ 4 := by ring

private lemma dirichletPoly_eq_sum_Icc (M : ℕ) (t : ℝ) :
    P90.dirichletPoly M t = ∑ n ∈ Finset.Icc 1 M, dirTerm n t := by
  induction M with
  | zero =>
    simp [P90.dirichletPoly]
  | succ m ih =>
    rw [P90.dirichletPoly, Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega)]
    change P90.dirichletPoly m t +
        (P90.divisorCoeff (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) ^ (-P90.critical t) =
      (∑ n ∈ Finset.Icc 1 m, dirTerm n t) + dirTerm (m + 1) t
    rw [ih]
    congr 1
    have hcard : (ArithmeticFunction.sigma 0 (m + 1) : ℕ) = P90.divisorCoeff (m + 1) := by
      have h := divFn_eq_card_divisors (m + 1)
      dsimp [divFn, P90.divisorCoeff] at h ⊢
      exact_mod_cast h
    have hexp : -P90.critical t = -(1 / 2 : ℂ) - Complex.I * (t : ℂ) := by
      dsimp [P90.critical]
      ring
    dsimp [dirTerm]
    rw [hcard, hexp]

private lemma moving_integrable_local (g : ℕ → ℝ → ℝ) (hg : ∀ n, Continuous (g n))
    {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ => g ⌊t / L⌋₊ t) volume 0 T := by
  classical
  let N := ⌊T / L⌋₊
  let piece (j : ℕ) := {t : ℝ | ⌊t / L⌋₊ = j}
  have meas (j) : MeasurableSet (piece j) :=
    (measurableSet_singleton j).preimage
      (Nat.measurable_floor.comp (measurable_id.div_const L))
  have onepiece (j) : IntervalIntegrable ((piece j).indicator (g j)) volume 0 T := by
    rw [intervalIntegrable_iff]
    exact ((hg j).intervalIntegrable (μ := volume) 0 T).1.indicator (meas j) |>
      fun h => by simpa [Set.uIoc_of_le hT] using h
  apply (IntervalIntegrable.sum (Finset.range (N + 1)) (fun j _ => onepiece j)).congr
  intro t ht
  have hle : ⌊t / L⌋₊ ≤ N :=
    Nat.floor_mono (div_le_div_of_nonneg_right ((Set.uIoc_of_le hT ▸ ht).2) hL.le)
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⌊t / L⌋₊ (Finset.mem_range.mpr (by omega))]
  · simp [piece]
  · intro j _ hne
    exact Set.indicator_of_notMem (s := piece j) (a := t) (fun h => hne (Eq.symm h)) (g j)

private lemma moving_pair_integral_local (g : ℕ → ℕ → ℝ → ℝ)
    (hg : ∀ i ≥ 1, ∀ j ≥ 1, Continuous (g i j))
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) :
    (∫ t in (0 : ℝ)..T, ∑ i ∈ Finset.Icc 1 ⌊t / L⌋₊,
      ∑ j ∈ Finset.Icc 1 ⌊t / L⌋₊, g i j t) =
    ∑ i ∈ Finset.Icc 1 ⌊T / L⌋₊, ∑ j ∈ Finset.Icc 1 ⌊T / L⌋₊,
      ∫ t in (max (i : ℝ) j) * L..T, g i j t := by
  classical
  let S := Finset.Icc 1 ⌊T / L⌋₊
  let start (i j : ℕ) := max (i : ℝ) j * L
  let term (i j : ℕ) := (Set.Ici (start i j)).indicator (g i j)
  have hint (i) (hi : i ∈ S) (j) (hj : j ∈ S) (x y : ℝ) :
      IntervalIntegrable (term i j) volume x y := by
    rw [intervalIntegrable_iff]
    exact ((intervalIntegrable_iff.mp ((hg i (Finset.mem_Icc.mp hi).1 j
      (Finset.mem_Icc.mp hj).1).intervalIntegrable x y)).indicator measurableSet_Ici)
  have fixed (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      (∑ i ∈ Finset.Icc 1 ⌊t / L⌋₊, ∑ j ∈ Finset.Icc 1 ⌊t / L⌋₊, g i j t) =
      ∑ i ∈ S, ∑ j ∈ S, term i j t := by
    have eq : Finset.Icc 1 ⌊t / L⌋₊ = S.filter (fun i : ℕ => (i : ℝ) * L ≤ t) := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_Icc,
        Nat.le_floor_iff (div_nonneg ht.1 hL.le), Nat.le_floor_iff (div_nonneg hT hL.le),
        le_div_iff₀ hL]
      exact ⟨fun h => ⟨⟨h.1, h.2.trans ht.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [eq]
    simp_rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (i : ℝ) * L ≤ t
    · rw [if_pos hi]
      apply Finset.sum_congr rfl
      intro j _
      simp [term, start, Set.indicator, max_mul_of_nonneg _ _ hL.le, hi]
    · simp [hi, term, start, max_mul_of_nonneg _ _ hL.le]
  trans ∫ t in (0 : ℝ)..T, ∑ i ∈ S, ∑ j ∈ S, term i j t
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hT]
    exact fun t ht => fixed t ht
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum (fun j hj => hint i hi j hj 0 T)]
    apply Finset.sum_congr rfl
    intro j hj
    have hstart : 0 ≤ start i j := mul_nonneg (le_max_of_le_left (Nat.cast_nonneg _)) hL.le
    have hle : start i j ≤ T := by
      apply (le_div_iff₀ hL).mp
      exact max_le ((Nat.le_floor_iff (div_nonneg hT hL.le)).mp (Finset.mem_Icc.mp hi).2)
        ((Nat.le_floor_iff (div_nonneg hT hL.le)).mp (Finset.mem_Icc.mp hj).2)
    have hbefore : (∫ t in (0 : ℝ)..start i j, term i j t) = 0 := by
      trans ∫ _ in (0 : ℝ)..start i j, (0 : ℝ)
      swap
      · exact intervalIntegral.integral_zero
      apply intervalIntegral.integral_congr_Ioo_of_le hstart
      intro t ht
      exact Set.indicator_of_notMem (not_le.mpr ht.2) _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint i hi j hj 0 (start i j))
      (hint i hi j hj (start i j) T), hbefore, zero_add]
    apply intervalIntegral.integral_congr_Ioo_of_le hle
    intro t ht
    exact Set.indicator_of_mem ht.1.le _
  · intro i hi
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S (fun j hj => hint i hi j hj 0 T)

private lemma diag_term_local (n : ℕ) (hn : 0 < n) (t : ℝ) :
    ‖dirTerm n t‖ ^ 2 = (divFn n) ^ 2 / (n : ℝ) := by
  dsimp [dirTerm, divFn]
  rw [norm_mul, mul_pow, Complex.norm_natCast_cpow_of_pos hn, Complex.norm_natCast]
  have h : (-(1 / 2 : ℂ) - Complex.I * (t : ℂ)).re = -(1 / 2 : ℝ) := by norm_num
  rw [h, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num [div_eq_mul_inv, Real.rpow_neg_one]

private lemma expand_norm_sq_local (S : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ i ∈ S, a i‖ ^ 2 = (∑ i ∈ S, ‖a i‖ ^ 2) +
      (∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else (a i * star (a j)).re) := by
  have sq_eq (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  rw [sq_eq, ← Finset.sum_add_distrib]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.add_sum_erase _ _ hi]
  congr 1
  · exact (sq_eq _).symm
  · rw [← Finset.add_sum_erase _ _ hi]
    simp only [ite_true, zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (Finset.ne_of_mem_erase hj).symm]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem mainPoly_integrable {U : ℝ} (hU : 0 ≤ U) :
    IntervalIntegrable (fun t : ℝ => ‖P90.mainPoly t‖ ^ 2) volume 0 U := by
  have hcont : ∀ M : ℕ, Continuous (fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 M, dirTerm n t‖ ^ 2) := by
    intro M
    refine (Continuous.norm ?_).pow 2
    exact continuous_finsetSum _ fun n hn => continuous_dirTerm (Finset.mem_Icc.mp hn).1
  have hint := moving_integrable_local
    (fun M t => ‖∑ n ∈ Finset.Icc 1 M, dirTerm n t‖ ^ 2) hcont
    (by positivity : (0 : ℝ) < 2 * Real.pi) hU
  refine hint.congr fun t _ => ?_
  dsimp [P90.mainPoly, P90.cutoff]
  rw [dirichletPoly_eq_sum_Icc]

theorem integral_mainPoly_sq_le {U : ℝ} (hU : 8 ≤ U) :
    ∫ t in (0 : ℝ)..U, ‖P90.mainPoly t‖ ^ 2 ≤ 1616 * U * Real.log U ^ 4 := by
  have hU0 : 0 ≤ U := by linarith
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_le : 2 * Real.pi ≤ U := by linarith [Real.pi_lt_four]
  have h2pi_gt6 : 6 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  set N := ⌊U / (2 * Real.pi)⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt := Nat.floor_eq_zero.mp h0
    have hge : (1 : ℝ) ≤ U / (2 * Real.pi) := (one_le_div h2pi).mpr h2pi_le
    linarith)
  have hN_le_U6 : (N : ℝ) ≤ U / 6 := by
    have h1 : (N : ℝ) ≤ U / (2 * Real.pi) := Nat.floor_le (by positivity)
    have h2 : U / (2 * Real.pi) ≤ U / 6 :=
      div_le_div_of_nonneg_left hU0 (by norm_num) h2pi_gt6.le
    linarith
  have hlogU_ge1 : 1 ≤ Real.log U := by
    have hexp1 : Real.exp 1 ≤ U := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  let diagG : ℕ → ℝ → ℝ := fun M _ => ∑ i ∈ Finset.Icc 1 M, (divFn i) ^ 2 / (i : ℝ)
  let offPair : ℕ → ℕ → ℝ → ℝ := fun i j t =>
    if i = j then 0 else (dirTerm i t * star (dirTerm j t)).re
  let offG : ℕ → ℝ → ℝ := fun M t =>
    ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 M, offPair i j t
  have hOffPairCont : ∀ i ≥ 1, ∀ j ≥ 1, Continuous (offPair i j) := by
    intro i hi j hj
    by_cases hij : i = j
    · simpa [offPair, hij] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · simp only [offPair, if_neg hij]
      exact Complex.continuous_re.comp
        ((continuous_dirTerm hi).mul (continuous_star.comp (continuous_dirTerm hj)))
  have hDiagInt : IntervalIntegrable (fun t => diagG ⌊t / (2 * Real.pi)⌋₊ t) volume 0 U :=
    moving_integrable_local diagG (fun _ => continuous_const) h2pi hU0
  have hOffInt : IntervalIntegrable (fun t => offG ⌊t / (2 * Real.pi)⌋₊ t) volume 0 U := by
    refine moving_integrable_local offG (fun M => ?_) h2pi hU0
    exact continuous_finsetSum _ fun i hi =>
      continuous_finsetSum _ fun j hj =>
        hOffPairCont i (Finset.mem_Icc.mp hi).1 j (Finset.mem_Icc.mp hj).1
  have hSplitPt : ∀ t : ℝ, ‖P90.mainPoly t‖ ^ 2 =
      diagG ⌊t / (2 * Real.pi)⌋₊ t + offG ⌊t / (2 * Real.pi)⌋₊ t := by
    intro t
    dsimp [P90.mainPoly, P90.cutoff]
    rw [dirichletPoly_eq_sum_Icc, expand_norm_sq_local]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    exact diag_term_local i (Finset.mem_Icc.mp hi).1 t
  have hIntEq : (∫ t in (0 : ℝ)..U, ‖P90.mainPoly t‖ ^ 2) =
      (∫ t in (0 : ℝ)..U, diagG ⌊t / (2 * Real.pi)⌋₊ t) +
      (∫ t in (0 : ℝ)..U, offG ⌊t / (2 * Real.pi)⌋₊ t) := by
    simp_rw [hSplitPt]
    exact intervalIntegral.integral_add hDiagInt hOffInt
  have hDiagBnd : ∫ t in (0 : ℝ)..U, diagG ⌊t / (2 * Real.pi)⌋₊ t ≤
      16 * U * Real.log U ^ 4 := by
    have hpt : ∀ t ∈ Set.Icc 0 U,
        diagG ⌊t / (2 * Real.pi)⌋₊ t ≤ 16 * Real.log U ^ 4 := by
      intro t ht
      have hsub : diagG ⌊t / (2 * Real.pi)⌋₊ t ≤ diagG N t := by
        dsimp [diagG]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
        intro i hi
        rw [Finset.mem_Icc] at hi ⊢
        refine ⟨hi.1, hi.2.trans ?_⟩
        exact Nat.floor_mono (div_le_div_of_nonneg_right ht.2 h2pi.le)
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogN : Real.log (N : ℝ) + 1 ≤ 2 * Real.log U := by
        have h1 : Real.log (N : ℝ) ≤ Real.log U := Real.log_le_log hNpos (by linarith)
        linarith
      have hlogN_nn : 0 ≤ Real.log (N : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith [Real.log_nonneg h1]
      have hpow : (Real.log (N : ℝ) + 1) ^ 4 ≤ 16 * Real.log U ^ 4 := by
        calc (Real.log (N : ℝ) + 1) ^ 4 ≤ (2 * Real.log U) ^ 4 :=
              pow_le_pow_left₀ hlogN_nn hlogN 4
          _ = 16 * Real.log U ^ 4 := by ring
      exact hsub.trans ((sum_divFn_sq_div_self_le hN1).trans hpow)
    calc ∫ t in (0 : ℝ)..U, diagG ⌊t / (2 * Real.pi)⌋₊ t
        ≤ ∫ _t in (0 : ℝ)..U, (16 * Real.log U ^ 4) :=
          intervalIntegral.integral_mono_on hU0 hDiagInt intervalIntegrable_const hpt
      _ = 16 * U * Real.log U ^ 4 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hOffBnd : ∫ t in (0 : ℝ)..U, offG ⌊t / (2 * Real.pi)⌋₊ t ≤
      1600 * U * Real.log U ^ 4 := by
    have hPairEq := moving_pair_integral_local offPair hOffPairCont hU0 h2pi
    dsimp [offG]
    rw [hPairEq]
    have hSumRw : (∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        ∫ t in (max (i : ℝ) j) * (2 * Real.pi)..U, offPair i j t) =
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        if m ≠ n then
          ∫ t in (max (2 * Real.pi * (m : ℝ)) (2 * Real.pi * (n : ℝ)))..U,
            (dirTerm m t * star (dirTerm n t)).re
        else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij
        simp [offPair]
      · rw [if_pos hij]
        have hmax : (max (i : ℝ) j) * (2 * Real.pi) =
            max (2 * Real.pi * (i : ℝ)) (2 * Real.pi * (j : ℝ)) := by
          rw [max_mul_of_nonneg _ _ h2pi.le, mul_comm (i : ℝ), mul_comm (j : ℝ)]
        rw [hmax]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [offPair, hij]
    rw [hSumRw]
    have hoff := (le_abs_self _).trans (offDiag_sum_bound h2pi_le)
    have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      linarith
    have hlog2N : Real.log (2 * (N : ℝ)) + 1 ≤ 2 * Real.log U := by
      have h1 : Real.log (2 * (N : ℝ)) ≤ Real.log U := Real.log_le_log h2N_pos (by linarith)
      linarith
    have hlog2N_nn : 0 ≤ Real.log (2 * (N : ℝ)) + 1 := by
      have : (1 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        linarith
      linarith [Real.log_nonneg this]
    have hcube : (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ 8 * Real.log U ^ 4 := by
      have h1 : (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤ (2 * Real.log U) ^ 3 :=
        pow_le_pow_left₀ hlog2N_nn hlog2N 3
      have h2 : (2 * Real.log U) ^ 3 = 8 * Real.log U ^ 3 := by ring
      have h3 : 8 * Real.log U ^ 3 ≤ 8 * Real.log U ^ 4 := by
        have hnn : 0 ≤ 8 * Real.log U ^ 3 := by positivity
        nlinarith
      linarith
    have hprod : 200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤
        1600 * U * Real.log U ^ 4 := by
      have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have h1 : 200 * (N : ℝ) * (Real.log (2 * (N : ℝ)) + 1) ^ 3 ≤
          (200 * U) * (8 * Real.log U ^ 4) :=
        mul_le_mul (by linarith) hcube (by positivity) (by positivity)
      linarith
    exact hoff.trans hprod
  linarith

end DiagAndIntegral

end ZetaMomentsH2Proof

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1

open Complex Filter Real MeasureTheory Set
open scoped ComplexConjugate

lemma global_afe_bound : P90.GlobalBound := by
  apply P90.globalBound_of_weight_transition
  refine ⟨P90.weightTransitionConstant, P90.weightTransitionConstant_nonneg, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16384 : ℝ)] with t ht
  exact fun n hn => P90.smoothingWeight_transition_le ht hn

lemma cont_zeta4 :
    Continuous (fun t : ℝ => ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4) := by
  refine (Continuous.norm ?_).pow 4
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
  intro h
  have hr := congrArg Complex.re h
  norm_num at hr

lemma log_pow_four_le_rpow {U η : ℝ} (hU : 1 ≤ U) (hη : 0 < η) :
    Real.log U ^ 4 ≤ (4 / η) ^ 4 * U ^ η := by
  have hUpos : 0 < U := by linarith
  have hlog_nn : 0 ≤ Real.log U := Real.log_nonneg hU
  set δ : ℝ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hexp : Real.log U * δ ≤ U ^ δ := by
    rw [Real.rpow_def_of_pos hUpos]
    have h1 := Real.add_one_le_exp (Real.log U * δ)
    linarith
  have hlog_le : Real.log U ≤ (4 / η) * U ^ δ := by
    have h1 : Real.log U ≤ U ^ δ / δ := (le_div_iff₀ hδ).mpr hexp
    have h2 : U ^ δ / δ = (4 / η) * U ^ δ := by
      dsimp [δ]
      field_simp [hη.ne']
    rwa [h2] at h1
  calc Real.log U ^ 4
      ≤ ((4 / η) * U ^ δ) ^ 4 := pow_le_pow_left₀ hlog_nn hlog_le 4
    _ = (4 / η) ^ 4 * (U ^ δ) ^ 4 := by ring
    _ = (4 / η) ^ 4 * U ^ η := by
        rw [← Real.rpow_natCast (U ^ δ) 4, ← Real.rpow_mul hUpos.le]
        congr 2
        dsimp [δ]
        norm_num

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  obtain ⟨CE, hCE_nn, hCE⟩ :=
    OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1.global_afe_bound
  intro η hη
  refine ⟨(12928 + 2 * CE ^ 2 + 1) * (4 / η) ^ 4 * (4 : ℝ) ^ (1 + η), by positivity, ?_⟩
  intro T hT
  have hTpos : 0 < T := by linarith
  set U : ℝ := 4 * T with hUdef
  have hU8 : 8 ≤ U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hU0 : 0 ≤ U := by linarith
  have h3T0 : 0 ≤ 3 * T := by linarith
  have h3TU : 3 * T ≤ U := by linarith
  let f : ℝ → ℝ := fun t => ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ ^ 4
  have hfCont : Continuous f :=
    OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1.cont_zeta4
  have hMonoU : ∫ t in (0 : ℝ)..(3 * T), f t ≤ ∫ t in (0 : ℝ)..U, f t := by
    have hsplit : (∫ t in (0 : ℝ)..(3 * T), f t) + (∫ t in (3 * T)..U, f t) =
        ∫ t in (0 : ℝ)..U, f t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hfCont.intervalIntegrable (μ := MeasureTheory.volume) 0 (3 * T))
        (hfCont.intervalIntegrable (μ := MeasureTheory.volume) (3 * T) U)
    have htail : 0 ≤ ∫ t in (3 * T)..U, f t :=
      intervalIntegral.integral_nonneg h3TU (fun t _ => by dsimp [f]; positivity)
    linarith
  have hlogU_ge1 : 1 ≤ Real.log U := by
    have hexp1 : Real.exp 1 ≤ U := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    rwa [Real.log_exp] at h
  have hPt : ∀ t ∈ Set.Icc 0 U,
      f t ≤ 8 * ‖P90.mainPoly t‖ ^ 2 + 2 * CE ^ 2 * Real.log U ^ 2 := by
    intro t ht
    have hcrit : (1 / 2 : ℂ) + Complex.I * (t : ℂ) = P90.critical t := rfl
    have hf_sq : f t = ‖riemannZeta (P90.critical t) ^ 2‖ ^ 2 := by
      dsimp [f]
      rw [hcrit, norm_pow]
      ring
    let M : ℂ := P90.mainPoly t + P90.gammaRatio t ^ 2 * starRingEnd ℂ (P90.mainPoly t)
    have hdecomp : riemannZeta (P90.critical t) ^ 2 = M + P90.error t := by
      dsimp [M, P90.error]
      ring
    have hM_le : ‖M‖ ≤ 2 * ‖P90.mainPoly t‖ := by
      calc ‖M‖
          ≤ ‖P90.mainPoly t‖ + ‖P90.gammaRatio t ^ 2 * starRingEnd ℂ (P90.mainPoly t)‖ :=
            norm_add_le _ _
        _ = ‖P90.mainPoly t‖ + ‖P90.mainPoly t‖ := by
            rw [P90.norm_gammaRatio_pow_mul_conj t 2 (P90.mainPoly t)]
        _ = 2 * ‖P90.mainPoly t‖ := by ring
    have hmax_le : max 3 t ≤ U := max_le (by linarith) ht.2
    have hmax_pos : (0 : ℝ) < max 3 t := lt_of_lt_of_le (by norm_num) (le_max_left 3 t)
    have hErr_le : ‖P90.error t‖ ≤ CE * Real.log U := by
      refine (hCE t ht.1).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hmax_pos hmax_le) hCE_nn
    have hZ2_le : ‖riemannZeta (P90.critical t) ^ 2‖ ≤
        2 * ‖P90.mainPoly t‖ + CE * Real.log U := by
      rw [hdecomp]
      exact (norm_add_le M (P90.error t)).trans (add_le_add hM_le hErr_le)
    rw [hf_sq]
    have hsq1 : ‖riemannZeta (P90.critical t) ^ 2‖ ^ 2 ≤
        (2 * ‖P90.mainPoly t‖ + CE * Real.log U) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hZ2_le 2
    have hsq2 : (2 * ‖P90.mainPoly t‖ + CE * Real.log U) ^ 2 ≤
        8 * ‖P90.mainPoly t‖ ^ 2 + 2 * CE ^ 2 * Real.log U ^ 2 := by
      nlinarith [sq_nonneg (2 * ‖P90.mainPoly t‖ - CE * Real.log U)]
    exact hsq1.trans hsq2
  have hMainInt : IntervalIntegrable (fun t : ℝ => ‖P90.mainPoly t‖ ^ 2) MeasureTheory.volume 0 U :=
    ZetaMomentsH2Proof.mainPoly_integrable hU0
  have hConstInt : IntervalIntegrable (fun _t : ℝ => 2 * CE ^ 2 * Real.log U ^ 2)
      MeasureTheory.volume 0 U :=
    intervalIntegrable_const
  have hRhsInt : IntervalIntegrable
      (fun t : ℝ => 8 * ‖P90.mainPoly t‖ ^ 2 + 2 * CE ^ 2 * Real.log U ^ 2)
      MeasureTheory.volume 0 U :=
    (hMainInt.const_mul 8).add hConstInt
  have hIntU : ∫ t in (0 : ℝ)..U, f t ≤
      (12928 + 2 * CE ^ 2 + 1) * U * Real.log U ^ 4 := by
    have h1 : ∫ t in (0 : ℝ)..U, f t ≤
        ∫ t in (0 : ℝ)..U, (8 * ‖P90.mainPoly t‖ ^ 2 + 2 * CE ^ 2 * Real.log U ^ 2) :=
      intervalIntegral.integral_mono_on hU0
        (hfCont.intervalIntegrable (μ := MeasureTheory.volume) 0 U) hRhsInt hPt
    rw [intervalIntegral.integral_add (hMainInt.const_mul 8) hConstInt,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
    have hMainBnd := ZetaMomentsH2Proof.integral_mainPoly_sq_le hU8
    have hLog24 : Real.log U ^ 2 ≤ Real.log U ^ 4 := by
      nlinarith [sq_nonneg (Real.log U ^ 2 - 1), sq_nonneg (Real.log U - 1)]
    have hErrTerm : (U - 0) * (2 * CE ^ 2 * Real.log U ^ 2) ≤
        2 * CE ^ 2 * U * Real.log U ^ 4 := by
      have hnn : 0 ≤ 2 * CE ^ 2 * U := by positivity
      nlinarith
    have hExtra : 0 ≤ U * Real.log U ^ 4 := by positivity
    nlinarith
  have hLogPow :=
    OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1.log_pow_four_le_rpow
      hU1 hη
  have hURpow : U * U ^ η = (4 : ℝ) ^ (1 + η) * T ^ (1 + η) := by
    have hUpos : 0 < U := by linarith
    calc U * U ^ η
        = U ^ (1 : ℝ) * U ^ η := by rw [Real.rpow_one]
      _ = U ^ (1 + η) := (Real.rpow_add hUpos 1 η).symm
      _ = (4 * T) ^ (1 + η) := rfl
      _ = (4 : ℝ) ^ (1 + η) * T ^ (1 + η) := Real.mul_rpow (by norm_num) hTpos.le
  calc ∫ t in (0 : ℝ)..(3 * T), f t
      ≤ ∫ t in (0 : ℝ)..U, f t := hMonoU
    _ ≤ (12928 + 2 * CE ^ 2 + 1) * U * Real.log U ^ 4 := hIntU
    _ ≤ (12928 + 2 * CE ^ 2 + 1) * U * ((4 / η) ^ 4 * U ^ η) := by
        refine mul_le_mul_of_nonneg_left hLogPow ?_
        positivity
    _ = (12928 + 2 * CE ^ 2 + 1) * (4 / η) ^ 4 * (U * U ^ η) := by ring
    _ = (12928 + 2 * CE ^ 2 + 1) * (4 / η) ^ 4 * (4 : ℝ) ^ (1 + η) * T ^ (1 + η) := by
        rw [hURpow]
        ring
