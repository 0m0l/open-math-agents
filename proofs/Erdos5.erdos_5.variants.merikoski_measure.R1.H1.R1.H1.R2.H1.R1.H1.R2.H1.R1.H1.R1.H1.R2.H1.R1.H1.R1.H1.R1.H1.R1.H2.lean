import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Filter Real Finset
open scoped Topology BigOperators

lemma factor_bound {d' : ℕ} [NeZero d'] (ψ : DirichletCharacter ℂ d') (p : ℕ) (hp : p.Prime)
    (s : ℂ) (hs : 1 < s.re) :
    (1 - ψ (p : ZMod d') * (p : ℂ) ^ (-s)) ≠ 0 ∧
      DifferentiableAt ℂ (fun z : ℂ => 1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z)) s ∧
      ‖logDeriv (fun z : ℂ => 1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z)) s‖ ≤ Real.log p := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    simp
  have hu : (p : ℝ) ^ (-s.re) ≤ 1 / 2 := by
    have h1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith
  have hu0 : 0 ≤ (p : ℝ) ^ (-s.re) := by positivity
  have hc : ‖ψ (p : ZMod d')‖ ≤ 1 := DirichletCharacter.norm_le_one ψ _
  have hcu : ‖ψ (p : ZMod d') * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
    rw [norm_mul, hnorm]
    exact mul_le_of_le_one_left hu0 hc
  have hden : 1 / 2 ≤ ‖1 - ψ (p : ZMod d') * (p : ℂ) ^ (-s)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (ψ (p : ZMod d') * (p : ℂ) ^ (-s))
    rw [norm_one] at h
    linarith
  have hne : (1 - ψ (p : ZMod d') * (p : ℂ) ^ (-s)) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hden
    linarith
  have hd : HasDerivAt (fun z : ℂ => 1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z))
      (-(ψ (p : ZMod d') * ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)))) s := by
    have h1 : HasDerivAt (fun z : ℂ => -z) (-1) s := (hasDerivAt_id' s).neg
    have h2 := h1.const_cpow (c := (p : ℂ)) (Or.inl hpC)
    exact (h2.const_mul (ψ (p : ZMod d'))).const_sub 1
  refine ⟨hne, hd.differentiableAt, ?_⟩
  have hlog : Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  rw [logDeriv_apply, hd.deriv, norm_div, hlog]
  have hnum : ‖-(ψ (p : ZMod d') * ((p : ℂ) ^ (-s) * ((Real.log (p : ℝ) : ℝ) : ℂ) * (-1)))‖ ≤
      (p : ℝ) ^ (-s.re) * Real.log (p : ℝ) := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one, hnorm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlp]
    have := mul_le_of_le_one_left (mul_nonneg hu0 hlp) hc
    linarith [this, show ‖ψ (p : ZMod d')‖ * ((p : ℝ) ^ (-s.re) * Real.log (p : ℝ)) =
      ‖ψ (p : ZMod d')‖ * (p : ℝ) ^ (-s.re) * Real.log (p : ℝ) by ring]
  have hdpos : 0 < ‖1 - ψ (p : ZMod d') * (p : ℂ) ^ (-s)‖ := by linarith
  rw [div_le_iff₀ hdpos]
  have h3 : (p : ℝ) ^ (-s.re) * Real.log (p : ℝ) ≤ 1 / 2 * Real.log (p : ℝ) :=
    mul_le_mul_of_nonneg_right hu hlp
  have h4 : 1 / 2 * Real.log (p : ℝ) ≤ Real.log (p : ℝ) * ‖1 - ψ (p : ZMod d') * (p : ℂ) ^ (-s)‖ := by
    nlinarith
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2

open scoped Topology

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d' d _ _ hdd ψ σ t hσ
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hsre : s.re = σ := by simp [s]
  have hs1 : 1 < s.re := hsre ▸ hσ
  have hsne : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs1
    exact lt_irrefl _ hs1
  have hev : (DirichletCharacter.changeLevel hdd ψ).LFunction =ᶠ[nhds s]
      (fun z => ψ.LFunction z * ∏ p ∈ d.primeFactors, (1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z))) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} :=
      Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
    filter_upwards [hopen.mem_nhds hs1] with z hz
    apply DirichletCharacter.LFunction_changeLevel hdd ψ
    right
    intro h
    rw [h] at hz
    simp at hz
  rw [(logDeriv_congr_nhds hev).eq_of_nhds]
  have hfac := fun p (hp : p ∈ d.primeFactors) =>
    factor_bound ψ p (Nat.prime_of_mem_primeFactors hp) s hs1
  have hL0 : ψ.LFunction s ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inr hsne) hs1.le
  have hLd : DifferentiableAt ℂ ψ.LFunction s :=
    DirichletCharacter.differentiableAt_LFunction ψ s (.inl hsne)
  have hP0 : (∏ p ∈ d.primeFactors, (1 - ψ (p : ZMod d') * (p : ℂ) ^ (-s))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hfac p hp).1)
  have hPd : DifferentiableAt ℂ
      (fun z : ℂ => ∏ p ∈ d.primeFactors, (1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z))) s :=
    DifferentiableAt.fun_finsetProd (fun p hp => (hfac p hp).2.1)
  rw [logDeriv_mul s hL0 hP0 hLd hPd, add_sub_cancel_left]
  rw [logDeriv_prod (f := fun (p : ℕ) (z : ℂ) => 1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z))
    (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2.1)]
  have hprod_pos : (0 : ℝ) < ∏ p ∈ d.primeFactors, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  have hprod_le : (∏ p ∈ d.primeFactors, (p : ℝ)) ≤ (d : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (NeZero.pos d) (Nat.prod_primeFactors_dvd d)
  calc ‖∑ p ∈ d.primeFactors,
        logDeriv (fun z : ℂ => 1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z)) s‖
      ≤ ∑ p ∈ d.primeFactors,
        ‖logDeriv (fun z : ℂ => 1 - ψ (p : ZMod d') * (p : ℂ) ^ (-z)) s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ d.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum (fun p hp => (hfac p hp).2.2)
    _ = Real.log (∏ p ∈ d.primeFactors, (p : ℝ)) :=
        (Real.log_prod (fun p hp => by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)).symm
    _ ≤ Real.log (d : ℝ) := Real.log_le_log hprod_pos hprod_le
