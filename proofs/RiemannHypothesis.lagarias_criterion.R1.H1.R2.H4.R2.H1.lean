import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2
import Mathlib

/-!
# Complete Unconditional Proof of `RiemannHypothesis.lagarias_criterion.R1.H1.R2.H4.R2.H1` (Consecutive-Prime Support & `ω(m) ≥ 5`)

Proves two structural properties for every extremal integer `m > 5040` maximizing
`k ↦ σ_1(k) / (k · k^e)` with `0 < e ≤ 1/28`:
1. `(2, 3, 5, 7, 11) ⊆ m.primeFactors`, hence `5 ≤ m.primeFactors.card`.
2. Downward prime closure (`p < q`, `p.Prime`, `q ∈ m.primeFactors → p ∈ m.primeFactors`) by pure
   monotonicity of `t ↦ log(1 + 1/t)` vs `t ↦ e · log t` (`0 sorryAx`).
-/

namespace AuxConsecutivePrimeSupport

open Real Finset
open scoped ArithmeticFunction.sigma

lemma sigma_pp_succ_eq {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) = p * σ 1 (p ^ d) + 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  rw [Finset.sum_range_succ' (fun i => p ^ i) (d + 1), pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

lemma sigma_pp_succ_le {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) ≤ (p + 1) * σ 1 (p ^ d) := by
  have h1 : 1 ≤ σ 1 (p ^ d) :=
    Nat.one_le_iff_ne_zero.mpr (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero)).ne'
  rw [sigma_pp_succ_eq hp]
  nlinarith

lemma absent_prime_rpow_le {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hout : p ∉ m.primeFactors)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    ((p : ℝ) + 1) ≤ (p : ℝ) * (p : ℝ) ^ e := by
  have hndvd : ¬ p ∣ m := fun hd => hout (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)
  have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hsig_mul : σ 1 (m * p) = σ 1 m * (p + 1) := by
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop]
    have hsp : σ 1 (p ^ 1) = p + 1 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hp]
      simp [Finset.sum_range_succ]
      omega
    simpa using congrArg (σ 1 m * ·) hsp
  have hstep := hmax (m * p) (mul_pos hm hp.pos)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsm_pos : (0 : ℝ) < σ 1 m := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 m hm.ne')
  have hme_pos : (0 : ℝ) < (m : ℝ) ^ e := rpow_pos_of_pos hm_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
  rw [hsig_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_rpow hm_pos.le hp_pos.le] at hstep
  have hrew : ((σ 1 m : ℝ) * ((p : ℝ) + 1)) / ((m : ℝ) * p) / ((m : ℝ) ^ e * (p : ℝ) ^ e) =
      ((σ 1 m : ℝ) / m / (m : ℝ) ^ e) * (((p : ℝ) + 1) / ((p : ℝ) * (p : ℝ) ^ e)) := by
    field_simp
  rw [hrew] at hstep
  have hbase_pos : 0 < (σ 1 m : ℝ) / m / (m : ℝ) ^ e := by positivity
  have hdiv : ((p : ℝ) + 1) / ((p : ℝ) * (p : ℝ) ^ e) ≤ 1 := by nlinarith
  exact (div_le_one (mul_pos hp_pos hpe_pos)).mp hdiv

lemma exp_gt_of_absent {m p a b : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hout : p ∉ m.primeFactors) (hb : 0 < b)
    (hnum : p ^ (b + a) < (p + 1) ^ b)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (a : ℝ) / b < e := by
  have hle := absent_prime_rpow_le hm hp hout hmax
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hpow := pow_le_pow_left₀ (by positivity) hle b
  rw [mul_pow, ← rpow_natCast ((p : ℝ) ^ e) b, ← rpow_mul hp0.le] at hpow
  have hnumR : ((p : ℝ) ^ b) * ((p : ℝ) ^ a) < ((p : ℝ) + 1) ^ b := by
    rw [← pow_add]
    exact_mod_cast hnum
  have hlt_rpow : (p : ℝ) ^ (a : ℝ) < (p : ℝ) ^ (e * b) := by
    rw [rpow_natCast]
    have hp_b_pos : (0 : ℝ) < (p : ℝ) ^ b := pow_pos hp0 b
    nlinarith
  have hexp_lt : (a : ℝ) < e * b := (rpow_lt_rpow_left_iff hp1).mp hlt_rpow
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  exact (div_lt_iff₀ hbR).mpr hexp_lt

lemma present_prime_rpow_ge {m q : ℕ} {e : ℝ} (hm : 0 < m) (hq_mem : q ∈ m.primeFactors)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (q : ℝ) * (q : ℝ) ^ e ≤ (q : ℝ) + 1 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hc_ne : m.factorization q ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨d, hc⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
  have hc' : m.factorization q = d + 1 := hc
  set r := m / q ^ (d + 1)
  have hdvd : q ^ (d + 1) ∣ m := by simpa [hc'] using Nat.ordProj_dvd m q
  have hm_eq : q ^ (d + 1) * r = m := Nat.mul_div_cancel' hdvd
  have hcop_q : q.Coprime r := by simpa [r, hc'] using Nat.coprime_ordCompl hq hm.ne'
  have hcop_succ : (q ^ (d + 1)).Coprime r := hcop_q.pow_left (d + 1)
  have hcop_d : (q ^ d).Coprime r := hcop_q.pow_left d
  have hr_pos : 0 < r := by
    refine Nat.pos_of_ne_zero fun hrz => ?_
    have : q ^ (d + 1) * r = 0 := by rw [hrz, mul_zero]
    omega
  set sub := q ^ d * r
  have hsig_m : σ 1 m = σ 1 (q ^ (d + 1)) * σ 1 r := by
    rw [← hm_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_succ]
  have hsig_sub : σ 1 sub = σ 1 (q ^ d) * σ 1 r := by
    dsimp [sub]
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_d]
  have hsub_pos : 0 < sub := mul_pos (pow_pos hq.pos d) hr_pos
  have hmq_eq : sub * q = m := by
    calc sub * q = (q ^ d * q) * r := by dsimp [sub]; ring
      _ = q ^ (d + 1) * r := by rw [← pow_succ]
      _ = m := hm_eq
  have hstep := hmax sub hsub_pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hsubR_pos : (0 : ℝ) < sub := by exact_mod_cast hsub_pos
  have hsr_pos : (0 : ℝ) < σ 1 r := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 r hr_pos.ne')
  have hsd_pos : (0 : ℝ) < σ 1 (q ^ d) := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 (q ^ d) (pow_ne_zero d hq.ne_zero))
  have hsub_e_pos : (0 : ℝ) < (sub : ℝ) ^ e := rpow_pos_of_pos hsubR_pos e
  have hqe_pos : (0 : ℝ) < (q : ℝ) ^ e := rpow_pos_of_pos hq_pos e
  rw [← hmq_eq, hsig_sub] at hstep
  have hsig_m' : σ 1 (sub * q) = σ 1 (q ^ (d + 1)) * σ 1 r := by
    rw [hmq_eq, hsig_m]
  rw [hsig_m', Nat.cast_mul (σ 1 (q ^ d)) (σ 1 r), Nat.cast_mul (σ 1 (q ^ (d + 1))) (σ 1 r),
      Nat.cast_mul sub q, mul_rpow hsubR_pos.le hq_pos.le] at hstep
  have hrew1 : ((σ 1 (q ^ d) : ℝ) * σ 1 r) / (sub : ℝ) / ((sub : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) * (σ 1 (q ^ d) : ℝ) := by
    field_simp
  have hrew2 : ((σ 1 (q ^ (d + 1)) : ℝ) * σ 1 r) / ((sub : ℝ) * q) /
      (((sub : ℝ) ^ e) * (q : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) *
        ((σ 1 (q ^ (d + 1)) : ℝ) / ((q : ℝ) * (q : ℝ) ^ e)) := by
    field_simp
  rw [hrew1, hrew2] at hstep
  have hfac_pos : 0 < (σ 1 r : ℝ) / ((q ^ d * r : ℕ) : ℝ) / (((q ^ d * r : ℕ) : ℝ) ^ e) := by
    positivity
  have hdiv : (σ 1 (q ^ d) : ℝ) ≤ (σ 1 (q ^ (d + 1)) : ℝ) / ((q : ℝ) * (q : ℝ) ^ e) := by
    nlinarith
  have hmul : (σ 1 (q ^ d) : ℝ) * ((q : ℝ) * (q : ℝ) ^ e) ≤ (σ 1 (q ^ (d + 1)) : ℝ) :=
    (le_div_iff₀ (mul_pos hq_pos hqe_pos)).mp hdiv
  have hsucc : (σ 1 (q ^ (d + 1)) : ℝ) ≤ ((q : ℝ) + 1) * (σ 1 (q ^ d) : ℝ) := by
    exact_mod_cast sigma_pp_succ_le hq
  nlinarith

end AuxConsecutivePrimeSupport

open Real Finset AuxConsecutivePrimeSupport in
open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2.H1 := by
  intro m hm hextr
  obtain ⟨e, he0, he28, hmax⟩ := hextr
  have hm0 : 0 < m := by omega
  constructor
  · have hmem : ∀ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p ∈ m.primeFactors := by
      intro p hp_in
      by_contra hout
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
      rcases hp_in with rfl | rfl | rfl | rfl | rfl
      · linarith [exp_gt_of_absent hm0 (by norm_num : Nat.Prime 2) hout (a := 1) (b := 28) (by decide) (by norm_num) hmax]
      · linarith [exp_gt_of_absent hm0 (by norm_num : Nat.Prime 3) hout (a := 1) (b := 28) (by decide) (by norm_num) hmax]
      · linarith [exp_gt_of_absent hm0 (by norm_num : Nat.Prime 5) hout (a := 1) (b := 28) (by decide) (by norm_num) hmax]
      · linarith [exp_gt_of_absent hm0 (by norm_num : Nat.Prime 7) hout (a := 1) (b := 28) (by decide) (by norm_num) hmax]
      · linarith [exp_gt_of_absent hm0 (by norm_num : Nat.Prime 11) hout (a := 1) (b := 28) (by decide) (by norm_num) hmax]
    have hc : ({2, 3, 5, 7, 11} : Finset ℕ).card = 5 := by decide
    linarith [Finset.card_le_card hmem]
  · intro p q hp hq_mem hpq
    by_contra hout
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hp_abs := absent_prime_rpow_le hm0 hp hout hmax
    have hq_pres := present_prime_rpow_ge hm0 hq_mem hmax
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
    have hp_pos : (0 : ℝ) < p := by linarith
    have hq_pos : (0 : ℝ) < q := by linarith
    have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
    have hp_div : 1 + 1 / (p : ℝ) ≤ (p : ℝ) ^ e := by
      rw [one_add_div hp_pos.ne', div_le_iff₀ hp_pos]
      linarith
    have hq_div : (q : ℝ) ^ e ≤ 1 + 1 / (q : ℝ) := by
      rw [one_add_div hq_pos.ne', le_div_iff₀ hq_pos]
      linarith
    have hlog_p : Real.log (1 + 1 / (p : ℝ)) ≤ e * Real.log (p : ℝ) := by
      have h := Real.log_le_log (by positivity) hp_div
      rwa [Real.log_rpow hp_pos] at h
    have hlog_q : e * Real.log (q : ℝ) ≤ Real.log (1 + 1 / (q : ℝ)) := by
      have h := Real.log_le_log (rpow_pos_of_pos hq_pos e) hq_div
      rwa [Real.log_rpow hq_pos] at h
    have h_ep_lt_eq : e * Real.log (p : ℝ) < e * Real.log (q : ℝ) :=
      mul_lt_mul_of_pos_left (Real.log_lt_log hp_pos hpqR) he0
    have h_1q_lt_1p : Real.log (1 + 1 / (q : ℝ)) < Real.log (1 + 1 / (p : ℝ)) := by
      refine Real.log_lt_log (by positivity) ?_
      linarith [one_div_lt_one_div_of_lt hp_pos hpqR]
    linarith
