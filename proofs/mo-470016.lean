import OMAStatements.S_mo_470016

open OMA.S_mo_470016
open Polynomial MeasureTheory ProbabilityTheory Finset

namespace OMA.P_mo_470016

lemma weighted_integrable (p : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa only [eval_add, add_mul, Pi.add_apply] using hp.fun_add hq
  | monomial n a =>
      have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ))
        (s := (n : ℝ)) (by norm_num) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg n))
      simp only [Real.rpow_natCast] at h
      have he : ∀ x : ℝ, -(x ^ 2 / 2) = -(1 / 2) * x ^ 2 := fun x => by ring
      simpa only [eval_monomial, he, mul_assoc] using h.const_mul a

lemma pdf_integrable (p : ℝ[X]) :
    Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * p.eval x) := by
  convert (weighted_integrable p).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ext x
  simp [gaussianPDFReal]
  ring

lemma eval_integrable (p : ℝ[X]) : Integrable (fun x : ℝ => p.eval x) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  simpa [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul] using
    pdf_integrable p

lemma cre_eval (p : ℝ[X]) : cre p = X * p - derivative p := rfl

lemma cre_mean (p : ℝ[X]) : ∫ x, (cre p).eval x ∂(gaussianReal 0 1) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have h : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      apply ((((hasDerivAt_id' x).fun_pow 2).div_const 2).fun_neg).congr_deriv
      norm_num
    simpa [mul_comm] using h.exp
  have hder (x : ℝ) : HasDerivAt (fun y : ℝ => p.eval y * Real.exp (-(y ^ 2 / 2)))
      (-(cre p).eval x * Real.exp (-(x ^ 2 / 2))) x := by
    apply ((p.hasDerivAt x).fun_mul (hd x)).congr_deriv
    simp [cre_eval]
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hder
    (by simpa only [neg_mul, Pi.neg_apply] using (weighted_integrable (cre p)).fun_neg) (weighted_integrable p)
  simp only [neg_mul, integral_neg, neg_eq_zero] at hz
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, (cre p).eval x * Real.exp (-(x ^ 2 / 2)) := by
      rw [← integral_const_mul]
      congr 1
      ext x
      simp [gaussianPDFReal, smul_eq_mul]
      ring
    _ = 0 := by rw [hz, mul_zero]

lemma derivative_cre (p : ℝ[X]) : derivative (cre p) = p + cre (derivative p) := by
  simp [cre_eval, derivative_mul]
  ring

lemma unique_mean (p q : ℝ[X]) (hd : derivative p = derivative q)
    (hp : ∫ x, p.eval x ∂(gaussianReal 0 1) = 0)
    (hq : ∫ x, q.eval x ∂(gaussianReal 0 1) = 0) : p = q := by
  have hd0 : derivative (p - q) = 0 := by simp [hd]
  have hc := eq_C_of_derivative_eq_zero hd0
  have hi : ∫ x, (p - q).eval x ∂(gaussianReal 0 1) = 0 := by
    simp only [eval_sub, integral_sub (eval_integrable p) (eval_integrable q), hp, hq, sub_self]
  rw [hc] at hi
  simp at hi
  exact sub_eq_zero.mp (by rw [hc]; simp [hi])

lemma P_rec (P : ℕ → ℝ[X]) (h0 : P 0 = 1)
    (hd : ∀ n : ℕ, derivative (P (n + 1)) = ((n : ℝ) + 1) • P n)
    (hm : ∀ n : ℕ, 1 ≤ n → ∫ x, (P n).eval x ∂(gaussianReal 0 1) = 0) :
    ∀ n : ℕ, P (n + 1) = cre (P n) := by
  intro n
  induction n with
  | zero =>
      apply unique_mean _ _ _ (hm 1 (by omega)) (cre_mean _)
      rw [hd, derivative_cre, h0]
      simp [cre_eval]
  | succ n ih =>
      apply unique_mean _ _ _ (hm (n + 2) (by omega)) (cre_mean _)
      rw [hd, derivative_cre, hd, map_smul, ← ih]
      push_cast
      rw [add_smul, one_smul, add_comm]

noncomputable def normal (n : ℕ) : Module.End ℝ ℝ[X] :=
  ∑ k ∈ range (n + 1), n.choose k • (cre ^ k * ann ^ (n - k))

lemma normal_succ (n : ℕ) : normal (n + 1) = cre * normal n + normal n * ann := by
  unfold normal
  rw [mul_sum, sum_mul, sum_range_succ' _ (n + 1)]
  simp only [Nat.choose_zero_right, pow_zero, one_mul, one_nsmul, Nat.sub_zero,
    Nat.choose_succ_succ, Nat.add_sub_add_right, add_nsmul, sum_add_distrib]
  have h1 : (∑ k ∈ range (n + 1), n.choose k • (cre ^ (k + 1) * ann ^ (n - k))) =
      ∑ k ∈ range (n + 1), cre * (n.choose k • (cre ^ k * ann ^ (n - k))) := by
    apply sum_congr rfl
    intro k hk
    rw [mul_smul_comm, pow_succ' cre, mul_assoc]
  have h2 : (∑ k ∈ range (n + 1), n.choose (k + 1) • (cre ^ (k + 1) * ann ^ (n - k))) + ann ^ (n + 1) =
      ∑ k ∈ range (n + 1), (n.choose k • (cre ^ k * ann ^ (n - k))) * ann := by
    rw [sum_range_succ (fun k => n.choose (k + 1) • (cre ^ (k + 1) * ann ^ (n - k))) n,
      sum_range_succ' (fun k => (n.choose k • (cre ^ k * ann ^ (n - k))) * ann) n]
    simp only [Nat.choose_succ_self, zero_nsmul, add_zero, Nat.choose_zero_right, pow_zero,
      one_mul, one_nsmul, Nat.sub_zero, ← pow_succ]
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [smul_mul_assoc, mul_assoc, ← pow_succ]
    rw [mem_range] at hk
    rw [show n - (k + 1) + 1 = n - k by omega]
  rw [← h1, ← h2]
  abel

lemma normal_mul (P : ℕ → ℝ[X]) (h0 : P 0 = 1)
    (hr : ∀ n, P (n + 1) = cre (P n)) : ∀ n, normal n = LinearMap.mulLeft ℝ (P n) := by
  intro n
  induction n with
  | zero =>
      apply LinearMap.ext
      intro p
      simp [normal, h0, LinearMap.mulLeft_apply]
  | succ n ih =>
      rw [normal_succ, ih, hr]
      apply LinearMap.ext
      intro p
      simp [Module.End.mul_apply, cre_eval, ann, LinearMap.mulLeft_apply, derivative_mul]
      ring

end OMA.P_mo_470016

open OMA.P_mo_470016

theorem OMA.solution : type_of% @OMA.S_mo_470016.main := by
  intro P h0 hd hm n
  exact normal_mul P h0 (P_rec P h0 hd hm) n
