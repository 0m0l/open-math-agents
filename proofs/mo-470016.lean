import OMAStatements.S_mo_470016

open OMA.S_mo_470016 Polynomial MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WickAux

section Alg

variable {R : Type*} [Ring R]

/-- normal ordered power -/
def NO (a b : R) (n : ℕ) : R := ∑ k ∈ Finset.range (n + 1), (n.choose k) • (b ^ k * a ^ (n - k))

lemma NO_zero (a b : R) : NO a b 0 = 1 := by
  simp [NO]

lemma NO_succ (a b : R) (n : ℕ) : NO a b (n + 1) = b * NO a b n + NO a b n * a := by
  unfold NO
  have h1 : ∀ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1)) • (b ^ (k + 1) * a ^ (n + 1 - (k + 1)))
      = b * ((n.choose k) • (b ^ k * a ^ (n - k))) + (n.choose (k + 1)) • (b ^ (k + 1) * a ^ (n - k)) := by
    intro k _
    rw [Nat.choose_succ_succ, add_smul, Nat.add_sub_add_right, mul_smul_comm, pow_succ', mul_assoc]
  have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1)) • (b ^ (k + 1) * a ^ (n - k)) + a ^ (n + 1)
      = (∑ k ∈ Finset.range (n + 1), (n.choose k) • (b ^ k * a ^ (n - k))) * a := by
    rw [Finset.sum_mul, Finset.sum_range_succ' (fun k => ((n.choose k) • (b ^ k * a ^ (n - k))) * a),
      Finset.sum_range_succ (fun k => (n.choose (k + 1)) • (b ^ (k + 1) * a ^ (n - k)))]
    simp only [Nat.choose_succ_self, zero_smul, add_zero, Nat.choose_zero_right, one_smul, pow_zero, one_mul,
      Nat.sub_zero, smul_mul_assoc, pow_succ]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have : n - k = n - (k + 1) + 1 := by omega
    rw [this]
    simp only [pow_succ, mul_assoc]
  rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Nat.choose_zero_right, one_smul, pow_zero, one_mul, Nat.sub_zero] at *
  rw [← h2]
  abel

lemma NO_comm (a b : R) (h : a * b = b * a + 1) (n : ℕ) :
    a * NO a b (n + 1) = NO a b (n + 1) * a + (n + 1) • NO a b n := by
  induction n with
  | zero =>
    rw [NO_succ, NO_zero]
    simp only [mul_one, one_mul, mul_add, add_mul, h, zero_add, one_smul]
    abel
  | succ n ih =>
    have e : a * NO a b (n + 1 + 1) = (a * b) * NO a b (n + 1) + (a * NO a b (n + 1)) * a := by
      rw [NO_succ a b (n + 1)]
      simp only [mul_add, mul_assoc]
    have e2 : NO a b (n + 1 + 1) = b * NO a b (n + 1) + NO a b (n + 1) * a := NO_succ a b (n + 1)
    have e3 : NO a b (n + 1) = b * NO a b n + NO a b n * a := NO_succ a b n
    have hba : (b * a) * NO a b (n + 1) = b * NO a b (n + 1) * a + (n + 1) • (b * NO a b n) := by
      rw [mul_assoc, ih, mul_add, mul_smul_comm, mul_assoc]
    have e4 : (n + 1) • NO a b (n + 1) = (n + 1) • (b * NO a b n) + (n + 1) • (NO a b n * a) := by
      rw [← smul_add, ← e3]
    calc a * NO a b (n + 1 + 1) = (a * b) * NO a b (n + 1) + (a * NO a b (n + 1)) * a := e
      _ = (b * a + 1) * NO a b (n + 1) + (NO a b (n + 1) * a + (n + 1) • NO a b n) * a := by rw [h, ih]
      _ = (b * a) * NO a b (n + 1) + NO a b (n + 1) + NO a b (n + 1) * a * a + (n + 1) • (NO a b n * a) := by
          rw [add_mul, one_mul, add_mul, smul_mul_assoc]
          abel
      _ = b * NO a b (n + 1) * a + (n + 1) • (b * NO a b n) + NO a b (n + 1) + NO a b (n + 1) * a * a
            + (n + 1) • (NO a b n * a) := by rw [hba]
      _ = (b * NO a b (n + 1) + NO a b (n + 1) * a) * a + (n + 1 + 1) • NO a b (n + 1) := by
          rw [add_smul (n + 1) 1 (NO a b (n + 1)), one_smul, e4, add_mul]
          abel
      _ = NO a b (n + 1 + 1) * a + (n + 1 + 1) • NO a b (n + 1) := by rw [e2]

end Alg

noncomputable def hh : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => X * hh n - derivative (hh n)

lemma hh_deriv (n : ℕ) : derivative (hh (n + 1)) = ((n : ℝ) + 1) • hh n := by
  induction n with
  | zero => simp [hh]
  | succ n ih =>
    have e : hh (n + 1 + 1) = X * hh (n + 1) - derivative (hh (n + 1)) := rfl
    have e1 : hh (n + 1) = X * hh n - derivative (hh n) := rfl
    rw [e, derivative_sub, derivative_mul, derivative_X, one_mul, ih, derivative_smul, e1]
    push_cast
    simp only [smul_eq_C_mul, C_add, C_1, map_natCast]
    ring

lemma ann_cre : ann * cre = cre * ann + 1 := by
  refine LinearMap.ext fun p => ?_
  simp only [ann, cre, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply, map_sub,
    derivative_mul, derivative_X, one_mul, LinearMap.add_apply, Module.End.one_apply]
  ring

lemma ann_add_cre : ann + cre = LinearMap.mulLeft ℝ X := by
  refine LinearMap.ext fun p => ?_
  simp [ann, cre]

lemma NO_conc (n : ℕ) : NO ann cre n = LinearMap.mulLeft ℝ (hh n) ∧
    NO ann cre (n + 1) = LinearMap.mulLeft ℝ (hh (n + 1)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [NO_zero]
      refine LinearMap.ext fun p => ?_
      simp [hh]
    · rw [NO_succ, NO_zero, mul_one, one_mul, add_comm, ann_add_cre]
      refine LinearMap.ext fun p => ?_
      simp [hh]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have key : NO ann cre (n + 1 + 1) = (ann + cre) * NO ann cre (n + 1) - (n + 1) • NO ann cre n := by
      rw [add_mul, NO_comm ann cre ann_cre n, NO_succ ann cre (n + 1)]
      abel
    have e : hh (n + 1 + 1) = X * hh (n + 1) - ((n : ℝ) + 1) • hh n := by
      rw [show hh (n + 1 + 1) = X * hh (n + 1) - derivative (hh (n + 1)) from rfl, hh_deriv]
    rw [key, ih.2, ih.1, ann_add_cre, e]
    refine LinearMap.ext fun p => ?_
    simp [sub_mul, add_mul, mul_assoc, Polynomial.smul_eq_C_mul]

noncomputable def rho (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

lemma rho_eq (x : ℝ) : rho x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [rho, gaussianPDFReal]

lemma rho_deriv (x : ℝ) : HasDerivAt rho (-x * rho x) x := by
  have h := ((((hasDerivAt_pow 2 x).neg).div_const 2).exp).const_mul (√(2 * Real.pi))⁻¹
  have hf : rho = fun y => (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := funext rho_eq
  rw [hf]
  refine h.congr_deriv ?_
  simp
  ring

lemma gauss_int (g : ℝ → ℝ) : ∫ x, g x ∂(gaussianReal 0 1) = ∫ x, rho x * g x := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl

lemma gauss_integrable (g : ℝ → ℝ) (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun x => rho x * g x) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero] at hg
  have h := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun x => gaussianPDF_lt_top) (g := g)).mp hg
  have hρ : ∀ x, (gaussianPDF 0 1 x).toReal = rho x := fun x => by
    simp [gaussianPDF, rho, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]
  simp only [smul_eq_mul, hρ] at h
  exact h

lemma integrable_pow_gauss (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero]
    exact integrable_const _
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)).integrable_norm_pow
      (p := k) (by omega)
    refine (integrable_norm_iff (by fun_prop)).mp ?_
    simpa using h

lemma integrable_poly (q : ℝ[X]) : Integrable (fun x => q.eval x) (gaussianReal 0 1) := by
  have : (fun x => q.eval x) = fun x => ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * x ^ i := by
    funext x
    exact eval_eq_sum_range x
  rw [this]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_gauss i).const_mul _

lemma stein (q : ℝ[X]) : ∫ x, (X * q).eval x ∂(gaussianReal 0 1) = ∫ x, (derivative q).eval x ∂(gaussianReal 0 1) := by
  have hf : ∀ x, HasDerivAt (fun x => rho x * q.eval x)
      (rho x * (-(X * q) + derivative q).eval x) x := by
    intro x
    have := (rho_deriv x).mul (q.hasDerivAt x)
    refine this.congr_deriv ?_
    simp only [eval_add, eval_neg, eval_mul, eval_X]
    ring
  have int1 : Integrable (fun x => rho x * q.eval x) :=
    gauss_integrable _ (integrable_poly q)
  have int2 : Integrable (fun x => rho x * (-(X * q) + derivative q).eval x) :=
    gauss_integrable _ (integrable_poly _)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hf int2 int1
  have h1 : ∫ x, (-(X * q) + derivative q).eval x ∂(gaussianReal 0 1) = 0 :=
    (gauss_int (fun x => (-(X * q) + derivative q).eval x)).trans h0
  simp only [eval_add, eval_neg] at h1
  rw [integral_add (integrable_poly (X * q)).fun_neg (integrable_poly _), integral_neg] at h1
  linarith

lemma int_hh (n : ℕ) : ∫ x, (hh (n + 1)).eval x ∂(gaussianReal 0 1) = 0 := by
  have e : hh (n + 1) = X * hh n - derivative (hh n) := rfl
  rw [e]
  simp only [eval_sub]
  rw [integral_sub (integrable_poly (X * hh n)) (integrable_poly _), stein]
  simp

lemma P_eq (P : ℕ → ℝ[X]) (h0 : P 0 = 1)
    (hd : ∀ n : ℕ, derivative (P (n + 1)) = ((n : ℝ) + 1) • P n)
    (hm : ∀ n : ℕ, 1 ≤ n → ∫ x, (P n).eval x ∂(gaussianReal 0 1) = 0) (n : ℕ) : P n = hh n := by
  induction n with
  | zero => simp [h0, hh]
  | succ n ih =>
    have hder : derivative (P (n + 1) - hh (n + 1)) = 0 := by
      rw [derivative_sub, hd n, hh_deriv n, ih, sub_self]
    obtain ⟨c, hc⟩ : ∃ c, P (n + 1) - hh (n + 1) = C c := ⟨_, eq_C_of_derivative_eq_zero hder⟩
    have hz : ∫ x, (P (n + 1) - hh (n + 1)).eval x ∂(gaussianReal 0 1) = 0 := by
      simp only [eval_sub]
      rw [integral_sub (integrable_poly _) (integrable_poly _), hm (n + 1) (by omega), int_hh n]
      simp
    rw [hc] at hz
    simp at hz
    rw [hz, C_0, sub_eq_zero] at hc
    exact hc

theorem solution_aux : ∀ P : ℕ → ℝ[X], P 0 = 1 →
    (∀ n : ℕ, Polynomial.derivative (P (n + 1)) = ((n : ℝ) + 1) • P n) →
    (∀ n : ℕ, 1 ≤ n → ∫ x, (P n).eval x ∂(gaussianReal 0 1) = 0) →
    ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), (n.choose k) • (cre ^ k * ann ^ (n - k)) : Module.End ℝ ℝ[X]) =
      LinearMap.mulLeft ℝ (P n) := by
  intro P h0 hd hm n
  rw [P_eq P h0 hd hm n]
  exact (NO_conc n).1

end WickAux

theorem OMA.solution : type_of% @OMA.S_mo_470016.main := WickAux.solution_aux
