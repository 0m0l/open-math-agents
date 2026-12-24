import OMAReductions.R_mo_29233_R1_H1_R1_H2_R1

/-!
Proves `OMA.R_mo_29233_R1_H1_R1_H2_R1.H1`: uniform primary-peak lower bound
`(58/100) * P_0(r) * √(2π / g) ≤ ∫_{-θ_0}^{θ_0} Re(P_0(r e^{iθ}) e^{-i f θ}) dθ`
and modulus upper bound `∫_{-θ_0}^{θ_0} ‖P_0(r e^{iθ})‖ dθ ≤ (129/100) * P_0(r) * √(2π / g)`
for all `n ≥ 101` and `r ∈ [95183/100000, 1)`.
-/

namespace BorweinH1

open Finset Polynomial

noncomputable def polyP0 (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 2 (n - 1), (1 + (Polynomial.X : Polynomial ℤ) ^ k + Polynomial.X ^ (2 * k))

private lemma two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  have h := Nat.even_mul_succ_self m
  obtain ⟨k, hk⟩ := h
  omega

-- ---- Section 4A: Fourier Orthogonality, Saddle Functions, and Radius Bound ----

private lemma integral_cos_int_mul (d : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((d : ℝ) * θ) =
      if d = 0 then 2 * Real.pi else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, ↓reduceIte,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [if_neg hd]
    have hdR : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun θ => Real.sin ((d : ℝ) * θ) / (d : ℝ)) (Real.cos ((d : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun θ => (d : ℝ) * θ) (d : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (d : ℝ)
      have h2 := (Real.hasDerivAt_sin ((d : ℝ) * x)).comp x h1
      have h3 := h2.div_const (d : ℝ)
      have h4 : Real.cos ((d : ℝ) * x) * (d : ℝ) / (d : ℝ) = Real.cos ((d : ℝ) * x) :=
        mul_div_cancel_right₀ _ hdR
      rwa [h4] at h3
    have hint : IntervalIntegrable (fun θ => Real.cos ((d : ℝ) * θ)) MeasureTheory.volume
        (-Real.pi) Real.pi :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Real.sin ((d : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi d
    have h2 : Real.sin ((d : ℝ) * (-Real.pi)) = 0 := by
      rw [mul_neg, Real.sin_neg, h1, neg_zero]
    rw [h1, h2]; ring

/-- Fourier orthogonality for any `P : Polynomial ℤ`, `r > 0`, `m : ℕ`. -/
lemma poly_coeff_eq_fourier (P : Polynomial ℤ) {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (P.coeff m : ℝ) = (r ^ m)⁻¹ / (2 * Real.pi) *
      ∫ θ in (-Real.pi)..Real.pi,
        (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re := by
  set N := max (P.natDegree + 1) (m + 1)
  have hpoint : ∀ θ : ℝ,
      (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P *
        Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I))).re =
      ∑ k ∈ Finset.range N, (P.coeff k : ℝ) * r ^ k *
        Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ) := by
    intro θ
    have haev : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) P =
        ∑ k ∈ Finset.range N, (P.coeff k : ℂ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k := by
      rw [Polynomial.aeval_eq_sum_range' (show P.natDegree < N by omega)]
      apply Finset.sum_congr rfl; intro k _
      simp [Algebra.smul_def]
    rw [haev, Finset.sum_mul, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hmul : (P.coeff k : ℂ) * ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))) *
          Complex.exp (-((m : ℂ) * (θ : ℂ) * Complex.I)) =
        (((P.coeff k : ℝ) * r ^ k : ℝ) : ℂ) *
          Complex.exp ((((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← mul_assoc]
      push_cast
      congr 1; congr 1
      ring
    rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range N,
        (∫ θ in (-Real.pi)..Real.pi, (P.coeff k : ℝ) * r ^ k *
          Real.cos ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ)) =
        if k = m then (P.coeff m : ℝ) * r ^ m * (2 * Real.pi) else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
      by_cases hkm : k = m
      · subst hkm; simp
      · have hne : (k : ℤ) - (m : ℤ) ≠ 0 := by omega
        rw [if_neg hne, if_neg hkm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range N) m,
        if_pos (Finset.mem_range.mpr (by omega))]
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [hrm, hpi]
  · intro k _
    exact (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-- Saddle-point helper functions `hFn`, `wFn`, `fSaddle`, `gSaddle`, `LSaddle`, `Xp`. -/
noncomputable def hFn (x : ℝ) : ℝ := (x + 2 * x ^ 2) / (1 + x + x ^ 2)

noncomputable def wFn (x : ℝ) : ℝ := (1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2

noncomputable def fSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)

noncomputable def gSaddle (n : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)

noncomputable def LSaddle (n : ℕ) (r : ℝ) : ℝ := (1 - r ^ n) / (1 - r)

noncomputable def Xp (n p : ℕ) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ p * r ^ k

private lemma one_add_x_add_sq_pos {x : ℝ} (hx : 0 ≤ x) : 0 < 1 + x + x ^ 2 := by nlinarith

lemma hFn_le {x : ℝ} (hx : 0 ≤ x) : hFn x ≤ (29 / 25 : ℝ) * x := by
  unfold hFn
  rw [div_le_iff₀ (one_add_x_add_sq_pos hx)]
  have hsq : 0 ≤ (29 * x - 21 / 2) ^ 2 + 23 / 4 := by positivity
  nlinarith

lemma wFn_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 3 ≤ wFn x := by
  unfold wFn
  rw [le_div_iff₀ (pow_pos (one_add_x_add_sq_pos hx) 2)]
  have h1 : 0 ≤ x * (1 - x) ^ 2 * (6 + 7 * x + 4 * x ^ 2 + x ^ 3) := by positivity
  nlinarith

lemma wFn_ge_two_thirds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : (2 / 3 : ℝ) ≤ wFn x := by
  have h1 := wFn_ge hx0
  have h2 : x ^ 2 ≤ 1 := by nlinarith
  linarith

lemma wFn_le (x : ℝ) : wFn x ≤ 6 / 5 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := by
    have : 0 < 1 + x + x ^ 2 := by nlinarith [sq_nonneg (x + 1 / 2)]
    positivity
  rw [div_le_iff₀ hden]
  have hsos : 6 * (1 + x + x ^ 2) ^ 2 - 5 * (1 + 4 * x + x ^ 2) =
      (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by ring
  have hnn : 0 ≤ (1 - 4 * x - (3 / 2 : ℝ) * x ^ 2) ^ 2 + (15 / 4 : ℝ) * x ^ 4 := by positivity
  linarith

lemma mul_wFn_le {x : ℝ} (hx : 0 ≤ x) : x * wFn x ≤ 2 / 3 := by
  unfold wFn
  have hden : 0 < (1 + x + x ^ 2) ^ 2 := pow_pos (one_add_x_add_sq_pos hx) 2
  rw [mul_div_assoc', div_le_iff₀ hden]
  have hid : 2 * (1 + x + x ^ 2) ^ 2 - 3 * (x * (1 + 4 * x + x ^ 2)) =
      (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by ring
  have hnn : 0 ≤ (1 - x) ^ 2 * (2 * x ^ 2 + 5 * x + 2) := by positivity
  linarith

lemma sum_k_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := by linarith
  rw [le_div_iff₀ (pow_pos h1r 2)]
  have hid : ∀ M : ℕ, (∑ k ∈ Finset.range M, (k : ℝ) * r ^ k) * (1 - r) ^ 2 =
      r * (1 - r ^ M) - (M : ℝ) * r ^ M * (1 - r) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hid N]
  have h1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 (N + 1)
  have h2 : 0 ≤ (N : ℝ) * r ^ N * (1 - r) := by positivity
  have h3 : r * (1 - r ^ N) = r - r ^ (N + 1) := by rw [pow_succ]; ring
  linarith

lemma fSaddle_le {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    fSaddle n r ≤ (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by
  unfold fSaddle
  calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * hFn (r ^ k)
      ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((29 / 25 : ℝ) * r ^ k) := by
        apply Finset.sum_le_sum; intro k _
        exact mul_le_mul_of_nonneg_left (hFn_le (pow_nonneg hr0 k)) (Nat.cast_nonneg k)
    _ = (29 / 25 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * r ^ k := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    _ ≤ (29 / 25 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k _ _; positivity
    _ ≤ (29 / 25 : ℝ) * (r / (1 - r) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_k_mul_pow_le hr0 hr1 n) (by norm_num)
    _ = (29 / 25 : ℝ) * r / (1 - r) ^ 2 := by ring

lemma radius_lower_bound {n m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hm : 0 < m)
    (hf : (m : ℝ) ≤ fSaddle n r) :
    1 - r < Real.sqrt ((29 / 25 : ℝ) / m) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1r : 0 < 1 - r := by linarith
  have hle := le_trans hf (fSaddle_le hr0 hr1)
  have hlt : (m : ℝ) < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
    have : (29 / 25 : ℝ) * r / (1 - r) ^ 2 < (29 / 25 : ℝ) / (1 - r) ^ 2 := by
      apply div_lt_div_of_pos_right _ (pow_pos h1r 2)
      linarith
    linarith
  have hsq : (1 - r) ^ 2 < (29 / 25 : ℝ) / m := by
    rw [lt_div_iff₀ (pow_pos h1r 2)] at hlt
    rw [lt_div_iff₀ hmR]
    linarith
  calc 1 - r = Real.sqrt ((1 - r) ^ 2) := (Real.sqrt_sq h1r.le).symm
    _ < Real.sqrt ((29 / 25 : ℝ) / m) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq

lemma fSaddle_zero (n : ℕ) : fSaddle n 0 = 0 := by
  unfold fSaddle hFn
  apply Finset.sum_eq_zero; intro k hk
  simp only [Finset.mem_Icc] at hk
  rw [zero_pow (by omega : k ≠ 0)]; simp

lemma fSaddle_one {n : ℕ} (hn : 2 ≤ n) :
    fSaddle n 1 = (((n ^ 2 - n - 2) / 2 : ℕ) : ℝ) := by
  unfold fSaddle hFn
  have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) * ((1 ^ k + 2 * (1 ^ k) ^ 2) / (1 + 1 ^ k + (1 ^ k) ^ 2)) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) := by
    apply Finset.sum_congr rfl; intro k _; norm_num
  rw [hsum]
  have hnat : ∑ k ∈ Finset.Icc 2 (n - 1), k = (n ^ 2 - n - 2) / 2 := by
    have hsplit : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsum_range := Finset.sum_range_id n
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hsum_range
    have hmul : n * (n - 1) = n ^ 2 - n := by
      zify [show 1 ≤ n by omega, show n ≤ n ^ 2 by nlinarith]; ring
    rw [hmul] at hsum_range
    have hge : 2 ≤ n ^ 2 - n := by
      have : n + 2 ≤ n ^ 2 := by nlinarith
      omega
    omega
  rw [← hnat, Nat.cast_sum]

lemma fSaddle_continuousOn (n : ℕ) : ContinuousOn (fSaddle n) (Set.Icc 0 1) := by
  unfold fSaddle hFn
  apply continuousOn_finsetSum; intro k _
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div
  · exact ((continuous_pow k).add (continuous_const.mul ((continuous_pow k).pow 2))).continuousOn
  · exact ((continuous_const.add (continuous_pow k)).add ((continuous_pow k).pow 2)).continuousOn
  · intro r hr; exact (one_add_x_add_sq_pos (pow_nonneg hr.1 k)).ne'

lemma exists_saddle_radius {n m : ℕ} (hn : 101 ≤ n) (hm_lo : max 500 n ≤ m)
    (hm_hi : m < (n ^ 2 - n - 2) / 2) :
    ∃ r : ℝ, (95183 / 100000 : ℝ) ≤ r ∧ r < 1 ∧ fSaddle n r = m := by
  have hcont := fSaddle_continuousOn n
  have h0 : fSaddle n 0 = 0 := fSaddle_zero n
  have h1 : fSaddle n 1 = (((n ^ 2 - n - 2) / 2 : ℕ) : ℝ) := fSaddle_one (by omega)
  have hmem : (m : ℝ) ∈ Set.Icc (fSaddle n 0) (fSaddle n 1) := by
    rw [h0, h1]
    exact ⟨Nat.cast_nonneg m, by exact_mod_cast hm_hi.le⟩
  obtain ⟨r, hr_mem, hfr⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hr1 : r < 1 := by
    rcases eq_or_lt_of_le hr_mem.2 with rfl | hlt
    · rw [h1] at hfr
      have : m = (n ^ 2 - n - 2) / 2 := by exact_mod_cast hfr.symm
      omega
    · exact hlt
  have hrad := radius_lower_bound hr_mem.1 hr1 (by omega : 0 < m) hfr.symm.le
  have h500 : (500 : ℝ) ≤ m := by exact_mod_cast (show 500 ≤ m by omega)
  have hsq_le : Real.sqrt ((29 / 25 : ℝ) / m) ≤ Real.sqrt ((29 / 25 : ℝ) / 500) := by
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h500
  have hnum : Real.sqrt ((29 / 25 : ℝ) / 500) ≤ 4817 / 100000 := by
    rw [Real.sqrt_le_iff]
    norm_num
  exact ⟨r, by linarith, hr1, hfr⟩

-- ---- Section 4B: Elementary Sum Inequalities ----

lemma LSaddle_eq_sum {n : ℕ} {r : ℝ} (hr : r ≠ 1) :
    LSaddle n r = ∑ k ∈ Finset.range n, r ^ k := by
  unfold LSaddle
  rw [geom_sum_eq hr]
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne, hne']; ring

lemma LSaddle_ge_of_r_ge {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95183 / 100000 : ℝ) ≤ r)
    (hr1 : r < 1) : (206 / 10 : ℝ) ≤ LSaddle n r := by
  rw [LSaddle_eq_sum hr1.ne]
  have hsub : Finset.range 101 ⊆ Finset.range n := Finset.range_mono hn
  have hge1 : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k ≤ ∑ k ∈ Finset.range n, r ^ k := by
    calc ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k
        ≤ ∑ k ∈ Finset.range 101, r ^ k :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (by norm_num) hr0 k
      _ ≤ ∑ k ∈ Finset.range n, r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => pow_nonneg (by linarith) k
  have hgeom : ∑ k ∈ Finset.range 101, (95183 / 100000 : ℝ) ^ k =
      (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [geom_sum_eq (by norm_num)]; ring
  have hpow : (95183 / 100000 : ℝ) ^ 101 ≤ 1 / 140 := by
    have h10 : (95183 / 100000 : ℝ) ^ 10 ≤ 611 / 1000 := by norm_num
    have h100 : (95183 / 100000 : ℝ) ^ 100 ≤ (611 / 1000 : ℝ) ^ 10 := by
      rw [show (100 : ℕ) = 10 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h10 10
    have h101 : (95183 / 100000 : ℝ) ^ 101 ≤ (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h100 (by norm_num)
    have hfin : (611 / 1000 : ℝ) ^ 10 * (95183 / 100000) ≤ 1 / 140 := by norm_num
    linarith
  have hval : (206 / 10 : ℝ) ≤ (1 - (95183 / 100000 : ℝ) ^ 101) / (1 - 95183 / 100000) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 95183 / 100000)]
    linarith
  linarith

lemma r_pow_mul_k_sq_le_LSaddle_sq {n k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hk : k < n) :
    r ^ k * (k : ℝ) ^ 2 ≤ (LSaddle n r) ^ 2 := by
  have hL : LSaddle n r = ∑ i ∈ Finset.range n, r ^ i := LSaddle_eq_sum hr1.ne
  have hL_ge : ∑ i ∈ Finset.range k, r ^ i ≤ LSaddle n r := by
    rw [hL]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) fun i _ _ => pow_nonneg hr0 i
  have hpair : (k : ℝ) * Real.sqrt (r ^ k) ≤ ∑ i ∈ Finset.range k, r ^ i := by
    have hrev : ∑ i ∈ Finset.range k, r ^ i = ∑ i ∈ Finset.range k, r ^ (k - 1 - i) := by
      exact (Finset.sum_range_reflect (fun i => r ^ i) k).symm
    have h2 : 2 * ∑ i ∈ Finset.range k, r ^ i =
        ∑ i ∈ Finset.range k, (r ^ i + r ^ (k - 1 - i)) := by
      rw [two_mul, Finset.sum_add_distrib, ← hrev]
    have hterm : ∀ i ∈ Finset.range k, 2 * Real.sqrt (r ^ k) ≤ r ^ i + r ^ (k - 1 - i) := by
      intro i hi
      simp only [Finset.mem_range] at hi
      have hsq : 0 ≤ (Real.sqrt (r ^ i) - Real.sqrt (r ^ (k - 1 - i))) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (r ^ i) * Real.sqrt (r ^ (k - 1 - i)) = Real.sqrt (r ^ (k - 1)) := by
        rw [← Real.sqrt_mul (pow_nonneg hr0 i), ← pow_add, show i + (k - 1 - i) = k - 1 by omega]
      have hle_k : Real.sqrt (r ^ k) ≤ Real.sqrt (r ^ (k - 1)) := by
        apply Real.sqrt_le_sqrt
        have h1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        nlinarith [pow_nonneg hr0 (k - 1)]
      rw [sub_sq, Real.sq_sqrt (pow_nonneg hr0 _), Real.sq_sqrt (pow_nonneg hr0 _)] at hsq
      linarith
    have hsum_ge := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
    linarith
  have hnn : 0 ≤ (k : ℝ) * Real.sqrt (r ^ k) := by positivity
  have hle := le_trans hpair hL_ge
  have hsq := pow_le_pow_left₀ hnn hle 2
  rwa [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k), mul_comm] at hsq

lemma Xp_two_le_two_LSaddle_cube {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := by
  rw [LSaddle_eq_sum hr1.ne]
  -- Combinatorial bound: `(∑_{a < n} r^a)^3 ≥ ∑_{k < n} ((k+1)(k+2)/2) r^k ≥ (1/2) Xp n 2 r`
  have hcube : (∑ a ∈ Finset.range n, r ^ a) ^ 3 =
      ∑ x ∈ (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n,
        r ^ (x.1.1 + x.1.2 + x.2) := by
    rw [pow_three, Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_product, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    rw [pow_add, pow_add]; ring
  set S3 := (Finset.range n ×ˢ Finset.range n) ×ˢ Finset.range n
  set S3_lt := S3.filter (fun x => x.1.1 + x.1.2 + x.2 < n)
  have hge1 : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) ≤ ∑ x ∈ S3, r ^ (x.1.1 + x.1.2 + x.2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => pow_nonneg hr0 _
  have hfib : ∑ x ∈ S3_lt, r ^ (x.1.1 + x.1.2 + x.2) =
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := fun x : (ℕ × ℕ) × ℕ => x.1.1 + x.1.2 + x.2)
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl; intro k _
    have hcongr : ∑ x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ (x.1.1 + x.1.2 + x.2) =
        ∑ _x ∈ S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k), r ^ k :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ k ∈ Finset.range n,
      ((k + 1) * (k + 2) / 2 : ℕ) ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
    intro k hk; simp only [Finset.mem_range] at hk
    -- Map `(a, b)` with `a ≤ k`, `b ≤ k - a` injectively into `((a, b), k - a - b)`
    set P := (Finset.range (k + 1)).sigma (fun a => Finset.range (k + 1 - a))
    have hinj : Finset.card P ≤ (S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card := by
      apply Finset.card_le_card_of_injOn (fun p => ((p.1, p.2), k - p.1 - p.2))
      · intro p hp
        simp only [Finset.mem_coe, P, Finset.mem_sigma, Finset.mem_range] at hp
        simp only [Finset.mem_coe, S3_lt, S3, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Prod.mk.injEq] at heq
        exact Sigma.ext heq.1.1 (heq_of_eq heq.1.2)
    have hPcard : P.card = (k + 1) * (k + 2) / 2 := by
      simp only [P, Finset.card_sigma, Finset.card_range]
      have hrev : ∑ a ∈ Finset.range (k + 1), (k + 1 - a) = ∑ a ∈ Finset.range (k + 1), (a + 1) := by
        have := Finset.sum_range_reflect (fun a => a + 1) (k + 1)
        rw [← this]; apply Finset.sum_congr rfl; intro a ha
        simp only [Finset.mem_range] at ha; omega
      rw [hrev]
      have hid := Finset.sum_range_id (k + 2)
      rw [Finset.sum_range_succ'] at hid
      simp only [Nat.add_zero] at hid
      have h2 : (k + 2) * (k + 2 - 1) / 2 = (k + 1) * (k + 2) / 2 := by
        rw [show k + 2 - 1 = k + 1 by omega]; congr 1; ring
      omega
    omega
  have hge2 : (1 / 2 : ℝ) * Xp n 2 r ≤
      ∑ k ∈ Finset.range n, ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
    unfold Xp
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_lt : k ∈ Finset.range n := Finset.mem_range.mpr (by omega)
          have hc : (k ^ 2 : ℝ) ≤ 2 * ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) := by
            have h1 := hcard k hk_lt
            have h2 : k ^ 2 ≤ 2 * ((k + 1) * (k + 2) / 2) := by
              have hev : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := two_mul_tri (k + 1)
              nlinarith
            exact_mod_cast le_trans h2 (Nat.mul_le_mul_left 2 h1)
          nlinarith [pow_nonneg hr0 k]
      _ ≤ ∑ k ∈ Finset.range n,
            ((S3_lt.filter (fun x => x.1.1 + x.1.2 + x.2 = k)).card : ℝ) * r ^ k := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  linarith

lemma gSaddle_le_L3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    gSaddle n r ≤ (12 / 5 : ℝ) * (LSaddle n r) ^ 3 := by
  have h1 : gSaddle n r ≤ (6 / 5 : ℝ) * Xp n 2 r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have h2 := Xp_two_le_two_LSaddle_cube (n := n) hr0 hr1
  linarith

lemma gSaddle_le_n3 {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) :
    gSaddle n r ≤ (2 / 9 : ℝ) * (n : ℝ) ^ 3 := by
  unfold gSaddle
  have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) ≤
      (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
    calc ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)
        ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (2 / 3 : ℝ) * (k : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro k _
          have hw := mul_wFn_le (pow_nonneg hr0 k)
          nlinarith [sq_nonneg (k : ℝ)]
      _ = (2 / 3 : ℝ) * ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 / 3 : ℝ) * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
          · intro k _ _; positivity
  have hsq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
    have h6 : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 ≤ 2 * (n : ℝ) ^ 3 := by
      clear h1
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add]
        push_cast
        have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith
    linarith
  linarith

/-- Exact closed form for `∑_{m=0}^M m^2 r^m`. -/
lemma sum_sq_geom (r : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1), (m : ℝ) ^ 2 * r ^ m) * (1 - r) ^ 3 =
      r * (1 + r) - r ^ (M + 1) * ((1 - r) ^ 2 * (M : ℝ) ^ 2 + 2 * (1 - r) * (M : ℝ) + 1 + r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    rw [pow_succ r (M + 1)]
    ring

/-- Exact 19-positive-term degree-5 identity proving `∑_{t=0}^d (6 (m+2+t)^2 (m+2+d-t)^2 - (m+2+t)^4) ≥ 0`. -/
private lemma sum_quartic_sym_nonneg (d m : ℕ) :
    (0 : ℝ) ≤ ∑ t ∈ Finset.range (d + 1),
      (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
        ((m + 2 + t : ℕ) : ℝ) ^ 4) := by
  -- Prove exact polynomial identity by induction on `d` (multiplied by `30`!)
  suffices hid : 30 * (∑ t ∈ Finset.range (d + 1),
      (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
        ((m + 2 + t : ℕ) : ℝ) ^ 4)) =
      (2400 + 4800 * (m : ℝ) + 3600 * (m : ℝ) ^ 2 + 1200 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) +
      (4435 + 8040 * (m : ℝ) + 5310 * (m : ℝ) ^ 2 + 1500 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) * (d : ℝ) +
      (2580 + 3870 * (m : ℝ) + 1890 * (m : ℝ) ^ 2 + 300 * (m : ℝ) ^ 3) * (d : ℝ) ^ 2 +
      (590 + 660 * (m : ℝ) + 180 * (m : ℝ) ^ 2) * (d : ℝ) ^ 3 +
      (45 + 30 * (m : ℝ)) * (d : ℝ) ^ 4 by
    have hpos : (0 : ℝ) ≤
        (2400 + 4800 * (m : ℝ) + 3600 * (m : ℝ) ^ 2 + 1200 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) +
        (4435 + 8040 * (m : ℝ) + 5310 * (m : ℝ) ^ 2 + 1500 * (m : ℝ) ^ 3 + 150 * (m : ℝ) ^ 4) * (d : ℝ) +
        (2580 + 3870 * (m : ℝ) + 1890 * (m : ℝ) ^ 2 + 300 * (m : ℝ) ^ 3) * (d : ℝ) ^ 2 +
        (590 + 660 * (m : ℝ) + 180 * (m : ℝ) ^ 2) * (d : ℝ) ^ 3 +
        (45 + 30 * (m : ℝ)) * (d : ℝ) ^ 4 := by positivity
    linarith
  -- Direct expansion via Faulhaber sums `∑ t^p` for `p = 0, 1, 2, 3, 4`
  have hcast : ∀ t ∈ Finset.range (d + 1),
      ((m + 2 + d - t : ℕ) : ℝ) = (m : ℝ) + 2 + (d : ℝ) - (t : ℝ) := by
    intro t ht; simp only [Finset.mem_range] at ht
    have hle : t ≤ m + 2 + d := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  have hrew : ∑ t ∈ Finset.range (d + 1),
      (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
        ((m + 2 + t : ℕ) : ℝ) ^ 4) =
      ∑ t ∈ Finset.range (d + 1),
        (6 * ((m : ℝ) + 2 + (t : ℝ)) ^ 2 * ((m : ℝ) + 2 + (d : ℝ) - (t : ℝ)) ^ 2 -
          ((m : ℝ) + 2 + (t : ℝ)) ^ 4) := by
    apply Finset.sum_congr rfl; intro t ht
    rw [hcast t ht]; push_cast; ring
  rw [hrew]
  -- Standard Faulhaber power sums on `Finset.range (d + 1)` (proved by 1-line induction each!)
  have hp0 : ∑ _t ∈ Finset.range (d + 1), (1 : ℝ) = (d : ℝ) + 1 := by simp
  have hp1 : 2 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) = (d : ℝ) * ((d : ℝ) + 1) := by
    clear hcast hrew hp0
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hp2 : 6 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 2 =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) := by
    clear hcast hrew hp0 hp1
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hp3 : 4 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 3 =
      ((d : ℝ) * ((d : ℝ) + 1)) ^ 2 := by
    clear hcast hrew hp0 hp1 hp2
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hp4 : 30 * ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 4 =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) * (3 * (d : ℝ) ^ 2 + 3 * (d : ℝ) - 1) := by
    clear hcast hrew hp0 hp1 hp2 hp3
    induction d with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  set S0 := ∑ _t ∈ Finset.range (d + 1), (1 : ℝ)
  set S1 := ∑ t ∈ Finset.range (d + 1), (t : ℝ)
  set S2 := ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 2
  set S3 := ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 3
  set S4 := ∑ t ∈ Finset.range (d + 1), (t : ℝ) ^ 4
  have hexp : ∑ t ∈ Finset.range (d + 1),
      (6 * ((m : ℝ) + 2 + (t : ℝ)) ^ 2 * ((m : ℝ) + 2 + (d : ℝ) - (t : ℝ)) ^ 2 -
        ((m : ℝ) + 2 + (t : ℝ)) ^ 4) =
      (6 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 2 + (d : ℝ)) ^ 2 - ((m : ℝ) + 2) ^ 4) * S0 +
      (12 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) * (d : ℝ) - 4 * ((m : ℝ) + 2) ^ 3) * S1 +
      (6 * (((m : ℝ) + 2 + (d : ℝ)) ^ 2 - 4 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) + ((m : ℝ) + 2) ^ 2) -
        6 * ((m : ℝ) + 2) ^ 2) * S2 +
      (-12 * (d : ℝ) - 4 * ((m : ℝ) + 2)) * S3 +
      5 * S4 := by
    simp only [S0, S1, S2, S3, S4, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t _; ring
  rw [hexp]
  linear_combination
    (30 * (6 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 2 + (d : ℝ)) ^ 2 - ((m : ℝ) + 2) ^ 4)) * hp0 +
    (15 * (12 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) * (d : ℝ) - 4 * ((m : ℝ) + 2) ^ 3)) * hp1 +
    (5 * (6 * (((m : ℝ) + 2 + (d : ℝ)) ^ 2 - 4 * ((m : ℝ) + 2) * ((m : ℝ) + 2 + (d : ℝ)) + ((m : ℝ) + 2) ^ 2) -
      6 * ((m : ℝ) + 2) ^ 2)) * hp2 +
    (30 / 4 * (-12 * (d : ℝ) - 4 * ((m : ℝ) + 2))) * hp3 +
    5 * hp4

/-- `X_0 * X_4 ≤ 6 * X_2^2` for ALL `n : ℕ` and ALL `r ≥ 0` (via fiberwise grouping by `a + b`). -/
lemma X0_mul_X4_le_six_X2_sq (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    Xp n 0 r * Xp n 4 r ≤ 6 * (Xp n 2 r) ^ 2 := by
  unfold Xp
  set I := Finset.Icc 2 (n - 1)
  have hdiff : 6 * (∑ k ∈ I, (k : ℝ) ^ 2 * r ^ k) ^ 2 -
      (∑ k ∈ I, (k : ℝ) ^ 0 * r ^ k) * (∑ k ∈ I, (k : ℝ) ^ 4 * r ^ k) =
      ∑ p ∈ I ×ˢ I, (6 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 4) * r ^ (p.1 + p.2) := by
    have hswap : ∑ p ∈ I ×ˢ I, (p.1 : ℝ) ^ 0 * r ^ p.1 * ((p.2 : ℝ) ^ 4 * r ^ p.2) =
        ∑ p ∈ I ×ˢ I, (p.1 : ℝ) ^ 4 * r ^ (p.1 + p.2) := by
      apply Finset.sum_bij (fun p _ => (p.2, p.1))
      · intro p hp; simp only [Finset.mem_product] at hp ⊢; exact ⟨hp.2, hp.1⟩
      · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp; simp only [Finset.mem_product] at hp; exact ⟨(p.2, p.1), Finset.mem_product.mpr ⟨hp.2, hp.1⟩, rfl⟩
      · intro p _; simp only [pow_zero, one_mul, pow_add]; ring
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_product',
        Finset.mul_sum, hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; rw [pow_add]; ring
  suffices hnn : 0 ≤ ∑ p ∈ I ×ˢ I, (6 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 4) * r ^ (p.1 + p.2) by
    linarith
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (2 * n)) (g := fun p => p.1 + p.2)
    (fun p hp => by simp only [Finset.mem_product, I, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega)]
  apply Finset.sum_nonneg
  intro s _
  by_cases hempty : ((I ×ˢ I).filter (fun p => p.1 + p.2 = s)).Nonempty
  · obtain ⟨p0, hp0⟩ := hempty
    simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp0
    set L := max 2 (s - (n - 1))
    have hL2 : 2 ≤ L := le_max_left _ _
    have h2Ls : 2 * L ≤ s := by omega
    set d := s - 2 * L
    set m := L - 2
    have hfib : ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 + p.2 = s),
          (6 * (p.1 : ℝ) ^ 2 * (p.2 : ℝ) ^ 2 - (p.1 : ℝ) ^ 4) * r ^ (p.1 + p.2) =
        (∑ t ∈ Finset.range (d + 1),
          (6 * ((m + 2 + t : ℕ) : ℝ) ^ 2 * ((m + 2 + d - t : ℕ) : ℝ) ^ 2 -
            ((m + 2 + t : ℕ) : ℝ) ^ 4)) * r ^ s := by
      rw [Finset.sum_mul]
      apply Finset.sum_bij (fun p _ => p.1 - L)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc, Finset.mem_range] at hp ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp1 hp2
        exact Prod.ext (by omega) (by omega)
      · intro t ht
        simp only [Finset.mem_range] at ht
        refine ⟨(L + t, s - (L + t)), ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, I, Finset.mem_Icc] at hp
        rw [hp.2, show m + 2 + (p.1 - L) = p.1 by omega, show m + 2 + d - (p.1 - L) = p.2 by omega]
    rw [hfib]
    exact mul_nonneg (sum_quartic_sym_nonneg d m) (pow_nonneg hr0 s)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty]

lemma X3_sq_le_X2_mul_X4 (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    (Xp n 3 r) ^ 2 ≤ Xp n 2 r * Xp n 4 r := by
  unfold Xp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 2 (n - 1))
    (fun k => (k : ℝ) * Real.sqrt (r ^ k))
    (fun k => (k : ℝ) ^ 2 * Real.sqrt (r ^ k))
  have hL : ∑ k ∈ Finset.Icc 2 (n - 1), ((k : ℝ) * Real.sqrt (r ^ k)) * ((k : ℝ) ^ 2 * Real.sqrt (r ^ k)) =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 3 * r ^ k := by
    apply Finset.sum_congr rfl; intro k _
    have hs := Real.mul_self_sqrt (pow_nonneg hr0 k)
    linear_combination (k : ℝ) ^ 3 * hs
  have hR1 : ∑ k ∈ Finset.Icc 2 (n - 1), ((k : ℝ) * Real.sqrt (r ^ k)) ^ 2 =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := by
    apply Finset.sum_congr rfl; intro k _
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k)]
  have hR2 : ∑ k ∈ Finset.Icc 2 (n - 1), ((k : ℝ) ^ 2 * Real.sqrt (r ^ k)) ^ 2 =
      ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 4 * r ^ k := by
    apply Finset.sum_congr rfl; intro k _
    rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 k)]; ring
  rwa [hL, hR1, hR2] at hcs

lemma X0_mul_X3_sq_le_six_X2_cube (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    Xp n 0 r * (Xp n 3 r) ^ 2 ≤ 6 * (Xp n 2 r) ^ 3 := by
  have h1 := X3_sq_le_X2_mul_X4 n hr0
  have h2 := X0_mul_X4_le_six_X2_sq n hr0
  have h0 : 0 ≤ Xp n 0 r := Finset.sum_nonneg fun k _ => by positivity
  have hX2 : 0 ≤ Xp n 2 r := Finset.sum_nonneg fun k _ => by positivity
  calc Xp n 0 r * (Xp n 3 r) ^ 2
      ≤ Xp n 0 r * (Xp n 2 r * Xp n 4 r) := mul_le_mul_of_nonneg_left h1 h0
    _ = Xp n 2 r * (Xp n 0 r * Xp n 4 r) := by ring
    _ ≤ Xp n 2 r * (6 * (Xp n 2 r) ^ 2) := mul_le_mul_of_nonneg_left h2 hX2
    _ = 6 * (Xp n 2 r) ^ 3 := by ring

lemma gSaddle_ge_two_thirds_X2 (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 / 3 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
  unfold gSaddle Xp
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro k _
  have hw := wFn_ge_two_thirds (pow_nonneg hr0 k) (pow_le_one₀ hr0 hr1)
  have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
  nlinarith

/-- Sharper lower bound `gSaddle n r ≥ (14/15) * Xp n 2 r` whenever `r^n ≤ 1/8` (`n ≥ 101`, `r ≥ 95/100`). -/
lemma gSaddle_ge_14_15_X2 {n : ℕ} {r : ℝ} (hn : 101 ≤ n) (hr0 : (95 / 100 : ℝ) ≤ r)
    (hr1 : r < 1) (hrn : r ^ n ≤ 1 / 8) :
    (14 / 15 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
  have h1r : 0 < 1 - r := by linarith
  have hrpos : 0 < r := by linarith
  -- Step 1: `gSaddle n r ≥ Xp n 2 r - (1/3) * Xp n 2 (r^3)`
  have hg_sub : Xp n 2 r - (1 / 3 : ℝ) * Xp n 2 (r ^ 3) ≤ gSaddle n r := by
    unfold gSaddle Xp
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_ge (pow_nonneg hrpos.le k)
    have h3 : (r ^ 3) ^ k = r ^ k * (r ^ k) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    rw [h3]
    have hnn : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  -- Step 2: Upper bound `Xp n 2 (r^3) * (1 - r)^3 ≤ 9 / 100`
  have hX2_r3 : Xp n 2 (r ^ 3) * (1 - r) ^ 3 ≤ 9 / 100 := by
    have hle1 : Xp n 2 (r ^ 3) ≤ ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 * (r ^ 3) ^ m := by
      unfold Xp
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k _ _; positivity
    have hgeom := sum_sq_geom (r ^ 3) (n - 1)
    rw [show n - 1 + 1 = n by omega] at hgeom
    have htail_nn : 0 ≤ (r ^ 3) ^ n * ((1 - r ^ 3) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 +
        2 * (1 - r ^ 3) * ((n - 1 : ℕ) : ℝ) + 1 + r ^ 3) := by
      have : r ^ 3 ≤ 1 := pow_le_one₀ hrpos.le hr1.le
      have : 0 ≤ 1 - r ^ 3 := by linarith
      positivity
    have h1r3 : 1 - r ^ 3 = (1 - r) * (1 + r + r ^ 2) := by ring
    have hnum : Xp n 2 (r ^ 3) * (1 - r ^ 3) ^ 3 ≤ r ^ 3 * (1 + r ^ 3) := by
      have hmul := mul_le_mul_of_nonneg_right hle1 (pow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 3) 3)
      linarith
    have hden_ge : (285 / 100 : ℝ) ^ 3 ≤ (1 + r + r ^ 2) ^ 3 := by
      apply pow_le_pow_left₀ (by norm_num) (by nlinarith) 3
    have hnum_le : r ^ 3 * (1 + r ^ 3) ≤ 2 := by
      have : r ^ 3 ≤ 1 := pow_le_one₀ hrpos.le hr1.le
      nlinarith [pow_nonneg hrpos.le 3]
    rw [h1r3, mul_pow] at hnum
    have hnn : 0 ≤ Xp n 2 (r ^ 3) * (1 - r) ^ 3 := by
      have : 0 ≤ Xp n 2 (r ^ 3) := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    nlinarith
  -- Step 3: Lower bound `Xp n 2 r * (1 - r)^3 ≥ 45 / 100` (from `r^n ≤ 1/8`)
  have hX2_r : 45 / 100 ≤ Xp n 2 r * (1 - r) ^ 3 := by
    have hgeom := sum_sq_geom r (n - 1)
    rw [show n - 1 + 1 = n by omega] at hgeom
    have hsplit : ∑ m ∈ Finset.range n, (m : ℝ) ^ 2 * r ^ m = r + Xp n 2 r := by
      have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp [Xp]
    rw [hsplit] at hgeom
    -- Bound `u := (n - 1) * (1 - r)`: notice `r^n ≤ 1/8` and `r^n * (u^2 + 2u + 2)`!
    -- Since `r ≤ exp(-(1 - r))`, `r^n ≤ exp(-n*(1-r))`, and `u ≤ n*(1-r)`:
    -- Let `v := n * (1 - r)`. Since `r = exp(log r)` and `1 - r ≤ -log r`, `v ≤ -log(r^n)`.
    -- Wait: we need an UPPER bound on `r^n * (u^2 + 2u + 2)`!
    -- Directly: `u ≤ v := n * (1 - r)`. Since `r ≤ exp(-(1-r))` (`Real.add_one_le_exp`),
    -- `r^n ≤ exp(-v)`! And what if `v < 2`? Check: since `r^n ≤ 1/8` and `log r ≥ -(1-r)/r` (`1 - 1/r ≤ log r`? Wait: `1/r - 1 = (1-r)/r`, `log(1/r) ≤ 1/r - 1 = (1-r)/r`, so `n * (1-r) / r ≥ -log(r^n) ≥ log 8 > 2.079` -> `v ≥ 0.95 * 2.079 = 1.975 > 19/10`!!).
    -- AND `(v^2 + 2v + 2) * exp(-v)` is DECREASING on `[0, ∞)` (derivative `-v^2 * exp(-v) ≤ 0`)!
    -- At `v = 19/10`: `(3.61 + 3.8 + 2) * exp(-1.9) = 9.41 * 0.1496 = 1.408 < 141/100`!
    -- Meanwhile `r * (1 + r) - r * (1 - r)^3 ≥ 0.95 * 1.95 - 1 * 0.05^3 = 1.852`!
    -- `1.852 - 1.408 = 0.444`... let's use `log 8 > 2079/1000` -> `v ≥ 0.95 * 2.079 = 1.975 > 197/100` ->
    -- `(1.97^2 + 3.94 + 2) * exp(-1.97) = 9.821 * 0.13946 = 1.370 < 138/100` -> `1.852 - 1.370 = 0.482 > 45/100`!!
    set v : ℝ := (n : ℝ) * (1 - r)
    have hv_ge : (197 / 100 : ℝ) ≤ v := by
      have hlog_inv : -Real.log r ≤ (1 - r) / r := by
        have h1 : Real.log (r⁻¹) ≤ r⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
        rw [Real.log_inv] at h1
        have h2 : r⁻¹ - 1 = (1 - r) / r := by field_simp [hrpos.ne']
        linarith
      have hlog8 : (2079 / 1000 : ℝ) ≤ -Real.log (r ^ n) := by
        have h1 : Real.log (r ^ n) ≤ Real.log (1 / 8 : ℝ) :=
          Real.log_le_log (pow_pos hrpos n) hrn
        have h2 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
          rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
        have h3 : (693 / 1000 : ℝ) < Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
        linarith
      rw [Real.log_pow] at hlog8
      have hv_div : (2079 / 1000 : ℝ) ≤ v / r := by
        have : (n : ℝ) * (-Real.log r) ≤ (n : ℝ) * ((1 - r) / r) :=
          mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg n)
        have hrew : (n : ℝ) * ((1 - r) / r) = v / r := by dsimp only [v]; ring
        linarith
      rw [le_div_iff₀ hrpos] at hv_div
      nlinarith
    have hrn_exp : r ^ n ≤ Real.exp (-v) := by
      have h1 : r ≤ Real.exp (-(1 - r)) := by
        have := Real.add_one_le_exp (-(1 - r)); linarith
      calc r ^ n ≤ (Real.exp (-(1 - r))) ^ n := pow_le_pow_left₀ hrpos.le h1 n
        _ = Real.exp (-v) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [v]; ring
    have hdec : (v ^ 2 + 2 * v + 2) * Real.exp (-v) ≤
        ((197 / 100 : ℝ) ^ 2 + 2 * (197 / 100) + 2) * Real.exp (-(197 / 100 : ℝ)) := by
      have hmono : AntitoneOn (fun x => (x ^ 2 + 2 * x + 2) * Real.exp (-x)) (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact (((continuous_pow 2).add (continuous_const.mul continuous_id)).add continuous_const).mul
            (Real.continuous_exp.comp continuous_neg) |>.continuousOn
        · intro x _; exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
            (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp) |>.differentiableAt.differentiableWithinAt
        · intro x _
          have hd : HasDerivAt (fun t => (t ^ 2 + 2 * t + 2) * Real.exp (-t))
              (-(x ^ 2) * Real.exp (-x)) x := by
            have h1 := (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
              (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp)
            exact h1.congr_deriv (by
              dsimp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply, id_eq]
              norm_num; ring)
          rw [hd.deriv]; nlinarith [Real.exp_pos (-x), sq_nonneg x]
      exact hmono (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hv_ge
    have hexp_ub : Real.exp (-(197 / 100 : ℝ)) ≤ 140 / 1000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 197 / 100) 9
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs ⊢
      linarith
    have hu_le : ((n - 1 : ℕ) : ℝ) * (1 - r) ≤ v := by
      dsimp only [v]
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    have hpoly_le : (1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r ≤
        v ^ 2 + 2 * v + 2 := by
      have : ((n - 1 : ℕ) : ℝ) ^ 2 * (1 - r) ^ 2 ≤ v ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu_le 2
      nlinarith
    have htail_ub : r ^ n * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r) ≤
        138 / 100 := by
      have h1 := mul_le_mul hrn_exp hpoly_le (by positivity) (Real.exp_pos _).le
      have h2 : ((197 / 100 : ℝ) ^ 2 + 2 * (197 / 100) + 2) * Real.exp (-(197 / 100 : ℝ)) ≤ 138 / 100 := by
        nlinarith
      linarith
    have hr_term : r * (1 - r) ^ 3 ≤ 1 / 1000 := by
      have h1 : (1 - r) ^ 3 ≤ (5 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ h1r.le (by linarith) 3
      nlinarith
    have hmain : (185 / 100 : ℝ) ≤ r * (1 + r) := by nlinarith
    rw [add_mul] at hgeom
    linarith
  have hratio : Xp n 2 (r ^ 3) ≤ (1 / 5 : ℝ) * Xp n 2 r := by
    have hpos3 : 0 < (1 - r) ^ 3 := pow_pos h1r 3
    nlinarith
  linarith

end BorweinH1


-- ---- Section 4C: Trig Taylor Bounds & Region S(0.55) Pointwise Bounds ----

namespace BorweinH1

open Finset Polynomial

private lemma sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  have hmono : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_sin).continuousOn
    · intro x _; exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun t => t - Real.sin t) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]
      linarith [Real.cos_le_one x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, sub_zero] at h
  linarith

lemma one_sub_cos_le_half_sq (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - Real.cos t ≤ t ^ 2 / 2 by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith); rwa [Real.cos_neg, neg_sq] at this
  intro t ht
  have hmono : MonotoneOn (fun x => x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)).continuousOn
    · intro x _
      exact (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => y ^ 2 / 2 - (1 - Real.cos y)) (x - Real.sin x) x := by
        have h1 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x))
        have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - (0 - -Real.sin x) = x - Real.sin x := by
          norm_num
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [sin_le_self_of_nonneg (Set.mem_Ici.mp (interior_subset hx))]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

private lemma sin_ge_sub_cube_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  have hmono : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sin.sub (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · intro x _
      exact ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6)) (Real.cos x - 1 + x ^ 2 / 2) x := by
        have h1 := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))
        have heq : Real.cos x - (1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) = Real.cos x - 1 + x ^ 2 / 2 := by
          norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [one_sub_cos_le_half_sq x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self] at h
  linarith

lemma one_sub_cos_ge_quad (u : ℝ) : u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 - t ^ 4 / 24 ≤ 1 - Real.cos t by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [Real.cos_neg, neg_sq, h4] at this
  intro t ht
  have hmono : MonotoneOn (fun x => (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.sub Real.continuous_cos).sub
        (((continuous_pow 2).div_const 2).sub ((continuous_pow 4).div_const 24))).continuousOn
    · intro x _
      exact (((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x)).sub
        (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 24))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hd : HasDerivAt (fun y => (1 - Real.cos y) - (y ^ 2 / 2 - y ^ 4 / 24))
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        have h1 := ((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x)).sub
          (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 24))
        have heq : 0 - -Real.sin x - (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24) =
            Real.sin x - (x - x ^ 3 / 6) := by norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [sin_ge_sub_cube_of_nonneg (Set.mem_Ici.mp (interior_subset hx))]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr ht) ht
  simp only [Real.cos_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

private lemma sin_le_fifth_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have hmono : MonotoneOn (fun x => (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
    · intro x _
      exact ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun y => (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y)
          ((1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24)) x := by
        have h1 := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)
        have heq : 1 - ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 - Real.cos x =
            (1 - Real.cos x) - (x ^ 2 / 2 - x ^ 4 / 24) := by norm_num; ring
        rwa [heq] at h1
      rw [hd.deriv]
      linarith [one_sub_cos_ge_quad x]
  have h := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hu) hu
  simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_self, add_zero] at h
  linarith

private lemma sin_le_82_100_mul {u : ℝ} (hu : 11 / 10 ≤ u) : Real.sin u ≤ (82 / 100 : ℝ) * u := by
  by_cases hle : u ≤ 5 / 4
  · have h5 := sin_le_fifth_of_nonneg (by linarith : 0 ≤ u)
    have hu2_lo : (121 / 100 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu2_hi : u ^ 2 ≤ 25 / 16 := by nlinarith
    have hfac : u - u ^ 3 / 6 + u ^ 5 / 120 - (82 / 100 : ℝ) * u =
        u * (18 / 100 - u ^ 2 / 6 + u ^ 4 / 120) := by ring
    have hinner : (18 / 100 : ℝ) - u ^ 2 / 6 + u ^ 4 / 120 ≤ 0 := by
      have hquad : (u ^ 2 - 121 / 100) * (u ^ 2 - 25 / 16) ≤ 0 := by nlinarith
      nlinarith
    nlinarith
  · have h1 := Real.sin_le_one u
    linarith

private lemma neg_log_one_sub_ge_quad {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z + z ^ 2 / 2 ≤ -Real.log (1 - z) := by
  have hmono : MonotoneOn (fun t => -Real.log (1 - t) - (t + t ^ 2 / 2)) (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · intro t ht
      have h1t : (1 - t : ℝ) ≠ 0 := by linarith [ht.2]
      exact ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h1t).neg.sub
        ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))).continuousAt.continuousWithinAt
    · intro t ht
      have h1t : (1 - t : ℝ) ≠ 0 := by linarith [(interior_subset ht).2]
      exact ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h1t).neg.sub
        ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have h1t_pos : 0 < 1 - t := by linarith [ht'.2]
      have hd : HasDerivAt (fun s => -Real.log (1 - s) - (s + s ^ 2 / 2)) (t ^ 2 / (1 - t)) t := by
        have h1 := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log h1t_pos.ne').neg.sub
          ((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2))
        exact h1.congr_deriv (by
          dsimp only [Pi.sub_apply, id_eq]; norm_num; field_simp [h1t_pos.ne']; ring)
      rw [hd.deriv]
      positivity
  have h := hmono ⟨le_refl 0, hz0⟩ ⟨hz0, le_refl z⟩ hz0
  simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero] at h
  linarith

lemma one_sub_cos_ge_two_fifths_sq_sub (u : ℝ) :
    (2 / 5 : ℝ) * u ^ 2 - (1 / 48 : ℝ) * u ^ 4 ≤ 1 - Real.cos u := by
  suffices h : ∀ t : ℝ, 0 ≤ t → (2 / 5 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4 ≤ 1 - Real.cos t by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (by linarith)
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [Real.cos_neg, neg_sq, h4] at this
  intro t ht
  by_cases hlo : t ^ 2 ≤ 24 / 5
  · have hq := one_sub_cos_ge_quad t
    have hdiff : (2 / 5 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4 ≤ t ^ 2 / 2 - t ^ 4 / 24 := by
      have : 0 ≤ (t ^ 2 / 48) * (24 / 5 - t ^ 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    linarith
  · by_cases hhi : 96 / 5 ≤ t ^ 2
    · have h0 : 0 ≤ 1 - Real.cos t := by linarith [Real.cos_le_one t]
      have hle : (2 / 5 : ℝ) * t ^ 2 - (1 / 48 : ℝ) * t ^ 4 ≤ 0 := by
        have : 0 ≤ (t ^ 2 / 48) * (t ^ 2 - 96 / 5) := mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
    · have ht_lo : (219 / 100 : ℝ) < t := by nlinarith
      have ht_hi : t < 439 / 100 := by nlinarith
      have hcos_eq : 1 - Real.cos t = 2 - (1 - Real.cos (t - Real.pi)) := by
        rw [Real.cos_sub_pi]; ring
      have hlb : 2 - (t - Real.pi) ^ 2 / 2 ≤ 1 - Real.cos t := by
        rw [hcos_eq]; linarith [one_sub_cos_le_half_sq (t - Real.pi)]
      have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
      have hpi_hi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
      set v := t - 3
      have hv_lo : -(81 / 100 : ℝ) ≤ v := by dsimp only [v]; linarith
      have hv_hi : v ≤ 139 / 100 := by dsimp only [v]; linarith
      have ht_eq : t = v + 3 := by dsimp only [v]; ring
      have hpi_sq : (t - Real.pi) ^ 2 / 2 ≤ (v - 14155 / 100000) ^ 2 / 2 + 1 / 5000 := by
        set d := Real.pi - 314155 / 100000
        have hd : |d| ≤ 5 / 100000 := by
          rw [abs_le]; dsimp only [d]; constructor <;> linarith
        have hvd : |v - 14155 / 100000| ≤ 13 / 10 := by
          rw [abs_le]; constructor <;> linarith
        have htr : t - Real.pi = (v - 14155 / 100000) - d := by dsimp only [v, d]; ring
        rw [htr]
        have hprod : -(v - 14155 / 100000) * d ≤ (13 / 10 : ℝ) * (5 / 100000) := by
          have := le_abs_self (-(v - 14155 / 100000) * d)
          rw [abs_mul, abs_neg] at this
          have hm := mul_le_mul hvd hd (abs_nonneg d) (by norm_num)
          linarith
        have hd2 : d ^ 2 ≤ (5 / 100000 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg d) hd 2
          rwa [sq_abs] at this
        nlinarith
      have hpoly : (2 / 5 : ℝ) * (v + 3) ^ 2 - (1 / 48 : ℝ) * (v + 3) ^ 4 ≤
          2 - (v - 14155 / 100000) ^ 2 / 2 - 1 / 5000 := by
        have hcub : (9 / 400 : ℝ) * v ^ 2 ≤ (9 / 40 : ℝ) * v ^ 2 + (1 / 4 : ℝ) * v ^ 3 + (1 / 48 : ℝ) * v ^ 4 := by
          have h1 : (9 / 400 : ℝ) ≤ 9 / 40 + (1 / 4 : ℝ) * v := by linarith
          have h2 : (9 / 400 : ℝ) * v ^ 2 ≤ (9 / 40 + (1 / 4 : ℝ) * v) * v ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
          nlinarith [pow_nonneg (sq_nonneg v) 2]
        nlinarith [sq_nonneg (v - 1 / 5)]
      rw [ht_eq] at hlb ⊢
      linarith

/-- Normalized squared modulus `M_2(x, u) = |1 + x e^{iu} + x^2 e^{2iu}|^2 / (1 + x + x^2)^2`. -/
noncomputable def M2Fn (x u : ℝ) : ℝ :=
  1 - 2 * x * wFn x * (1 - Real.cos u) + 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2

/-- Centered phase error `ψ(x, u) = arg(1 + x e^{iu} + x^2 e^{2iu}) - h(x) u`. -/
noncomputable def psiFn (x u : ℝ) : ℝ :=
  Real.arctan ((x * Real.sin u + x ^ 2 * Real.sin (2 * u)) /
    (1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u))) - hFn x * u

lemma norm_sq_one_add_add_sq (x u : ℝ) (hx : 0 ≤ x) :
    ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 * M2Fn x u := by
  have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).re =
      1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)).im =
      x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  unfold M2Fn wFn
  have hD : (1 + x + x ^ 2) ^ 2 ≠ 0 := (pow_pos (one_add_x_add_sq_pos hx) 2).ne'
  have hc2 : Real.cos (2 * u) = 2 * Real.cos u ^ 2 - 1 := Real.cos_two_mul u
  have hs2 : Real.sin (2 * u) = 2 * Real.sin u * Real.cos u := Real.sin_two_mul u
  have hcs : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  rw [hc2, hs2]
  field_simp [hD]
  linear_combination (x ^ 2 + 4 * x ^ 3 * Real.cos u + 4 * x ^ 4 * Real.cos u ^ 2) * hcs

lemma re_one_add_add_sq_pos {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    0 < 1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
  by_cases hxh : x ≤ 1 / 2
  · have hc1 : -1 ≤ Real.cos u := Real.neg_one_le_cos u
    have hc2 : -1 ≤ Real.cos (2 * u) := Real.neg_one_le_cos (2 * u)
    nlinarith
  · have hu2 : u ^ 2 ≤ 605 / 1000 := by nlinarith
    have hc1 : 1 - u ^ 2 / 2 ≤ Real.cos u := by linarith [one_sub_cos_le_half_sq u]
    have hc2 : 1 - 2 * u ^ 2 ≤ Real.cos (2 * u) := by
      have := one_sub_cos_le_half_sq (2 * u); linarith
    nlinarith

lemma M2Fn_ge_63_100 {x u : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (63 / 100 : ℝ) ≤ M2Fn x u := by
  unfold M2Fn
  have hs : 1 - Real.cos u ≤ u ^ 2 / 2 := one_sub_cos_le_half_sq u
  have hw_nn : 0 ≤ wFn x := by unfold wFn; positivity
  have hw_le : wFn x ≤ 6 / 5 := wFn_le x
  have hsq : 0 ≤ 4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
  have hprod : 2 * x * wFn x * (1 - Real.cos u) ≤ x * wFn x * u ^ 2 := by
    have : 0 ≤ 2 * x * wFn x := by positivity
    nlinarith
  have hxw : x * wFn x * u ^ 2 ≤ (6 / 5 : ℝ) * (11 / 20) ^ 2 := by
    have h1 : x * wFn x * u ^ 2 = wFn x * (x * u ^ 2) := by ring
    rw [h1]
    exact mul_le_mul hw_le hxu (by positivity) (by norm_num)
  linarith

lemma complex_one_add_add_sq_polar {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I) =
      (((1 + x + x ^ 2) * Real.sqrt (M2Fn x u) : ℝ) : ℂ) *
        Complex.exp (((psiFn x u + hFn x * u : ℝ) : ℂ) * Complex.I) := by
  set z : ℂ := (1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)
  have hre : z.re = 1 + x * Real.cos u + x ^ 2 * Real.cos (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    dsimp only [z]
    simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have him : z.im = x * Real.sin u + x ^ 2 * Real.sin (2 * u) := by
    have h2 : (2 : ℂ) * (u : ℂ) * Complex.I = ((2 * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have he2r : (Complex.exp (2 * (u : ℂ) * Complex.I)).re = Real.cos (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_re]
    have he2i : (Complex.exp (2 * (u : ℂ) * Complex.I)).im = Real.sin (2 * u) := by
      rw [h2, Complex.exp_ofReal_mul_I_im]
    dsimp only [z]
    simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      he2r, he2i, sq]
  have hre_pos : 0 < z.re := by rw [hre]; exact re_one_add_add_sq_pos hx0 hx1 hxu
  have hnorm : ‖z‖ = (1 + x + x ^ 2) * Real.sqrt (M2Fn x u) := by
    have hsq := norm_sq_one_add_add_sq x u hx0
    have hM : 0 ≤ M2Fn x u := by linarith [M2Fn_ge_63_100 hx0 hx1 hxu]
    have hD : 0 ≤ 1 + x + x ^ 2 := (one_add_x_add_sq_pos hx0).le
    rw [← Real.sqrt_sq (norm_nonneg z), hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hD]
  have hang : psiFn x u + hFn x * u = Real.arctan (z.im / z.re) := by
    unfold psiFn; rw [hre, him]; ring
  rw [← hnorm, hang]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]
    have h1 : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
      have hsq : 1 + (z.im / z.re) ^ 2 = (‖z‖ / z.re) ^ 2 := by
        rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; field_simp [hre_pos.ne']
      rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg z) hre_pos.le)]
    rw [h1]
    have hnz : ‖z‖ ≠ 0 := by
      intro h0; have := norm_eq_zero.mp h0; rw [this] at hre_pos; simp at hre_pos
    field_simp [hre_pos.ne', hnz]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
    have h1 : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
      have hsq : 1 + (z.im / z.re) ^ 2 = (‖z‖ / z.re) ^ 2 := by
        rw [div_pow, div_pow, Complex.sq_norm, Complex.normSq_apply]; field_simp [hre_pos.ne']
      rw [hsq, Real.sqrt_sq (div_nonneg (norm_nonneg z) hre_pos.le)]
    rw [h1]
    have hnz : ‖z‖ ≠ 0 := by
      intro h0; have := norm_eq_zero.mp h0; rw [this] at hre_pos; simp at hre_pos
    field_simp [hre_pos.ne', hnz]

private lemma poly_P1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ ((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) *
        (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
      (8 / 25 : ℝ) * (1 + x + x ^ 2) ^ 4 - x * (1 + 4 * x + x ^ 2) ^ 2 +
      (139 / 100 : ℝ) * x * (1 + x + x ^ 2) ^ 2 := by
  by_cases hxh : x ≤ 1 / 2
  · set u := 2 * x
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hident : ((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) *
          (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
        (8 / 25 : ℝ) * (1 + x + x ^ 2) ^ 4 - x * (1 + 4 * x + x ^ 2) ^ 2 +
        (139 / 100 : ℝ) * x * (1 + x + x ^ 2) ^ 2 =
        (237 / 625 : ℝ) * (1 - u) ^ 8 + (20231 / 5000 : ℝ) * u * (1 - u) ^ 7 +
        (21723 / 1250 : ℝ) * u ^ 2 * (1 - u) ^ 6 + (791301 / 20000 : ℝ) * u ^ 3 * (1 - u) ^ 5 +
        (130801 / 2500 : ℝ) * u ^ 4 * (1 - u) ^ 4 + (3280047 / 80000 : ℝ) * u ^ 5 * (1 - u) ^ 3 +
        (1476591 / 80000 : ℝ) * u ^ 6 * (1 - u) ^ 2 + (348797 / 80000 : ℝ) * u ^ 7 * (1 - u) +
        (35013 / 80000 : ℝ) * u ^ 8 := by dsimp only [u]; ring
    rw [hident]; positivity
  · set u := 2 * x - 1
    have hu0 : 0 ≤ u := by dsimp only [u]; linarith
    have hu1 : 0 ≤ 1 - u := by dsimp only [u]; linarith
    have hident : ((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) *
          (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
        (8 / 25 : ℝ) * (1 + x + x ^ 2) ^ 4 - x * (1 + 4 * x + x ^ 2) ^ 2 +
        (139 / 100 : ℝ) * x * (1 + x + x ^ 2) ^ 2 =
        (35013 / 80000 : ℝ) * (1 - u) ^ 8 + (211411 / 80000 : ℝ) * u * (1 - u) ^ 7 +
        (514889 / 80000 : ℝ) * u ^ 2 * (1 - u) ^ 6 + (825921 / 80000 : ℝ) * u ^ 3 * (1 - u) ^ 5 +
        (766011 / 40000 : ℝ) * u ^ 4 * (1 - u) ^ 4 + (697377 / 20000 : ℝ) * u ^ 5 * (1 - u) ^ 3 +
        (398001 / 10000 : ℝ) * u ^ 6 * (1 - u) ^ 2 + (118071 / 5000 : ℝ) * u ^ 7 * (1 - u) +
        (14067 / 2500 : ℝ) * u ^ 8 := by dsimp only [u]; ring
    rw [hident]; positivity

private lemma poly_P2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
      (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
      x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
        4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) := by
  by_cases hx18 : x ≤ 1 / 8
  · set v := 8 * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hident : (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
        (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
        x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
          4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) =
        (17 / 150 : ℝ) * (1 - v) ^ 8 + (2812723 / 3840000 : ℝ) * v * (1 - v) ^ 7 +
        (7646261 / 3840000 : ℝ) * v ^ 2 * (1 - v) ^ 6 + (22561291 / 7680000 : ℝ) * v ^ 3 * (1 - v) ^ 5 +
        (242437 / 96000 : ℝ) * v ^ 4 * (1 - v) ^ 4 + (7735793 / 6144000 : ℝ) * v ^ 5 * (1 - v) ^ 3 +
        (336356723 / 983040000 : ℝ) * v ^ 6 * (1 - v) ^ 2 + (46073491 / 983040000 : ℝ) * v ^ 7 * (1 - v) +
        (125987341 / 31457280000 : ℝ) * v ^ 8 := by dsimp only [v]; ring
    rw [hident]; positivity
  · by_cases hx14 : x ≤ 1 / 4
    · set v := 8 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hident : (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
          (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
          x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
            4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) =
          (125987341 / 31457280000 : ℝ) * (1 - v) ^ 8 + (33840359 / 1966080000 : ℝ) * v * (1 - v) ^ 7 +
          (52913417 / 393216000 : ℝ) * v ^ 2 * (1 - v) ^ 6 + (115367221 / 163840000 : ℝ) * v ^ 3 * (1 - v) ^ 5 +
          (119711261 / 65536000 : ℝ) * v ^ 4 * (1 - v) ^ 4 + (105613767 / 40960000 : ℝ) * v ^ 5 * (1 - v) ^ 3 +
          (83877363 / 40960000 : ℝ) * v ^ 6 * (1 - v) ^ 2 + (1771539 / 2048000 : ℝ) * v ^ 7 * (1 - v) +
          (6218599 / 40960000 : ℝ) * v ^ 8 := by dsimp only [v]; ring
      rw [hident]; positivity
    · set v := (4 * x - 1) / 3
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hident : (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 -
          (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 +
          x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
            4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2) =
          (6218599 / 40960000 : ℝ) * (1 - v) ^ 8 + (4239277 / 1280000 : ℝ) * v * (1 - v) ^ 7 +
          (141856697 / 5120000 : ℝ) * v ^ 2 * (1 - v) ^ 6 + (18387551 / 160000 : ℝ) * v ^ 3 * (1 - v) ^ 5 +
          (6876199 / 25600 : ℝ) * v ^ 4 * (1 - v) ^ 4 + (239250551 / 640000 : ℝ) * v ^ 5 * (1 - v) ^ 3 +
          (198213331 / 640000 : ℝ) * v ^ 6 * (1 - v) ^ 2 + (91019789 / 640000 : ℝ) * v ^ 7 * (1 - v) +
          (4502641 / 160000 : ℝ) * v ^ 8 := by dsimp only [v]; ring
      rw [hident]; positivity

private lemma poly_P3a_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
      (1 - x ^ 2) * (1 + 7 * x + x ^ 2) := by
  by_cases hx14 : x ≤ 1 / 4
  · set v := 4 * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
        (1 - x ^ 2) * (1 + 7 * x + x ^ 2) =
        (203 / 625 : ℝ) * (1 - v) ^ 6 + (61 / 50 : ℝ) * v * (1 - v) ^ 5 +
        (34841 / 20000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (121961 / 80000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
        (118839 / 80000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (311931 / 256000 : ℝ) * v ^ 5 * (1 - v) +
        (2104281 / 5120000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
    rw [hid]; positivity
  · by_cases hx12 : x ≤ 1 / 2
    · set v := 4 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2) =
          (2104281 / 5120000 : ℝ) * (1 - v) ^ 6 + (1188297 / 320000 : ℝ) * v * (1 - v) ^ 5 +
          (17869089 / 1280000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (547579 / 20000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (9410051 / 320000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (65687 / 4000 : ℝ) * v ^ 5 * (1 - v) +
          (298947 / 80000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity
    · set v := 2 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2) =
          (298947 / 80000 : ℝ) * (1 - v) ^ 6 + (1376783 / 40000 : ℝ) * v * (1 - v) ^ 5 +
          (647231 / 5000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (2544533 / 10000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (1381881 / 5000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (197199 / 1250 : ℝ) * v ^ 5 * (1 - v) +
          (23184 / 625 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity

private lemma poly_P3b_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2) *
        ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
      (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) := by
  by_cases hx14 : x ≤ 1 / 4
  · set v := 4 * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
          ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
        (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) =
        (67933 / 100000 : ℝ) * (1 - v) ^ 6 + (229369 / 80000 : ℝ) * v * (1 - v) ^ 5 +
        (1790297 / 400000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (19495323 / 6400000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
        (20474163 / 25600000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (277867 / 2560000 : ℝ) * v ^ 5 * (1 - v) +
        (215331 / 3200000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
    rw [hid]; positivity
  · by_cases hx12 : x ≤ 1 / 2
    · set v := 4 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) =
          (215331 / 3200000 : ℝ) * (1 - v) ^ 6 + (8946553 / 12800000 : ℝ) * v * (1 - v) ^ 5 +
          (96046343 / 25600000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (62572223 / 6400000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (10287909 / 800000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (2659631 / 320000 : ℝ) * v ^ 5 * (1 - v) +
          (3373689 / 1600000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity
    · set v := 2 * x - 1
      have hv0 : 0 ≤ v := by dsimp only [v]; linarith
      have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
      have hid : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800)) =
          (3373689 / 1600000 : ℝ) * (1 - v) ^ 6 + (8532523 / 400000 : ℝ) * v * (1 - v) ^ 5 +
          (138806637 / 1600000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (145309489 / 800000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
          (83037863 / 400000 : ℝ) * v ^ 4 * (1 - v) ^ 2 + (12354887 / 100000 : ℝ) * v ^ 5 * (1 - v) +
          (752031 / 25000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
      rw [hid]; positivity

private lemma poly_H1_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 121 / 800) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) := by
  set v := (800 / 121 : ℝ) * x
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * x) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * x) =
      (981 / 2500 : ℝ) * (1 - v) ^ 4 + (981 / 625 : ℝ) * v * (1 - v) ^ 3 +
      (717083679 / 320000000 : ℝ) * v ^ 2 * (1 - v) ^ 2 +
      (214811679 / 160000000 : ℝ) * v ^ 3 * (1 - v) +
      (285790058862261 / 1024000000000000 : ℝ) * v ^ 4 := by dsimp only [v]; ring
  rw [hid]; positivity

private lemma poly_H2_nonneg {x : ℝ} (hx0 : 121 / 800 ≤ x) :
    0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) := by
  set y := x - 121 / 800
  have hy0 : 0 ≤ y := by dsimp only [y]; linarith
  have hid : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800)) -
      ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * (121 / 800)) =
      (285790058862261 / 1024000000000000 : ℝ) +
      (1894157709741 / 320000000000 : ℝ) * y +
      (226770063 / 800000000 : ℝ) * y ^ 2 +
      (3511101 / 500000 : ℝ) * y ^ 3 + (981 / 2500 : ℝ) * y ^ 4 := by dsimp only [y]; ring
  rw [hid]; positivity

private lemma neg_half_log_M2_deriv_nn {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    0 ≤ x * wFn x * y + (8 / 25 : ℝ) * x * y ^ 3 -
      (x * wFn x - 4 * x ^ 2 * (1 - Real.cos y) / (1 + x + x ^ 2) ^ 2) * Real.sin y / M2Fn x y := by
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hw_pos : 0 < wFn x := by unfold wFn; positivity
  have hM : (63 / 100 : ℝ) ≤ M2Fn x y := M2Fn_ge_63_100 hx0 hx1 hxy
  have hM_pos : 0 < M2Fn x y := by linarith
  set s := 1 - Real.cos y
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one y]
  have hs_ub : s ≤ y ^ 2 / 2 := one_sub_cos_le_half_sq y
  have hM_w : 1 - (121 / 400 : ℝ) * wFn x ≤ M2Fn x y := by
    unfold M2Fn
    have h1 : 2 * x * wFn x * (1 - Real.cos y) ≤ (121 / 400 : ℝ) * wFn x := by
      have h2 : 2 * x * (1 - Real.cos y) ≤ x * y ^ 2 := by nlinarith [hs_ub]
      have h3 : (2 * x * (1 - Real.cos y)) * wFn x ≤ (121 / 400 : ℝ) * wFn x :=
        mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
      linarith
    have hsq : 0 ≤ 4 * x ^ 2 * (1 - Real.cos y) ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
    linarith
  rw [sub_nonneg, div_le_iff₀ hM_pos]
  have hterm_extra : 0 ≤ x * wFn x * y * (4 * x ^ 2 * s ^ 2 / (1 + x + x ^ 2) ^ 2) := by positivity
  have hrew : (x * wFn x * y + (8 / 25 : ℝ) * x * y ^ 3) * M2Fn x y -
      (x * wFn x - 4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y =
      x * wFn x * (y - Real.sin y) - 2 * (x * wFn x) ^ 2 * s * y +
        (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y +
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y +
        x * wFn x * y * (4 * x ^ 2 * s ^ 2 / (1 + x + x ^ 2) ^ 2) := by
    unfold M2Fn; dsimp only [s]; ring
  suffices hcore : 0 ≤ x * wFn x * (y - Real.sin y) - 2 * (x * wFn x) ^ 2 * s * y +
      (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y +
      (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y by linarith
  by_cases hy1 : y ≤ 11 / 10
  · have h5 := sin_le_fifth_of_nonneg hy0
    have hsub : (156 / 1000 : ℝ) * y ^ 3 ≤ y - Real.sin y := by
      have hy2 : y ^ 2 ≤ 121 / 100 := by nlinarith
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
      have : y ^ 5 ≤ (121 / 100 : ℝ) * y ^ 3 := by nlinarith
      linarith
    have hsin_lb : (79 / 100 : ℝ) * y ≤ Real.sin y := by
      have h3 := sin_ge_sub_cube_of_nonneg hy0
      have hy2 : y ^ 2 ≤ 121 / 100 := by nlinarith
      have : y ^ 3 ≤ (121 / 100 : ℝ) * y := by nlinarith
      linarith
    have hs_lb : (44 / 100 : ℝ) * y ^ 2 ≤ s := by
      have h4 := one_sub_cos_ge_quad y
      have hy2 : y ^ 2 ≤ 121 / 100 := by nlinarith
      have : y ^ 4 ≤ (121 / 100 : ℝ) * y ^ 2 := by nlinarith [sq_nonneg y]
      linarith
    have h2xw : 2 * (x * wFn x) ^ 2 * s * y ≤ (x * wFn x) ^ 2 * y ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hs_ub (by positivity : 0 ≤ 2 * (x * wFn x) ^ 2 * y)
      linarith
    have hsin_term : (139 / 100 : ℝ) * (x ^ 2 / (1 + x + x ^ 2) ^ 2) * y ^ 3 ≤
        (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by
      have h1 : (139 / 400 : ℝ) * y ^ 3 ≤ s * Real.sin y := by
        have := mul_le_mul hs_lb hsin_lb (by positivity) hs0
        have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
        linarith
      have h2 : 0 ≤ 4 * x ^ 2 / (1 + x + x ^ 2) ^ 2 := by positivity
      have h3 := mul_le_mul_of_nonneg_left h1 h2
      have hl : (4 * x ^ 2 / (1 + x + x ^ 2) ^ 2) * ((139 / 400 : ℝ) * y ^ 3) =
          (139 / 100 : ℝ) * (x ^ 2 / (1 + x + x ^ 2) ^ 2) * y ^ 3 := by ring
      have hr : (4 * x ^ 2 / (1 + x + x ^ 2) ^ 2) * (s * Real.sin y) =
          (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by ring
      linarith
    have hcoeff_nn : 0 ≤ (156 / 1000 : ℝ) * wFn x + (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * wFn x) -
        x * (wFn x) ^ 2 + (139 / 100 : ℝ) * (x / (1 + x + x ^ 2) ^ 2) := by
      unfold wFn
      have hD4 : 0 < (1 + x + x ^ 2) ^ 4 := pow_pos hD_pos 4
      have hdiv := div_nonneg (poly_P1_nonneg hx0 hx1) hD4.le
      have heq_gen : ∀ D W : ℝ, D ≠ 0 →
          (((156 / 1000 : ℝ) - (8 / 25 : ℝ) * (121 / 400)) * W * D ^ 2 +
            (8 / 25 : ℝ) * D ^ 4 - x * W ^ 2 + (139 / 100 : ℝ) * x * D ^ 2) / D ^ 4 =
          (156 / 1000 : ℝ) * (W / D ^ 2) +
          (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * (W / D ^ 2)) -
          x * (W / D ^ 2) ^ 2 + (139 / 100 : ℝ) * (x / D ^ 2) := by
        intro D W hD; field_simp [hD]; ring
      rw [← heq_gen (1 + x + x ^ 2) (1 + 4 * x + x ^ 2) hD_pos.ne']
      exact hdiv
    have hM_term : (8 / 25 : ℝ) * x * y ^ 3 * (1 - (121 / 400 : ℝ) * wFn x) ≤
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y :=
      mul_le_mul_of_nonneg_left hM_w (by positivity)
    have hsub_x := mul_le_mul_of_nonneg_left hsub (mul_nonneg hx0 hw_pos.le)
    have hcombine : x * y ^ 3 * ((156 / 1000 : ℝ) * wFn x +
          (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * wFn x) -
          x * (wFn x) ^ 2 + (139 / 100 : ℝ) * (x / (1 + x + x ^ 2) ^ 2)) ≤
        x * wFn x * (y - Real.sin y) - 2 * (x * wFn x) ^ 2 * s * y +
        (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y +
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y := by
      have hid : x * y ^ 3 * ((156 / 1000 : ℝ) * wFn x +
            (8 / 25 : ℝ) * (1 - (121 / 400 : ℝ) * wFn x) -
            x * (wFn x) ^ 2 + (139 / 100 : ℝ) * (x / (1 + x + x ^ 2) ^ 2)) =
          x * wFn x * ((156 / 1000 : ℝ) * y ^ 3) - (x * wFn x) ^ 2 * y ^ 3 +
          (139 / 100 : ℝ) * (x ^ 2 / (1 + x + x ^ 2) ^ 2) * y ^ 3 +
          (8 / 25 : ℝ) * x * y ^ 3 * (1 - (121 / 400 : ℝ) * wFn x) := by ring
      linarith only [hid, hsub_x, h2xw, hsin_term, hM_term]
    exact le_trans (mul_nonneg (mul_nonneg hx0 (pow_nonneg hy0 3)) hcoeff_nn) hcombine
  · have hy_ge : (11 / 10 : ℝ) ≤ y := le_of_not_ge hy1
    have hxw_s : 2 * x * wFn x * s ≤ 363 / 1000 := by
      have hw := wFn_le x
      have h1 : 2 * x * wFn x * s ≤ wFn x * (x * y ^ 2) := by
        have : 0 ≤ 2 * x * wFn x := by positivity
        nlinarith only [this, hs_ub]
      have h2 : wFn x * (x * y ^ 2) ≤ (6 / 5 : ℝ) * (11 / 20) ^ 2 :=
        mul_le_mul hw hxy (by positivity) (by norm_num)
      linarith only [h1, h2]
    have hy3 : (121 / 100 : ℝ) * y ≤ y ^ 3 := by
      have hy2 : (121 / 100 : ℝ) ≤ y ^ 2 := by nlinarith only [hy_ge]
      nlinarith only [hy2, hy_ge]
    have hM_term : (8 / 25 : ℝ) * (121 / 100) * (63 / 100) * (x * y) ≤
        (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y := by
      have h1 : (121 / 100 : ℝ) * (63 / 100) * y ≤ y ^ 3 * M2Fn x y := by nlinarith only [hy3, hM, hy0]
      have h2 : 0 ≤ (8 / 25 : ℝ) * x := by positivity
      nlinarith only [h1, h2]
    by_cases hsin_nn : 0 ≤ Real.sin y
    · have hsin_ub := sin_le_82_100_mul hy_ge
      have hpos_sin : 0 ≤ (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by positivity
      have h2xw : 2 * (x * wFn x) ^ 2 * s * y ≤ (363 / 1000 : ℝ) * (x * wFn x * y) := by
        have : 0 ≤ x * wFn x * y := by positivity
        nlinarith only [hxw_s, this]
      have h1 : (18 / 100 : ℝ) * (x * wFn x * y) ≤ x * wFn x * (y - Real.sin y) := by
        have : 0 ≤ x * wFn x := by positivity
        nlinarith only [hsin_ub, this]
      have hw_le : wFn x ≤ 6 / 5 := wFn_le x
      have hxy_nn : 0 ≤ x * y := by positivity
      have hcmp : (363 / 1000 - 18 / 100 : ℝ) * (x * wFn x * y) ≤
          (8 / 25 : ℝ) * (121 / 100) * (63 / 100) * (x * y) := by
        have : (363 / 1000 - 18 / 100 : ℝ) * wFn x ≤ (8 / 25 : ℝ) * (121 / 100) * (63 / 100) := by
          linarith only [hw_le]
        have hm := mul_le_mul_of_nonneg_left this hxy_nn
        linarith only [hm]
      linarith only [h1, h2xw, hpos_sin, hM_term, hcmp]
    · have hy_gt_pi : Real.pi < y := by
        by_contra hle_pi
        push Not at hle_pi
        exact hsin_nn (Real.sin_nonneg_of_mem_Icc ⟨hy0, hle_pi⟩)
      have hy_gt3 : (3 : ℝ) < y := lt_trans Real.pi_gt_three hy_gt_pi
      have hx_small : x ≤ 1 / 25 := by nlinarith only [hxy, hy_gt3, hx0]
      have hs_le2 : s ≤ 2 := by linarith [Real.neg_one_le_cos y]
      have hsin_ge : -1 ≤ Real.sin y := Real.neg_one_le_sin y
      have hneg_sin : -((8 / 25 : ℝ) * (x * wFn x)) ≤
          (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by
        have h1 : 4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2 ≤ (8 / 25 : ℝ) * (x * wFn x) := by
          unfold wFn
          have hW : 1 ≤ 1 + 4 * x + x ^ 2 := by nlinarith only [hx0]
          have hnum : 4 * x ^ 2 * s ≤ (8 / 25 : ℝ) * (x * (1 + 4 * x + x ^ 2)) := by
            nlinarith only [hx0, hx_small, hs_le2, hW]
          have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hD_pos.le 2)
          have hrw : (8 / 25 : ℝ) * (x * (1 + 4 * x + x ^ 2)) / (1 + x + x ^ 2) ^ 2 =
              (8 / 25 : ℝ) * (x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2)) := by ring
          linarith only [hdiv, hrw]
        have h2 : -(4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) ≤
            (4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2) * Real.sin y := by
          have : 0 ≤ 4 * x ^ 2 * s / (1 + x + x ^ 2) ^ 2 := by positivity
          nlinarith only [hsin_ge, this]
        linarith only [h1, h2]
      have hsub_ge : x * wFn x * y ≤ x * wFn x * (y - Real.sin y) := by
        have : 0 ≤ x * wFn x := by positivity
        nlinarith only [hsin_nn, this]
      have h2xw : 2 * (x * wFn x) ^ 2 * s * y ≤ (363 / 1000 : ℝ) * (x * wFn x * y) := by
        have : 0 ≤ x * wFn x * y := by positivity
        nlinarith only [hxw_s, this]
      have hM_nn : 0 ≤ (8 / 25 : ℝ) * x * y ^ 3 * M2Fn x y := by positivity
      have hxw_nn : 0 ≤ x * wFn x := by positivity
      have hxw_le : x * wFn x ≤ x * wFn x * y := by nlinarith only [hxw_nn, hy_gt3]
      linarith only [hsub_ge, h2xw, hneg_sin, hM_nn, hxw_le, hxw_nn]

/-- Upper bound `-(1/2) log M_2(x, u) ≤ (1/2) x w(x) u^2 + (2/25) x u^4` on Region S(0.55). -/
lemma neg_half_log_M2_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    -(1 / 2 : ℝ) * Real.log (M2Fn x u) ≤
      (1 / 2 : ℝ) * x * wFn x * u ^ 2 + (2 / 25 : ℝ) * x * u ^ 4 := by
  suffices h : ∀ t : ℝ, 0 ≤ t → x * t ^ 2 ≤ (11 / 20 : ℝ) ^ 2 →
      -(1 / 2 : ℝ) * Real.log (M2Fn x t) ≤
        (1 / 2 : ℝ) * x * wFn x * t ^ 2 + (2 / 25 : ℝ) * x * t ^ 4 by
    rcases le_or_gt 0 u with hu | hu
    · exact h u hu hxu
    · have := h (-u) (by linarith) (by rwa [neg_sq])
      have hm : M2Fn x (-u) = M2Fn x u := by unfold M2Fn; rw [Real.cos_neg]
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [hm, neg_sq, h4] at this
  intro t ht hxt
  by_cases hx_zero : x = 0
  · subst hx_zero; simp [M2Fn]
  have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
  set F : ℝ → ℝ := fun y =>
    (1 / 2 : ℝ) * x * wFn x * y ^ 2 + (2 / 25 : ℝ) * x * y ^ 4 +
      (1 / 2 : ℝ) * Real.log (M2Fn x y)
  have hM2_pos : ∀ y ∈ Set.Icc 0 t, (63 / 100 : ℝ) ≤ M2Fn x y := by
    intro y hy
    apply M2Fn_ge_63_100 hx0 hx1
    have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy.1, hy.2]) hy.2
    nlinarith
  have hderiv : ∀ y ∈ Set.Icc 0 t,
      HasDerivAt F (x * wFn x * y + (8 / 25 : ℝ) * x * y ^ 3 -
        (x * wFn x - 4 * x ^ 2 * (1 - Real.cos y) / (1 + x + x ^ 2) ^ 2) * Real.sin y / M2Fn x y) y := by
    intro y hy
    have hM_ne : M2Fn x y ≠ 0 := by linarith [hM2_pos y hy]
    have h1ms : HasDerivAt (fun z => 1 - Real.cos z) (Real.sin y) y := by
      have h1 := (hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)
      exact h1.congr_deriv (by ring)
    have hM_deriv : HasDerivAt (M2Fn x)
        ((-2 * x * wFn x + 8 * x ^ 2 * (1 - Real.cos y) / (1 + x + x ^ 2) ^ 2) * Real.sin y) y := by
      have ha := (hasDerivAt_const y 1).sub (h1ms.const_mul (2 * x * wFn x))
      have hb := ((h1ms.pow 2).const_mul (4 * x ^ 2)).div_const ((1 + x + x ^ 2) ^ 2)
      have hc := ha.add hb
      exact hc.congr_deriv (by norm_num; ring)
    have hlog := (hM_deriv.log hM_ne).const_mul (1 / 2 : ℝ)
    have hpoly := (((hasDerivAt_pow 2 y).const_mul ((1 / 2 : ℝ) * x * wFn x)).add
      ((hasDerivAt_pow 4 y).const_mul ((2 / 25 : ℝ) * x)))
    exact (hpoly.add hlog).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn F (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro y hy; exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy; exact (hderiv y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' := interior_subset hy
      rw [(hderiv y hy').deriv]
      have hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
        have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy'.1, hy'.2]) hy'.2
        nlinarith
      exact neg_half_log_M2_deriv_nn hx0 hx1 hy'.1 hxy
  have hF0 : F 0 = 0 := by dsimp only [F]; unfold M2Fn; simp
  have hFt := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
  rw [hF0] at hFt; dsimp only [F] at hFt; linarith

end BorweinH1


namespace BorweinH1

open Finset Polynomial

/-- Tight lower bound `-(1/2) log M_2(x, u) ≥ (1/2) x w(x) u^2 - (7/100) x u^4` on Region S(0.55). -/
lemma neg_half_log_M2_ge_tight {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (1 / 2 : ℝ) * x * wFn x * u ^ 2 - (7 / 100 : ℝ) * x * u ^ 4 ≤
      -(1 / 2 : ℝ) * Real.log (M2Fn x u) := by
  set s := 1 - Real.cos u
  set z := 1 - M2Fn x u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs_ub : s ≤ u ^ 2 / 2 := one_sub_cos_le_half_sq u
  have hs_lb : u ^ 2 / 2 - u ^ 4 / 24 ≤ s := one_sub_cos_ge_quad u
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hW_pos : 0 < 1 + 4 * x + x ^ 2 := by positivity
  have hM_ge : (63 / 100 : ℝ) ≤ M2Fn x u := M2Fn_ge_63_100 hx0 hx1 hxu
  have hz1 : z < 1 := by dsimp only [z]; linarith
  have hz0 : 0 ≤ z := by
    dsimp only [z]; unfold M2Fn wFn
    have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
    have hnum : 4 * x ^ 2 * s ^ 2 ≤ 2 * x * (1 + 4 * x + x ^ 2) * s := by
      have : 2 * x * s ≤ 1 + 4 * x + x ^ 2 := by nlinarith
      nlinarith [mul_nonneg hx0 hs0]
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hD_pos.le 2)
    have hrw : 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * s =
        2 * x * (1 + 4 * x + x ^ 2) * s / (1 + x + x ^ 2) ^ 2 := by ring
    dsimp only [s] at hdiv hrw ⊢; linarith
  have hlog : z + z ^ 2 / 2 ≤ -Real.log (M2Fn x u) := by
    have := neg_log_one_sub_ge_quad hz0 hz1
    have h1z : 1 - z = M2Fn x u := by dsimp only [z]; ring
    rwa [h1z] at this
  set t := x * s
  have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
  have ht_ub : t ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left hs_ub hx0; linarith
  have hz_exp : (1 / 2 : ℝ) * (z + z ^ 2 / 2) =
      x * wFn x * s + x * s ^ 2 * (x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
        4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (1 + x + x ^ 2) ^ 4) := by
    dsimp only [z, t]; unfold M2Fn wFn; dsimp only [s]; field_simp [hD_pos.ne']; ring
  have hquad_t : -4 * (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2) + 4 * (121 / 800 : ℝ) ^ 2 ≤
      -4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2 := by
    have : 0 ≤ (121 / 800 - t) * (4 * (1 + 4 * x + x ^ 2) - 4 * (t + 121 / 800)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hpoly_nn := poly_P2_nonneg hx0 hx1
  have hcoef_ge : (1 / 24 : ℝ) * wFn x - (7 / 100 : ℝ) ≤
      x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
        4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (4 * (1 + x + x ^ 2) ^ 4) := by
    have hD4 : 0 < 4 * (1 + x + x ^ 2) ^ 4 := by positivity
    have hnum : (1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 - (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4 ≤
        x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
          4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hquad_t hx0
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hD4.le
    have hrw : ((1 / 6 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        (28 / 100 : ℝ) * (1 + x + x ^ 2) ^ 4) / (4 * (1 + x + x ^ 2) ^ 4) =
        (1 / 24 : ℝ) * wFn x - 7 / 100 := by
      unfold wFn; field_simp [hD_pos.ne']; ring
    linarith
  have hs2_le : s ^ 2 ≤ u ^ 4 / 4 := by
    have := pow_le_pow_left₀ hs0 hs_ub 2; linarith
  set C := x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
      4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (1 + x + x ^ 2) ^ 4
  have hterm_C : x * ((1 / 24 : ℝ) * wFn x - 7 / 100) * u ^ 4 ≤ x * s ^ 2 * C := by
    by_cases hC : 0 ≤ C
    · have h1 : 0 ≤ x * s ^ 2 * C := by positivity
      have h2 : (1 / 24 : ℝ) * wFn x - 7 / 100 ≤ 0 := by linarith [wFn_le x]
      have h3 : x * ((1 / 24 : ℝ) * wFn x - 7 / 100) * u ^ 4 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx0 h2) (by positivity)
      linarith
    · push Not at hC
      have h1 : (u ^ 4 / 4) * C ≤ s ^ 2 * C := by nlinarith
      have h2 : x * ((u ^ 4 / 4) * C) ≤ x * (s ^ 2 * C) := mul_le_mul_of_nonneg_left h1 hx0
      have hC4 : (1 / 24 : ℝ) * wFn x - 7 / 100 ≤ C / 4 := by
        have hC_eq : C / 4 = x * ((1 + 4 * x + x ^ 2) ^ 2 - 2 * (1 + x + x ^ 2) ^ 2 -
            4 * t * (1 + 4 * x + x ^ 2) + 4 * t ^ 2) / (4 * (1 + x + x ^ 2) ^ 4) := by
          dsimp only [C]; rw [div_div, mul_comm _ 4]
        rw [hC_eq]; exact hcoef_ge
      have h3 : x * ((1 / 24 : ℝ) * wFn x - 7 / 100) * u ^ 4 ≤ x * (C / 4) * u ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC4 hx0) (by positivity)
      linarith
  have hxw_s : x * wFn x * (u ^ 2 / 2 - u ^ 4 / 24) ≤ x * wFn x * s :=
    mul_le_mul_of_nonneg_left hs_lb (by unfold wFn; positivity)
  linarith

/-- Lower bound `-(1/2) log M_2(x, u) ≥ (43/50) * x * w(x) * (1 - cos u)` on Region S(0.55). -/
lemma neg_half_log_M2_ge_43_50_s {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    (43 / 50 : ℝ) * x * wFn x * (1 - Real.cos u) ≤ -(1 / 2 : ℝ) * Real.log (M2Fn x u) := by
  set s := 1 - Real.cos u
  set z := 1 - M2Fn x u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hW_pos : 0 < 1 + 4 * x + x ^ 2 := by positivity
  have hM_ge : (63 / 100 : ℝ) ≤ M2Fn x u := M2Fn_ge_63_100 hx0 hx1 hxu
  have hz1 : z < 1 := by dsimp only [z]; linarith
  have hz0 : 0 ≤ z := by
    dsimp only [z]; unfold M2Fn wFn
    have hnum : 4 * x ^ 2 * s ^ 2 ≤ 2 * x * (1 + 4 * x + x ^ 2) * s := by
      have : 2 * x * s ≤ 1 + 4 * x + x ^ 2 := by nlinarith
      nlinarith [mul_nonneg hx0 hs0]
    have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hD_pos.le 2)
    have hrw : 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * s =
        2 * x * (1 + 4 * x + x ^ 2) * s / (1 + x + x ^ 2) ^ 2 := by ring
    dsimp only [s] at hdiv hrw ⊢; linarith
  have hlog : z + z ^ 2 / 2 ≤ -Real.log (M2Fn x u) := by
    have := neg_log_one_sub_ge_quad hz0 hz1
    have h1z : 1 - z = M2Fn x u := by dsimp only [z]; ring
    rwa [h1z] at this
  set t := x * s
  have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
  have ht_ub1 : t ≤ 2 * x := by nlinarith
  have ht_ub2 : t ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0; linarith
  have hfac : (1 / 2 : ℝ) * (z + z ^ 2 / 2) =
      x * wFn x * s * (1 - 2 * t / (1 + 4 * x + x ^ 2) +
        wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2) := by
    dsimp only [z, t]; unfold M2Fn wFn; dsimp only [s]
    field_simp [hD_pos.ne', hW_pos.ne']; ring
  suffices hbr : (43 / 50 : ℝ) ≤ 1 - 2 * t / (1 + 4 * x + x ^ 2) +
      wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 by
    have h1 := mul_le_mul_of_nonneg_left hbr (by unfold wFn; positivity : 0 ≤ x * wFn x * s)
    linarith
  have hlin : ∀ t_hi : ℝ, 0 ≤ t_hi → t ≤ t_hi → 2 * t_hi ≤ 1 + 4 * x + x ^ 2 →
      (43 / 50 : ℝ) ≤ 1 - 2 * t_hi / (1 + 4 * x + x ^ 2) +
        wFn x * t_hi * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 →
      (43 / 50 : ℝ) ≤ 1 - 2 * t / (1 + 4 * x + x ^ 2) +
        wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 := by
    intro t_hi hthi0 htle h2le hend
    have hsq : (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 ≤ (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 := by
      have h0 : 0 ≤ 1 - 2 * t_hi / (1 + 4 * x + x ^ 2) := by
        rw [sub_nonneg, div_le_one hW_pos]; exact h2le
      have h1 : 1 - 2 * t_hi / (1 + 4 * x + x ^ 2) ≤ 1 - 2 * t / (1 + 4 * x + x ^ 2) := by
        have := div_le_div_of_nonneg_right (by linarith : 2 * t ≤ 2 * t_hi) hW_pos.le
        linarith
      exact pow_le_pow_left₀ h0 h1 2
    have hge : 1 - 2 * t / (1 + 4 * x + x ^ 2) + wFn x * t * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 ≤
        1 - 2 * t / (1 + 4 * x + x ^ 2) + wFn x * t * (1 - 2 * t / (1 + 4 * x + x ^ 2)) ^ 2 := by
      have : 0 ≤ wFn x * t := by unfold wFn; positivity
      nlinarith
    by_cases hthi_zero : t_hi = 0
    · have ht_zero : t = 0 := by linarith
      rw [ht_zero]; norm_num
    · have hthi_pos : 0 < t_hi := lt_of_le_of_ne hthi0 (Ne.symm hthi_zero)
      have hcomb : (1 - t / t_hi) * 1 + (t / t_hi) *
            (1 - 2 * t_hi / (1 + 4 * x + x ^ 2) + wFn x * t_hi * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2) =
          1 - 2 * t / (1 + 4 * x + x ^ 2) + wFn x * t * (1 - 2 * t_hi / (1 + 4 * x + x ^ 2)) ^ 2 := by
        field_simp [hthi_pos.ne', hW_pos.ne']; ring
      have hfrac_le : t / t_hi ≤ 1 := (div_le_one hthi_pos).mpr htle
      have hfrac_nn : 0 ≤ t / t_hi := div_nonneg ht0 hthi_pos.le
      have h1 := mul_le_mul_of_nonneg_left (by norm_num : (43 / 50 : ℝ) ≤ 1) (by linarith : 0 ≤ 1 - t / t_hi)
      have h2 := mul_le_mul_of_nonneg_left hend hfrac_nn
      linarith
  by_cases hx_cut : x ≤ 121 / 1600
  · apply hlin (2 * x) (by linarith) ht_ub1 (by nlinarith)
    have hden : 0 < (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 := by positivity
    suffices hR1 : 0 ≤ (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        4 * x * (1 + x + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2) ^ 2 by
      have hdiv := div_nonneg hR1 hden.le
      have heq : ((7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
          4 * x * (1 + x + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2) ^ 2) /
          ((1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2) =
          (1 - 2 * (2 * x) / (1 + 4 * x + x ^ 2) +
            wFn x * (2 * x) * (1 - 2 * (2 * x) / (1 + 4 * x + x ^ 2)) ^ 2) - 43 / 50 := by
        unfold wFn; field_simp [hD_pos.ne', hW_pos.ne']; ring
      linarith
    set v := (1600 / 121 : ℝ) * x
    have hv0 : 0 ≤ v := by dsimp only [v]; linarith
    have hv1 : 0 ≤ 1 - v := by dsimp only [v]; linarith
    have hident : (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        4 * x * (1 + x + x ^ 2) ^ 2 + 2 * x * (1 + x ^ 2) ^ 2 =
        (7 / 50 : ℝ) * (1 - v) ^ 6 + (30091 / 40000 : ℝ) * v * (1 - v) ^ 5 +
        (52007361 / 32000000 : ℝ) * v ^ 2 * (1 - v) ^ 4 + (11364344751 / 6400000000 : ℝ) * v ^ 3 * (1 - v) ^ 3 +
        (81772519126801 / 81920000000000 : ℝ) * v ^ 4 * (1 - v) ^ 2 +
        (65248964471332971 / 262144000000000000 : ℝ) * v ^ 5 * (1 - v) +
        (11265239743493904247 / 838860800000000000000 : ℝ) * v ^ 6 := by dsimp only [v]; ring
    rw [hident]; positivity
  · apply hlin (121 / 800) (by norm_num) ht_ub2 (by nlinarith)
    have hden : 0 < (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 := by positivity
    suffices hR2 : 0 ≤ (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        (121 / 400 : ℝ) * (1 + x + x ^ 2) ^ 2 +
        (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2 - 121 / 400) ^ 2 by
      have hdiv := div_nonneg hR2 hden.le
      have heq : ((7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
          (121 / 400 : ℝ) * (1 + x + x ^ 2) ^ 2 +
          (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2 - 121 / 400) ^ 2) /
          ((1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2) =
          (1 - 2 * (121 / 800 : ℝ) / (1 + 4 * x + x ^ 2) +
            wFn x * (121 / 800 : ℝ) * (1 - 2 * (121 / 800 : ℝ) / (1 + 4 * x + x ^ 2)) ^ 2) - 43 / 50 := by
        unfold wFn; field_simp [hD_pos.ne', hW_pos.ne']; ring
      linarith
    set y := x - 121 / 1600
    have hy0 : 0 ≤ y := by dsimp only [y]; linarith
    have hident : (7 / 50 : ℝ) * (1 + 4 * x + x ^ 2) * (1 + x + x ^ 2) ^ 2 -
        (121 / 400 : ℝ) * (1 + x + x ^ 2) ^ 2 +
        (121 / 800 : ℝ) * (1 + 4 * x + x ^ 2 - 121 / 400) ^ 2 =
        (11265239743493904247 / 838860800000000000000 : ℝ) +
        (431318773906884621 / 262144000000000000 : ℝ) * y +
        (269032732390901 / 65536000000000 : ℝ) * y ^ 2 +
        (34372594527 / 10240000000 : ℝ) * y ^ 3 +
        (47574661 / 25600000 : ℝ) * y ^ 4 +
        (36141 / 40000 : ℝ) * y ^ 5 + (7 / 50 : ℝ) * y ^ 6 := by dsimp only [y]; ring
    rw [hident]; positivity

/-- Exact phase derivative bound `|psiFn x u| ≤ (23/100) * x * |u|^3` on Region S(0.55). -/
lemma abs_psiFn_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    |psiFn x u| ≤ (23 / 100 : ℝ) * x * |u| ^ 3 := by
  have hodd : ∀ y : ℝ, psiFn x (-y) = -psiFn x y := by
    intro y
    unfold psiFn
    rw [mul_neg, Real.sin_neg, Real.sin_neg, Real.cos_neg, Real.cos_neg]
    have hnum : (x * -Real.sin y + x ^ 2 * -Real.sin (2 * y)) /
        (1 + x * Real.cos y + x ^ 2 * Real.cos (2 * y)) =
        -((x * Real.sin y + x ^ 2 * Real.sin (2 * y)) /
        (1 + x * Real.cos y + x ^ 2 * Real.cos (2 * y))) := by ring
    rw [hnum, Real.arctan_neg]; ring
  suffices hpos : ∀ t : ℝ, 0 ≤ t → x * t ^ 2 ≤ (11 / 20 : ℝ) ^ 2 →
      -(23 / 100 : ℝ) * x * t ^ 3 ≤ psiFn x t ∧ psiFn x t ≤ 0 by
    rcases le_or_gt 0 u with hu | hu
    · have hp := hpos u hu hxu
      rw [abs_of_nonneg hu, abs_of_nonpos hp.2]; linarith [hp.1]
    · have hp := hpos (-u) (by linarith) (by rwa [neg_sq])
      have heq : psiFn x u = -psiFn x (-u) := by
        have := hodd (-u); simp only [neg_neg] at this; linarith
      rw [heq, abs_neg, abs_of_neg hu, abs_of_nonpos hp.2]; linarith [hp.1]
  intro t ht hxt
  have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
  have hW_pos : 0 < 1 + 4 * x + x ^ 2 := by positivity
  -- Exact derivative of `psiFn x` on `[0, t]`
  have hpsi_deriv : ∀ y ∈ Set.Icc 0 t,
      HasDerivAt (psiFn x)
        (-x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
          ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y))) y := by
    intro y hy
    have hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
      have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy.1, hy.2]) hy.2
      nlinarith
    set R := 1 + x * Real.cos y + x ^ 2 * Real.cos (2 * y)
    set I := x * Real.sin y + x ^ 2 * Real.sin (2 * y)
    have hR_pos : 0 < R := re_one_add_add_sq_pos hx0 hx1 hxy
    have hM_pos : 0 < M2Fn x y := by linarith [M2Fn_ge_63_100 hx0 hx1 hxy]
    have hR2I2 : R ^ 2 + I ^ 2 = (1 + x + x ^ 2) ^ 2 * M2Fn x y := by
      have hsq := norm_sq_one_add_add_sq x y hx0
      have hre : ((1 : ℂ) + (x : ℂ) * Complex.exp ((y : ℂ) * Complex.I) +
          (x : ℂ) ^ 2 * Complex.exp (2 * (y : ℂ) * Complex.I)).re = R := by
        have h2 : (2 : ℂ) * (y : ℂ) * Complex.I = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have he2r : (Complex.exp (2 * (y : ℂ) * Complex.I)).re = Real.cos (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_re]
        have he2i : (Complex.exp (2 * (y : ℂ) * Complex.I)).im = Real.sin (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_im]
        dsimp only [R]
        simp [Complex.add_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          he2r, he2i, sq]
      have him : ((1 : ℂ) + (x : ℂ) * Complex.exp ((y : ℂ) * Complex.I) +
          (x : ℂ) ^ 2 * Complex.exp (2 * (y : ℂ) * Complex.I)).im = I := by
        have h2 : (2 : ℂ) * (y : ℂ) * Complex.I = ((2 * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have he2r : (Complex.exp (2 * (y : ℂ) * Complex.I)).re = Real.cos (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_re]
        have he2i : (Complex.exp (2 * (y : ℂ) * Complex.I)).im = Real.sin (2 * y) := by
          rw [h2, Complex.exp_ofReal_mul_I_im]
        dsimp only [I]
        simp [Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          he2r, he2i, sq]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him] at hsq
      linarith
    have hdI : HasDerivAt (fun z => x * Real.sin z + x ^ 2 * Real.sin (2 * z))
        (x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) y := by
      have h1 := (Real.hasDerivAt_sin y).const_mul x
      have h2 := ((Real.hasDerivAt_sin (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (x ^ 2)
      have h3 := h1.add h2
      have heq : x * Real.cos y + x ^ 2 * (Real.cos (2 * y) * (2 * 1)) =
          x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y) := by ring
      rwa [heq] at h3
    have hdR : HasDerivAt (fun z => 1 + x * Real.cos z + x ^ 2 * Real.cos (2 * z))
        (-x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y)) y := by
      have h1 := (hasDerivAt_const y 1).add ((Real.hasDerivAt_cos y).const_mul x)
      have h2 := ((Real.hasDerivAt_cos (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul (x ^ 2)
      have h3 := h1.add h2
      have heq : 0 + x * -Real.sin y + x ^ 2 * (-Real.sin (2 * y) * (2 * 1)) =
          -x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y) := by ring
      rwa [heq] at h3
    have hdQ := hdI.div hdR hR_pos.ne'
    have hdAtan := (Real.hasDerivAt_arctan (I / R)).comp y hdQ
    have hdLin : HasDerivAt (fun z => hFn x * z) (hFn x) y := by
      simpa using (hasDerivAt_id y).const_mul (hFn x)
    have htot := hdAtan.sub hdLin
    refine htot.congr_deriv ?_
    have hR2I2_ne : R ^ 2 + I ^ 2 ≠ 0 := by rw [hR2I2]; positivity
    have h1 : (1 + (I / R) ^ 2)⁻¹ * (((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R -
        I * (-x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y))) / R ^ 2) =
        ((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R +
          I * (x * Real.sin y + 2 * x ^ 2 * Real.sin (2 * y))) / (R ^ 2 + I ^ 2) := by
      field_simp [hR_pos.ne', hR2I2_ne]; ring
    have h1' : 1 / (1 + (I / R) ^ 2) * (((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R -
        I * (-x * Real.sin y - 2 * x ^ 2 * Real.sin (2 * y))) / R ^ 2) =
        ((x * Real.cos y + 2 * x ^ 2 * Real.cos (2 * y)) * R +
          I * (x * Real.sin y + 2 * x ^ 2 * Real.sin (2 * y))) / (R ^ 2 + I ^ 2) := by
      rw [one_div]; exact h1
    have hP2_eq : (1 + x + x ^ 2) ^ 2 * M2Fn x y =
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos y)) +
          4 * (x * (1 - Real.cos y)) ^ 2 := by
      unfold M2Fn wFn; field_simp [hD_pos.ne']
    have hMne : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos y)) +
        4 * (x * (1 - Real.cos y)) ^ 2 ≠ 0 := by
      rw [← hP2_eq]; positivity
    try rw [h1]
    try rw [h1']
    rw [hR2I2, hP2_eq]
    unfold hFn
    rw [div_sub_div _ _ hMne hD_pos.ne']
    congr 1
    · dsimp only [R, I]
      rw [Real.cos_two_mul y, Real.sin_two_mul y]
      have hcs : Real.sin y ^ 2 = 1 - Real.cos y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
      linear_combination (x ^ 2 * (1 + x + x ^ 2) * (1 + 6 * x * Real.cos y + 8 * x ^ 2 * Real.cos y ^ 2)) * hcs
    · ring
  have hpsi_bounds : ∀ y ∈ Set.Icc 0 t,
      -(69 / 100 : ℝ) * x * y ^ 2 ≤
        -x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
          ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) ∧
      -x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
          ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) ≤ 0 := by
    intro y hy
    have hxy : x * y ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
      have hy2 : y ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith [hy.1, hy.2]) hy.2
      nlinarith
    set s := 1 - Real.cos y
    have hs0 : 0 ≤ s := by linarith [Real.cos_le_one y]
    have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos y]
    have hfac_nn : 0 ≤ 1 + 7 * x + x ^ 2 - 4 * x * s := by nlinarith
    have hM_pos : 0 < M2Fn x y := by linarith [M2Fn_ge_63_100 hx0 hx1 hxy]
    have hden_pos : 0 < (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y) := by positivity
    constructor
    · have h2s : 2 * s ≤ y ^ 2 := by linarith [one_sub_cos_le_half_sq y]
      have hstep1 : -(69 / 100 : ℝ) * x * y ^ 2 ≤ -(138 / 100 : ℝ) * x * s := by nlinarith
      refine le_trans hstep1 ?_
      rw [le_div_iff₀ hden_pos]
      set txs := x * s
      have htxs0 : 0 ≤ txs := mul_nonneg hx0 hs0
      have htxs_ub : txs ≤ 121 / 800 := by
        have : x * s ≤ x * (y ^ 2 / 2) := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq y) hx0
        linarith
      have hP2_eq : (1 + x + x ^ 2) ^ 2 * M2Fn x y =
          (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2 := by
        unfold M2Fn wFn; dsimp only [txs]; field_simp [hD_pos.ne']; ring
      have hQ_nn : 0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2) -
          (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) := by
        have hsq_t : (4 / 5 : ℝ) * txs - 1 / 25 ≤ 4 * txs ^ 2 := by nlinarith [sq_nonneg (txs - 1 / 10)]
        have hlin_ge : (138 / 100 : ℝ) * (1 + x + x ^ 2) *
              ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + (4 / 5) * txs - 1 / 25) -
            (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) ≤
            (138 / 100 : ℝ) * (1 + x + x ^ 2) *
              ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2) -
            (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) := by
          have := mul_le_mul_of_nonneg_left hsq_t (by positivity : 0 ≤ (138 / 100 : ℝ) * (1 + x + x ^ 2))
          linarith
        have h0 := poly_P3a_nonneg hx0 hx1
        have h1 := poly_P3b_nonneg hx0 hx1
        have hcomb : (1 - txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
                (1 - x ^ 2) * (1 + 7 * x + x ^ 2)) +
            (txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) *
                ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
              (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800))) =
            (138 / 100 : ℝ) * (1 + x + x ^ 2) *
              ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + (4 / 5) * txs - 1 / 25) -
            (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs) := by ring
        have hnn_comb : 0 ≤ (1 - txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 - 1 / 25) -
                (1 - x ^ 2) * (1 + 7 * x + x ^ 2)) +
            (txs / (121 / 800)) *
              ((138 / 100 : ℝ) * (1 + x + x ^ 2) *
                ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) + (4 / 5) * (121 / 800) - 1 / 25) -
              (1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * (121 / 800))) :=
          add_nonneg (mul_nonneg (by linarith) h0) (mul_nonneg (by positivity) h1)
        linarith
      have hmul := mul_nonneg htxs0 hQ_nn
      have hident : -(138 / 100 : ℝ) * x * s * ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) =
          -txs * ((138 / 100 : ℝ) * (1 + x + x ^ 2) *
            ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * txs + 4 * txs ^ 2)) := by
        rw [hP2_eq]; dsimp only [txs]; ring
      have hident2 : -x * (1 - x ^ 2) * s * (1 + 7 * x + x ^ 2 - 4 * x * s) =
          -txs * ((1 - x ^ 2) * (1 + 7 * x + x ^ 2 - 4 * txs)) := by
        dsimp only [txs]; ring
      rw [hident, hident2]
      linarith
    · apply div_nonpos_of_nonpos_of_nonneg _ hden_pos.le
      have : 0 ≤ x * (1 - x ^ 2) * s * (1 + 7 * x + x ^ 2 - 4 * x * s) := by
        have : 0 ≤ 1 - x ^ 2 := by nlinarith
        positivity
      linarith
  have hpsi0 : psiFn x 0 = 0 := by unfold psiFn; simp
  constructor
  · have hmono : MonotoneOn (fun y => psiFn x y + (23 / 100 : ℝ) * x * y ^ 3) (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · intro y hy
        exact ((hpsi_deriv y hy).add ((hasDerivAt_pow 3 y).const_mul ((23 / 100 : ℝ) * x))).continuousAt.continuousWithinAt
      · intro y hy
        exact ((hpsi_deriv y (interior_subset hy)).add
          ((hasDerivAt_pow 3 y).const_mul ((23 / 100 : ℝ) * x))).differentiableAt.differentiableWithinAt
      · intro y hy
        have hd : HasDerivAt (fun z => psiFn x z + (23 / 100 : ℝ) * x * z ^ 3)
            (-x * (1 - x ^ 2) * (1 - Real.cos y) * (1 + 7 * x + x ^ 2 - 4 * x * (1 - Real.cos y)) /
              ((1 + x + x ^ 2) * ((1 + x + x ^ 2) ^ 2 * M2Fn x y)) +
              (69 / 100 : ℝ) * x * y ^ 2) y :=
          ((hpsi_deriv y (interior_subset hy)).add
            ((hasDerivAt_pow 3 y).const_mul ((23 / 100 : ℝ) * x))).congr_deriv (by norm_num; ring)
        rw [hd.deriv]
        linarith [(hpsi_bounds y (interior_subset hy)).1]
    have h := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    simp only [hpsi0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h
    linarith
  · have hanti : AntitoneOn (psiFn x) (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · intro y hy; exact (hpsi_deriv y hy).continuousAt.continuousWithinAt
      · intro y hy; exact (hpsi_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [(hpsi_deriv y (interior_subset hy)).deriv]
        exact (hpsi_bounds y (interior_subset hy)).2
    have h := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht
    rwa [hpsi0] at h

/-- Region S(0.55) bound `|1 / (1 + z + z^2)| ≤ 6 / 5`. -/
lemma norm_inv_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))⁻¹‖ ≤ 6 / 5 := by
  rw [norm_inv]
  have hsq := norm_sq_one_add_add_sq x u hx0
  have hM := M2Fn_ge_63_100 hx0 hx1 hxu
  have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
  have hnorm_sq : (25 / 36 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
    -- Actually `(1 + x + x^2)^2 * M2 ≥ (1 + x + x^2)^2 - 2*(1+4x+x^2)*(121/800) ≥ 6975/10000 > 25/36`!
    rw [hsq]
    unfold M2Fn wFn
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    have hs : x * (1 - Real.cos u) ≤ 121 / 800 := by
      have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0
      linarith
    have hrew : (1 + x + x ^ 2) ^ 2 *
        (1 - 2 * x * ((1 + 4 * x + x ^ 2) / (1 + x + x ^ 2) ^ 2) * (1 - Real.cos u) +
          4 * x ^ 2 * (1 - Real.cos u) ^ 2 / (1 + x + x ^ 2) ^ 2) =
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
          4 * (x * (1 - Real.cos u)) ^ 2 := by
      field_simp [hD_pos.ne']
    rw [hrew]
    have h4 : 0 ≤ 4 * (x * (1 - Real.cos u)) ^ 2 := by positivity
    have hW : 0 ≤ 1 + 4 * x + x ^ 2 := by positivity
    have hlin : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) ≤
        (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) := by nlinarith
    have hpoly : (25 / 36 : ℝ) ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (121 / 800) := by
      nlinarith [sq_nonneg x]
    linarith
  have hnorm_ge : (5 / 6 : ℝ) ≤ ‖(1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have hnn := norm_nonneg ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
      (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))
    nlinarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- Region S(0.55) bound `|(1 - z)^2 / (1 + z + z^2)| ≤ 118 / 100` (for `|u| ≤ π`). -/
lemma norm_one_sub_sq_div_P_le {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hu_pi : |u| ≤ Real.pi) (hxu : x * u ^ 2 ≤ (11 / 20 : ℝ) ^ 2) :
    ‖((1 : ℂ) - (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) ^ 2 /
      ((1 : ℂ) + (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I) +
        (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I))‖ ≤ 118 / 100 := by
  set z : ℂ := (x : ℂ) * Complex.exp ((u : ℂ) * Complex.I)
  have hnum_sq : ‖(1 : ℂ) - z‖ ^ 2 = (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - z).re = 1 - x * Real.cos u := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_re]
    have him : ((1 : ℂ) - z).im = -(x * Real.sin u) := by
      dsimp only [z]; simp [Complex.exp_ofReal_mul_I_im]
    rw [hre, him]
    have hcs := Real.sin_sq_add_cos_sq u
    linear_combination x ^ 2 * hcs
  have hP_sq : ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 =
      (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * (1 - Real.cos u)) +
        4 * (x * (1 - Real.cos u)) ^ 2 := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hD_pos : 0 < 1 + x + x ^ 2 := one_add_x_add_sq_pos hx0
    rw [h1]; unfold M2Fn wFn; field_simp [hD_pos.ne']
  set s := 1 - Real.cos u
  have hs0 : 0 ≤ s := by linarith [Real.cos_le_one u]
  have hs2 : s ≤ 2 := by linarith [Real.neg_one_le_cos u]
  have hxs_ub : x * s ≤ 121 / 800 := by
    have := mul_le_mul_of_nonneg_left (one_sub_cos_le_half_sq u) hx0; linarith
  have hP_pos : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ := by
    have h1 := norm_sq_one_add_add_sq x u hx0
    have hM := M2Fn_ge_63_100 hx0 hx1 hxu
    have hD : 1 ≤ 1 + x + x ^ 2 := by nlinarith
    have h2 : 0 < ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖ ^ 2 := by
      dsimp only [z]; rw [h1]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at h2; simp at h2)
  rw [norm_div, norm_pow, div_le_iff₀ hP_pos]
  suffices hsq_ineq : (((1 - x) ^ 2 + 2 * (x * s)) ^ 2) ≤
      (118 / 100 : ℝ) ^ 2 *
        ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2) by
    have hL : (‖(1 : ℂ) - z‖ ^ 2) ^ 2 ≤ ((118 / 100 : ℝ) *
        ‖(1 : ℂ) + z + (x : ℂ) ^ 2 * Complex.exp (2 * (u : ℂ) * Complex.I)‖) ^ 2 := by
      rw [hnum_sq, mul_pow, hP_sq]; dsimp only [s] at hsq_ineq
      have hrew : (1 - x) ^ 2 + 2 * x * (1 - Real.cos u) = (1 - x) ^ 2 + 2 * (x * (1 - Real.cos u)) := by ring
      rw [hrew]; exact hsq_ineq
    nlinarith [sq_nonneg ‖(1 : ℂ) - z‖, hP_pos]
  by_cases hs1 : s ≤ 1
  · set t := x * s
    have ht0 : 0 ≤ t := mul_nonneg hx0 hs0
    have htx : t ≤ x := by nlinarith
    have hdrop : (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) ≤
        (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t + 4 * t ^ 2) -
        ((1 - x) ^ 2 + 2 * t) ^ 2 := by
      have : 0 ≤ ((118 / 100 : ℝ) ^ 2 - 1) * (4 * t ^ 2) := by positivity
      linarith
    suffices hlin : 0 ≤ (118 / 100 : ℝ) ^ 2 * ((1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * t) -
        ((1 - x) ^ 4 + 4 * (1 - x) ^ 2 * t) by linarith
    have hslope : 0 ≤ (118 / 100 : ℝ) ^ 2 * 2 * (1 + 4 * x + x ^ 2) + 4 * (1 - x) ^ 2 := by positivity
    by_cases hx_sm : x ≤ 121 / 800
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ x - t)
      have h2 := poly_H1_nonneg hx0 hx_sm
      linarith
    · have h1 := mul_nonneg hslope (by linarith : 0 ≤ 121 / 800 - t)
      have h2 := poly_H2_nonneg (le_of_not_ge hx_sm)
      linarith
  · have hs_gt : 1 < s := lt_of_not_ge hs1
    have hcos_neg : Real.cos |u| < 0 := by
      rw [Real.cos_abs]; linarith
    have habsu_gt : Real.pi / 2 < |u| := by
      by_contra hle
      push Not at hle
      have hnn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg u, Real.pi_pos], hle⟩
      linarith
    have habsu_ge : s + 1 / 2 ≤ |u| := by
      have hsin_eq : s - 1 = Real.sin (|u| - Real.pi / 2) := by
        rw [Real.sin_sub_pi_div_two, Real.cos_abs]; dsimp only [s]; ring
      have hsin_le : Real.sin (|u| - Real.pi / 2) ≤ |u| - Real.pi / 2 :=
        sin_le_self_of_nonneg (by linarith)
      have hpi := Real.pi_gt_three
      linarith
    have hx_s : x * (s + 1 / 2) ^ 2 ≤ 121 / 400 := by
      have hsq : (s + 1 / 2) ^ 2 ≤ u ^ 2 := by
        have := pow_le_pow_left₀ (by linarith : 0 ≤ s + 1 / 2) habsu_ge 2
        rwa [sq_abs] at this
      have := mul_le_mul_of_nonneg_left hsq hx0
      linarith
    have hx_le : x ≤ 121 / 900 := by
      have h94 : (9 / 4 : ℝ) ≤ (s + 1 / 2) ^ 2 := by nlinarith only [hs_gt]
      nlinarith only [hx0, hx_s, h94]
    -- Upper bound `(1 - x)^2 + 2*x*s = 1 + x*(2*s - 2 + x) ≤ 1 + (35/100)*x*(s+1/2)^2 ≤ 1 + 4235/40000`
    have hnum_ub : (1 - x) ^ 2 + 2 * (x * s) ≤ 1106 / 1000 := by
      have h1 : 2 * s - 2 + x ≤ (35 / 100 : ℝ) * (s + 1 / 2) ^ 2 := by
        nlinarith only [hx_le, sq_nonneg (s - 33 / 14)]
      have h2 : x * (2 * s - 2 + x) ≤ (35 / 100 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        nlinarith only [hx0, h1]
      nlinarith only [hx_s, h2]
    -- Lower bound `P2 ≥ 88 / 100`
    have hP2_lb : 88 / 100 ≤ (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 := by
      have hxs1 : 2 * x * (s - 1) ≤ (8 / 25 : ℝ) * (x * (s + 1 / 2) ^ 2) := by
        have h6 : (25 / 4 : ℝ) * (s - 1) ≤ (s + 1 / 2) ^ 2 := by
          have hprod : 0 ≤ (2 - s) * (13 / 4 - s) := mul_nonneg (by linarith only [hs2]) (by linarith only [hs2])
          nlinarith only [hprod]
        nlinarith only [hx0, h6]
      have hrew : (1 + x + x ^ 2) ^ 2 - 2 * (1 + 4 * x + x ^ 2) * (x * s) + 4 * (x * s) ^ 2 =
          1 - 2 * x * (s - 1) + x ^ 2 * (3 - 8 * s + 4 * s ^ 2) + 2 * x ^ 3 * (1 - s) + x ^ 4 := by ring
      rw [hrew]
      have h384 : -1 ≤ 3 - 8 * s + 4 * s ^ 2 := by nlinarith only [sq_nonneg (2 * s - 2)]
      have h1ms : -1 ≤ 1 - s := by linarith only [hs2]
      have hx2 : x ^ 2 ≤ (121 / 900 : ℝ) ^ 2 := by nlinarith only [hx0, hx_le]
      have hx3 : x ^ 3 ≤ (121 / 900 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
      have hterm2 : -(121 / 900 : ℝ) ^ 2 ≤ x ^ 2 * (3 - 8 * s + 4 * s ^ 2) := by
        nlinarith only [sq_nonneg x, hx2, h384]
      have hterm3 : -2 * (121 / 900 : ℝ) ^ 3 ≤ 2 * x ^ 3 * (1 - s) := by
        nlinarith only [pow_nonneg hx0 3, hx3, h1ms]
      nlinarith only [hx_s, hxs1, hterm2, hterm3, pow_nonneg hx0 4]
    have hnum_nn : 0 ≤ (1 - x) ^ 2 + 2 * (x * s) := by positivity
    nlinarith only [hnum_nn, hnum_ub, hP2_lb]

-- ---- Section 4D: Gaussian Integrals & Primary Peak `ε_0` Lower Bound ----

private lemma gaussian_integral_full {g : ℝ} (hg : 0 < g) :
    ∫ x : ℝ, Real.exp (-(g / 2) * x ^ 2) = Real.sqrt (2 * Real.pi / g) := by
  have h := integral_gaussian (g / 2)
  rw [h]
  congr 1; field_simp [hg.ne']

private lemma gaussian_tail_le {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    ∫ x in Set.Ioi a, Real.exp (-(g / 2) * x ^ 2) ≤ (1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2) := by
  have hint_rhs : MeasureTheory.IntegrableOn (fun x => (x / a) * Real.exp (-(g / 2) * x ^ 2)) (Set.Ioi a) := by
    have h1 : MeasureTheory.Integrable (fun x : ℝ => x * Real.exp (-(g / 2) * x ^ 2)) :=
      integrable_mul_exp_neg_mul_sq (by linarith : 0 < g / 2)
    have h2 : MeasureTheory.Integrable (fun x : ℝ => (1 / a) * (x * Real.exp (-(g / 2) * x ^ 2))) :=
      h1.const_mul (1 / a)
    have heq : (fun x : ℝ => (x / a) * Real.exp (-(g / 2) * x ^ 2)) =
        (fun x : ℝ => (1 / a) * (x * Real.exp (-(g / 2) * x ^ 2))) := by ext x; ring
    rw [heq]; exact h2.integrableOn
  have hint_lhs : MeasureTheory.IntegrableOn (fun x => Real.exp (-(g / 2) * x ^ 2)) (Set.Ioi a) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < g / 2)).integrableOn
  have hle : ∫ x in Set.Ioi a, Real.exp (-(g / 2) * x ^ 2) ≤
      ∫ x in Set.Ioi a, (x / a) * Real.exp (-(g / 2) * x ^ 2) := by
    apply MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi
    intro x hx
    have hxa : 1 ≤ x / a := (one_le_div ha).mpr (le_of_lt (Set.mem_Ioi.mp hx))
    nlinarith [Real.exp_pos (-(g / 2) * x ^ 2)]
  have heval : ∫ x in Set.Ioi a, (x / a) * Real.exp (-(g / 2) * x ^ 2) =
      (1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2) := by
    have hderiv : ∀ x ∈ Set.Ici a,
        HasDerivAt (fun t => -(1 / (g * a)) * Real.exp (-(g / 2) * t ^ 2))
          ((x / a) * Real.exp (-(g / 2) * x ^ 2)) x := by
      intro x _
      have h1 := ((hasDerivAt_pow 2 x).const_mul (-(g / 2))).exp.const_mul (-(1 / (g * a)))
      exact h1.congr_deriv (by norm_num; field_simp [hg.ne', ha.ne'])
    have htend : Filter.Tendsto (fun t => -(1 / (g * a)) * Real.exp (-(g / 2) * t ^ 2))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => -(g / 2) * t ^ 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by omega : 2 ≠ 0)
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) hsq
      have h2 := Real.tendsto_exp_atBot.comp h1
      simpa using h2.const_mul (-(1 / (g * a)))
    have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_rhs htend
    simpa using hres
  linarith

private lemma integrable_pow_mul_gaussian {g : ℝ} (hg : 0 < g) (k : ℕ) :
    MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(g / 2) * x ^ 2)) := by
  have h4 := integrable_exp_neg_mul_sq (by linarith : 0 < g / 4)
  refine (h4.const_mul ((k.factorial : ℝ) * (4 / g) ^ k + 1)).mono'
    (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-(g / 2) * x ^ 2) = Real.exp (-(g / 4) * x ^ 2) * Real.exp (-(g / 4) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  by_cases hx1 : |x| ≤ 1
  · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
    have he : Real.exp (-(g / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have hnn : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k := by positivity
    have hm : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ 1 * 1 :=
      mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
    linarith
  · have hx_gt : 1 < |x| := lt_of_not_ge hx1
    have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
    have hexp_ge : ((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((g / 4) * x ^ 2) :=
      Real.pow_div_factorial_le_exp ((g / 4) * x ^ 2) (by positivity) k
    have hinv : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ (k.factorial : ℝ) * (4 / g) ^ k := by
      rw [show -(g / 4) * x ^ 2 = -((g / 4) * x ^ 2) by ring, Real.exp_neg,
          mul_inv_le_iff₀ (Real.exp_pos _)]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have h1 : |x| ^ k ≤ (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
        have hrw : (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
            (x ^ 2) ^ k := by
          rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
        rw [hrw]; exact hpow
      have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k)
      linarith
    linarith

private lemma gaussian_moment4 {g : ℝ} (hg : 0 < g) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-(g / 2) * x ^ 2) = (3 / g ^ 2) * Real.sqrt (2 * Real.pi / g) := by
  -- Use two exact integration-by-parts steps on `ℝ` (`x^k * exp(-b*x^2)`):
  -- `∫ x^(2k) exp(-b*x^2) = ((2k-1)/(2b)) * ∫ x^(2k-2) exp(-b*x^2)`
  have hstep : ∀ m : ℕ,
      ∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-(g / 2) * x ^ 2) =
        ((2 * m + 1 : ℝ) / g) * ∫ x : ℝ, x ^ (2 * m) * Real.exp (-(g / 2) * x ^ 2) := by
    intro m
    set F : ℝ → ℝ := fun x => -(1 / g) * x ^ (2 * m + 1) * Real.exp (-(g / 2) * x ^ 2)
    have hderiv : ∀ x : ℝ, HasDerivAt F
        (x ^ (2 * m + 2) * Real.exp (-(g / 2) * x ^ 2) -
          ((2 * m + 1 : ℝ) / g) * (x ^ (2 * m) * Real.exp (-(g / 2) * x ^ 2))) x := by
      intro x
      have h1 := ((hasDerivAt_pow (2 * m + 1) x).const_mul (-(1 / g))).mul
        (((hasDerivAt_pow 2 x).const_mul (-(g / 2))).exp)
      refine h1.congr_deriv ?_
      have hp1 : 2 * m + 1 - 1 = 2 * m := by omega
      have hp2 : x ^ (2 * m + 1) * x ^ (2 - 1) = x ^ (2 * m + 2) := by
        rw [← pow_add]
      rw [hp1]; push_cast
      have : -(1 / g) * x ^ (2 * m + 1) * (Real.exp (-(g / 2) * x ^ 2) * (-(g / 2) * (2 * x ^ (2 - 1)))) =
          (x ^ (2 * m + 1) * x ^ (2 - 1)) * Real.exp (-(g / 2) * x ^ 2) := by
        field_simp [hg.ne']
      rw [this, hp2]; ring
    have hint_pow : ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(g / 2) * x ^ 2)) := by
      intro k
      have h4 := integrable_exp_neg_mul_sq (by linarith : 0 < g / 4)
      have hC : ∃ C : ℝ, ∀ x : ℝ, ‖x ^ k * Real.exp (-(g / 2) * x ^ 2)‖ ≤ C * Real.exp (-(g / 4) * x ^ 2) := by
        refine ⟨((k.factorial : ℝ) * (4 / g) ^ k + 1), fun x => ?_⟩
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have hsplit : Real.exp (-(g / 2) * x ^ 2) = Real.exp (-(g / 4) * x ^ 2) * Real.exp (-(g / 4) * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        by_cases hx1 : |x| ≤ 1
        · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
          have he : Real.exp (-(g / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
          have hnn : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k := by positivity
          have hm : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ 1 * 1 :=
            mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
          linarith
        · have hx_gt : 1 < |x| := lt_of_not_ge hx1
          have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
          have hexp_ge : ((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((g / 4) * x ^ 2) :=
            Real.pow_div_factorial_le_exp ((g / 4) * x ^ 2) (by positivity) k
          have hinv : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ (k.factorial : ℝ) * (4 / g) ^ k := by
            rw [show -(g / 4) * x ^ 2 = -((g / 4) * x ^ 2) by ring, Real.exp_neg,
                mul_inv_le_iff₀ (Real.exp_pos _)]
            have h1 : |x| ^ k ≤ (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
              have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hrw : (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
                  (x ^ 2) ^ k := by
                rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
              rw [hrw]; exact hpow
            have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k)
            linarith
          linarith
      rcases hC with ⟨C, hC⟩
      exact (h4.const_mul C).mono'
        (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
        (Filter.Eventually.of_forall hC)
    have hF_tend_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have h1 : ∀ x : ℝ, 1 ≤ x → |F x| ≤ ((1 / g) * (((2 * m + 1).factorial : ℝ) * (2 / g) ^ (2 * m + 1))) / x := by
        intro x hx
        dsimp only [F]
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hg), abs_pow, abs_of_pos (by linarith),
            abs_of_pos (Real.exp_pos _)]
        have hexp := Real.pow_div_factorial_le_exp ((g / 2) * x ^ 2) (by positivity) (2 * m + 1)
        have hx2 : x ^ (2 * m + 1) * x ≤ (x ^ 2) ^ (2 * m + 1) := by
          rw [← pow_succ, ← pow_mul]
          exact pow_le_pow_right₀ hx (by omega)
        have hfac_ne : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [le_div_iff₀ (by linarith : 0 < x), show -(g / 2) * x ^ 2 = -((g / 2) * x ^ 2) by ring,
            Real.exp_neg]
        have hmul : (1 / g) * x ^ (2 * m + 1) * (Real.exp ((g / 2) * x ^ 2))⁻¹ * x =
            (1 / g) * (x ^ (2 * m + 1) * x) * (Real.exp ((g / 2) * x ^ 2))⁻¹ := by ring
        rw [hmul, mul_inv_le_iff₀ (Real.exp_pos _)]
        have hstep1 : (1 / g) * (x ^ (2 * m + 1) * x) ≤ (1 / g) * (x ^ 2) ^ (2 * m + 1) :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
        have hstep2 : (1 / g) * (x ^ 2) ^ (2 * m + 1) =
            (1 / g) * (((2 * m + 1).factorial : ℝ) * (2 / g) ^ (2 * m + 1)) *
              (((g / 2) * x ^ 2) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) := by
          rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
        have hstep3 := mul_le_mul_of_nonneg_left hexp (by positivity :
          0 ≤ (1 / g) * (((2 * m + 1).factorial : ℝ) * (2 / g) ^ (2 * m + 1)))
        linarith
      apply squeeze_zero_norm'
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        simpa [Real.norm_eq_abs] using h1 x hx
      · simpa using tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hF_tend_bot : Filter.Tendsto F Filter.atBot (nhds 0) := by
      have heq : F = fun x => -(F (-x)) := by
        ext x; dsimp only [F]; rw [neg_sq, Odd.neg_pow ⟨m, rfl⟩]; ring
      rw [heq]
      have hcomp := (hF_tend_top.comp Filter.tendsto_neg_atBot_atTop).neg
      simpa using hcomp
    have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
      ((hint_pow (2 * m + 2)).sub ((hint_pow (2 * m)).const_mul _)) hF_tend_bot hF_tend_top
    rw [MeasureTheory.integral_sub (hint_pow (2 * m + 2)) ((hint_pow (2 * m)).const_mul _),
        MeasureTheory.integral_const_mul] at hzero
    linarith
  have h0 := hstep 0
  have h1 := hstep 1
  simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero] at h0
  simp only [mul_one, Nat.cast_one] at h1
  rw [gaussian_integral_full hg] at h0
  rw [h1, h0]
  ring

private lemma gaussian_moment6 {g : ℝ} (hg : 0 < g) :
    ∫ x : ℝ, x ^ 6 * Real.exp (-(g / 2) * x ^ 2) = (15 / g ^ 3) * Real.sqrt (2 * Real.pi / g) := by
  -- One more integration-by-parts step from `gaussian_moment4`
  set F : ℝ → ℝ := fun x => -(1 / g) * x ^ 5 * Real.exp (-(g / 2) * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F
      (x ^ 6 * Real.exp (-(g / 2) * x ^ 2) -
        (5 / g) * (x ^ 4 * Real.exp (-(g / 2) * x ^ 2))) x := by
    intro x
    have h1 := ((hasDerivAt_pow 5 x).const_mul (-(1 / g))).mul
      (((hasDerivAt_pow 2 x).const_mul (-(g / 2))).exp)
    exact h1.congr_deriv (by norm_num; field_simp [hg.ne']; ring)
  have hint_pow : ∀ k : ℕ, MeasureTheory.Integrable (fun x : ℝ => x ^ k * Real.exp (-(g / 2) * x ^ 2)) := by
    intro k
    have h4 := integrable_exp_neg_mul_sq (by linarith : 0 < g / 4)
    refine (h4.const_mul ((k.factorial : ℝ) * (4 / g) ^ k + 1)).mono'
      (((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-(g / 2) * x ^ 2) = Real.exp (-(g / 4) * x ^ 2) * Real.exp (-(g / 4) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    by_cases hx1 : |x| ≤ 1
    · have hp : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
      have he : Real.exp (-(g / 4) * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hnn : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k := by positivity
      have hm : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ 1 * 1 :=
        mul_le_mul hp he (Real.exp_pos _).le (by norm_num)
      linarith
    · have hx_gt : 1 < |x| := lt_of_not_ge hx1
      have hpow : |x| ^ k ≤ (x ^ 2) ^ k := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) (by nlinarith) k
      have hexp_ge : ((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((g / 4) * x ^ 2) :=
        Real.pow_div_factorial_le_exp ((g / 4) * x ^ 2) (by positivity) k
      have hinv : |x| ^ k * Real.exp (-(g / 4) * x ^ 2) ≤ (k.factorial : ℝ) * (4 / g) ^ k := by
        rw [show -(g / 4) * x ^ 2 = -((g / 4) * x ^ 2) by ring, Real.exp_neg,
            mul_inv_le_iff₀ (Real.exp_pos _)]
        have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h1 : |x| ^ k ≤ (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) := by
          have hrw : (k.factorial : ℝ) * (4 / g) ^ k * (((g / 4) * x ^ 2) ^ k / (k.factorial : ℝ)) =
              (x ^ 2) ^ k := by
            rw [mul_pow, div_pow, div_pow]; field_simp [hfac_ne, hg.ne']
          rw [hrw]; exact hpow
        have h2 := mul_le_mul_of_nonneg_left hexp_ge (by positivity : 0 ≤ (k.factorial : ℝ) * (4 / g) ^ k)
        linarith
      linarith
  have hF_tend_top : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h1 : ∀ x : ℝ, 1 ≤ x → |F x| ≤ ((1 / g) * (((5 : ℕ).factorial : ℝ) * (2 / g) ^ 5)) / x := by
      intro x hx
      dsimp only [F]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hg), abs_pow, abs_of_pos (by linarith),
          abs_of_pos (Real.exp_pos _)]
      have hexp := Real.pow_div_factorial_le_exp ((g / 2) * x ^ 2) (by positivity) 5
      have hx2 : x ^ 5 * x ≤ (x ^ 2) ^ 5 := by
        rw [← pow_succ, ← pow_mul]; exact pow_le_pow_right₀ hx (by omega)
      rw [le_div_iff₀ (by linarith : 0 < x), show -(g / 2) * x ^ 2 = -((g / 2) * x ^ 2) by ring,
          Real.exp_neg]
      have hmul : (1 / g) * x ^ 5 * (Real.exp ((g / 2) * x ^ 2))⁻¹ * x =
          (1 / g) * (x ^ 5 * x) * (Real.exp ((g / 2) * x ^ 2))⁻¹ := by ring
      rw [hmul, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hstep1 : (1 / g) * (x ^ 5 * x) ≤ (1 / g) * (x ^ 2) ^ 5 :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hstep2 : (1 / g) * (x ^ 2) ^ 5 =
          (1 / g) * (((5 : ℕ).factorial : ℝ) * (2 / g) ^ 5) * (((g / 2) * x ^ 2) ^ 5 / ((5 : ℕ).factorial : ℝ)) := by
        rw [mul_pow, div_pow, div_pow]; norm_num [Nat.factorial]; field_simp [hg.ne']
      have hstep3 := mul_le_mul_of_nonneg_left hexp (by positivity :
        0 ≤ (1 / g) * (((5 : ℕ).factorial : ℝ) * (2 / g) ^ 5))
      linarith
    apply squeeze_zero_norm'
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      simpa [Real.norm_eq_abs] using h1 x hx
    · simpa using tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hF_tend_bot : Filter.Tendsto F Filter.atBot (nhds 0) := by
    have heq : F = fun x => -(F (-x)) := by
      ext x; dsimp only [F]; rw [neg_sq, show (-x) ^ 5 = -(x ^ 5) by ring]; ring
    rw [heq]
    simpa using (hF_tend_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    ((hint_pow 6).sub ((hint_pow 4).const_mul _)) hF_tend_bot hF_tend_top
  rw [MeasureTheory.integral_sub (hint_pow 6) ((hint_pow 4).const_mul _),
      MeasureTheory.integral_const_mul, gaussian_moment4 hg] at hzero
  have hrhs : (5 / g) * ((3 / g ^ 2) * Real.sqrt (2 * Real.pi / g)) =
      (15 / g ^ 3) * Real.sqrt (2 * Real.pi / g) := by ring
  linarith

/-- Pairing lemma: if `n ≥ 101`, `1/8 < r^n ≤ y_hi`, `95183/100000 ≤ r < 1`, then
    `((5/6) - y_hi / (6 * r)) * X_2 ≤ g`. -/
private lemma gSaddle_ge_pairing {n : ℕ} {r y_hi : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hlo : (1 / 8 : ℝ) < r ^ n) (hhi : r ^ n ≤ y_hi) :
    ((5 / 6 : ℝ) - y_hi / (6 * r)) * Xp n 2 r ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  set m := n / 2
  have hm_ge : 50 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have h2m_ge : n - 1 ≤ 2 * m := by omega
  have hrm_gt : (1 / 4 : ℝ) < r ^ m := by
    have h1 : r ^ n ≤ r ^ (2 * m) := pow_le_pow_of_le_one hrpos.le hr1.le h2m_le
    have hsq : r ^ (2 * m) = (r ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hsq] at h1
    have hnn : 0 ≤ r ^ m := pow_nonneg hrpos.le m
    nlinarith
  set S_lo := ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ 2 * r ^ k
  set S_hi := ∑ k ∈ Finset.Icc m (n - 1), (k : ℝ) ^ 2 * r ^ k
  have hsplit_X2 : Xp n 2 r = S_lo + S_hi := by
    unfold Xp
    have hdisj : Disjoint (Finset.Icc 2 (m - 1)) (Finset.Icc m (n - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 2 (n - 1) = Finset.Icc 2 (m - 1) ∪ Finset.Icc m (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hSlo_le_Shi : S_lo ≤ S_hi := by
    have hmap : S_lo ≤ ∑ k ∈ Finset.Icc 2 (m - 1), ((k + m : ℕ) : ℝ) ^ 2 * r ^ (k + m) := by
      apply Finset.sum_le_sum; intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkm : (2 * (k : ℝ)) ≤ ((k + m : ℕ) : ℝ) := by
        have : 2 * k ≤ k + m := by omega
        exact_mod_cast this
      have hsq : 4 * (k : ℝ) ^ 2 ≤ ((k + m : ℕ) : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)) hkm 2
        linarith
      rw [pow_add]
      have h1 : (k : ℝ) ^ 2 * r ^ k ≤ 4 * (k : ℝ) ^ 2 * (r ^ k * r ^ m) := by
        have : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
        nlinarith
      have h2 := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ r ^ k * r ^ m)
      linarith
    have hsub : ∑ k ∈ Finset.Icc 2 (m - 1), ((k + m : ℕ) : ℝ) ^ 2 * r ^ (k + m) ≤ S_hi := by
      have hinj : ∑ k ∈ Finset.Icc 2 (m - 1), ((k + m : ℕ) : ℝ) ^ 2 * r ^ (k + m) =
          ∑ j ∈ (Finset.Icc 2 (m - 1)).image (· + m), (j : ℝ) ^ 2 * r ^ j := by
        rw [Finset.sum_image (fun a _ b _ h => by omega)]
      rw [hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _ _; positivity
    linarith
  have hsplit_g : gSaddle n r =
      (∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) +
      (∑ k ∈ Finset.Icc m (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) := by
    unfold gSaddle
    have hdisj : Disjoint (Finset.Icc 2 (m - 1)) (Finset.Icc m (n - 1)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    have hunion : Finset.Icc 2 (n - 1) = Finset.Icc 2 (m - 1) ∪ Finset.Icc m (n - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hg_lo : (2 / 3 : ℝ) * S_lo ≤ ∑ k ∈ Finset.Icc 2 (m - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_ge_two_thirds (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le)
    have : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  have hg_hi : (1 - y_hi / (3 * r)) * S_hi ≤ ∑ k ∈ Finset.Icc m (n - 1), (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k hk
    simp only [Finset.mem_Icc] at hk
    have h2k : n - 1 ≤ 2 * k := by omega
    have hr2k : (r ^ k) ^ 2 ≤ y_hi / r := by
      rw [← pow_mul, mul_comm, le_div_iff₀ hrpos]
      have h1 : r ^ (2 * k) ≤ r ^ (n - 1) := pow_le_pow_of_le_one hrpos.le hr1.le h2k
      have h2 : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ]; congr 1; omega
      nlinarith
    have hw : 1 - y_hi / (3 * r) ≤ wFn (r ^ k) := by
      have hw1 := wFn_ge (pow_nonneg hrpos.le k)
      have hdiv : (r ^ k) ^ 2 / 3 ≤ y_hi / (3 * r) := by
        have := div_le_div_of_nonneg_right hr2k (by norm_num : (0 : ℝ) ≤ 3)
        have heq : y_hi / r / 3 = y_hi / (3 * r) := by ring
        linarith
      linarith
    have : 0 ≤ (k : ℝ) ^ 2 * r ^ k := by positivity
    nlinarith
  by_cases hyr : y_hi ≤ r
  · have h6 : y_hi / (6 * r) = (1 / 2 : ℝ) * (y_hi / (3 * r)) := by ring
    have hcoef : 0 ≤ (1 / 3 : ℝ) - y_hi / (3 * r) := by
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hdiff : 0 ≤ ((1 / 6 : ℝ) - y_hi / (6 * r)) * (S_hi - S_lo) :=
      mul_nonneg (by linarith only [hcoef, h6]) (by linarith only [hSlo_le_Shi])
    rw [hsplit_X2, hsplit_g, h6]
    rw [h6] at hdiff
    linarith only [hg_lo, hg_hi, hdiff]
  · push Not at hyr
    have hlt : (5 / 6 : ℝ) - y_hi / (6 * r) ≤ 2 / 3 := by
      have : (1 / 6 : ℝ) ≤ y_hi / (6 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
    have h23 := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
    nlinarith

/-- Helper: `exp(-x) ≤ 1 / s` from `Real.sum_le_exp_of_nonneg` for rational checks. -/
private lemma exp_neg_le_of_le_exp {x c : ℝ} (hc : 0 < c) (h : 1 / c ≤ Real.exp x) :
    Real.exp (-x) ≤ c := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) hc]
  simpa [one_div] using h

/-- Lower bound on `LSaddle n r` when `r^n > y_0`: `(1 - exp(-t_0)) / t_0 * n ≤ L` for `exp(-t_0) ≤ y_0`. -/
private lemma L_ge_of_r_pow_gt {n : ℕ} {r t0 : ℝ} (hn : 1 ≤ n) (hr0 : 0 < r) (hr1 : r < 1)
    (ht0 : 0 < t0) (hpow : Real.exp (-t0) < r ^ n) :
    (n : ℝ) * ((1 - Real.exp (-t0)) / t0) ≤ LSaddle n r := by
  set t := -(n : ℝ) * Real.log r
  have hlog_neg : Real.log r < 0 := Real.log_neg hr0 hr1
  have ht_pos : 0 < t := by dsimp only [t]; nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn]
  have hrn_eq : r ^ n = Real.exp (-t) := by
    have ht_eq : -t = (n : ℝ) * Real.log r := by dsimp only [t]; ring
    rw [ht_eq, mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]
  have ht_lt : t < t0 := by
    rw [hrn_eq] at hpow
    have := Real.exp_lt_exp.mp hpow; linarith
  have h1mr : 1 - r ≤ t / (n : ℝ) := by
    have hr_eq : r = Real.exp (-(t / (n : ℝ))) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp only [t]
      have : -(-(n : ℝ) * Real.log r / (n : ℝ)) = Real.log r := by field_simp [hn_ne]
      rw [this, Real.exp_log hr0]
    have hle := Real.add_one_le_exp (-(t / (n : ℝ)))
    linarith
  have hanti : AntitoneOn (fun x => (1 - Real.exp (-x)) / x) (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · intro x hx
      exact (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x)
        (Set.mem_Ioi.mp hx).ne').continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      exact (((hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x)
        hx'.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := Set.mem_Ioi.mp (interior_subset hx)
      have hd : HasDerivAt (fun y => (1 - Real.exp (-y)) / y)
          ((Real.exp (-x) * (1 + x) - 1) / x ^ 2) x := by
        have h1 := ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).neg.exp)).div (hasDerivAt_id x) hx'.ne'
        exact h1.congr_deriv (by dsimp only [Pi.sub_apply, Pi.neg_apply, id_eq]; ring)
      rw [hd.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
      have h1 := Real.add_one_le_exp x
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-x)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
      linarith
  have hfrac : (1 - Real.exp (-t0)) / t0 ≤ (1 - Real.exp (-t)) / t :=
    hanti (Set.mem_Ioi.mpr ht_pos) (Set.mem_Ioi.mpr ht0) ht_lt.le
  have hL_ge : (n : ℝ) * ((1 - Real.exp (-t)) / t) ≤ LSaddle n r := by
    unfold LSaddle
    rw [hrn_eq]
    have h1r_pos : 0 < 1 - r := by linarith
    have hnum_nn : 0 ≤ 1 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have hdiv : (1 - Real.exp (-t)) / (t / (n : ℝ)) ≤ (1 - Real.exp (-t)) / (1 - r) :=
      div_le_div_of_nonneg_left hnum_nn h1r_pos h1mr
    have heq : (1 - Real.exp (-t)) / (t / (n : ℝ)) = (n : ℝ) * ((1 - Real.exp (-t)) / t) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hn_ne, ht_pos.ne']
    linarith
  have hm := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
  linarith

/-- Elementary induction: `(∑_{k=0}^{n-1} r^k)^3 ≤ 3 * ∑_{k=0}^{n-1} (k + 1)^2 * r^k` for `0 ≤ r ≤ 1`. -/
private lemma L_cube_le_three_sum_sq_shift (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (∑ k ∈ Finset.range n, r ^ k) ^ 3 ≤ 3 * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    set S := ∑ k ∈ Finset.range m, r ^ k
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
    have hS_le : S ≤ (m : ℝ) := by
      calc S ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => pow_le_one₀ hr0 hr1
        _ = (m : ℝ) := by simp
    have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
    have hrm1 : r ^ m ≤ 1 := pow_le_one₀ hr0 hr1
    have hstep : 3 * S ^ 2 + 3 * S * r ^ m + (r ^ m) ^ 2 ≤ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [sq_nonneg S, sq_nonneg (r ^ m)]
    have hmul := mul_le_mul_of_nonneg_right hstep hrm0
    nlinarith

/-- Helper: `2 - e^{-t} * (t^2 + 2t + 2) ≥ (1/3) * t * (1 - e^{-t})^2` for `0 ≤ t ≤ 3`. -/
private lemma exp_geom_sq_ineq {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3) :
    (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 ≤ 2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2) := by
  set h : ℝ → ℝ := fun x => (6 - x) * Real.exp x - (6 + 4 * x + 3 * x ^ 2) - x * Real.exp (-x)
  set h1 : ℝ → ℝ := fun x => (5 - x) * Real.exp x - (4 + 6 * x) - (1 - x) * Real.exp (-x)
  set h2 : ℝ → ℝ := fun x => (4 - x) * Real.exp x - 6 + (2 - x) * Real.exp (-x)
  have hd_h : ∀ x, HasDerivAt h (h1 x) x := by
    intro x
    have ha := ((hasDerivAt_const x 6).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x)
    have hb := ((hasDerivAt_const x 6).add ((hasDerivAt_id x).const_mul 4)).add
      ((hasDerivAt_pow 2 x).const_mul 3)
    have hc := (hasDerivAt_id x).mul ((hasDerivAt_id x).neg.exp)
    have htot := (ha.sub hb).sub hc
    exact htot.congr_deriv (by
      dsimp only [h1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      norm_num; ring)
  have hd_h1 : ∀ x, HasDerivAt h1 (h2 x) x := by
    intro x
    have ha := ((hasDerivAt_const x 5).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x)
    have hb := (hasDerivAt_const x 4).add ((hasDerivAt_id x).const_mul 6)
    have hc := ((hasDerivAt_const x 1).sub (hasDerivAt_id x)).mul ((hasDerivAt_id x).neg.exp)
    have htot := (ha.sub hb).sub hc
    exact htot.congr_deriv (by
      dsimp only [h2, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      ring)
  have hd_h2 : ∀ x, HasDerivAt h2 ((3 - x) * (Real.exp x - Real.exp (-x))) x := by
    intro x
    have ha := ((hasDerivAt_const x 4).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x)
    have hb := hasDerivAt_const x (6 : ℝ)
    have hc := ((hasDerivAt_const x 2).sub (hasDerivAt_id x)).mul ((hasDerivAt_id x).neg.exp)
    have htot := (ha.sub hb).add hc
    exact htot.congr_deriv (by
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      ring)
  have hh2_nn : ∀ x ∈ Set.Icc (0 : ℝ) 3, 0 ≤ h2 x := by
    intro x hx
    have hmono : MonotoneOn h2 (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
      · exact fun y _ => (hd_h2 y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_h2 y).differentiableAt.differentiableWithinAt
      · intro y hy
        have hy' := interior_subset hy
        rw [(hd_h2 y).deriv]
        have h1 : 0 ≤ 3 - y := by linarith [hy'.2]
        have h2e : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr (by linarith [hy'.1])
        exact mul_nonneg h1 (by linarith)
    have h0 : h2 0 = 0 := by dsimp only [h2]; norm_num
    have := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
    linarith
  have hh1_nn : ∀ x ∈ Set.Icc (0 : ℝ) 3, 0 ≤ h1 x := by
    intro x hx
    have hmono : MonotoneOn h1 (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
      · exact fun y _ => (hd_h1 y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_h1 y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hd_h1 y).deriv]; exact hh2_nn y (interior_subset hy)
    have h0 : h1 0 = 0 := by dsimp only [h1]; norm_num
    have := hmono ⟨le_refl 0, by norm_num⟩ hx hx.1
    linarith
  have hh_nn : 0 ≤ h t := by
    have hmono : MonotoneOn h (Set.Icc 0 3) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
      · exact fun y _ => (hd_h y).continuousAt.continuousWithinAt
      · exact fun y _ => (hd_h y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hd_h y).deriv]; exact hh1_nn y (interior_subset hy)
    have h0 : h 0 = 0 := by dsimp only [h]; norm_num
    have := hmono ⟨le_refl 0, by norm_num⟩ ⟨ht0, ht3⟩ ht0
    linarith
  have hmul := mul_nonneg (div_nonneg (Real.exp_pos (-t)).le (by norm_num : (0 : ℝ) ≤ 3)) hh_nn
  have hident : Real.exp (-t) / 3 * h t =
      (2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2)) - (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 := by
    dsimp only [h]
    have hcancel : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination ((6 - t) / 3) * hcancel
  linarith

/-- Helper: `1 - x + x^2/2 - x^3/6 ≤ exp(-x)` for all `0 ≤ x`. -/
private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  set f : ℝ → ℝ := fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  set f1 : ℝ → ℝ := fun t => -Real.exp (-t) + 1 - t + t ^ 2 / 2
  have hdf : ∀ t, HasDerivAt f (f1 t) t := by
    intro t
    have ha := (hasDerivAt_id t).neg.exp
    have hb := (((hasDerivAt_const t 1).sub (hasDerivAt_id t)).add
      ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)
    exact (ha.sub hb).congr_deriv (by
      dsimp only [f1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      norm_num; ring)
  have hdf1 : ∀ t, HasDerivAt f1 (Real.exp (-t) - 1 + t) t := by
    intro t
    have ha := (((hasDerivAt_id t).neg.exp).neg.add (hasDerivAt_const t 1)).sub (hasDerivAt_id t)
    have hb := (hasDerivAt_pow 2 t).div_const 2
    exact (ha.add hb).congr_deriv (by
      dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
      ring_nf)
  have hf1_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ f1 t := by
    intro t ht
    have hmono : MonotoneOn f1 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hdf1 y).continuousAt.continuousWithinAt
      · exact fun y _ => (hdf1 y).differentiableAt.differentiableWithinAt
      · intro y _; rw [(hdf1 y).deriv]; linarith [Real.add_one_le_exp (-y)]
    have h0 : f1 0 = 0 := by dsimp only [f1]; norm_num
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) ht (Set.mem_Ici.mp ht)
    linarith
  have hf_nn : 0 ≤ f x := by
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun y _ => (hdf y).continuousAt.continuousWithinAt
      · exact fun y _ => (hdf y).differentiableAt.differentiableWithinAt
      · intro y hy; rw [(hdf y).deriv]; exact hf1_nn y (interior_subset hy)
    have h0 : f 0 = 0 := by dsimp only [f]; norm_num
    have := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
    linarith
  dsimp only [f] at hf_nn; linarith

private lemma exp_neg_28_10_le : Real.exp (-(28 / 10 : ℝ)) ≤ 61 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 28 / 10) 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

private lemma exp_neg_23_10_le : Real.exp (-(23 / 10 : ℝ)) ≤ 101 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 10) 10
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

private lemma exp_neg_197_100_le : Real.exp (-(197 / 100 : ℝ)) ≤ 140 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 197 / 100) 9
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

private lemma sixteen_L_sq_regimeA {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) (hrn18 : r ^ n ≤ 1 / 8) :
    16 * (LSaddle n r) ^ 2 ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hL_ge : (206 / 10 : ℝ) ≤ LSaddle n r := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hg14 := gSaddle_ge_14_15_X2 hn (by linarith : (95 / 100 : ℝ) ≤ r) hr1 hrn18
  have hgeom := sum_sq_geom r (n - 1)
  rw [show n - 1 + 1 = n by omega] at hgeom
  have hX2_eq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * r ^ k = Xp n 2 r + r := by
    have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold Xp; simp; ring
  rw [hX2_eq] at hgeom
  set v := (n : ℝ) * (1 - r)
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hdec_fn : AntitoneOn (fun x => (x ^ 2 + 2 * x + 2) * Real.exp (-x)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (((continuous_pow 2).add (continuous_const.mul continuous_id)).add continuous_const).mul
        (Real.continuous_exp.comp continuous_neg) |>.continuousOn
    · intro x _; exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
        (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp) |>.differentiableAt.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun t => (t ^ 2 + 2 * t + 2) * Real.exp (-t))
          (-(x ^ 2) * Real.exp (-x)) x := by
        have h1 := (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 2)).add
          (hasDerivAt_const x 2)).mul ((hasDerivAt_id x).neg.exp)
        exact h1.congr_deriv (by
          dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, id_eq]
          norm_num; ring)
      rw [hd.deriv]; nlinarith [Real.exp_pos (-x), sq_nonneg x]
  have hX2_from_v : ∀ v0 c : ℝ, 0 ≤ v0 → v0 ≤ v →
      (v0 ^ 2 + 2 * v0 + 2) * Real.exp (-v0) ≤ c →
      (185 / 100 - c - 1 / 1000 : ℝ) * (LSaddle n r) ^ 3 ≤ Xp n 2 r := by
    intro v0 c hv0 hv_ge hc
    have hrn_exp : r ^ n ≤ Real.exp (-v) := by
      have h1 : r ≤ Real.exp (-(1 - r)) := by
        have := Real.add_one_le_exp (-(1 - r)); linarith
      calc r ^ n ≤ (Real.exp (-(1 - r))) ^ n := pow_le_pow_left₀ hrpos.le h1 n
        _ = Real.exp (-v) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [v]; ring
    have hu_le : ((n - 1 : ℕ) : ℝ) * (1 - r) ≤ v := by
      dsimp only [v]
      have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      nlinarith
    have hpoly_le : (1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r ≤
        v ^ 2 + 2 * v + 2 := by
      have : ((n - 1 : ℕ) : ℝ) ^ 2 * (1 - r) ^ 2 ≤ v ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu_le 2
      nlinarith
    have hdec := hdec_fn (Set.mem_Ici.mpr hv0) (Set.mem_Ici.mpr hv_pos.le) hv_ge
    have htail : r ^ n * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r) ≤ c := by
      have := mul_le_mul hrn_exp hpoly_le (by positivity) (Real.exp_pos _).le
      linarith
    have hr_term : r * (1 - r) ^ 3 ≤ 1 / 1000 := by
      have := pow_le_pow_left₀ h1r.le (by linarith : 1 - r ≤ 5 / 100) 3; nlinarith
    have hmain : (185 / 100 : ℝ) ≤ r * (1 + r) := by nlinarith
    rw [add_mul] at hgeom
    have hX2_3 : (185 / 100 - c - 1 / 1000 : ℝ) ≤ Xp n 2 r * (1 - r) ^ 3 := by linarith
    have hL3_le : (LSaddle n r) ^ 3 * (1 - r) ^ 3 ≤ 1 := by
      rw [← mul_pow]
      have h1 : LSaddle n r * (1 - r) ≤ 1 := by
        unfold LSaddle; rw [div_mul_cancel₀ _ h1r.ne']; linarith [pow_nonneg hrpos.le n]
      exact pow_le_one₀ (by positivity) h1
    have hpos3 : 0 < (1 - r) ^ 3 := pow_pos h1r 3
    by_cases hcn : 0 ≤ 185 / 100 - c - 1 / 1000
    · have hmul : (185 / 100 - c - 1 / 1000 : ℝ) * ((LSaddle n r) ^ 3 * (1 - r) ^ 3) ≤
          (185 / 100 - c - 1 / 1000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hL3_le hcn
      nlinarith only [hX2_3, hmul, hpos3]
    · have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
      nlinarith only [hcn, hX2_nn, pow_pos hL_pos 3]
  by_cases hL31 : LSaddle n r ≤ 31
  · have hv_ge : (28 / 10 : ℝ) ≤ v := by
      have h1 : (7 / 8 : ℝ) ≤ LSaddle n r * (1 - r) := by
        unfold LSaddle; rw [div_mul_cancel₀ _ h1r.ne']; linarith
      have h2 : (7 / 8 : ℝ) ≤ 31 * (1 - r) := by nlinarith only [h1, hL31, h1r]
      have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp only [v]; nlinarith only [h2, hn101, h1r]
    have hexp := exp_neg_28_10_le
    have hX2 := hX2_from_v (28 / 10) (942 / 1000) (by norm_num) hv_ge (by nlinarith only [hexp])
    nlinarith only [hg14, hX2, hL_ge, sq_nonneg (LSaddle n r)]
  · by_cases hL38 : LSaddle n r ≤ 38
    · have hv_ge : (23 / 10 : ℝ) ≤ v := by
        have h1 : (7 / 8 : ℝ) ≤ LSaddle n r * (1 - r) := by
          unfold LSaddle; rw [div_mul_cancel₀ _ h1r.ne']; linarith
        have h2 : (7 / 8 : ℝ) ≤ 38 * (1 - r) := by nlinarith only [h1, hL38, h1r]
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp only [v]; nlinarith only [h2, hn101, h1r]
      have hexp := exp_neg_23_10_le
      have hX2 := hX2_from_v (23 / 10) (121 / 100) (by norm_num) hv_ge (by nlinarith only [hexp])
      nlinarith only [hg14, hX2, hL31, sq_nonneg (LSaddle n r)]
    · have hv_ge : (197 / 100 : ℝ) ≤ v := by
        have hlog_ge : -(1 - r) / r ≤ Real.log r := by
          have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hrpos)
          rw [Real.log_inv] at h1
          have : -(r⁻¹ - 1) = -(1 - r) / r := by field_simp [hrpos.ne']
          linarith
        have hlog8 : Real.log (1 / 8 : ℝ) < -(207 / 100 : ℝ) := by
          rw [one_div, Real.log_inv, neg_lt_neg_iff]
          have h1 : Real.exp (207 / 100 : ℝ) < 8 := by
            have hcub := exp_neg_ge_cubic (x := (207 / 800 : ℝ)) (by norm_num)
            have hpow : (1 / 8 : ℝ) < (Real.exp (-(207 / 800 : ℝ))) ^ 8 := by
              have hnum : (1 / 8 : ℝ) < (1 - (207 / 800 : ℝ) + (207 / 800 : ℝ) ^ 2 / 2 - (207 / 800 : ℝ) ^ 3 / 6) ^ 8 := by
                norm_num
              have hle := pow_le_pow_left₀ (by norm_num) hcub 8
              linarith
            rw [← Real.exp_nat_mul] at hpow
            have heq : (8 : ℕ) * (-(207 / 800 : ℝ)) = -(207 / 100 : ℝ) := by norm_num
            rw [heq, Real.exp_neg] at hpow
            have h8 : (1 / 8 : ℝ) = (8 : ℝ)⁻¹ := by norm_num
            rw [h8] at hpow
            exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).mp hpow
          rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 8)]; exact h1
        have hnr : (n : ℝ) * Real.log r ≤ Real.log (1 / 8 : ℝ) := by
          have := Real.log_le_log (pow_pos hrpos n) hrn18
          rwa [Real.log_pow] at this
        dsimp only [v]
        have hmul_log : -((n : ℝ) * (1 - r) / r) ≤ (n : ℝ) * Real.log r := by
          have h1 := mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg n)
          have h2 : (n : ℝ) * (-(1 - r) / r) = -((n : ℝ) * (1 - r) / r) := by ring
          linarith only [h1, h2]
        have h207 : (207 / 100 : ℝ) * r ≤ (n : ℝ) * (1 - r) := by
          have h1 : (207 / 100 : ℝ) ≤ (n : ℝ) * (1 - r) / r := by linarith only [hmul_log, hnr, hlog8]
          rwa [le_div_iff₀ hrpos] at h1
        nlinarith only [h207, hr0]
      have hexp := exp_neg_197_100_le
      have hX2 := hX2_from_v (197 / 100) (138 / 100) (by norm_num) hv_ge (by nlinarith only [hexp])
      nlinarith only [hg14, hX2, hL38, sq_nonneg (LSaddle n r)]

private lemma sixteen_L_sq_regimeB1 {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hrn18 : (1 / 8 : ℝ) < r ^ n) (hrn12 : r ^ n ≤ 1 / 2) :
    16 * (LSaddle n r) ^ 2 ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hg11 : (11 / 15 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
    have h := gSaddle_ge_pairing hn hr0 hr1 hrn18 hrn12
    have hcoef : (11 / 15 : ℝ) ≤ 5 / 6 - (1 / 2 : ℝ) / (6 * r) := by
      have : (1 / 2 : ℝ) / (6 * r) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith
    have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
    nlinarith only [h, hcoef, hX2_nn]
  set t := -(n : ℝ) * Real.log r
  have hlog_neg : Real.log r < 0 := Real.log_neg hrpos hr1
  have ht_pos : 0 < t := by dsimp only [t]; nlinarith [show (0 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 0 < n)]
  have hrn_eq : r ^ n = Real.exp (-t) := by
    have ht_eq : -t = (n : ℝ) * Real.log r := by dsimp only [t]; ring
    rw [ht_eq, mul_comm, Real.exp_mul, Real.exp_log hrpos, Real.rpow_natCast]
  have ht_le3 : t ≤ 3 := by
    have h1 : Real.exp (-3 : ℝ) < 1 / 8 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 9
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    rw [hrn_eq] at hrn18
    have := Real.exp_lt_exp.mp (lt_trans h1 hrn18); linarith
  have h1mr_le : 1 - r ≤ t / (n : ℝ) := by
    have hr_eq : r = Real.exp (-(t / (n : ℝ))) := by
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      dsimp only [t]
      have : -(-(n : ℝ) * Real.log r / (n : ℝ)) = Real.log r := by field_simp [hn_ne]
      rw [this, Real.exp_log hrpos]
    have := Real.add_one_le_exp (-(t / (n : ℝ))); linarith
  have hgeom := sum_sq_geom r (n - 1)
  rw [show n - 1 + 1 = n by omega] at hgeom
  have hX2_eq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * r ^ k = Xp n 2 r + r := by
    have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold Xp; simp; ring
  rw [hX2_eq, add_mul] at hgeom
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnt : (n : ℝ) * (1 - r) ≤ t := by rwa [le_div_iff₀ hn_pos, mul_comm] at h1mr_le
  have hu_le : ((n - 1 : ℕ) : ℝ) * (1 - r) ≤ t := by
    have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith only [h1, hnt, h1r]
  have hpoly_le : (1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 2 ≤
      t ^ 2 + 2 * t + 2 := by
    have hsq : ((n - 1 : ℕ) : ℝ) ^ 2 * (1 - r) ^ 2 ≤ t ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hu_le 2
    nlinarith only [hsq, hu_le]
  have hineq := exp_geom_sq_ineq ht_pos.le ht_le3
  have hX2_3 : (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 - (288 / 100 : ℝ) * (1 - r) ≤
      Xp n 2 r * (1 - r) ^ 3 := by
    have hrew : r * (1 + r) - r ^ n * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 +
          2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 1 + r) =
        (2 - Real.exp (-t) * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 +
          2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 2)) - (1 - r) * (2 + r - Real.exp (-t)) := by
      rw [hrn_eq]; ring
    have h1 : 2 - Real.exp (-t) * (t ^ 2 + 2 * t + 2) ≤
        2 - Real.exp (-t) * ((1 - r) ^ 2 * ((n - 1 : ℕ) : ℝ) ^ 2 + 2 * (1 - r) * ((n - 1 : ℕ) : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hpoly_le (Real.exp_pos (-t)).le; linarith
    have h2 : (1 - r) * (2 + r - Real.exp (-t)) + r * (1 - r) ^ 3 ≤ (288 / 100 : ℝ) * (1 - r) := by
      have h2r : 2 + r - Real.exp (-t) ≤ 2875 / 1000 := by rw [← hrn_eq]; linarith
      have hr3 : r * (1 - r) ^ 2 ≤ 5 / 1000 := by nlinarith only [hr0, hr1]
      nlinarith only [h1r, h2r, hr3]
    linarith only [hgeom, hrew, h1, h2, hineq]
  have h1met_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-t) := by rw [← hrn_eq]; linarith
  have hX2_L2 : 22 * (LSaddle n r) ^ 2 ≤ Xp n 2 r := by
    have hL2_eq : (LSaddle n r) ^ 2 * (1 - r) ^ 3 = (1 - r) * (1 - Real.exp (-t)) ^ 2 := by
      unfold LSaddle; rw [hrn_eq]; field_simp [h1r.ne']
    have hpos3 : 0 < (1 - r) ^ 3 := pow_pos h1r 3
    suffices hmul : 22 * ((LSaddle n r) ^ 2 * (1 - r) ^ 3) ≤ Xp n 2 r * (1 - r) ^ 3 by
      nlinarith only [hmul, hpos3]
    rw [hL2_eq]
    have hn101 : (101 : ℝ) * (1 - r) ≤ t := by
      have hn' : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith only [hn', hnt, h1r]
    have hsq : (1 / 4 : ℝ) ≤ (1 - Real.exp (-t)) ^ 2 := by nlinarith only [h1met_ge]
    have hmul_sq : (101 / 3 : ℝ) * (1 - r) * (1 - Real.exp (-t)) ^ 2 ≤
        (1 / 3 : ℝ) * t * (1 - Real.exp (-t)) ^ 2 := by
      have hnn := sq_nonneg (1 - Real.exp (-t))
      nlinarith only [hn101, hnn]
    nlinarith only [hX2_3, hmul_sq, hsq, h1r]
  nlinarith only [hg11, hX2_L2, sq_nonneg (LSaddle n r)]

/-- Uniform lower bound `16 * L^2 ≤ g`, equivalently `(22/10) / √g ≤ θ_0 = (11/20) / L`! -/
private lemma sixteen_L_sq_le_gSaddle {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    16 * (LSaddle n r) ^ 2 ≤ gSaddle n r := by
  have hrpos : 0 < r := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hL_ge : (206 / 10 : ℝ) ≤ LSaddle n r := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  by_cases hrn18 : r ^ n ≤ 1 / 8
  · exact sixteen_L_sq_regimeA hn hr0 hr1 hrn18
  · push Not at hrn18
    by_cases hrn12 : r ^ n ≤ 1 / 2
    · exact sixteen_L_sq_regimeB1 hn hr0 hr1 hrn18 hrn12
    · push Not at hrn12
      by_cases hrn34 : r ^ n ≤ 3 / 4
      · -- Regime B2a: `1/2 < r^n ≤ 3/4` -> `g ≥ (40/57) * X2` and `L ≥ 72.76` -> `L^3 ≤ 3 ∑ (k+1)^2 r^k`!
        have hg40 : (40 / 57 : ℝ) * Xp n 2 r ≤ gSaddle n r := by
          have h := gSaddle_ge_pairing hn hr0 hr1 (by linarith) hrn34
          have hcoef : (40 / 57 : ℝ) ≤ 5 / 6 - (3 / 4 : ℝ) / (6 * r) := by
            have : (3 / 4 : ℝ) / (6 * r) ≤ 5 / 38 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            linarith
          have hX2_nn : 0 ≤ Xp n 2 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
          nlinarith
        have hL_ge72 : (727 / 10 : ℝ) ≤ LSaddle n r := by
          have hexp : Real.exp (-(694 / 1000 : ℝ)) < 1 / 2 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
            have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 694 / 1000) 6
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
            norm_num at hs ⊢; linarith
          have hL := L_ge_of_r_pow_gt (by omega) hrpos hr1 (by norm_num : (0 : ℝ) < 694 / 1000) (lt_trans hexp hrn12)
          have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hfrac : (72 / 100 : ℝ) ≤ (1 - Real.exp (-(694 / 1000 : ℝ))) / (694 / 1000) := by
            rw [le_div_iff₀ (by norm_num)]; linarith
          nlinarith
        have hcube := L_cube_le_three_sum_sq_shift n hrpos.le hr1.le
        rw [← LSaddle_eq_sum hr1.ne] at hcube
        have hshift_le : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k ≤
            (41 / 40 : ℝ) * Xp n 2 r + 41 * LSaddle n r + 2 := by
          have hterm : ∀ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ 2 * r ^ k ≤
              (41 / 40 : ℝ) * ((k : ℝ) ^ 2 * r ^ k) + 41 * r ^ k := by
            intro k _
            push_cast
            have h1 : ((k : ℝ) + 1) ^ 2 ≤ (41 / 40 : ℝ) * (k : ℝ) ^ 2 + 41 := by
              nlinarith [sq_nonneg ((k : ℝ) - 40)]
            have hm := mul_le_mul_of_nonneg_right h1 (pow_nonneg hrpos.le k)
            linarith
          have hsum := Finset.sum_le_sum hterm
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← LSaddle_eq_sum hr1.ne] at hsum
          have hX2_eq : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * r ^ k = Xp n 2 r + r := by
            have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
            unfold Xp; simp; ring
          rw [hX2_eq] at hsum; linarith
        nlinarith [pow_pos hL_pos 2]
      · -- Regime B2b: `3/4 < r^n`, so `X2 ≥ (3/4) * ∑_{k=2}^{n-1} k^2` and `L ≤ n`!
        push Not at hrn34
        have hg23 := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
        have hL_le_n : LSaddle n r ≤ (n : ℝ) := by
          rw [LSaddle_eq_sum hr1.ne]
          calc ∑ k ∈ Finset.range n, r ^ k ≤ ∑ _k ∈ Finset.range n, (1 : ℝ) :=
                Finset.sum_le_sum fun k _ => pow_le_one₀ hrpos.le hr1.le
            _ = (n : ℝ) := by simp
        have hX2_ge : (3 / 4 : ℝ) * (∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2) ≤ Xp n 2 r := by
          rw [Finset.mul_sum]; unfold Xp
          apply Finset.sum_le_sum; intro k hk
          simp only [Finset.mem_Icc] at hk
          have hrk : r ^ n ≤ r ^ k := pow_le_pow_of_le_one hrpos.le hr1.le (by omega)
          have : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
          nlinarith
        have hsum_sq : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
            ((n - 1 : ℕ) : ℝ) * (n : ℝ) * (2 * (n : ℝ) - 1) := by
          clear hn hL_le_n hX2_ge hg23 hrn34 hrn12 hrn18 hL_pos hL_ge h1r hrpos hr0 hr1
          induction n with
          | zero => simp
          | succ m ih =>
            cases m with
            | zero => simp
            | succ p =>
              rw [Finset.sum_range_succ, mul_add, ih]
              simp only [Nat.add_sub_cancel]
              push_cast; ring
        have hIcc_sq : ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 =
            (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) - 1 := by
          have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          norm_num
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hnm1] at hsum_sq
        have hsq_lb : (328 / 1000 : ℝ) * (n : ℝ) ^ 3 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 := by
          rw [hIcc_sq]; nlinarith [sq_nonneg ((n : ℝ) - 101)]
        have hL2_le : (LSaddle n r) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_n 2
        nlinarith [sq_nonneg (n : ℝ)]

/-- Uniform moment ratios across ALL `n ≥ 101` and `95183/100000 ≤ r < 1`:
    `X4 / g^2 ≤ 371/1000`, `X3^2 / g^3 ≤ 397/1000`, and `S4w * θ_0^2 / g ≤ 52/10`. -/
private lemma moments_over_g_bound {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let g := gSaddle n r
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let S4w := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 4 * r ^ k * wFn (r ^ k)
    Xp n 4 r / g ^ 2 ≤ 371 / 1000 ∧
    (Xp n 3 r) ^ 2 / g ^ 3 ≤ 397 / 1000 ∧
    S4w * θ0 ^ 2 / g ≤ 52 / 10 := by
  intro g θ0 S4w
  have hrpos : 0 < r := by linarith
  have hL_ge : (206 / 10 : ℝ) ≤ LSaddle n r := LSaddle_ge_of_r_ge hn hr0 hr1
  have hL_pos : 0 < LSaddle n r := by linarith
  have hX0_eq : LSaddle n r = 1 + r + Xp n 0 r := by
    rw [LSaddle_eq_sum hr1.ne]
    have hset : Finset.range n = insert 0 (insert 1 (Finset.Icc 2 (n - 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    unfold Xp; simp [add_assoc]
  have hX0_ge_base : (186 / 10 : ℝ) ≤ Xp n 0 r := by linarith
  have hX0_pos : 0 < Xp n 0 r := by linarith
  have hX2_pos : 0 < Xp n 2 r := by
    unfold Xp
    have hmem : (2 : ℕ) ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr (by omega)
    have hle : (2 : ℝ) ^ 2 * r ^ 2 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := by
      simpa using Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ 2 * r ^ k) (fun _ _ => by positivity) hmem
    have : (0 : ℝ) < (2 : ℝ) ^ 2 * r ^ 2 := by positivity
    linarith
  have hg_pos : 0 < g := by linarith [gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le]
  have hX4 := X0_mul_X4_le_six_X2_sq n hrpos.le
  have hX3 := X0_mul_X3_sq_le_six_X2_cube n hrpos.le
  have hS4w_le : S4w ≤ (6 / 5 : ℝ) * Xp n 4 r := by
    dsimp only [S4w]; unfold Xp; rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hw := wFn_le (r ^ k)
    have : 0 ≤ (k : ℝ) ^ 4 * r ^ k := by positivity
    nlinarith
  have hX2_ub : Xp n 2 r ≤ 2 * (LSaddle n r) ^ 3 := Xp_two_le_two_LSaddle_cube (n := n) hrpos.le hr1
  have hfrom_cg : ∀ c_g x0_lb : ℝ, 0 < c_g → 0 < x0_lb → c_g * Xp n 2 r ≤ g → x0_lb ≤ Xp n 0 r →
      6 ≤ (371 / 1000 : ℝ) * c_g ^ 2 * x0_lb →
      6 ≤ (397 / 1000 : ℝ) * c_g ^ 3 * x0_lb →
      Xp n 4 r / g ^ 2 ≤ 371 / 1000 ∧ (Xp n 3 r) ^ 2 / g ^ 3 ≤ 397 / 1000 := by
    intro c_g x0_lb hcg hx0 hgc hx0_ge h1 h2
    have hg2 : c_g ^ 2 * (Xp n 2 r) ^ 2 ≤ g ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hgc 2; rwa [mul_pow] at this
    have hg3 : c_g ^ 3 * (Xp n 2 r) ^ 3 ≤ g ^ 3 := by
      have := pow_le_pow_left₀ (by positivity) hgc 3; rwa [mul_pow] at this
    constructor
    · rw [div_le_iff₀ (pow_pos hg_pos 2)]
      have hX4_le : Xp n 4 r * x0_lb ≤ 6 * (Xp n 2 r) ^ 2 := by
        have hX4_nn : 0 ≤ Xp n 4 r := by unfold Xp; exact Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
      nlinarith [pow_pos hX2_pos 2]
    · rw [div_le_iff₀ (pow_pos hg_pos 3)]
      have hX3_le : (Xp n 3 r) ^ 2 * x0_lb ≤ 6 * (Xp n 2 r) ^ 3 := by nlinarith [sq_nonneg (Xp n 3 r)]
      nlinarith [pow_pos hX2_pos 3]
  by_cases hrn18 : r ^ n ≤ 1 / 8
  · have hg14 := gSaddle_ge_14_15_X2 hn (by linarith : (95 / 100 : ℝ) ≤ r) hr1 hrn18
    have h12 := hfrom_cg (14 / 15) (186 / 10) (by norm_num) (by norm_num) hg14 hX0_ge_base
      (by norm_num) (by norm_num)
    refine ⟨h12.1, h12.2, ?_⟩
    rw [div_le_iff₀ hg_pos]
    -- `S4w * θ0^2 ≤ (6/5) * (6 * X2^2 / X0) * (11/20)^2 / L^2`
    -- Since `X2 ≤ (15/14) * g` and `X2 ≤ 2 * L^3` and `L / X0 ≤ 206 / 186`:
    have hL_X0 : LSaddle n r ≤ (206 / 186 : ℝ) * Xp n 0 r := by linarith
    have hX4_ub : Xp n 4 r ≤ 6 * (Xp n 2 r) ^ 2 / Xp n 0 r := by
      rw [le_div_iff₀ hX0_pos]; linarith
    have hX2_L2 : (Xp n 2 r) ^ 2 ≤ (15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3) := by
      have h1 : Xp n 2 r ≤ (15 / 14 : ℝ) * g := by linarith
      rw [sq]; exact mul_le_mul h1 hX2_ub hX2_pos.le (by positivity)
    have hstep : Xp n 4 r * θ0 ^ 2 ≤ 6 * ((15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3)) / Xp n 0 r * θ0 ^ 2 := by
      have h1 : Xp n 4 r ≤ 6 * ((15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3)) / Xp n 0 r :=
        le_trans hX4_ub (div_le_div_of_nonneg_right (by linarith) hX0_pos.le)
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg θ0)
    have hsimp : 6 * ((15 / 14 : ℝ) * g * (2 * (LSaddle n r) ^ 3)) / Xp n 0 r * θ0 ^ 2 =
        (90 / 7 : ℝ) * (11 / 20 : ℝ) ^ 2 * g * (LSaddle n r / Xp n 0 r) := by
      dsimp only [θ0]; field_simp [hL_pos.ne', hX0_pos.ne']; ring
    rw [hsimp] at hstep
    have hrat : LSaddle n r / Xp n 0 r ≤ 206 / 186 := (div_le_iff₀ hX0_pos).mpr hL_X0
    have hS4_th : S4w * θ0 ^ 2 ≤ (6 / 5 : ℝ) * (Xp n 4 r * θ0 ^ 2) := by
      have := mul_le_mul_of_nonneg_right hS4w_le (sq_nonneg θ0); linarith
    have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ (90 / 7 : ℝ) * (11 / 20 : ℝ) ^ 2 * g)
    nlinarith
  · push Not at hrn18
    -- For `r^n > 1/8`: `L ≥ (5/12) * n`, so `S4w * θ0^2 / g ≤ n^2 * (11/20)^2 / ((5/12)*n)^2 = 1.7424 ≤ 52/10`!
    have hL_ge_512 : (5 / 12 : ℝ) * (n : ℝ) ≤ LSaddle n r := by
      have hexp : Real.exp (-(21 / 10 : ℝ)) < 1 / 8 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 21 / 10) 9
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs ⊢; linarith
      have hL := L_ge_of_r_pow_gt (by omega) hrpos hr1 (by norm_num : (0 : ℝ) < 21 / 10) (lt_trans hexp hrn18)
      have hfrac : (5 / 12 : ℝ) ≤ (1 - Real.exp (-(21 / 10 : ℝ))) / (21 / 10) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n)
      linarith
    have hS4w_th_bound : S4w * θ0 ^ 2 / g ≤ 52 / 10 := by
      have hS4w_n2g : S4w ≤ (n : ℝ) ^ 2 * g := by
        dsimp only [S4w, g, gSaddle]; rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro k hk
        simp only [Finset.mem_Icc] at hk
        have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
        have hsq : (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2
        have hw_nn : 0 ≤ (k : ℝ) ^ 2 * r ^ k * wFn (r ^ k) := by unfold wFn; positivity
        have hm := mul_le_mul_of_nonneg_right hsq hw_nn
        linarith
      rw [div_le_iff₀ hg_pos]
      have h1 : S4w * θ0 ^ 2 ≤ ((n : ℝ) ^ 2 * θ0 ^ 2) * g := by
        have := mul_le_mul_of_nonneg_right hS4w_n2g (sq_nonneg θ0); linarith
      have h2 : (n : ℝ) ^ 2 * θ0 ^ 2 ≤ 52 / 10 := by
        dsimp only [θ0]
        have hL2 : ((5 / 12 : ℝ) * (n : ℝ)) ^ 2 ≤ (LSaddle n r) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hL_ge_512 2
        rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hL_pos 2)]
        nlinarith [sq_nonneg (n : ℝ)]
      nlinarith
    have hX0_ge40 : (40 : ℝ) ≤ Xp n 0 r := by
      have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    by_cases hrn12 : r ^ n ≤ 1 / 2
    · have hg11 : (11 / 15 : ℝ) * Xp n 2 r ≤ g := by
        have h := gSaddle_ge_pairing hn hr0 hr1 hrn18 hrn12
        have hcoef : (11 / 15 : ℝ) ≤ 5 / 6 - (1 / 2 : ℝ) / (6 * r) := by
          have : (1 / 2 : ℝ) / (6 * r) ≤ 1 / 10 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        nlinarith
      have h12 := hfrom_cg (11 / 15) 40 (by norm_num) (by norm_num) hg11 hX0_ge40
        (by norm_num) (by norm_num)
      exact ⟨h12.1, h12.2, hS4w_th_bound⟩
    · push Not at hrn12
      have hX0_ge70 : (70 : ℝ) ≤ Xp n 0 r := by
        have hexp : Real.exp (-(7 / 10 : ℝ)) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
          have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 5
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
          norm_num at hs ⊢; linarith
        have hL := L_ge_of_r_pow_gt (by omega) hrpos hr1 (by norm_num : (0 : ℝ) < 7 / 10) (lt_trans hexp hrn12)
        have hn101 : (101 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hfrac : (5 / 7 : ℝ) ≤ (1 - Real.exp (-(7 / 10 : ℝ))) / (7 / 10) := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        have : (5 / 7 : ℝ) * (n : ℝ) ≤ LSaddle n r := by
          have := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg n); linarith
        linarith
      have hg23 : (2 / 3 : ℝ) * Xp n 2 r ≤ g := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
      have h12 := hfrom_cg (2 / 3) 70 (by norm_num) (by norm_num) hg23 hX0_ge70
        (by norm_num) (by norm_num)
      exact ⟨h12.1, h12.2, hS4w_th_bound⟩

/-- Polar factorization and uniform modulus bounds on `|θ| ≤ θ_0 = (11/20)/L`. -/
private lemma polyP0_polar_and_M_bounds {n : ℕ} {r θ : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1)
    (hθ : |θ| ≤ (11 / 20 : ℝ) / LSaddle n r) :
    let M := ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
    let Ψ := ∑ k ∈ Finset.Icc 2 (n - 1), psiFn (r ^ k) ((k : ℝ) * θ)
    Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
      Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I)) =
      (((Polynomial.aeval r (polyP0 n)) * M : ℝ) : ℂ) * Complex.exp ((Ψ : ℂ) * Complex.I) ∧
    0 ≤ M ∧
    Real.exp (-(gSaddle n r / 2) * θ ^ 2) * Real.exp (-((2 / 25 : ℝ) * Xp n 4 r * θ ^ 4)) ≤ M ∧
    M ≤ Real.exp (-(gSaddle n r / 2) * θ ^ 2 + (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4) ∧
    M ≤ Real.exp (-(1 / 4 : ℝ) * gSaddle n r * θ ^ 2) ∧
    |Ψ| ≤ (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := by
  intro M Ψ
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  set θ0 := (11 / 20 : ℝ) / LSaddle n r
  have hθ_sq : θ ^ 2 ≤ θ0 ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg θ) hθ 2; rwa [sq_abs] at this
  have hregion : ∀ k ∈ Finset.Icc 2 (n - 1), r ^ k * ((k : ℝ) * θ) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    intro k hk; simp only [Finset.mem_Icc] at hk
    have h1 := r_pow_mul_k_sq_le_LSaddle_sq hrpos.le hr1 (by omega : k < n)
    calc r ^ k * ((k : ℝ) * θ) ^ 2
        = (r ^ k * (k : ℝ) ^ 2) * θ ^ 2 := by ring
      _ ≤ (LSaddle n r) ^ 2 * θ0 ^ 2 := mul_le_mul h1 hθ_sq (sq_nonneg θ) (sq_nonneg _)
      _ = (11 / 20 : ℝ) ^ 2 := by dsimp only [θ0]; field_simp [hL_pos.ne']
  have hpolar : Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
        Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I)) =
      (((Polynomial.aeval r (polyP0 n)) * M : ℝ) : ℂ) * Complex.exp ((Ψ : ℂ) * Complex.I) := by
    unfold polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    have hterm : ∀ k ∈ Finset.Icc 2 (n - 1),
        (1 : ℂ) + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k) =
        (((1 + r ^ k + (r ^ k) ^ 2) * Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ)) : ℝ) : ℂ) *
          Complex.exp (((psiFn (r ^ k) ((k : ℝ) * θ) + hFn (r ^ k) * ((k : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
      intro k hk
      have hq1 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k =
          ((r ^ k : ℝ) : ℂ) * Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; congr 2; ring
      have hq2 : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k) =
          ((r ^ k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]; push_cast
        rw [← pow_mul, mul_comm 2 k]; congr 2; ring
      rw [hq1, hq2]
      exact complex_one_add_add_sq_polar (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Complex.exp_sum]
    have hcast_prod : ∏ k ∈ Finset.Icc 2 (n - 1),
          (((1 + r ^ k + (r ^ k) ^ 2) * Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ)) : ℝ) : ℂ) =
        (((∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k))) * M : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, Finset.prod_mul_distrib]
      congr 1; congr 1
      apply Finset.prod_congr rfl; intro k _; rw [← pow_mul, mul_comm]
    rw [hcast_prod, mul_assoc, ← Complex.exp_add]
    congr 1; congr 1
    dsimp only [Ψ]; unfold fSaddle
    push_cast
    simp only [Finset.sum_mul]
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hM_exp : M = Real.exp (∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
    dsimp only [M]; rw [Real.exp_sum]
    apply Finset.prod_congr rfl; intro k hk
    have hM_pos : 0 < M2Fn (r ^ k) ((k : ℝ) * θ) := by
      linarith [M2Fn_ge_63_100 (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hM_pos]; congr 1; ring
  have hneg_sum : ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) =
      -(∑ k ∈ Finset.Icc 2 (n - 1), (1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _; ring
  have hM_lb : Real.exp (-(gSaddle n r / 2) * θ ^ 2) * Real.exp (-((2 / 25 : ℝ) * Xp n 4 r * θ ^ 4)) ≤ M := by
    rw [hM_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) ≤
        (gSaddle n r / 2) * θ ^ 2 + (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4 := by
      calc ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ)))
          ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              ((1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) * θ ^ 2 +
                (2 / 25 : ℝ) * ((k : ℝ) ^ 4 * r ^ k) * θ ^ 4) := by
            apply Finset.sum_le_sum; intro k hk
            have h := neg_half_log_M2_le (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
            linarith
        _ = (gSaddle n r / 2) * θ ^ 2 + (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4 := by
            rw [Finset.sum_add_distrib]; unfold gSaddle Xp
            simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            congr 1
            apply Finset.sum_congr rfl; intro k _; ring
    linarith
  have hM_ub1 : M ≤ Real.exp (-(gSaddle n r / 2) * θ ^ 2 + (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4) := by
    rw [hM_exp]
    apply Real.exp_le_exp.mpr
    have hsum : (gSaddle n r / 2) * θ ^ 2 - (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
      calc (gSaddle n r / 2) * θ ^ 2 - (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4
          = ∑ k ∈ Finset.Icc 2 (n - 1),
              ((1 / 2 : ℝ) * ((k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) * θ ^ 2 -
                (7 / 100 : ℝ) * ((k : ℝ) ^ 4 * r ^ k) * θ ^ 4) := by
            rw [Finset.sum_sub_distrib]; unfold gSaddle Xp
            simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            congr 1
            apply Finset.sum_congr rfl; intro k _; ring
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
            apply Finset.sum_le_sum; intro k hk
            have h := neg_half_log_M2_ge_tight (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
            linarith
    linarith
  have hM_ub2 : M ≤ Real.exp (-(1 / 4 : ℝ) * gSaddle n r * θ ^ 2) := by
    rw [hM_exp]
    apply Real.exp_le_exp.mpr
    have hmom := (moments_over_g_bound hn hr0 hr1).2.2
    have hg_pos : 0 < gSaddle n r := by
      have := gSaddle_ge_two_thirds_X2 n hrpos.le hr1.le
      have hmem : (2 : ℕ) ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr (by omega)
      have hX2 : 0 < Xp n 2 r := by
        unfold Xp
        have hle : (2 : ℝ) ^ 2 * r ^ 2 ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 2 * r ^ k := by
          simpa using Finset.single_le_sum (f := fun k : ℕ => (k : ℝ) ^ 2 * r ^ k) (fun _ _ => by positivity) hmem
        have : (0 : ℝ) < (2 : ℝ) ^ 2 * r ^ 2 := by positivity
        linarith
      linarith
    set S4w := ∑ k ∈ Finset.Icc 2 (n - 1), (k : ℝ) ^ 4 * r ^ k * wFn (r ^ k)
    have hS4_le : S4w * θ ^ 2 ≤ (52 / 10 : ℝ) * gSaddle n r := by
      have hS4_nn : 0 ≤ S4w := Finset.sum_nonneg fun k _ => by unfold wFn; positivity
      have h1 : S4w * θ ^ 2 ≤ S4w * θ0 ^ 2 := mul_le_mul_of_nonneg_left hθ_sq hS4_nn
      have h2 : S4w * θ0 ^ 2 ≤ (52 / 10 : ℝ) * gSaddle n r := by
        have := (div_le_iff₀ hg_pos).mp hmom; exact this
      linarith
    have hsum : (1 / 4 : ℝ) * gSaddle n r * θ ^ 2 ≤
        ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
      have h1 : ∑ k ∈ Finset.Icc 2 (n - 1), (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) *
            ((2 / 5 : ℝ) * ((k : ℝ) * θ) ^ 2 - (1 / 48 : ℝ) * ((k : ℝ) * θ) ^ 4) ≤
          ∑ k ∈ Finset.Icc 2 (n - 1), (-(1 / 2 : ℝ) * Real.log (M2Fn (r ^ k) ((k : ℝ) * θ))) := by
        apply Finset.sum_le_sum; intro k hk
        have ha := neg_half_log_M2_ge_43_50_s (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
        have hb := one_sub_cos_ge_two_fifths_sq_sub ((k : ℝ) * θ)
        have hw : 0 ≤ (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) := by unfold wFn; positivity
        have := mul_le_mul_of_nonneg_left hb hw
        linarith
      have h2 : ∑ k ∈ Finset.Icc 2 (n - 1), (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) *
            ((2 / 5 : ℝ) * ((k : ℝ) * θ) ^ 2 - (1 / 48 : ℝ) * ((k : ℝ) * θ) ^ 4) =
          (43 / 50 : ℝ) * ((2 / 5 : ℝ) * gSaddle n r - (1 / 48 : ℝ) * (S4w * θ ^ 2)) * θ ^ 2 := by
        have hrew : ∀ k ∈ Finset.Icc 2 (n - 1),
            (43 / 50 : ℝ) * r ^ k * wFn (r ^ k) *
              ((2 / 5 : ℝ) * ((k : ℝ) * θ) ^ 2 - (1 / 48 : ℝ) * ((k : ℝ) * θ) ^ 4) =
            (43 / 50 : ℝ) * (2 / 5 : ℝ) * ((k : ℝ) ^ 2 * r ^ k * wFn (r ^ k)) * θ ^ 2 -
            (43 / 50 : ℝ) * (1 / 48 : ℝ) * ((k : ℝ) ^ 4 * r ^ k * wFn (r ^ k)) * θ ^ 4 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib]
        unfold gSaddle; dsimp only [S4w]
        rw [mul_sub, sub_mul]
        simp only [Finset.mul_sum, Finset.sum_mul]
        congr 1 <;> (apply Finset.sum_congr rfl; intro k _; ring)
      rw [h2] at h1
      have h3 : (1 / 4 : ℝ) * gSaddle n r ≤ (43 / 50 : ℝ) * ((2 / 5 : ℝ) * gSaddle n r - (1 / 48 : ℝ) * (S4w * θ ^ 2)) := by
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg θ)
      linarith
    linarith
  have hPsi : |Ψ| ≤ (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := by
    calc |Ψ| ≤ ∑ k ∈ Finset.Icc 2 (n - 1), |psiFn (r ^ k) ((k : ℝ) * θ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1), (23 / 100 : ℝ) * r ^ k * |(k : ℝ) * θ| ^ 3 :=
          Finset.sum_le_sum fun k hk => abs_psiFn_le (pow_nonneg hrpos.le k) (pow_le_one₀ hrpos.le hr1.le) (hregion k hk)
      _ = (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := by
          unfold Xp; rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]; ring
  exact ⟨hpolar, Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _, hM_lb, hM_ub1, hM_ub2, hPsi⟩

/-- Shared outer tail bound on `[(22/10)/√g, θ_0]`: `∫ M(θ) dθ ≤ (69/1000) * √(2π / g)`. -/
private lemma peak_outer_tail_le {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    let g := gSaddle n r
    let c1 := (22 / 10 : ℝ) / Real.sqrt g
    ∫ θ in c1..θ0, (∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))) ≤
      (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
  intro θ0 g c1
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  have hg16 : 16 * (LSaddle n r) ^ 2 ≤ g := sixteen_L_sq_le_gSaddle hn hr0 hr1
  have hg_pos : 0 < g := by nlinarith [sq_pos_of_pos hL_pos]
  have hsqg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  have hc1_le : c1 ≤ θ0 := by
    dsimp only [c1, θ0]
    rw [div_le_div_iff₀ hsqg_pos hL_pos]
    have h1 : 4 * LSaddle n r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * LSaddle n r)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hX4_g2 : Xp n 4 r / g ^ 2 ≤ 371 / 1000 := (moments_over_g_bound hn hr0 hr1).1
  have hB : (7 / 100 : ℝ) * Xp n 4 r ≤ (26 / 1000 : ℝ) * g ^ 2 := by
    have := (div_le_iff₀ (pow_pos hg_pos 2)).mp hX4_g2; nlinarith [sq_nonneg g]
  set Mfn : ℝ → ℝ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
  have hM_cont : Continuous Mfn := by
    dsimp only [Mfn]
    apply continuous_finsetProd; intro k _
    apply Real.continuous_sqrt.comp
    unfold M2Fn
    have hcos : Continuous (fun θ : ℝ => 1 - Real.cos ((k : ℝ) * θ)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (continuous_const.sub (continuous_const.mul hcos)).add
      ((continuous_const.mul (hcos.pow 2)).div_const _)
  have hinv_sqg : 1 / Real.sqrt g ≤ (2 / 5 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hrw : Real.sqrt (2 * Real.pi / g) = Real.sqrt (2 * Real.pi) / Real.sqrt g :=
      Real.sqrt_div h2pi_pos.le g
    rw [hrw, show (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi) / Real.sqrt g) =
        ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) / Real.sqrt g by ring]
    apply div_le_div_of_nonneg_right _ hsqg_pos.le
    have hpi := Real.pi_gt_d4
    have hsq : (1 : ℝ) ≤ ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2pi_pos.le]; linarith
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  -- 4-bin partition `p0 ≤ p1 ≤ p2 ≤ p3 ≤ p4 ≤ θ0` with `p_i = min θ0 (t_i / √g)`
  set p0 := c1
  set p1 := min θ0 ((24 / 10 : ℝ) / Real.sqrt g)
  set p2 := min θ0 ((26 / 10 : ℝ) / Real.sqrt g)
  set p3 := min θ0 ((28 / 10 : ℝ) / Real.sqrt g)
  set p4 := min θ0 ((30 / 10 : ℝ) / Real.sqrt g)
  have hp01 : p0 ≤ p1 := le_min hc1_le (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp12 : p1 ≤ p2 := min_le_min_left θ0 (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp23 : p2 ≤ p3 := min_le_min_left θ0 (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp34 : p3 ≤ p4 := min_le_min_left θ0 (div_le_div_of_nonneg_right (by norm_num) hsqg_pos.le)
  have hp4t : p4 ≤ θ0 := min_le_left _ _
  have hphi_mono : MonotoneOn (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4) (Set.Icc 0 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
    · exact ((continuous_const.mul (continuous_pow 2)).sub (continuous_const.mul (continuous_pow 4))).continuousOn
    · intro x _
      exact (((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_pow 4 x).const_mul (26 / 1000 : ℝ))).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hd : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4)
          (x * (1 - (104 / 1000 : ℝ) * x ^ 2)) x := by
        have h1 := ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).sub
          ((hasDerivAt_pow 4 x).const_mul (26 / 1000 : ℝ))
        exact h1.congr_deriv (by norm_num; ring)
      rw [hd.deriv]
      have hx2 : x ^ 2 ≤ 9 := by nlinarith [hx'.1, hx'.2]
      exact mul_nonneg hx'.1 (by linarith)
  -- Helper for each width-0.2 bin `[min θ0 (a/√g), min θ0 (b/√g)]`
  have hbin : ∀ a b e_ub : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 → b - a = 2 / 10 →
      Real.exp (-((1 / 2 : ℝ) * a ^ 2 - (26 / 1000 : ℝ) * a ^ 4)) ≤ e_ub →
      0 ≤ e_ub →
      ∫ θ in (min θ0 (a / Real.sqrt g))..(min θ0 (b / Real.sqrt g)), Mfn θ ≤
        ((2 / 10 : ℝ) / Real.sqrt g) * e_ub := by
    intro a b e_ub ha0 hab hb3 hba hexp he0
    set lo := min θ0 (a / Real.sqrt g)
    set hi := min θ0 (b / Real.sqrt g)
    have hlo_le : lo ≤ hi := min_le_min_left θ0 (div_le_div_of_nonneg_right hab hsqg_pos.le)
    by_cases htriv : lo = hi
    · rw [htriv, intervalIntegral.integral_same]; positivity
    · have hlo_lt : lo < hi := lt_of_le_of_ne hlo_le htriv
      have hlo_eq : lo = a / Real.sqrt g := by
        by_contra hne
        have h1 : θ0 ≤ a / Real.sqrt g := by
          rcases min_cases θ0 (a / Real.sqrt g) with ⟨h, _⟩ | ⟨h, _⟩
          · exact le_of_not_gt fun hlt => by dsimp only [lo] at hne; exact hne (min_eq_right hlt.le)
          · exact absurd h hne
        have : lo = θ0 := min_eq_left h1
        have : hi ≤ θ0 := min_le_left _ _
        linarith
      have hlen : hi - lo ≤ (2 / 10 : ℝ) / Real.sqrt g := by
        have hhi_le : hi ≤ b / Real.sqrt g := min_le_right _ _
        rw [hlo_eq]
        have : b / Real.sqrt g - a / Real.sqrt g = (b - a) / Real.sqrt g := by ring
        rw [hba] at this; linarith
      have hpt : ∀ θ ∈ Set.Icc lo hi, Mfn θ ≤ e_ub := by
        intro θ hθ
        have hθ0_le : |θ| ≤ θ0 := by
          have hlo0 : 0 ≤ lo := by rw [hlo_eq]; positivity
          rw [abs_of_nonneg (by linarith [hθ.1])]
          exact le_trans hθ.2 (min_le_left _ _)
        have hM1 := (polyP0_polar_and_M_bounds hn hr0 hr1 hθ0_le).2.2.2.1
        set t := Real.sqrt g * θ
        have ht_ge : a ≤ t := by
          dsimp only [t]; rw [hlo_eq] at hθ
          have := mul_le_mul_of_nonneg_left hθ.1 hsqg_pos.le
          rwa [mul_div_cancel₀ _ hsqg_pos.ne'] at this
        have ht_le : t ≤ 3 := by
          dsimp only [t]
          have hhi_le : hi ≤ b / Real.sqrt g := min_le_right _ _
          have := mul_le_mul_of_nonneg_left (le_trans hθ.2 hhi_le) hsqg_pos.le
          rw [mul_div_cancel₀ _ hsqg_pos.ne'] at this; linarith
        have ht2 : t ^ 2 = g * θ ^ 2 := by dsimp only [t]; rw [mul_pow, Real.sq_sqrt hg_pos.le]
        have ht4 : t ^ 4 = g ^ 2 * θ ^ 4 := by
          have := congrArg (· ^ 2) ht2; ring_nf at this ⊢; linarith
        have hexp1 : -(g / 2) * θ ^ 2 + (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤
            -((1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4) := by
          have h1 : (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤ (26 / 1000 : ℝ) * (g ^ 2 * θ ^ 4) := by
            have hm := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ θ ^ 4)
            linarith
          rw [ht2, ht4]; linarith
        have hphi_le : (1 / 2 : ℝ) * a ^ 2 - (26 / 1000 : ℝ) * a ^ 4 ≤
            (1 / 2 : ℝ) * t ^ 2 - (26 / 1000 : ℝ) * t ^ 4 :=
          hphi_mono ⟨ha0, by linarith⟩ ⟨by linarith, ht_le⟩ ht_ge
        exact le_trans hM1 (le_trans (Real.exp_le_exp.mpr (by linarith)) hexp)
      have hint := intervalIntegral.integral_mono_on hlo_le
        (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) lo hi)
        intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint
      exact le_trans hint (mul_le_mul_of_nonneg_right hlen he0)
  have hI01 : ∫ θ in p0..p1, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (164 / 1000) := by
    have hp0_eq : p0 = min θ0 ((22 / 10 : ℝ) / Real.sqrt g) := (min_eq_right hc1_le).symm
    rw [hp0_eq]
    apply hbin (22 / 10) (24 / 10) (164 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (22 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 4) ≤ -(181 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 181 / 100) 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI12 : ∫ θ in p1..p2, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (134 / 1000) := by
    apply hbin (24 / 10) (26 / 10) (134 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (24 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (24 / 10 : ℝ) ^ 4) ≤ -(201 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 201 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI23 : ∫ θ in p2..p3, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (112 / 1000) := by
    apply hbin (26 / 10) (28 / 10) (112 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (26 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (26 / 10 : ℝ) ^ 4) ≤ -(219 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 219 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI34 : ∫ θ in p3..p4, Mfn θ ≤ ((2 / 10 : ℝ) / Real.sqrt g) * (99 / 1000) := by
    apply hbin (28 / 10) (30 / 10) (99 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num)
    refine le_trans (Real.exp_le_exp.mpr (show -((1 / 2 : ℝ) * (28 / 10 : ℝ) ^ 2 - (26 / 1000 : ℝ) * (28 / 10 : ℝ) ^ 4) ≤ -(232 / 100 : ℝ) by norm_num)) ?_
    apply exp_neg_le_of_le_exp (by norm_num)
    have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 232 / 100) 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
    norm_num at hs ⊢; linarith
  have hI4t : ∫ θ in p4..θ0, Mfn θ ≤ ((2 / 3 : ℝ) / Real.sqrt g) * (106 / 1000) := by
    by_cases htriv : p4 = θ0
    · rw [htriv, intervalIntegral.integral_same]; positivity
    · have hp4_eq : p4 = (30 / 10 : ℝ) / Real.sqrt g := by
        rcases min_cases θ0 ((30 / 10 : ℝ) / Real.sqrt g) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h htriv
        · exact h
      have hp4_pos : 0 < p4 := by rw [hp4_eq]; positivity
      have hpt : ∀ θ ∈ Set.Icc p4 θ0, Mfn θ ≤ Real.exp (-((g / 2) / 2) * θ ^ 2) := by
        intro θ hθ
        have hθ0_le : |θ| ≤ θ0 := by rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.2
        have h := (polyP0_polar_and_M_bounds hn hr0 hr1 hθ0_le).2.2.2.2.1
        have heq : -((g / 2) / 2) * θ ^ 2 = -(1 / 4 : ℝ) * g * θ ^ 2 := by ring
        rw [heq]; exact h
      have hcont_e : Continuous (fun θ : ℝ => Real.exp (-((g / 2) / 2) * θ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
      have hint1 := intervalIntegral.integral_mono_on hp4t
        (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p4 θ0)
        (hcont_e.intervalIntegrable (μ := MeasureTheory.volume) p4 θ0) hpt
      have hint2 : ∫ θ in p4..θ0, Real.exp (-((g / 2) / 2) * θ ^ 2) ≤
          ∫ θ in Set.Ioi p4, Real.exp (-((g / 2) / 2) * θ ^ 2) := by
        rw [intervalIntegral.integral_of_le hp4t]
        apply MeasureTheory.setIntegral_mono_set
        · exact (integrable_exp_neg_mul_sq (by linarith : 0 < (g / 2) / 2)).integrableOn
        · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
        · exact Filter.Eventually.of_forall fun x hx => hx.1
      have htail := gaussian_tail_le (g := g / 2) (a := p4) (by linarith) hp4_pos
      have heval : (1 / ((g / 2) * p4)) * Real.exp (-((g / 2) / 2) * p4 ^ 2) =
          ((2 / 3 : ℝ) / Real.sqrt g) * Real.exp (-(9 / 4 : ℝ)) := by
        rw [hp4_eq, div_pow, Real.sq_sqrt hg_pos.le]
        have h1 : -((g / 2) / 2) * ((30 / 10 : ℝ) ^ 2 / g) = -(9 / 4 : ℝ) := by
          field_simp [hg_pos.ne']; norm_num
        have h2 : 1 / ((g / 2) * ((30 / 10 : ℝ) / Real.sqrt g)) = (2 / 3 : ℝ) / Real.sqrt g := by
          have hd : (g / 2) * ((30 / 10 : ℝ) / Real.sqrt g) = (3 / 2 : ℝ) * Real.sqrt g := by
            have hsq := Real.mul_self_sqrt hg_pos.le
            field_simp [hsqg_pos.ne']
            linarith
          rw [hd]; field_simp [hsqg_pos.ne']
        rw [h1, h2]
      have hexp225 : Real.exp (-(9 / 4 : ℝ)) ≤ 106 / 1000 := by
        apply exp_neg_le_of_le_exp (by norm_num)
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 10
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs ⊢; linarith
      have h3 : ((2 / 3 : ℝ) / Real.sqrt g) * Real.exp (-(9 / 4 : ℝ)) ≤
          ((2 / 3 : ℝ) / Real.sqrt g) * (106 / 1000) :=
        mul_le_mul_of_nonneg_left hexp225 (by positivity)
      linarith
  have hsplit : ∫ θ in p0..θ0, Mfn θ =
      (∫ θ in p0..p1, Mfn θ) + (∫ θ in p1..p2, Mfn θ) + (∫ θ in p2..p3, Mfn θ) +
      (∫ θ in p3..p4, Mfn θ) + (∫ θ in p4..θ0, Mfn θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p1)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p1 p2)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p2)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p2 p3)).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p3)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p3 p4)).symm
    have h4 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p0 p4)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) p4 θ0)).symm
    linarith
  have htot : ∫ θ in p0..θ0, Mfn θ ≤ (1725 / 10000 : ℝ) * (1 / Real.sqrt g) := by
    rw [hsplit]
    have hsum : ((2 / 10 : ℝ) / Real.sqrt g) * (164 / 1000) + ((2 / 10 : ℝ) / Real.sqrt g) * (134 / 1000) +
        ((2 / 10 : ℝ) / Real.sqrt g) * (112 / 1000) + ((2 / 10 : ℝ) / Real.sqrt g) * (99 / 1000) +
        ((2 / 3 : ℝ) / Real.sqrt g) * (106 / 1000) =
        (5174 / 30000 : ℝ) * (1 / Real.sqrt g) := by ring
    have hpos_inv : 0 < 1 / Real.sqrt g := one_div_pos.mpr hsqg_pos
    linarith
  nlinarith

private lemma gaussian_center_ge {g a : ℝ} (hg : 0 < g) (ha : 0 < a) :
    Real.sqrt (2 * Real.pi / g) - 2 * ((1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2)) ≤
      ∫ x in (-a)..a, Real.exp (-(g / 2) * x ^ 2) := by
  set f : ℝ → ℝ := fun x => Real.exp (-(g / 2) * x ^ 2)
  have hf_cont : Continuous f := Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have hf_int : MeasureTheory.Integrable f := integrable_exp_neg_mul_sq (by linarith : 0 < g / 2)
  have hbound : ∀ M : ℝ, a ≤ M →
      ∫ x in (-M)..M, f x ≤ (∫ x in (-a)..a, f x) + 2 * ((1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2)) := by
    intro M hM
    have hsplit : ∫ x in (-M)..M, f x =
        (∫ x in (-M)..(-a), f x) + (∫ x in (-a)..a, f x) + (∫ x in a..M, f x) := by
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-M) (-a))
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-a) a)).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) (-M) a)
        (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) a M)).symm
      linarith
    have heven : ∫ x in (-M)..(-a), f x = ∫ x in a..M, f x := by
      have h := intervalIntegral.integral_comp_neg f (a := -M) (b := -a)
      have hfev : ∀ x : ℝ, f (-x) = f x := fun x => by dsimp only [f]; rw [neg_sq]
      simp only [neg_neg, hfev] at h; exact h
    have htail_M : ∫ x in a..M, f x ≤ (1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2) := by
      rw [intervalIntegral.integral_of_le hM]
      have hsub : ∫ x in Set.Ioc a M, f x ≤ ∫ x in Set.Ioi a, f x :=
        MeasureTheory.setIntegral_mono_set hf_int.integrableOn
          (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ hx => hx.1)
      exact le_trans hsub (gaussian_tail_le hg ha)
    linarith
  have htend : Filter.Tendsto (fun M : ℝ => ∫ x in (-M)..M, f x) Filter.atTop (nhds (∫ x : ℝ, f x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hf_int Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have hlim : ∫ x : ℝ, f x ≤ (∫ x in (-a)..a, f x) + 2 * ((1 / (g * a)) * Real.exp (-(g / 2) * a ^ 2)) :=
    le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨a, hbound⟩)
  rw [show ∫ x : ℝ, f x = Real.sqrt (2 * Real.pi / g) from gaussian_integral_full hg] at hlim
  linarith

private lemma exp_neg_242_100_le : Real.exp (-(242 / 100 : ℝ)) ≤ 89 / 1000 := by
  apply exp_neg_le_of_le_exp (by norm_num)
  have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 242 / 100) 11
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
  norm_num at hs ⊢; linarith

/-- **Section 4D Main Theorem 1 (Primary Peak `ε_0`)**:
    For ALL `n ≥ 101` and `95183/100000 ≤ r < 1`, setting `θ_0 = (11/20) / L`:
    `∫_{-θ_0}^{θ_0} Re(P_{n,0}(r e^{iθ}) e^{-i f_n(r) θ}) dθ ≥ (58 / 100) * P_{n,0}(r) * √(2π / g_n(r))`.
    (i.e., `ε_0 ≤ 42 / 100` uniformly across ALL `(n, r)`!) -/
theorem primary_peak_lower_bound {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    (58 / 100 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) ≤
      ∫ θ in (-θ0)..θ0,
        (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
          Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re := by
  intro θ0
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  have hθ0_pos : 0 < θ0 := div_pos (by norm_num) hL_pos
  have hP0_pos : 0 < Polynomial.aeval r (polyP0 n) := by
    unfold polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    apply Finset.prod_pos; intro k _
    positivity
  set g := gSaddle n r
  have hg16 : 16 * (LSaddle n r) ^ 2 ≤ g := sixteen_L_sq_le_gSaddle hn hr0 hr1
  have hg_pos : 0 < g := by nlinarith [sq_pos_of_pos hL_pos]
  have hsqg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  set c1 := (22 / 10 : ℝ) / Real.sqrt g
  have hc1_pos : 0 < c1 := div_pos (by norm_num) hsqg_pos
  have hc1_le : c1 ≤ θ0 := by
    dsimp only [c1, θ0]
    rw [div_le_div_iff₀ hsqg_pos hL_pos]
    have h1 : 4 * LSaddle n r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * LSaddle n r)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hmom := moments_over_g_bound hn hr0 hr1
  have hX4_g2 : Xp n 4 r / g ^ 2 ≤ 371 / 1000 := hmom.1
  have hX3_g3 : (Xp n 3 r) ^ 2 / g ^ 3 ≤ 397 / 1000 := hmom.2.1
  set F : ℝ → ℝ := fun θ =>
    (Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n) *
      Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))).re
  set Mfn : ℝ → ℝ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
  have hF_cont : Continuous F := by
    dsimp only [F]
    have h1 : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have h2 : Continuous (fun θ : ℝ => Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)) :=
      (Polynomial.continuous_aeval (polyP0 n)).comp h1
    have h3 : Continuous (fun θ : ℝ => Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal |>.mul continuous_const).neg)
    exact Complex.continuous_re.comp (h2.mul h3)
  have hM_cont : Continuous Mfn := by
    dsimp only [Mfn]
    apply continuous_finsetProd; intro k _
    apply Real.continuous_sqrt.comp; unfold M2Fn
    have hcos : Continuous (fun θ : ℝ => 1 - Real.cos ((k : ℝ) * θ)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (continuous_const.sub (continuous_const.mul hcos)).add
      ((continuous_const.mul (hcos.pow 2)).div_const _)
  have hM_even : ∀ θ : ℝ, Mfn (-θ) = Mfn θ := by
    intro θ; dsimp only [Mfn]
    apply Finset.prod_congr rfl; intro k _
    congr 1; unfold M2Fn; rw [mul_neg, Real.cos_neg]
  -- Split `[-θ0, θ0]` into `[-θ0, -c1]`, `[-c1, c1]`, `[c1, θ0]`
  have hsplit : ∫ θ in (-θ0)..θ0, F θ =
      (∫ θ in (-θ0)..(-c1), F θ) + (∫ θ in (-c1)..c1, F θ) + (∫ θ in c1..θ0, F θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) c1)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0)).symm
    linarith
  -- Part 1: Outer intervals `F θ ≥ -P0(r) * Mfn θ`
  have hF_ge_neg : ∀ θ ∈ Set.Icc (-θ0) θ0, -(Polynomial.aeval r (polyP0 n) * Mfn θ) ≤ F θ := by
    intro θ hθ
    have hpol := polyP0_polar_and_M_bounds hn hr0 hr1 (abs_le.mpr hθ)
    dsimp only [F]; rw [hpol.1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcos := Real.neg_one_le_cos (∑ k ∈ Finset.Icc 2 (n - 1), psiFn (r ^ k) ((k : ℝ) * θ))
    have hnn : 0 ≤ Polynomial.aeval r (polyP0 n) * Mfn θ := mul_nonneg hP0_pos.le hpol.2.1
    nlinarith
  have hneg_cont : Continuous (fun θ : ℝ => -(Polynomial.aeval r (polyP0 n) * Mfn θ)) :=
    (hM_cont.const_mul (Polynomial.aeval r (polyP0 n))).neg
  have houter_pos : -(Polynomial.aeval r (polyP0 n) * ((69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g))) ≤
      ∫ θ in c1..θ0, F θ := by
    have h1 := intervalIntegral.integral_mono_on hc1_le
      (hneg_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0) (fun θ hθ => hF_ge_neg θ ⟨by linarith [hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
    have htail : ∫ θ in c1..θ0, Mfn θ ≤ (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) :=
      peak_outer_tail_le hn hr0 hr1
    nlinarith only [h1, htail, hP0_pos]
  have houter_neg : -(Polynomial.aeval r (polyP0 n) * ((69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g))) ≤
      ∫ θ in (-θ0)..(-c1), F θ := by
    have h1 := intervalIntegral.integral_mono_on (by linarith : -θ0 ≤ -c1)
      (hneg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (fun θ hθ => hF_ge_neg θ ⟨hθ.1, by linarith [hθ.2]⟩)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at h1
    have heven : ∫ θ in (-θ0)..(-c1), Mfn θ = ∫ θ in c1..θ0, Mfn θ := by
      have h := intervalIntegral.integral_comp_neg Mfn (a := -θ0) (b := -c1)
      simp only [neg_neg, hM_even] at h; exact h
    rw [heven] at h1
    have htail : ∫ θ in c1..θ0, Mfn θ ≤ (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) :=
      peak_outer_tail_le hn hr0 hr1
    nlinarith only [h1, htail, hP0_pos]
  -- Part 2: Inner interval `[-c1, c1]`, where `|Ψ| ≤ π/2`, so `cos Ψ ≥ 0` AND `cos Ψ ≥ 1 - Ψ^2/2`!
  have hinner_pt : ∀ θ ∈ Set.Icc (-c1) c1,
      Polynomial.aeval r (polyP0 n) *
        (Real.exp (-(g / 2) * θ ^ 2) *
          (1 - (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4 - (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * θ ^ 6)) ≤
        F θ := by
    intro θ hθ
    have hθ_abs : |θ| ≤ c1 := abs_le.mpr hθ
    have hpol := polyP0_polar_and_M_bounds hn hr0 hr1 (le_trans hθ_abs hc1_le)
    dsimp only [F]; rw [hpol.1, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    conv_rhs => rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hP0_pos.le
    set Ψ := ∑ k ∈ Finset.Icc 2 (n - 1), psiFn (r ^ k) ((k : ℝ) * θ)
    have hPsi_le : |Ψ| ≤ (23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3 := hpol.2.2.2.2.2
    have hPsi_pi2 : |Ψ| ≤ Real.pi / 2 := by
      have hsq : |Ψ| ^ 2 ≤ ((23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg Ψ) hPsi_le 2
      have hpow6 : (|θ| ^ 3) ^ 2 ≤ c1 ^ 6 := by
        rw [← pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 6
      have hc16 : c1 ^ 6 = (22 / 10 : ℝ) ^ 6 / g ^ 3 := by
        dsimp only [c1]; rw [div_pow]
        congr 1
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt hg_pos.le]
      have hX3_le : (Xp n 3 r) ^ 2 ≤ (397 / 1000 : ℝ) * g ^ 3 :=
        (div_le_iff₀ (pow_pos hg_pos 3)).mp hX3_g3
      have hprod : |Ψ| ^ 2 ≤ (23 / 100 : ℝ) ^ 2 * (397 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 6 := by
        have h1 : ((23 / 100 : ℝ) * Xp n 3 r * |θ| ^ 3) ^ 2 =
            (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * (|θ| ^ 3) ^ 2 := by ring
        rw [h1] at hsq
        have h2 : (Xp n 3 r) ^ 2 * (|θ| ^ 3) ^ 2 ≤ ((397 / 1000 : ℝ) * g ^ 3) * ((22 / 10 : ℝ) ^ 6 / g ^ 3) :=
          mul_le_mul hX3_le (by rwa [← hc16]) (by positivity) (by positivity)
        have h3 : ((397 / 1000 : ℝ) * g ^ 3) * ((22 / 10 : ℝ) ^ 6 / g ^ 3) =
            (397 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 6 := by field_simp [(pow_pos hg_pos 3).ne']
        rw [h3] at h2
        nlinarith
      have hpi := Real.pi_gt_d4
      nlinarith [abs_nonneg Ψ]
    have hcos_nn : 0 ≤ Real.cos Ψ := by
      have hmem : Ψ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := abs_le.mp hPsi_pi2
      exact Real.cos_nonneg_of_mem_Icc hmem
    set a := (2 / 25 : ℝ) * Xp n 4 r * θ ^ 4
    set b := (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * θ ^ 6
    have ha_nn : 0 ≤ a := by
      have hX4_nn : 0 ≤ Xp n 4 r := by unfold Xp; exact Finset.sum_nonneg fun k _ => by positivity
      dsimp only [a]; positivity
    have hb_nn : 0 ≤ b := by positivity
    have hcos_lb : 1 - b ≤ Real.cos Ψ := by
      have h1 := one_sub_cos_le_half_sq Ψ
      have h2 := pow_le_pow_left₀ (abs_nonneg Ψ) hPsi_le 2
      rw [sq_abs] at h2
      have hpow6 : (|θ| ^ 3) ^ 2 = θ ^ 6 := by
        rw [← pow_mul, show (3 * 2 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs]; ring
      rw [mul_pow, mul_pow, hpow6] at h2
      dsimp only [b]; linarith
    by_cases h1mb : 0 ≤ 1 - b
    · have hexp_ge : 1 - a ≤ Real.exp (-a) := by have := Real.add_one_le_exp (-a); linarith
      have h1 := mul_le_mul hpol.2.2.1 hcos_lb h1mb hpol.2.1
      have h2 : 1 - a - b ≤ Real.exp (-a) * (1 - b) := by nlinarith [mul_nonneg ha_nn hb_nn]
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(g / 2) * θ ^ 2)).le
      linarith
    · -- `1 - b < 0`, so `1 - a - b < 0`, while `Mfn θ * cos Ψ ≥ 0`!!
      have hMcos_nn : 0 ≤ Mfn θ * Real.cos Ψ := mul_nonneg hpol.2.1 hcos_nn
      have hneg : Real.exp (-(g / 2) * θ ^ 2) * (1 - a - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
      linarith
  -- Integrate `hinner_pt` over `[-c1, c1]`!
  have hinner_int : Polynomial.aeval r (polyP0 n) * ((718 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) ≤
      ∫ θ in (-c1)..c1, F θ := by
    set A := (2 / 25 : ℝ) * Xp n 4 r
    set B := (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2
    have hA_nn : 0 ≤ A := by
      have hX4_nn : 0 ≤ Xp n 4 r := by unfold Xp; exact Finset.sum_nonneg fun k _ => by positivity
      dsimp only [A]; positivity
    have hB_nn : 0 ≤ B := by positivity
    have hcont_g : Continuous (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have hcont_lhs : Continuous (fun θ : ℝ => Polynomial.aeval r (polyP0 n) *
        (Real.exp (-(g / 2) * θ ^ 2) * (1 - A * θ ^ 4 - B * θ ^ 6))) :=
      continuous_const.mul (hcont_g.mul ((continuous_const.sub (continuous_const.mul (continuous_pow 4))).sub
        (continuous_const.mul (continuous_pow 6))))
    have hmono := intervalIntegral.integral_mono_on (by linarith : -c1 ≤ c1)
      (hcont_lhs.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1)
      (hF_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1) hinner_pt
    have hrew_fn : (fun θ : ℝ => Polynomial.aeval r (polyP0 n) *
        (Real.exp (-(g / 2) * θ ^ 2) * (1 - A * θ ^ 4 - B * θ ^ 6))) =
        (fun θ : ℝ => Polynomial.aeval r (polyP0 n) *
          (Real.exp (-(g / 2) * θ ^ 2) - A * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2)) -
            B * (θ ^ 6 * Real.exp (-(g / 2) * θ ^ 2)))) := by ext θ; ring
    rw [hrew_fn, intervalIntegral.integral_const_mul] at hmono
    have hi0 : IntervalIntegrable (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) MeasureTheory.volume (-c1) c1 :=
      hcont_g.intervalIntegrable (-c1) c1
    have hi4 : IntervalIntegrable (fun θ : ℝ => A * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2))) MeasureTheory.volume (-c1) c1 :=
      (continuous_const.mul ((continuous_pow 4).mul hcont_g)).intervalIntegrable (-c1) c1
    have hi6 : IntervalIntegrable (fun θ : ℝ => B * (θ ^ 6 * Real.exp (-(g / 2) * θ ^ 2))) MeasureTheory.volume (-c1) c1 :=
      (continuous_const.mul ((continuous_pow 6).mul hcont_g)).intervalIntegrable (-c1) c1
    rw [intervalIntegral.integral_sub (hi0.sub hi4) hi6, intervalIntegral.integral_sub hi0 hi4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    -- Upper bound `∫_{-c1}^{c1} θ^4 exp` by full `gaussian_moment4` and `∫_{-c1}^{c1} θ^6 exp` by `gaussian_moment6`
    have hle_full : ∀ k : ℕ, Even k →
        ∫ θ in (-c1)..c1, θ ^ k * Real.exp (-(g / 2) * θ ^ 2) ≤
          ∫ θ : ℝ, θ ^ k * Real.exp (-(g / 2) * θ ^ 2) := by
      intro k hk
      rw [intervalIntegral.integral_of_le (by linarith : -c1 ≤ c1)]
      exact MeasureTheory.setIntegral_le_integral (integrable_pow_mul_gaussian hg_pos k)
        (Filter.Eventually.of_forall fun x => mul_nonneg (hk.pow_nonneg x) (Real.exp_pos _).le)
    have h4_ub := le_trans (hle_full 4 (by decide)) (le_of_eq (gaussian_moment4 hg_pos))
    have h6_ub := le_trans (hle_full 6 (by decide)) (le_of_eq (gaussian_moment6 hg_pos))
    -- Lower bound `∫_{-c1}^{c1} exp(-(g/2)*θ^2) ≥ √(2π/g) - 2 * (1/(g*c1)) * exp(-(g/2)*c1^2)`
    have h0_lb : (1 - 33 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ≤
        ∫ θ in (-c1)..c1, Real.exp (-(g / 2) * θ ^ 2) := by
      have hcen := gaussian_center_ge hg_pos hc1_pos
      have heval : (1 / (g * c1)) * Real.exp (-(g / 2) * c1 ^ 2) =
          ((10 / 22 : ℝ) / Real.sqrt g) * Real.exp (-(242 / 100 : ℝ)) := by
        dsimp only [c1]
        rw [div_pow, Real.sq_sqrt hg_pos.le]
        have h1 : -(g / 2) * ((22 / 10 : ℝ) ^ 2 / g) = -(242 / 100 : ℝ) := by
          field_simp [hg_pos.ne']; norm_num
        have h2 : 1 / (g * ((22 / 10 : ℝ) / Real.sqrt g)) = (10 / 22 : ℝ) / Real.sqrt g := by
          have hd : g * ((22 / 10 : ℝ) / Real.sqrt g) = (22 / 10 : ℝ) * Real.sqrt g := by
            have hsq := Real.mul_self_sqrt hg_pos.le
            field_simp [hsqg_pos.ne']
            linarith
          rw [hd]; field_simp [hsqg_pos.ne']
        rw [h1, h2]
      have hexp242 := exp_neg_242_100_le
      have hinv_sqg : 1 / Real.sqrt g ≤ (2 / 5 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
        have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        rw [Real.sqrt_div h2pi_pos.le g,
            show (2 / 5 : ℝ) * (Real.sqrt (2 * Real.pi) / Real.sqrt g) =
              ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) / Real.sqrt g by ring]
        apply div_le_div_of_nonneg_right _ hsqg_pos.le
        have hpi := Real.pi_gt_d4
        have hsq : (1 : ℝ) ≤ ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h2pi_pos.le]; linarith only [hpi]
        nlinarith only [hsq, Real.sqrt_nonneg (2 * Real.pi)]
      have htail_num : 2 * ((1 / (g * c1)) * Real.exp (-(g / 2) * c1 ^ 2)) ≤
          (33 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
        have h1 : (1 / (g * c1)) * Real.exp (-(g / 2) * c1 ^ 2) ≤
            (89 / 2200 : ℝ) * (1 / Real.sqrt g) := by
          rw [heval]
          have h2 := mul_le_mul_of_nonneg_left hexp242 (by positivity : 0 ≤ (10 / 22 : ℝ) / Real.sqrt g)
          have h2' : (10 / 22 : ℝ) / Real.sqrt g * (89 / 1000 : ℝ) =
              (89 / 2200 : ℝ) * (1 / Real.sqrt g) := by ring
          linarith only [h2, h2']
        linarith only [h1, hinv_sqg, Real.sqrt_nonneg (2 * Real.pi / g)]
      linarith only [hcen, htail_num]
    have hA_term : A * (3 / g ^ 2) ≤ 90 / 1000 := by
      dsimp only [A]
      have : (2 / 25 : ℝ) * Xp n 4 r * (3 / g ^ 2) = (6 / 25 : ℝ) * (Xp n 4 r / g ^ 2) := by ring
      linarith
    have hB_term : B * (15 / g ^ 3) ≤ 158 / 1000 := by
      dsimp only [B]
      have : (1 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * (Xp n 3 r) ^ 2 * (15 / g ^ 3) =
          (15 / 2 : ℝ) * (23 / 100 : ℝ) ^ 2 * ((Xp n 3 r) ^ 2 / g ^ 3) := by ring
      linarith
    have hsq_pos : 0 ≤ Real.sqrt (2 * Real.pi / g) := Real.sqrt_nonneg _
    have hcomb : (718 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) ≤
        (∫ θ in (-c1)..c1, Real.exp (-(g / 2) * θ ^ 2)) -
          A * (∫ θ in (-c1)..c1, θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2)) -
          B * (∫ θ in (-c1)..c1, θ ^ 6 * Real.exp (-(g / 2) * θ ^ 2)) := by
      have h4m := mul_le_mul_of_nonneg_left h4_ub hA_nn
      have h6m := mul_le_mul_of_nonneg_left h6_ub hB_nn
      have h4m' : A * (3 / g ^ 2 * Real.sqrt (2 * Real.pi / g)) = (A * (3 / g ^ 2)) * Real.sqrt (2 * Real.pi / g) := by ring
      have h6m' : B * (15 / g ^ 3 * Real.sqrt (2 * Real.pi / g)) = (B * (15 / g ^ 3)) * Real.sqrt (2 * Real.pi / g) := by ring
      nlinarith only [h0_lb, h4m, h6m, h4m', h6m', hA_term, hB_term, hsq_pos]
    have hm := mul_le_mul_of_nonneg_left hcomb hP0_pos.le
    linarith
  rw [hsplit]; linarith

/-- **Section 4D Main Theorem 2 (Peak Modulus Integral for `ε_1`)**:
    For ALL `n ≥ 101` and `95183/100000 ≤ r < 1`, setting `θ_0 = (11/20) / L`:
    `∫_{-θ_0}^{θ_0} ‖P_{n,0}(r e^{iθ})‖ dθ ≤ (129 / 100) * P_{n,0}(r) * √(2π / g_n(r))`. -/
theorem peak_modulus_integral_le {n : ℕ} {r : ℝ} (hn : 101 ≤ n)
    (hr0 : (95183 / 100000 : ℝ) ≤ r) (hr1 : r < 1) :
    let θ0 := (11 / 20 : ℝ) / LSaddle n r
    ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ ≤
      (129 / 100 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / gSaddle n r) := by
  intro θ0
  have hrpos : 0 < r := by linarith
  have hL_pos : 0 < LSaddle n r := by linarith [LSaddle_ge_of_r_ge hn hr0 hr1]
  have hP0_pos : 0 < Polynomial.aeval r (polyP0 n) := by
    unfold polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
    apply Finset.prod_pos; intro k _
    positivity
  set g := gSaddle n r
  have hg16 : 16 * (LSaddle n r) ^ 2 ≤ g := sixteen_L_sq_le_gSaddle hn hr0 hr1
  have hg_pos : 0 < g := by nlinarith [sq_pos_of_pos hL_pos]
  have hsqg_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg_pos
  set c1 := (22 / 10 : ℝ) / Real.sqrt g
  have hc1_pos : 0 < c1 := div_pos (by norm_num) hsqg_pos
  have hc1_le : c1 ≤ θ0 := by
    dsimp only [c1, θ0]
    rw [div_le_div_iff₀ hsqg_pos hL_pos]
    have h1 : 4 * LSaddle n r ≤ Real.sqrt g := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * LSaddle n r)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  set Mfn : ℝ → ℝ := fun θ => ∏ k ∈ Finset.Icc 2 (n - 1), Real.sqrt (M2Fn (r ^ k) ((k : ℝ) * θ))
  have hM_cont : Continuous Mfn := by
    dsimp only [Mfn]
    apply continuous_finsetProd; intro k _
    apply Real.continuous_sqrt.comp; unfold M2Fn
    have hcos : Continuous (fun θ : ℝ => 1 - Real.cos ((k : ℝ) * θ)) :=
      continuous_const.sub (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    exact (continuous_const.sub (continuous_const.mul hcos)).add
      ((continuous_const.mul (hcos.pow 2)).div_const _)
  have hM_even : ∀ θ : ℝ, Mfn (-θ) = Mfn θ := by
    intro θ; dsimp only [Mfn]
    apply Finset.prod_congr rfl; intro k _
    congr 1; unfold M2Fn; rw [mul_neg, Real.cos_neg]
  have hnorm_eq : ∀ θ ∈ Set.Icc (-θ0) θ0,
      ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ =
        Polynomial.aeval r (polyP0 n) * Mfn θ := by
    intro θ hθ
    have hpol := polyP0_polar_and_M_bounds hn hr0 hr1 (abs_le.mpr hθ)
    have hnorm := congrArg (‖·‖) hpol.1
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hP0_pos.le hpol.2.1)] at hnorm
    have h1 : ‖Complex.exp (-((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have : -((fSaddle n r : ℂ) * (θ : ℂ) * Complex.I) = (((-(fSaddle n r * θ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, mul_one] at hnorm
    exact hnorm
  have hnorm_cont : Continuous (fun θ : ℝ => ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖) := by
    have h1 : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    exact continuous_norm.comp ((Polynomial.continuous_aeval (polyP0 n)).comp h1)
  have hrew : ∫ θ in (-θ0)..θ0, ‖Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (polyP0 n)‖ =
      Polynomial.aeval r (polyP0 n) * (∫ θ in (-θ0)..θ0, Mfn θ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith : -θ0 ≤ θ0)] at hθ
    exact hnorm_eq θ hθ
  rw [hrew]
  have hrw_rhs : (129 / 100 : ℝ) * Polynomial.aeval r (polyP0 n) * Real.sqrt (2 * Real.pi / g) =
      Polynomial.aeval r (polyP0 n) * ((129 / 100 : ℝ) * Real.sqrt (2 * Real.pi / g)) := by ring
  rw [hrw_rhs]
  apply mul_le_mul_of_nonneg_left _ hP0_pos.le
  have hsplit : ∫ θ in (-θ0)..θ0, Mfn θ =
      (∫ θ in (-θ0)..(-c1), Mfn θ) + (∫ θ in (-c1)..c1, Mfn θ) + (∫ θ in c1..θ0, Mfn θ) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) (-c1))
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-θ0) c1)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) c1 θ0)).symm
    linarith
  have heven : ∫ θ in (-θ0)..(-c1), Mfn θ = ∫ θ in c1..θ0, Mfn θ := by
    have h := intervalIntegral.integral_comp_neg Mfn (a := -θ0) (b := -c1)
    simp only [neg_neg, hM_even] at h; exact h
  have htail : ∫ θ in c1..θ0, Mfn θ ≤ (69 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g) :=
    peak_outer_tail_le hn hr0 hr1
  -- Inner `[-c1, c1]`: `M(θ) ≤ exp(-(g/2) θ^2) * exp(B θ^4) ≤ exp(-(g/2) θ^2) * (1 + (187/100) * B * θ^4)`!
  have hinner : ∫ θ in (-c1)..c1, Mfn θ ≤ (115 / 100 : ℝ) * Real.sqrt (2 * Real.pi / g) := by
    have hX4_g2 : Xp n 4 r / g ^ 2 ≤ 371 / 1000 := (moments_over_g_bound hn hr0 hr1).1
    have hB : (7 / 100 : ℝ) * Xp n 4 r ≤ (26 / 1000 : ℝ) * g ^ 2 := by
      have := (div_le_iff₀ (pow_pos hg_pos 2)).mp hX4_g2; nlinarith [sq_nonneg g]
    have hexp_ub : Real.exp (61 / 100 : ℝ) ≤ 187 / 100 := by
      have h1 : (1 - 61 / 1600 : ℝ) ≤ Real.exp (-(61 / 1600 : ℝ)) := by
        have := Real.add_one_le_exp (-(61 / 1600 : ℝ)); linarith
      have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 - 61 / 1600) h1 16
      rw [← Real.exp_nat_mul] at hpow
      have heq : (16 : ℕ) * (-(61 / 1600 : ℝ)) = -(61 / 100 : ℝ) := by norm_num
      rw [heq, Real.exp_neg] at hpow
      have hnum : (187 / 100 : ℝ)⁻¹ ≤ (1 - 61 / 1600 : ℝ) ^ 16 := by norm_num
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 187 / 100) (Real.exp_pos _)).mp (le_trans hnum hpow)
    have hexp_lin : ∀ u : ℝ, 0 ≤ u → u ≤ 61 / 100 → Real.exp u ≤ 1 + (187 / 100 : ℝ) * u := by
      intro u hu0 hu1
      have hmono : MonotoneOn (fun t => 1 + (187 / 100 : ℝ) * t - Real.exp t) (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact ((continuous_const.add (continuous_const.mul continuous_id)).sub Real.continuous_exp).continuousOn
        · intro x _
          exact (((hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul (187 / 100 : ℝ))).sub
            (Real.hasDerivAt_exp x)).differentiableAt.differentiableWithinAt
        · intro x hx
          have hd : HasDerivAt (fun t => 1 + (187 / 100 : ℝ) * t - Real.exp t) ((187 / 100 : ℝ) - Real.exp x) x := by
            have h1 := ((hasDerivAt_const x 1).add ((hasDerivAt_id x).const_mul (187 / 100 : ℝ))).sub
              (Real.hasDerivAt_exp x)
            exact h1.congr_deriv (by ring)
          rw [hd.deriv]
          have hle := Real.exp_le_exp.mpr (le_trans (interior_subset hx).2 hu1)
          linarith
      have h := hmono ⟨le_refl 0, hu0⟩ ⟨hu0, le_refl u⟩ hu0
      simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at h
      linarith
    set K := (26 / 1000 : ℝ) * g ^ 2
    have hK_nn : 0 ≤ K := by positivity
    have hpt : ∀ θ ∈ Set.Icc (-c1) c1,
        Mfn θ ≤ Real.exp (-(g / 2) * θ ^ 2) + (187 / 100 : ℝ) * K * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2)) := by
      intro θ hθ
      have hθ_abs : |θ| ≤ c1 := abs_le.mpr hθ
      have hM1 := (polyP0_polar_and_M_bounds hn hr0 hr1 (le_trans hθ_abs hc1_le)).2.2.2.1
      have hle_K : (7 / 100 : ℝ) * Xp n 4 r * θ ^ 4 ≤ K * θ ^ 4 :=
        mul_le_mul_of_nonneg_right hB (by positivity)
      have hK4_ub : K * θ ^ 4 ≤ 61 / 100 := by
        have h4 : θ ^ 4 ≤ c1 ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg θ) hθ_abs 4
          rwa [show |θ| ^ 4 = θ ^ 4 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] at this
        have hc14 : c1 ^ 4 = (22 / 10 : ℝ) ^ 4 / g ^ 2 := by
          dsimp only [c1]; rw [div_pow]; congr 1
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hg_pos.le]
        have hmul := mul_le_mul_of_nonneg_left h4 hK_nn
        dsimp only [K] at hmul ⊢
        rw [hc14] at hmul
        have hsimp : (26 / 1000 : ℝ) * g ^ 2 * ((22 / 10 : ℝ) ^ 4 / g ^ 2) = (26 / 1000 : ℝ) * (22 / 10 : ℝ) ^ 4 := by
          field_simp [(pow_pos hg_pos 2).ne']
        rw [hsimp] at hmul; norm_num at hmul; linarith
      have hstep : Mfn θ ≤ Real.exp (-(g / 2) * θ ^ 2) * Real.exp (K * θ ^ 4) := by
        rw [← Real.exp_add]; exact le_trans hM1 (Real.exp_le_exp.mpr (by linarith))
      have hlin := hexp_lin (K * θ ^ 4) (by positivity) hK4_ub
      have hm := mul_le_mul_of_nonneg_left hlin (Real.exp_pos (-(g / 2) * θ ^ 2)).le
      linarith
    have hcont_g : Continuous (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have hi0 : IntervalIntegrable (fun θ : ℝ => Real.exp (-(g / 2) * θ ^ 2)) MeasureTheory.volume (-c1) c1 :=
      hcont_g.intervalIntegrable (-c1) c1
    have hi4 : IntervalIntegrable (fun θ : ℝ => (187 / 100 : ℝ) * K * (θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2))) MeasureTheory.volume (-c1) c1 :=
      (continuous_const.mul ((continuous_pow 4).mul hcont_g)).intervalIntegrable (-c1) c1
    have hint := intervalIntegral.integral_mono_on (by linarith : -c1 ≤ c1)
      (hM_cont.intervalIntegrable (μ := MeasureTheory.volume) (-c1) c1) (hi0.add hi4) hpt
    rw [intervalIntegral.integral_add hi0 hi4, intervalIntegral.integral_const_mul] at hint
    have h0_ub : ∫ θ in (-c1)..c1, Real.exp (-(g / 2) * θ ^ 2) ≤ Real.sqrt (2 * Real.pi / g) := by
      rw [← gaussian_integral_full hg_pos, intervalIntegral.integral_of_le (by linarith : -c1 ≤ c1)]
      apply MeasureTheory.setIntegral_le_integral
      · exact integrable_exp_neg_mul_sq (by linarith : 0 < g / 2)
      · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
    have h4_ub : ∫ θ in (-c1)..c1, θ ^ 4 * Real.exp (-(g / 2) * θ ^ 2) ≤
        (3 / g ^ 2) * Real.sqrt (2 * Real.pi / g) := by
      rw [← gaussian_moment4 hg_pos, intervalIntegral.integral_of_le (by linarith : -c1 ≤ c1)]
      exact MeasureTheory.setIntegral_le_integral (integrable_pow_mul_gaussian hg_pos 4)
        (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (Real.exp_pos _).le)
    have hK_simp : (187 / 100 : ℝ) * K * ((3 / g ^ 2) * Real.sqrt (2 * Real.pi / g)) =
        (187 / 100 : ℝ) * (26 / 1000 : ℝ) * 3 * Real.sqrt (2 * Real.pi / g) := by
      have hcancel : g ^ 2 * (3 / g ^ 2) = 3 := by field_simp [(pow_pos hg_pos 2).ne']
      dsimp only [K]
      linear_combination ((187 / 100 : ℝ) * (26 / 1000 : ℝ) * Real.sqrt (2 * Real.pi / g)) * hcancel
    have h4m := mul_le_mul_of_nonneg_left h4_ub (by positivity : 0 ≤ (187 / 100 : ℝ) * K)
    rw [hK_simp] at h4m
    nlinarith [Real.sqrt_nonneg (2 * Real.pi / g)]
  rw [hsplit, heven]; linarith [Real.sqrt_nonneg (2 * Real.pi / g)]


end BorweinH1

theorem OMA.solution : OMA.R_mo_29233_R1_H1_R1_H2_R1.H1 := by
  intro n r hn hr0 hr1
  have h1 := BorweinH1.primary_peak_lower_bound hn hr0 hr1
  have h2 := BorweinH1.peak_modulus_integral_le hn hr0 hr1
  have hP0r : Polynomial.aeval r (BorweinH1.polyP0 n) =
      ∏ k ∈ Finset.Icc 2 (n - 1), (1 + r ^ k + r ^ (2 * k)) := by
    unfold BorweinH1.polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  have hP0c : ∀ θ : ℝ, Polynomial.aeval ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (BorweinH1.polyP0 n) =
      ∏ k ∈ Finset.Icc 2 (n - 1), (1 + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k +
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (2 * k)) := fun θ => by
    unfold BorweinH1.polyP0
    simp only [map_prod, map_add, map_one, map_pow, Polynomial.aeval_X]
  simp_rw [hP0r, hP0c] at h1 h2
  exact ⟨h1, h2⟩
