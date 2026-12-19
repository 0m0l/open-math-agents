import OMAStatements.S_arxiv_2512_18121

/-!
# Closed form for the second parametric Apéry-like series

Proves `HasSum (fun n => aperyCoefficient a q n * x ^ n) (Gamma a ^ q * regularizedHGFun ... x)`
for `q > 0`, `‖x‖ ≤ 1`, and `∀ n : ℕ, a ≠ -n` by matching every term `n` with the
regularized hypergeometric series and establishing absolute convergence via the elementary
bound `(n.centralBinom : ℝ) / 4 ^ n ≤ (n + 1 : ℝ) ^ (-(1/2 : ℝ))`.
-/

open Complex

private lemma centralBinom_div_four_pow_sq_le (n : ℕ) :
    ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hrec : ((k + 1).centralBinom : ℝ) * ((k : ℝ) + 1) =
        2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
      have h := Nat.succ_mul_centralBinom_succ k
      have hR : (((k + 1) * (k + 1).centralBinom : ℕ) : ℝ) =
          ((2 * (2 * k + 1) * k.centralBinom : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at hR
      linarith
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : ((k + 1).centralBinom : ℝ) / 4 ^ (k + 1) =
        ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) * ((k.centralBinom : ℝ) / 4 ^ k) := by
      rw [pow_succ]
      have hcb : ((k + 1).centralBinom : ℝ) =
          2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) / ((k : ℝ) + 1) := by
        exact eq_div_of_mul_eq hk1.ne' hrec
      rw [hcb]
      field_simp [hk1.ne']
      ring
    rw [hstep, mul_pow]
    calc ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 * ((k.centralBinom : ℝ) / 4 ^ k) ^ 2
        ≤ ((2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1))) ^ 2 * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

private lemma centralBinom_div_four_pow_le (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
  have h1 := centralBinom_div_four_pow_sq_le n
  have hsq : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 ≤ (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have hrhs : (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num [Real.rpow_neg_one]
    rwa [hrhs]
  have hnn : 0 ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith [sq_nonneg ((n.centralBinom : ℝ) / 4 ^ n - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))]

private lemma ascPochhammer_half (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2 : ℂ) =
      (n.centralBinom : ℂ) * (n.factorial : ℂ) / 4 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    have hrec : ((k + 1).centralBinom : ℂ) * ((k : ℂ) + 1) =
        2 * (2 * (k : ℂ) + 1) * (k.centralBinom : ℂ) := by
      have h := Nat.succ_mul_centralBinom_succ k
      have hC : (((k + 1) * (k + 1).centralBinom : ℕ) : ℂ) =
          ((2 * (2 * k + 1) * k.centralBinom : ℕ) : ℂ) := by exact_mod_cast h
      push_cast at hC
      linear_combination hC
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    have h4k : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h4k]
    linear_combination -(2 * (k.factorial : ℂ)) * hrec

private lemma Gamma_mul_ascPochhammer (a : ℂ) (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) :
    ∀ n : ℕ, Gamma a * (ascPochhammer ℂ n).eval a = Gamma (a + n)
  | 0 => by simp
  | k + 1 => by
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, ← mul_assoc,
        Gamma_mul_ascPochhammer a ha k]
      have hne : a + (k : ℂ) ≠ 0 := by
        intro h0
        exact ha k (eq_neg_of_add_eq_zero_left h0)
      have hG := Complex.Gamma_add_one (a + k) hne
      push_cast
      rw [← add_assoc, hG, mul_comm]

private lemma term_eq (a x : ℂ) (q n : ℕ) (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) :
    Gamma a ^ q * (regularizedHGFunCoeff
        ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) n * x ^ n) =
      OMA.S_arxiv_2512_18121.aperyCoefficient a q n * x ^ n := by
  unfold regularizedHGFunCoeff OMA.S_arxiv_2512_18121.aperyCoefficient
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_replicate, Multiset.prod_replicate]
  have hG_eq : Gamma a * (ascPochhammer ℂ n).eval a = Gamma (a + n) :=
    Gamma_mul_ascPochhammer a ha n
  have han_ne : a + (n : ℂ) ≠ 0 := fun h0 => ha n (eq_neg_of_add_eq_zero_left h0)
  have hG_ne : Gamma (a + n) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m hm
    exact ha (n + m) (by push_cast; linear_combination hm)
  have hG1 : Gamma (a + 1 + (n : ℂ)) = (a + (n : ℂ)) * Gamma (a + n) := by
    have : a + 1 + (n : ℂ) = (a + n) + 1 := by ring
    rw [this, Complex.Gamma_add_one _ han_ne]
  rw [hG1, ascPochhammer_half]
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h4n_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hGq : Gamma a ^ q * (Polynomial.eval a (ascPochhammer ℂ n)) ^ q =
      Gamma (a + n) ^ q := by
    rw [← mul_pow, hG_eq]
  have hna_eq : (n : ℂ) + a = a + (n : ℂ) := add_comm _ _
  rw [hna_eq, mul_pow]
  have hGq_ne : Gamma (a + n) ^ q ≠ 0 := pow_ne_zero _ hG_ne
  have hanq_ne : (a + (n : ℂ)) ^ q ≠ 0 := pow_ne_zero _ han_ne
  field_simp [hfac_ne, h4n_ne, hGq_ne, hanq_ne]
  linear_combination (n.centralBinom : ℂ) * x ^ n * hGq

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18121.main := by
  intro a x q ha hq hx
  have hsumm : Summable (fun n : ℕ => OMA.S_arxiv_2512_18121.aperyCoefficient a q n * x ^ n) := by
    have hp : Summable (fun n : ℕ => (4 : ℝ) * (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
        (summable_nat_add_iff 1).mpr h1
      refine (h2.mul_left 4).congr fun n => ?_
      push_cast
      rw [Real.rpow_neg (by positivity)]
    refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (4 : ℝ) * (((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)))) hp ?_
    refine Filter.eventually_atTop.mpr ⟨⌈2 * ‖a‖⌉₊ + 2, fun n hn => ?_⟩
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have h2a : 2 * ‖a‖ ≤ (n : ℝ) := by
      have hceil : 2 * ‖a‖ ≤ (⌈2 * ‖a‖⌉₊ : ℝ) := Nat.le_ceil _
      have hnat : (⌈2 * ‖a‖⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show ⌈2 * ‖a‖⌉₊ ≤ n by omega)
      linarith
    have hna_lb : (n : ℝ) / 2 ≤ ‖(n : ℂ) + a‖ := by
      have htri : (n : ℝ) - ‖a‖ ≤ ‖(n : ℂ) + a‖ := by
        have h1 := norm_sub_norm_le ((n : ℂ) + a) a
        simp only [add_sub_cancel_right, Complex.norm_natCast] at h1
        have h2 := norm_sub_norm_le (n : ℂ) (-a)
        simp only [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at h2
        exact h2
      linarith
    have hna_ge1 : (1 : ℝ) ≤ ‖(n : ℂ) + a‖ := by linarith
    have hna_pow : (n : ℝ) / 2 ≤ ‖(n : ℂ) + a‖ ^ q := by
      have hle : ‖(n : ℂ) + a‖ ^ 1 ≤ ‖(n : ℂ) + a‖ ^ q :=
        pow_le_pow_right₀ hna_ge1 hq
      rw [pow_one] at hle
      linarith
    have hna_pos : (0 : ℝ) < ‖(n : ℂ) + a‖ ^ q := by linarith
    have h4_bound : ((n : ℝ) + 1) / 4 ≤ ‖(n : ℂ) + a‖ ^ q := by linarith
    unfold OMA.S_arxiv_2512_18121.aperyCoefficient
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
      show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    have hxpow : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
    have hcb := centralBinom_div_four_pow_le n
    have hdiv_eq : (n.centralBinom : ℝ) / (‖(n : ℂ) + a‖ ^ q * 4 ^ n) =
        ((n.centralBinom : ℝ) / 4 ^ n) * (‖(n : ℂ) + a‖ ^ q)⁻¹ := by
      field_simp
    rw [hdiv_eq]
    have hinv_le : (‖(n : ℂ) + a‖ ^ q)⁻¹ ≤ 4 * ((n : ℝ) + 1) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hna_pos]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    calc ((n.centralBinom : ℝ) / 4 ^ n) * (‖(n : ℂ) + a‖ ^ q)⁻¹ * ‖x‖ ^ n
        ≤ ((n.centralBinom : ℝ) / 4 ^ n) * (‖(n : ℂ) + a‖ ^ q)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hxpow (by positivity)
      _ = ((n.centralBinom : ℝ) / 4 ^ n) * (‖(n : ℂ) + a‖ ^ q)⁻¹ := mul_one _
      _ ≤ ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (4 * ((n : ℝ) + 1) ^ (-(1 : ℝ))) :=
          mul_le_mul hcb hinv_le (by positivity) (by positivity)
      _ = 4 * (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 : ℝ))) := by ring
      _ = 4 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.rpow_add (by positivity)]
          congr 2
          norm_num
  have hsum_eq : ∑' n : ℕ, OMA.S_arxiv_2512_18121.aperyCoefficient a q n * x ^ n =
      Gamma a ^ q * regularizedHGFun
        ((1 / 2 : ℂ) ::ₘ Multiset.replicate q a) (Multiset.replicate q (a + 1)) x := by
    unfold regularizedHGFun FormalMultilinearSeries.sum regularizedHGFunSeries
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [← term_eq a x q n ha]
  rw [← hsum_eq]
  exact hsumm.hasSum
