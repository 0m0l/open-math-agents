import OMAStatements.S_mo_380801
import Mathlib

namespace OMA.S_mo_380801

open MeasureTheory Filter Topology

private def rsPair : ℕ → (ℕ → ℝ) × (ℕ → ℝ)
  | 0 => (fun n => if n = 0 then 1 else 0, fun n => if n = 0 then 1 else 0)
  | k + 1 =>
    let p := rsPair k
    (fun n => if n < 2 ^ k then p.1 n else p.2 (n - 2 ^ k),
     fun n => if n < 2 ^ k then p.1 n else -p.2 (n - 2 ^ k))

private lemma rsPair_sq_eq_one : ∀ k n, n < 2 ^ k →
    (rsPair k).1 n * (rsPair k).1 n = 1 ∧ (rsPair k).2 n * (rsPair k).2 n = 1
  | 0, n, hn => by
    have hn0 : n = 0 := by omega
    subst hn0
    simp [rsPair]
  | k + 1, n, hn => by
    simp only [rsPair]
    by_cases hlt : n < 2 ^ k
    · simp only [hlt, ite_true]
      have ih := rsPair_sq_eq_one k n hlt
      exact ⟨ih.1, ih.1⟩
    · simp only [hlt, ite_false]
      have hsub : n - 2 ^ k < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have ih := rsPair_sq_eq_one k (n - 2 ^ k) hsub
      exact ⟨ih.2, by nlinarith [ih.2]⟩

private lemma rsPair_stable {k m n : ℕ} (hkm : k ≤ m) (hn : n < 2 ^ k) :
    (rsPair m).1 n = (rsPair k).1 n := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have hlt : n < 2 ^ m := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hkm)
    simp only [rsPair, hlt, ite_true]
    exact ih

private def eps (n : ℕ) : ℝ := (rsPair (n + 1)).1 n

private lemma rsPair_eq_eps {k n : ℕ} (hn : n < 2 ^ k) : (rsPair k).1 n = eps n := by
  have h1 : n < 2 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self)
  by_cases hle : k ≤ n + 1
  · exact (rsPair_stable hle hn).symm
  · exact rsPair_stable (by omega) h1

private lemma eps_sq (n : ℕ) : eps n * eps n = 1 := by
  have h1 : n < 2 ^ (n + 1) := lt_trans (Nat.lt_succ_self n) (Nat.lt_two_pow_self)
  exact (rsPair_sq_eq_one (n + 1) n h1).1

private lemma abs_eps (n : ℕ) : |eps n| = 1 := by
  have h := eps_sq n
  have h2 : |eps n| * |eps n| = 1 := by rw [← abs_mul, h, abs_one]
  nlinarith [abs_nonneg (eps n)]

private lemma char_zero (t : ℝ) : char 0 t = 1 := by
  simp [char]

private lemma char_add (m n : ℤ) (t : ℝ) : char (m + n) t = char m t * char n t := by
  rw [char, char, char, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_char (n : ℤ) (t : ℝ) : ‖char n t‖ = 1 := by
  rw [char]
  have h : (-(2 * Real.pi * (n : ℂ) * (t : ℂ)) * Complex.I) =
      ((-(2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma char_one_eq_one (n : ℤ) : char n 1 = 1 := by
  rw [char]
  simp only [Complex.ofReal_one, mul_one]
  have h : (-(2 * Real.pi * (n : ℂ)) * Complex.I) =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma char_zero_pt (n : ℤ) : char n 0 = 1 := by
  simp [char]

private lemma continuous_char (n : ℤ) : Continuous (char n) := by
  unfold char
  fun_prop

private lemma integral_char (n : ℤ) :
    (∫ t in (0 : ℝ)..1, char n t) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [char_zero]
  · simp only [hn, ite_false]
    let c : ℂ := -(2 * Real.pi * (n : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      simp only [c, neg_ne_zero, mul_ne_zero_iff]
      refine ⟨⟨⟨by norm_num, Complex.ofReal_ne_zero.2 Real.pi_ne_zero⟩,
        Int.cast_ne_zero.2 hn⟩, Complex.I_ne_zero⟩
    let F : ℝ → ℂ := fun t => char n t / c
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (char n t) t := by
      intro t _
      have harg : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have hexp : HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t :=
        harg.cexp
      have hfun : (fun s : ℝ => char n s) = fun s : ℝ => Complex.exp (c * (s : ℂ)) := by
        ext s
        simp only [char, c]
        congr 1
        ring
      have hF : F = fun s : ℝ => Complex.exp (c * (s : ℂ)) / c := by
        ext s
        simp only [F, hfun]
      rw [hF, show char n t = Complex.exp (c * (t : ℂ)) from congrFun hfun t]
      simpa [mul_div_cancel_right₀ _ hc] using hexp.div_const c
    have hint : IntervalIntegrable (char n) volume (0 : ℝ) 1 :=
      (continuous_char n).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F, char_one_eq_one, char_zero_pt]

private noncomputable def polyP (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (2 ^ k), ((rsPair k).1 n : ℂ) * char (n : ℤ) t

private noncomputable def polyQ (k : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (2 ^ k), ((rsPair k).2 n : ℂ) * char (n : ℤ) t

private lemma poly_succ (k : ℕ) (t : ℝ) :
    polyP (k + 1) t = polyP k t + char (2 ^ k : ℤ) t * polyQ k t ∧
    polyQ (k + 1) t = polyP k t - char (2 ^ k : ℤ) t * polyQ k t := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  constructor
  · simp only [polyP, polyQ, hpow, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_range] at hn
      simp [rsPair, hn]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      have hnot : ¬ (2 ^ k + n < 2 ^ k) := by omega
      simp only [rsPair, hnot, ite_false, Nat.add_sub_cancel_left]
      have hchar : char ((2 ^ k + n : ℕ) : ℤ) t = char (2 ^ k : ℤ) t * char (n : ℤ) t := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, char_add]
      rw [hchar]
      ring
  · simp only [polyP, polyQ, hpow, Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_range] at hn
      simp [rsPair, hn]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      have hnot : ¬ (2 ^ k + n < 2 ^ k) := by omega
      simp only [rsPair, hnot, ite_false, Nat.add_sub_cancel_left, Complex.ofReal_neg]
      have hchar : char ((2 ^ k + n : ℕ) : ℤ) t = char (2 ^ k : ℤ) t * char (n : ℤ) t := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, char_add]
      rw [hchar]
      ring

private lemma complex_parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

private lemma poly_norm_sq (k : ℕ) (t : ℝ) :
    ‖polyP k t‖ ^ 2 + ‖polyQ k t‖ ^ 2 = (2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero =>
    simp [polyP, polyQ, rsPair, char_zero]
    norm_num
  | succ k ih =>
    obtain ⟨hP, hQ⟩ := poly_succ k t
    rw [hP, hQ, complex_parallelogram, norm_mul, norm_char, one_mul, ih]
    ring

private lemma norm_polyP_le (k : ℕ) (t : ℝ) :
    ‖polyP (4 * k) t‖ ≤ 2 * (2 : ℝ) ^ (2 * k) := by
  have hsq : ‖polyP (4 * k) t‖ ^ 2 ≤ (2 * (2 : ℝ) ^ (2 * k)) ^ 2 := by
    have h1 := poly_norm_sq (4 * k) t
    have h2 : 0 ≤ ‖polyQ (4 * k) t‖ ^ 2 := sq_nonneg _
    have h3 : (2 : ℝ) ^ (4 * k + 1) ≤ (2 * (2 : ℝ) ^ (2 * k)) ^ 2 := by
      have h4 : (2 * (2 : ℝ) ^ (2 * k)) ^ 2 = 2 * (2 : ℝ) ^ (4 * k + 1) := by
        rw [mul_pow, ← pow_mul]
        have : 2 * k * 2 = 4 * k := by ring
        rw [this, pow_succ]
        ring
      rw [h4]
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * k + 1) := by positivity
      linarith
    linarith
  nlinarith [norm_nonneg (polyP (4 * k) t), show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * k) by positivity]

private noncomputable def cSeq (n : ℤ) : ℂ :=
  if 0 ≤ n then (eps n.toNat : ℂ) / ((n.toNat.sqrt.sqrt + 1 : ℕ) : ℂ) else 0

private lemma norm_cSeq_le_one (n : ℤ) : ‖cSeq n‖ ≤ 1 := by
  unfold cSeq
  split_ifs with h
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_eps, Complex.norm_natCast]
    have hge : (1 : ℝ) ≤ ((n.toNat.sqrt.sqrt + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    rw [div_le_one (by linarith)]
    exact hge
  · simp

private noncomputable def phiSeq (m : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.range m, cSeq (k : ℤ) * char (-(k : ℤ)) t

private lemma continuous_phiSeq (m : ℕ) : Continuous (phiSeq m) := by
  unfold phiSeq
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_char _)

private lemma coeff_phiSeq (m : ℕ) (n : ℤ) :
    coeff (phiSeq m) n = if 0 ≤ n ∧ n < m then cSeq n else 0 := by
  unfold coeff phiSeq
  simp only [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.range m,
        (∫ t in (0 : ℝ)..1, char n t * (cSeq (k : ℤ) * char (-(k : ℤ)) t)) =
          if n = (k : ℤ) then cSeq (k : ℤ) else 0 := by
      intro k _
      have hrew : (fun t : ℝ => char n t * (cSeq (k : ℤ) * char (-(k : ℤ)) t)) =
          fun t : ℝ => cSeq (k : ℤ) * char (n - (k : ℤ)) t := by
        ext t
        rw [sub_eq_add_neg, char_add]
        ring
      rw [hrew, intervalIntegral.integral_const_mul, integral_char]
      by_cases hnk : n = (k : ℤ)
      · simp [hnk]
      · have hsub : n - (k : ℤ) ≠ 0 := sub_ne_zero.2 hnk
        simp [hnk, hsub]
    rw [Finset.sum_congr rfl hterm]
    by_cases hcond : 0 ≤ n ∧ n < m
    · simp only [hcond]
      have hmem : n.toNat ∈ Finset.range m := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single n.toNat]
      · have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hcond.1
        simp [hcast]
      · intro k _ hk
        have hne : n ≠ (k : ℤ) := by omega
        simp [hne]
      · intro hnot; exact absurd hmem hnot
    · simp only [hcond, ite_false]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hne : n ≠ (k : ℤ) := by omega
      simp [hne]
  · intro k _
    exact ((continuous_char n).mul (continuous_const.mul (continuous_char _))).intervalIntegrable 0 1

private lemma integral_div_one_sub_char_of_lt_one (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)) = z ^ k := by
  have hsum_fn : ∀ t : ℝ, HasSum (fun n : ℕ => char (-(k : ℤ)) t * (char 1 t * z) ^ n)
      (char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
    intro t
    have hnorm : ‖char 1 t * z‖ < 1 := by rw [norm_mul, norm_char, one_mul]; exact hz
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one hnorm).mul_left _
  have htsum_eq : (fun t : ℝ => char (-(k : ℤ)) t / (1 - char 1 t * z)) =
      fun t : ℝ => ∑' n : ℕ, char (-(k : ℤ)) t * (char 1 t * z) ^ n := by
    ext t; exact (hsum_fn t).tsum_eq.symm
  rw [htsum_eq, intervalIntegral.integral_of_le zero_le_one]
  have hswap : (∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, char (-(k : ℤ)) t * (char 1 t * z) ^ n) =
      ∑' n : ℕ, ∫ t in Set.Ioc (0 : ℝ) 1, char (-(k : ℤ)) t * (char 1 t * z) ^ n := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm]
    · intro n
      have hcont : Continuous (fun t : ℝ => char (-(k : ℤ)) t * (char 1 t * z) ^ n) :=
        (continuous_char _).mul (((continuous_char 1).mul continuous_const).pow n)
      exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
        (summable_geometric_of_lt_one (norm_nonneg z) hz)
      · exact integral_nonneg (fun _ => norm_nonneg _)
      · rw [← intervalIntegral.integral_of_le zero_le_one]
        have hcont : Continuous (fun t : ℝ => ‖char (-(k : ℤ)) t * (char 1 t * z) ^ n‖) :=
          ((continuous_char _).mul (((continuous_char 1).mul continuous_const).pow n)).norm
        have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (hcont.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1)
          (fun t _ => by
            rw [norm_mul, norm_char, one_mul, norm_pow, norm_mul, norm_char, one_mul])
        simpa using hle
  rw [hswap]
  have hterm : ∀ n : ℕ, (∫ t in Set.Ioc (0 : ℝ) 1, char (-(k : ℤ)) t * (char 1 t * z) ^ n) =
      if n = k then z ^ k else 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hpow : ∀ t : ℝ, char (-(k : ℤ)) t * (char 1 t * z) ^ n =
        z ^ n * char ((n : ℤ) - (k : ℤ)) t := by
      intro t
      have hcpow : (char 1 t) ^ n = char (n : ℤ) t := by
        induction n with
        | zero => simp [char_zero]
        | succ m ih =>
          rw [pow_succ, ih, Nat.cast_succ, char_add]
      rw [mul_pow, hcpow, sub_eq_add_neg, char_add]
      ring
    simp_rw [hpow, intervalIntegral.integral_const_mul, integral_char]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hsub : (n : ℤ) - (k : ℤ) ≠ 0 := by omega
      simp [hnk, hsub]
  simp_rw [hterm]
  rw [tsum_eq_single k]
  · simp
  · intro n hn; simp [hn]

private lemma integral_div_one_sub_char_of_gt_one (k : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    (∫ t in (0 : ℝ)..1, char (-(k : ℤ)) t / (1 - char 1 t * z)) = 0 := by
  have hz0 : z ≠ 0 := by
    intro h; simp [h] at hz; linarith
  have hinv_lt : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hz
  have hsum_fn : ∀ t : ℝ,
      HasSum (fun n : ℕ => -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n))
        (char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
    intro t
    have hnorm : ‖char (-1) t * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_char, one_mul]; exact hinv_lt
    have hinv_char : char 1 t * char (-1) t = 1 := by
      rw [← char_add]; simp [char_zero]
    have hden2 : 1 - char (-1) t * z⁻¹ ≠ 0 := by
      intro h0
      have h1 : char (-1) t * z⁻¹ = 1 := (sub_eq_zero.1 h0).symm
      have h2 := congrArg norm h1
      rw [norm_mul, norm_char, one_mul, norm_one] at h2
      linarith
    have hden_eq : 1 - char 1 t * z = -(char 1 t * z * (1 - char (-1) t * z⁻¹)) := by
      calc
        1 - char 1 t * z = char 1 t * char (-1) t * (z * z⁻¹) - char 1 t * z := by
          rw [hinv_char, mul_inv_cancel₀ hz0, one_mul]
        _ = -(char 1 t * z * (1 - char (-1) t * z⁻¹)) := by ring
    have hinv_c : (char 1 t)⁻¹ = char (-1) t := inv_eq_of_mul_eq_one_right hinv_char
    have halg : char (-(k : ℤ)) t / (1 - char 1 t * z) =
        -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (1 - char (-1) t * z⁻¹)⁻¹) := by
      rw [hden_eq, div_eq_mul_inv, inv_neg, mul_neg, mul_inv, mul_inv, hinv_c]
      ring
    rw [halg]
    exact ((hasSum_geometric_of_norm_lt_one hnorm).mul_left _).neg
  have htsum_eq : (fun t : ℝ => char (-(k : ℤ)) t / (1 - char 1 t * z)) =
      fun t : ℝ => ∑' n : ℕ, -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n) := by
    ext t; exact (hsum_fn t).tsum_eq.symm
  rw [htsum_eq, intervalIntegral.integral_of_le zero_le_one]
  have hswap :
      (∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ,
        -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n)) =
      ∑' n : ℕ, ∫ t in Set.Ioc (0 : ℝ) 1,
        -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n) := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm]
    · intro n
      have hcont : Continuous (fun t : ℝ =>
          -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n)) :=
        ((((continuous_char _).mul (continuous_char _)).mul continuous_const).mul
          (((continuous_char _).mul continuous_const).pow n)).neg
      exact (hcont.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
        ((summable_geometric_of_lt_one (norm_nonneg z⁻¹) hinv_lt).mul_left ‖z⁻¹‖)
      · exact integral_nonneg (fun _ => norm_nonneg _)
      · rw [← intervalIntegral.integral_of_le zero_le_one]
        have hcont : Continuous (fun t : ℝ =>
            ‖-(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n)‖) :=
          ((((continuous_char _).mul (continuous_char _)).mul continuous_const).mul
            (((continuous_char _).mul continuous_const).pow n)).neg.norm
        have hle := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
          (hcont.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1)
          (fun t _ => by
            rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_char, norm_char, one_mul, one_mul,
              norm_pow, norm_mul, norm_char, one_mul])
        simpa using hle
  rw [hswap]
  have hterm : ∀ n : ℕ, (∫ t in Set.Ioc (0 : ℝ) 1,
      -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n)) = 0 := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hpow : ∀ t : ℝ,
        -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-1) t * z⁻¹) ^ n) =
          (-(z⁻¹ * z⁻¹ ^ n)) * char (-((k + n + 1 : ℕ) : ℤ)) t := by
      intro t
      have hcpow : (char (-1) t) ^ n = char (-(n : ℤ)) t := by
        induction n with
        | zero => simp [char_zero]
        | succ m ih =>
          rw [pow_succ, ih, ← char_add]
          congr 1; push_cast; ring
      rw [mul_pow, hcpow]
      have hmul : char (-(k : ℤ)) t * char (-1) t * char (-(n : ℤ)) t =
          char (-((k + n + 1 : ℕ) : ℤ)) t := by
        rw [← char_add, ← char_add]
        congr 1; push_cast; ring
      calc
        -(char (-(k : ℤ)) t * char (-1) t * z⁻¹ * (char (-(n : ℤ)) t * z⁻¹ ^ n))
            = -(z⁻¹ * z⁻¹ ^ n) * (char (-(k : ℤ)) t * char (-1) t * char (-(n : ℤ)) t) := by ring
        _ = -(z⁻¹ * z⁻¹ ^ n) * char (-((k + n + 1 : ℕ) : ℤ)) t := by rw [hmul]
    simp_rw [hpow, intervalIntegral.integral_const_mul, integral_char]
    have hne : -((k + n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  simp_rw [hterm]
  exact tsum_zero

private lemma cauchyT_one_phiSeq_lt (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    cauchyT 1 (phiSeq m) z = ∑ k ∈ Finset.range m, cSeq (k : ℤ) * z ^ k := by
  unfold cauchyT phiSeq
  simp only [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [show (fun t : ℝ => cSeq (k : ℤ) * char (-(k : ℤ)) t / (1 - char 1 t * z)) =
      fun t : ℝ => cSeq (k : ℤ) * (char (-(k : ℤ)) t / (1 - char 1 t * z)) by ext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_div_one_sub_char_of_lt_one k hz]
  · intro k _
    have hcont : Continuous (fun t : ℝ => cSeq (k : ℤ) * char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
      refine (continuous_const.mul (continuous_char _)).div
        (continuous_const.sub ((continuous_char 1).mul continuous_const)) (fun t => ?_)
      intro h0
      have h1 : char 1 t * z = 1 := (sub_eq_zero.1 h0).symm
      have h2 := congrArg norm h1
      rw [norm_mul, norm_char, one_mul, norm_one] at h2
      linarith
    exact hcont.intervalIntegrable 0 1

private lemma cauchyT_one_phiSeq_gt (m : ℕ) {z : ℂ} (hz : 1 < ‖z‖) :
    cauchyT 1 (phiSeq m) z = 0 := by
  unfold cauchyT phiSeq
  simp only [Complex.ofReal_one, Complex.cpow_one, Finset.sum_div]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [show (fun t : ℝ => cSeq (k : ℤ) * char (-(k : ℤ)) t / (1 - char 1 t * z)) =
      fun t : ℝ => cSeq (k : ℤ) * (char (-(k : ℤ)) t / (1 - char 1 t * z)) by ext t; ring]
    rw [intervalIntegral.integral_const_mul, integral_div_one_sub_char_of_gt_one k hz, mul_zero]
  · intro k _
    have hcont : Continuous (fun t : ℝ => cSeq (k : ℤ) * char (-(k : ℤ)) t / (1 - char 1 t * z)) := by
      refine (continuous_const.mul (continuous_char _)).div
        (continuous_const.sub ((continuous_char 1).mul continuous_const)) (fun t => ?_)
      intro h0
      have h1 : char 1 t * z = 1 := (sub_eq_zero.1 h0).symm
      have h2 := congrArg norm h1
      rw [norm_mul, norm_char, one_mul, norm_one] at h2
      linarith
    exact hcont.intervalIntegrable 0 1

private lemma w_disproof :
    ¬ (∀ (ω p : ℝ) (φ : ℕ → ℝ → ℂ) (c : ℤ → ℂ) (f g : ℂ → ℂ),
        0 < ω → 1 < p →
        (∀ m, MemLp (φ m) (ENNReal.ofReal p) (volume.restrict (Set.Ioc (0 : ℝ) 1))) →
        (∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
          TendstoUniformlyOn (fun m z => cauchyT ω (φ m) z) f atTop K) →
        (∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
          TendstoUniformlyOn (fun m z => cauchyT ω (φ m) z) g atTop K) →
        (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖c n - coeff (φ m) n‖ ≤ ε) →
        ∃ (ν : Measure ℝ) (h : ℝ → ℂ), IsFiniteMeasure ν ∧ Integrable h ν ∧
          ∀ n : ℤ, c n = ∫ t, char n t * h t ∂ν) := by
  intro hmain
  let fLim : ℂ → ℂ := fun z => ∑' k : ℕ, cSeq (k : ℤ) * z ^ k
  have hmemLp : ∀ m : ℕ,
      MemLp (phiSeq m) (ENNReal.ofReal 2) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro m
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn (continuous_phiSeq m).continuousOn
    refine MemLp.of_bound (continuous_phiSeq m).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t ⟨ht.1.le, ht.2⟩
  have hunif_in : ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball 0 1 →
      TendstoUniformlyOn (fun m z => cauchyT 1 (phiSeq m) z) fLim atTop K := by
    intro K hKcomp hKsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall fun _ _ h => h.elim
    · obtain ⟨z₀, hz₀K, hz₀max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      let r : ℝ := ‖z₀‖
      have hr0 : 0 ≤ r := norm_nonneg z₀
      have hr1 : r < 1 := by
        have := hKsub hz₀K
        simpa [Metric.mem_ball, dist_zero_right] using this
      have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0 hr1
      have htail : Tendsto (fun m : ℕ => ∑' k : ℕ, r ^ (k + m)) atTop (𝓝 0) := by
        have h1 : ∀ m : ℕ, (∑' k : ℕ, r ^ (k + m)) = r ^ m * (1 - r)⁻¹ := by
          intro m
          have hpow : (fun k : ℕ => r ^ (k + m)) = fun k => r ^ m * r ^ k := by
            ext k; rw [pow_add, mul_comm]
          rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        simp_rw [h1]
        simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (1 - r)⁻¹
      obtain ⟨M, hM⟩ := eventually_atTop.1 (htail.eventually (Iio_mem_nhds hε))
      refine eventually_atTop.2 ⟨M, fun m hm z hzK => ?_⟩
      have hz_le : ‖z‖ ≤ r := hz₀max hzK
      have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz_le hr1
      rw [cauchyT_one_phiSeq_lt m hz_lt, dist_eq_norm]
      have hsum_z : Summable (fun k : ℕ => cSeq (k : ℤ) * z ^ k) := by
        refine Summable.of_norm ?_
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hgeom
        rw [norm_mul, norm_pow]
        calc
          ‖cSeq (k : ℤ)‖ * ‖z‖ ^ k ≤ 1 * r ^ k :=
            mul_le_mul (norm_cSeq_le_one _) (pow_le_pow_left₀ (norm_nonneg z) hz_le k)
              (pow_nonneg (norm_nonneg z) k) zero_le_one
          _ = r ^ k := one_mul _
      have hsub : (∑' k : ℕ, cSeq (k : ℤ) * z ^ k) - (∑ k ∈ Finset.range m, cSeq (k : ℤ) * z ^ k) =
          ∑' k : ℕ, cSeq ((k + m : ℕ) : ℤ) * z ^ (k + m) := by
        rw [← hsum_z.sum_add_tsum_nat_add m, add_sub_cancel_left]
      rw [show fLim z - ∑ k ∈ Finset.range m, cSeq (k : ℤ) * z ^ k =
        ∑' k : ℕ, cSeq ((k + m : ℕ) : ℤ) * z ^ (k + m) from hsub]
      have hsum_shift : Summable (fun k : ℕ => ‖cSeq ((k + m : ℕ) : ℤ) * z ^ (k + m)‖) :=
        (hsum_z.norm).comp_injective (add_left_injective m)
      have hsum_rshift : Summable (fun k : ℕ => r ^ (k + m)) :=
        hgeom.comp_injective (add_left_injective m)
      have hle1 := norm_tsum_le_tsum_norm hsum_shift
      have hle2 : (∑' k : ℕ, ‖cSeq ((k + m : ℕ) : ℤ) * z ^ (k + m)‖) ≤
          ∑' k : ℕ, r ^ (k + m) := by
        refine Summable.tsum_le_tsum (fun k => ?_) hsum_shift hsum_rshift
        rw [norm_mul, norm_pow]
        calc
          ‖cSeq ((k + m : ℕ) : ℤ)‖ * ‖z‖ ^ (k + m) ≤ 1 * r ^ (k + m) :=
            mul_le_mul (norm_cSeq_le_one _) (pow_le_pow_left₀ (norm_nonneg z) hz_le _)
              (pow_nonneg (norm_nonneg z) _) zero_le_one
          _ = r ^ (k + m) := one_mul _
      exact lt_of_le_of_lt (le_trans hle1 hle2) (hM m hm)
  have hunif_out : ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 1 < ‖z‖} →
      TendstoUniformlyOn (fun m z => cauchyT 1 (phiSeq m) z) (fun _ => 0) atTop K := by
    intro K _ hKsub
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Eventually.of_forall (fun m z hz => ?_)
    rw [cauchyT_one_phiSeq_gt m (hKsub hz)]
    simpa using hε
  have hcoeff_unif : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℤ, ‖cSeq n - coeff (phiSeq m) n‖ ≤ ε := by
    intro ε hε
    let K : ℕ := Nat.ceil (1 / ε)
    refine ⟨K ^ 4, fun m hm n => ?_⟩
    rw [coeff_phiSeq]
    split_ifs with hcond
    · simp [hε.le]
    · by_cases hnn : 0 ≤ n
      · have hge_m : m ≤ n.toNat := by omega
        have hK4 : K ^ 4 ≤ n.toNat := le_trans hm hge_m
        have hsq1 : K ^ 2 ≤ n.toNat.sqrt := by
          rw [Nat.le_sqrt]
          calc
            K ^ 2 * K ^ 2 = K ^ 4 := by ring
            _ ≤ n.toNat := hK4
        have hsq2 : K ≤ n.toNat.sqrt.sqrt := by
          rw [Nat.le_sqrt]
          calc
            K * K = K ^ 2 := by ring
            _ ≤ n.toNat.sqrt := hsq1
        simp only [sub_zero, cSeq, hnn, ite_true, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_eps, Complex.norm_natCast]
        have hK_le : 1 / ε ≤ (K : ℝ) := Nat.le_ceil (1 / ε)
        have hden : (1 / ε : ℝ) ≤ ((n.toNat.sqrt.sqrt + 1 : ℕ) : ℝ) := by
          have h1 : (K : ℝ) ≤ (n.toNat.sqrt.sqrt : ℝ) := by exact_mod_cast hsq2
          push_cast
          linarith
        have hden_pos : (0 : ℝ) < ((n.toNat.sqrt.sqrt + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hden hε.le
        have h1 : ε * (1 / ε) = 1 := by field_simp [hε.ne']
        linarith
      · simp [cSeq, hnn, hε.le]
  obtain ⟨ν, h, hfin, hint, hrep⟩ :=
    hmain 1 2 phiSeq cSeq fLim (fun _ => 0) zero_lt_one (by norm_num) hmemLp hunif_in hunif_out
      hcoeff_unif
  let I : ℝ := ∫ t, ‖h t‖ ∂ν
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ k ≤ 2 * I := by
    intro k
    have hsum_eq :
        (∑ n ∈ Finset.range (2 ^ (4 * k)), ((rsPair (4 * k)).1 n : ℂ) * cSeq (n : ℤ)) =
          ∫ t, polyP (4 * k) t * h t ∂ν := by
      have h1 : ∀ n ∈ Finset.range (2 ^ (4 * k)),
          ((rsPair (4 * k)).1 n : ℂ) * cSeq (n : ℤ) =
            ∫ t, ((rsPair (4 * k)).1 n : ℂ) * char (n : ℤ) t * h t ∂ν := by
        intro n _
        rw [hrep (n : ℤ), ← integral_const_mul]
        congr 1; ext t; ring
      rw [Finset.sum_congr rfl h1, ← integral_finsetSum]
      · congr 1; ext t; simp only [polyP, Finset.sum_mul]
      · intro n _
        have hbd : ∀ t : ℝ, ‖((rsPair (4 * k)).1 n : ℂ) * char (n : ℤ) t * h t‖ ≤
            ‖((rsPair (4 * k)).1 n : ℂ)‖ * ‖h t‖ := by
          intro t
          rw [norm_mul, norm_mul, norm_char, mul_one]
        refine (hint.norm.const_mul ‖((rsPair (4 * k)).1 n : ℂ)‖).mono' ?_
          (Eventually.of_forall hbd)
        exact ((continuous_const.mul (continuous_char _)).aestronglyMeasurable).mul
          hint.aestronglyMeasurable
    have hlhs_val :
        (∑ n ∈ Finset.range (2 ^ (4 * k)), ((rsPair (4 * k)).1 n : ℂ) * cSeq (n : ℤ)) =
          Complex.ofReal (∑ n ∈ Finset.range (2 ^ (4 * k)),
            (1 : ℝ) / ((n.sqrt.sqrt + 1 : ℕ) : ℝ)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_range] at hn
      rw [rsPair_eq_eps hn]
      simp only [cSeq, Nat.cast_nonneg, ite_true, Int.toNat_natCast, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_natCast]
      rw [mul_div_assoc', ← Complex.ofReal_mul, eps_sq, Complex.ofReal_one]
    have hlhs_ge : (2 : ℝ) ^ (3 * k) ≤
        ‖∑ n ∈ Finset.range (2 ^ (4 * k)), ((rsPair (4 * k)).1 n : ℂ) * cSeq (n : ℤ)‖ := by
      rw [hlhs_val, Complex.norm_real, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ => by positivity)]
      have hterm_ge : ∀ n ∈ Finset.range (2 ^ (4 * k)),
          (1 : ℝ) / (2 : ℝ) ^ k ≤ (1 : ℝ) / ((n.sqrt.sqrt + 1 : ℕ) : ℝ) := by
        intro n hn
        rw [Finset.mem_range] at hn
        have hsq1 : n.sqrt < 2 ^ (2 * k) := by
          rw [Nat.sqrt_lt']
          calc
            n < 2 ^ (4 * k) := hn
            _ = (2 ^ (2 * k)) ^ 2 := by
              rw [← pow_mul]; congr 1; omega
        have hsq2 : n.sqrt.sqrt < 2 ^ k := by
          rw [Nat.sqrt_lt']
          calc
            n.sqrt < 2 ^ (2 * k) := hsq1
            _ = (2 ^ k) ^ 2 := by
              rw [← pow_mul]; congr 1; omega
        have hle : ((n.sqrt.sqrt + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
          have : n.sqrt.sqrt + 1 ≤ 2 ^ k := hsq2
          exact_mod_cast this
        exact one_div_le_one_div_of_le (by positivity) hle
      have hsum_ge := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_ge
      have hcalc : ((2 ^ (4 * k) : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ k) = (2 : ℝ) ^ (3 * k) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ (4 * k) = (2 : ℝ) ^ (3 * k) * (2 : ℝ) ^ k := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        have hpos : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hpos]
      linarith
    have hrhs_le : ‖∫ t, polyP (4 * k) t * h t ∂ν‖ ≤ (2 * (2 : ℝ) ^ (2 * k)) * I := by
      calc
        ‖∫ t, polyP (4 * k) t * h t ∂ν‖ ≤ ∫ t, ‖polyP (4 * k) t * h t‖ ∂ν :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t, (2 * (2 : ℝ) ^ (2 * k)) * ‖h t‖ ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hint.norm.const_mul _) (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_polyP_le k t) (norm_nonneg _)
        _ = (2 * (2 : ℝ) ^ (2 * k)) * I := integral_const_mul _ _
    rw [hsum_eq] at hlhs_ge
    have hcomb : (2 : ℝ) ^ (3 * k) ≤ (2 * (2 : ℝ) ^ (2 * k)) * I := le_trans hlhs_ge hrhs_le
    have hsplit : (2 : ℝ) ^ (3 * k) = (2 : ℝ) ^ (2 * k) * (2 : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := by positivity
    nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * I)
  have h1 : (k : ℝ) < (2 : ℝ) ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast this
  linarith [hbound k]

end OMA.S_mo_380801

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380801.main) := OMA.S_mo_380801.w_disproof
