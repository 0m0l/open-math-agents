import OMAStatements.S_mo_460610

open scoped BigOperators

namespace Mo460610

/-! ### Section 1: Additive characters, geometric sums, divisor and log bounds -/

noncomputable def eChar (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * x)

lemma norm_eChar (x : ℝ) : ‖eChar x‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_add (x y : ℝ) : eChar (x + y) = eChar x * eChar y := by
  unfold eChar; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eChar_sub (x y : ℝ) : eChar (x - y) = eChar x * (eChar y)⁻¹ := by
  rw [← div_eq_mul_inv]; unfold eChar; rw [← Complex.exp_sub]; congr 1; push_cast; ring

lemma eChar_neg (x : ℝ) : eChar (-x) = star (eChar x) := by
  unfold eChar
  change _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]
  ring

lemma eChar_zero : eChar 0 = 1 := by
  simp [eChar]

lemma eChar_int (k : ℤ) : eChar (k : ℝ) = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eChar_eq_of_sub_int {x y : ℝ} {k : ℤ} (h : x - y = k) : eChar x = eChar y := by
  have hx : x = y + k := by linarith
  rw [hx, eChar_add, eChar_int, mul_one]

lemma eChar_zmod_eq {c : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (c : ℤ)]) :
    eChar ((a : ℝ) / c) = eChar ((b : ℝ) / c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Int.modEq_iff_dvd] at h
    rcases h with ⟨k, hk⟩
    apply eChar_eq_of_sub_int (k := -k)
    have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have hk' : (b : ℝ) - a = (c : ℝ) * k := by exact_mod_cast hk
    field_simp [hc']
    push_cast; linarith

lemma eChar_nat_mul (n : ℕ) (x : ℝ) : eChar ((n : ℝ) * x) = (eChar x) ^ n := by
  induction n with
  | zero => simp [eChar_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, eChar_add, ih, pow_succ]

lemma norm_eChar_sub_one (x : ℝ) : ‖eChar x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hfac : eChar x - 1 =
      Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * (Real.sin (Real.pi * x) : ℂ)) := by
    unfold eChar
    rw [Complex.ofReal_sin, Complex.sin]
    have hcd : (2 : ℂ) * Complex.I *
        ((Complex.exp (-((Real.pi * x : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
        Complex.I * Complex.I *
          (Complex.exp (-(((Real.pi * x : ℝ) : ℂ) * Complex.I)) -
            Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I)) := by ring
    rw [hcd, Complex.I_mul_I]
    have h1 : Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((Real.pi * x : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h2 : Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((Real.pi * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination -h2 + h1
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma norm_eChar_sub_one_le (x : ℝ) : ‖eChar x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_eChar_sub_one]
  have hs : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at hs
  linarith

lemma norm_eChar_sub_le (x y : ℝ) : ‖eChar x - eChar y‖ ≤ 2 * Real.pi * |x - y| := by
  have h : eChar x - eChar y = eChar y * (eChar (x - y) - 1) := by
    rw [mul_sub, mul_one, ← eChar_add]; ring_nf
  rw [h, norm_mul, norm_eChar, one_mul]
  exact norm_eChar_sub_one_le (x - y)

lemma norm_eChar_sub_one_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖eChar x - 1‖ := by
  rw [norm_eChar_sub_one]
  have h1 : 0 ≤ Real.pi * |x| := mul_nonneg Real.pi_pos.le (abs_nonneg x)
  have h2 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin h1 h2
  have habs : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    have hnn : 0 ≤ Real.sin (Real.pi * |x|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos])
    rcases le_or_gt 0 x with hxp | hxn
    · rw [abs_of_nonneg hxp] at hnn ⊢; exact abs_of_nonneg hnn
    · rw [abs_of_neg hxn] at hnn ⊢
      rw [show Real.pi * x = -(Real.pi * (-x)) by ring, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
  rw [habs]
  have hcancel : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
    field_simp [Real.pi_ne_zero]
  linarith

lemma norm_sum_range_eChar_le (N : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.range N, eChar ((k : ℝ) * x)‖ ≤ N := by
  calc ‖∑ k ∈ Finset.range N, eChar ((k : ℝ) * x)‖
      ≤ ∑ k ∈ Finset.range N, ‖eChar ((k : ℝ) * x)‖ := norm_sum_le _ _
    _ = N := by simp [norm_eChar]

lemma norm_sum_range_eChar_le_inv (N : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) :
    ‖∑ k ∈ Finset.range N, eChar ((k : ℝ) * x)‖ ≤ 1 / (2 * |x|) := by
  have hpos : 0 < |x| := abs_pos.mpr hx0
  have hge : 4 * |x| ≤ ‖eChar x - 1‖ := norm_eChar_sub_one_ge hx
  have hne : eChar x ≠ 1 := by
    intro heq; rw [heq, sub_self, norm_zero] at hge; linarith
  have hsum : ∑ k ∈ Finset.range N, eChar ((k : ℝ) * x) = (eChar x ^ N - 1) / (eChar x - 1) := by
    simp_rw [eChar_nat_mul]
    exact geom_sum_eq hne N
  rw [hsum, norm_div]
  have hnum : ‖eChar x ^ N - 1‖ ≤ 2 := by
    calc ‖eChar x ^ N - 1‖ ≤ ‖eChar x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_eChar, one_pow, norm_one]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

lemma norm_sum_Ioc_eChar_le (a b : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.Ioc a b, eChar ((k : ℝ) * x)‖ ≤ (b - a : ℕ) := by
  calc ‖∑ k ∈ Finset.Ioc a b, eChar ((k : ℝ) * x)‖
      ≤ ∑ k ∈ Finset.Ioc a b, ‖eChar ((k : ℝ) * x)‖ := norm_sum_le _ _
    _ = (b - a : ℕ) := by simp [norm_eChar]

lemma norm_sum_Ioc_eChar_le_inv (a b : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 1 / 2) :
    ‖∑ k ∈ Finset.Ioc a b, eChar ((k : ℝ) * x)‖ ≤ 1 / (2 * |x|) := by
  have hrw : ∑ k ∈ Finset.Ioc a b, eChar ((k : ℝ) * x) =
      eChar (((a + 1 : ℕ) : ℝ) * x) * ∑ j ∈ Finset.range (b - a), eChar ((j : ℝ) * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - (a + 1)) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ioc] at hk₁ hk₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨j + (a + 1), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ioc] at hk
      rw [← eChar_add]
      congr 1
      have : ((a + 1 : ℕ) : ℝ) + ((k - (a + 1) : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast (by omega : a + 1 + (k - (a + 1)) = k)
      rw [← add_mul, this]
  rw [hrw, norm_mul, norm_eChar, one_mul]
  exact norm_sum_range_eChar_le_inv (b - a) hx0 hx

lemma sum_inv_Icc_le (N : ℕ) : ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) ≤ 1 + Real.log N := by
  cases N with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp
    | succ m ih =>
      have hrw : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hrw, Finset.sum_insert (by simp)]
      have hstep : 1 / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
        rw [Real.log_div hm1.ne' hm2.ne'] at hlog
        have hsub : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
          field_simp [hm2.ne']; push_cast; ring
        linarith
      linarith

lemma one_add_log_le_rpow {m : ℕ} (hm : 1 ≤ m) :
    1 + Real.log (m : ℝ) ≤ 128 * (m : ℝ) ^ ((1 : ℝ) / 128) := by
  have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrp : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / 128) := Real.rpow_pos_of_pos hmp _
  have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 128) :=
    Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
  have hlog := Real.log_le_sub_one_of_pos hrp
  rw [Real.log_rpow hmp] at hlog
  linarith

lemma exists_divConst : ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
    ((Nat.divisors m).card : ℝ) ≤ C * (m : ℝ) ^ ((1 : ℝ) / 128) := by
  refine ⟨(256 : ℝ) ^ (2 ^ 128 : ℕ), by positivity, ?_⟩
  intro m hm
  have hm0 : m ≠ 0 := by omega
  have hcard : (Nat.divisors m).card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
    Nat.card_divisors hm0
  have hfac : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    simp [Finsupp.prod, Nat.support_factorization]
  have hrpow : (m : ℝ) ^ ((1 : ℝ) / 128) =
      ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ((1 : ℝ) / 128) := by
    rw [hfac]
    exact (Real.finsetProd_rpow _ _ (fun p _ => pow_nonneg (Nat.cast_nonneg p) _) _).symm
  rw [hcard, Nat.cast_prod, hrpow]
  let S := m.primeFactors.filter (fun p => p < 2 ^ 128)
  have hstep : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < 2 ^ 128 then (256 : ℝ) else 1) *
          ((p : ℝ) ^ (m.factorization p)) ^ ((1 : ℝ) / 128) := by
    intro p hp
    have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    set k := m.factorization p
    rw [← Real.rpow_natCast ((p : ℝ)), ← Real.rpow_mul (by positivity)]
    split_ifs with hlt
    · have hbase : ((2 : ℝ) ^ ((k : ℝ) * (1 / 128))) ≤ (p : ℝ) ^ ((k : ℝ) * (1 / 128)) :=
        Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hexp : (k : ℝ) * (Real.log 2 / 128) + 1 ≤ (2 : ℝ) ^ ((k : ℝ) * (1 / 128)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : Real.log 2 * ((k : ℝ) * (1 / 128)) = (k : ℝ) * (Real.log 2 / 128) := by ring
        rw [this]
        exact Real.add_one_le_exp _
      have hln2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ 256 * ((k : ℝ) * (Real.log 2 / 128) + 1) := by
        push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
      nlinarith
    · push_neg at hlt
      rw [one_mul]
      have hpbig : ((2 : ℝ) ^ (128 : ℕ)) ≤ (p : ℝ) := by exact_mod_cast hlt
      have hbase : ((2 : ℝ) ^ (k : ℕ)) ≤ (p : ℝ) ^ ((k : ℝ) * (1 / 128)) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpbig (show (0 : ℝ) ≤ (k : ℝ) * (1 / 128) by positivity)
        rw [← Real.rpow_natCast (2 : ℝ) 128, ← Real.rpow_mul (by norm_num)] at h1
        have : ((128 : ℕ) : ℝ) * ((k : ℝ) * (1 / 128)) = (k : ℝ) := by push_cast; ring
        rw [this, Real.rpow_natCast] at h1
        exact h1
      have hk2 : k + 1 ≤ 2 ^ k := Nat.succ_le_of_lt Nat.lt_two_pow_self
      exact le_trans (by exact_mod_cast hk2) hbase
  calc ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ m.primeFactors, ((if p < 2 ^ 128 then (256 : ℝ) else 1) *
          ((p : ℝ) ^ (m.factorization p)) ^ ((1 : ℝ) / 128)) :=
        Finset.prod_le_prod (fun _ _ => by positivity) hstep
    _ = (∏ p ∈ m.primeFactors, (if p < 2 ^ 128 then (256 : ℝ) else 1)) *
          ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ((1 : ℝ) / 128) :=
        Finset.prod_mul_distrib
    _ ≤ (256 : ℝ) ^ (2 ^ 128 : ℕ) * ∏ p ∈ m.primeFactors, ((p : ℝ) ^ (m.factorization p)) ^ ((1 : ℝ) / 128) := by
        gcongr
        rw [← Finset.prod_filter_mul_prod_filter_not m.primeFactors (fun p => p < 2 ^ 128)]
        have h1 : ∏ p ∈ m.primeFactors with p < 2 ^ 128, (if p < 2 ^ 128 then (256 : ℝ) else 1) =
            (256 : ℝ) ^ (m.primeFactors.filter (fun p => p < 2 ^ 128)).card := by
          rw [Finset.prod_congr rfl (fun p hp => if_pos (Finset.mem_filter.mp hp).2), Finset.prod_const]
        have h2 : ∏ p ∈ m.primeFactors with ¬p < 2 ^ 128, (if p < 2 ^ 128 then (256 : ℝ) else 1) = 1 := by
          rw [Finset.prod_congr rfl (fun p hp => if_neg (Finset.mem_filter.mp hp).2), Finset.prod_const_one]
        rw [h1, h2, mul_one]
        refine pow_le_pow_right₀ (by norm_num) ?_
        calc (m.primeFactors.filter (fun p => p < 2 ^ 128)).card
            ≤ (Finset.range (2 ^ 128)).card :=
              Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
          _ = 2 ^ 128 := Finset.card_range _

noncomputable def divConst : ℝ := exists_divConst.choose

lemma divConst_pos : 0 < divConst := exists_divConst.choose_spec.1

lemma card_divisors_le_rpow {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.divisors m).card : ℝ) ≤ divConst * (m : ℝ) ^ ((1 : ℝ) / 128) :=
  exists_divConst.choose_spec.2 hm

/-! ### Section 2: Elementary 4th-moment bound on Kloosterman sums `S(a, a; c)` -/

noncomputable def invZ (x : ℤ) (c : ℕ) : ℕ :=
  ((x : ZMod c)⁻¹).val

lemma natCast_natAbs_real (c : ℤ) : (c.natAbs : ℝ) = |(c : ℝ)| := by
  rcases le_or_gt 0 c with h | h
  · have hz := congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg h)
    rw [Int.cast_natCast] at hz
    rw [hz, abs_of_nonneg (by exact_mod_cast h)]
  · have hz := congrArg (fun z : ℤ => (z : ℝ)) (Int.ofNat_natAbs_of_nonpos h.le)
    rw [Int.cast_natCast, Int.cast_neg] at hz
    rw [hz, abs_of_neg (Int.cast_lt_zero.mpr h)]

lemma eChar_eq_one_iff (x : ℝ) : eChar x = 1 ↔ ∃ k : ℤ, x = k := by
  constructor
  · intro h1
    unfold eChar at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨k, hk⟩
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hk' : (x : ℂ) = (k : ℂ) :=
      mul_left_cancel₀ hpi (by calc (2 : ℂ) * Real.pi * Complex.I * x = k * (2 * Real.pi * Complex.I) := hk
        _ = (2 : ℂ) * Real.pi * Complex.I * k := by ring)
    exact ⟨k, by exact_mod_cast hk'⟩
  · rintro ⟨k, rfl⟩; exact eChar_int k

lemma sum_moebius_divisors_eq (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  have hlhs : (∑ x ∈ n.divisorsAntidiagonal,
      ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    have hcongr : ∀ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ArithmeticFunction.moebius x.1 := by
      intro x hx
      have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (by rw [Nat.mem_divisorsAntidiagonal.mp hx |>.1]; omega)
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hx2]
    rw [Finset.sum_congr rfl hcongr]
    exact Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.moebius d)
  have hz : (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = if n = 1 then (1 : ℤ) else 0 := by
    rwa [← hlhs]
  have hc : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) := by push_cast; rfl
  rw [hc, hz]; split_ifs <;> simp

lemma coprime_mod_left {x m : ℕ} : Nat.Coprime (x % m) m ↔ Nat.Coprime x m := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]

lemma zmod_isUnit_of_isCoprime {c : ℕ} {x : ℤ} (hx : IsCoprime x (c : ℤ)) :
    IsUnit (x : ZMod c) := by
  rcases hx with ⟨u, v, huv⟩
  refine IsUnit.of_mul_eq_one (u : ZMod c) ?_
  have := congrArg (fun z : ℤ => (z : ZMod c)) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero, Int.cast_one] at this
  rwa [mul_comm]

lemma zmod_isUnit_of_coprime {c x : ℕ} (hx : Nat.Coprime x c) : IsUnit (x : ZMod c) := by
  simpa using zmod_isUnit_of_isCoprime (c := c) (x := (x : ℤ)) hx.isCoprime

lemma zmod_mul_invZ {c : ℕ} [NeZero c] {x : ℤ} (hx : IsCoprime x (c : ℤ)) :
    (x : ZMod c) * ((invZ x c : ℕ) : ZMod c) = 1 := by
  unfold invZ
  rw [ZMod.natCast_zmod_val]
  exact ZMod.mul_inv_of_unit (x : ZMod c) (zmod_isUnit_of_isCoprime hx)

noncomputable def kSum (a b : ℤ) (c : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
    eChar (((a * (x : ℤ) + b * (invZ (x : ℤ) c : ℤ) : ℤ) : ℝ) / c)

lemma kSum_eq_sum_units (a b : ℤ) (c : ℕ) [NeZero c] :
    kSum a b c = ∑ u : (ZMod c)ˣ,
      eChar (((a * ((u : ZMod c).val : ℤ) + b * (((↑u⁻¹ : ZMod c).val : ℕ) : ℤ) : ℤ) : ℝ) / c) := by
  unfold kSum
  refine (Finset.sum_bij (fun (u : (ZMod c)ˣ) _ => (u : ZMod c).val) ?_ ?_ ?_ ?_).symm
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩
  · intro u₁ _ u₂ _ h
    exact Units.ext (ZMod.val_injective c h)
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxr, hxc⟩
    refine ⟨ZMod.unitOfCoprime x hxc, Finset.mem_univ _, ?_⟩
    simp [ZMod.coe_unitOfCoprime, Nat.mod_eq_of_lt (Finset.mem_range.mp hxr)]
  · intro u _
    congr 4
    unfold invZ
    simp

lemma kSum_scale (a b : ℤ) (c : ℕ) [NeZero c] (v : (ZMod c)ˣ) :
    kSum (a * ((v : ZMod c).val : ℤ)) (b * (((↑v⁻¹ : ZMod c).val : ℕ) : ℤ)) c = kSum a b c := by
  rw [kSum_eq_sum_units, kSum_eq_sum_units]
  refine Fintype.sum_equiv (Equiv.mulLeft v) _ _ (fun u => ?_)
  apply eChar_zmod_eq
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  simp [ZMod.natCast_zmod_val, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]

lemma sum_zmod_eChar {c : ℕ} [NeZero c] (z : ZMod c) :
    ∑ t : ZMod c, eChar ((((t.val * z.val : ℕ) : ℤ) : ℝ) / c) = if z = 0 then (c : ℂ) else 0 := by
  split_ifs with hz
  · subst hz; simp [ZMod.val_zero, eChar_zero]
  · have hne : eChar ((z.val : ℝ) / c) ≠ 1 := by
      intro h1
      have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz ((ZMod.val_eq_zero z).mp h0))
      have hlt : z.val < c := ZMod.val_lt z
      unfold eChar at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcp : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne c))
      have hk' : ((z.val : ℝ) / c : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc (2 : ℂ) * Real.pi * Complex.I * ((z.val : ℝ) / c : ℂ)
            = 2 * Real.pi * Complex.I * (((z.val : ℝ) / c : ℝ) : ℂ) := by push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
      have hkr : (z.val : ℝ) / c = (k : ℝ) := by exact_mod_cast hk'
      have h0k : (0 : ℝ) < (k : ℝ) := by rw [← hkr]; exact div_pos (Nat.cast_pos.mpr hpos) hcp
      have hk1 : (k : ℝ) < 1 := by rw [← hkr]; rw [div_lt_one hcp]; exact_mod_cast hlt
      have : (0 : ℤ) < k := by exact_mod_cast h0k
      have : k < 1 := by exact_mod_cast hk1
      omega
    have hbij : ∑ t : ZMod c, eChar ((((t.val * z.val : ℕ) : ℤ) : ℝ) / c) =
        ∑ j ∈ Finset.range c, (eChar ((z.val : ℝ) / c)) ^ j := by
      refine (Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod c)) ?_ ?_ ?_ ?_).symm
      · intro j _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ h
        have hv := congrArg ZMod.val h
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj₁),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hj₂)] using hv
      · intro t _
        exact ⟨t.val, Finset.mem_range.mpr (ZMod.val_lt t), ZMod.natCast_zmod_val t⟩
      · intro j hj
        rw [← eChar_nat_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
        congr 1; push_cast; ring
    rw [hbij, geom_sum_eq hne]
    have hpow : eChar ((z.val : ℝ) / c) ^ c = 1 := by
      rw [← eChar_nat_mul]
      have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
      have : (c : ℝ) * ((z.val : ℝ) / c) = ((z.val : ℤ) : ℝ) := by field_simp [hc0]; simp
      rw [this, eChar_int]
    rw [hpow, sub_self, zero_div]

lemma fourth_moment_kSum (c : ℕ) [NeZero c] :
    ∑ u : ZMod c, ∑ v : ZMod c, ‖kSum (u.val : ℤ) (v.val : ℤ) c‖ ^ 4 =
      (c : ℝ) ^ 2 * ((Finset.univ.filter (fun q : (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ =>
        (q.1 : ZMod c) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
        (↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ = ↑q.2.2.1⁻¹ + ↑q.2.2.2⁻¹)).card : ℝ) := by
  have hcast : ∀ z : ℂ, ((‖z‖ ^ 4 : ℝ) : ℂ) = z * z * star z * star z := by
    intro z
    have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      change _ = z * (starRingEnd ℂ) z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have : ((‖z‖ ^ 4 : ℝ) : ℂ) = ((‖z‖ ^ 2 : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, h2]; ring
  apply Complex.ofReal_injective
  have hl : ∀ u v : ZMod c, ((‖kSum (u.val : ℤ) (v.val : ℤ) c‖ ^ 4 : ℝ) : ℂ) =
      kSum (u.val : ℤ) (v.val : ℤ) c * kSum (u.val : ℤ) (v.val : ℤ) c *
      star (kSum (u.val : ℤ) (v.val : ℤ) c) * star (kSum (u.val : ℤ) (v.val : ℤ) c) :=
    fun u v => hcast _
  have hlhs : (((∑ u : ZMod c, ∑ v : ZMod c, ‖kSum (u.val : ℤ) (v.val : ℤ) c‖ ^ 4 : ℝ)) : ℂ) =
      ∑ u : ZMod c, ∑ v : ZMod c,
        kSum (u.val : ℤ) (v.val : ℤ) c * kSum (u.val : ℤ) (v.val : ℤ) c *
        star (kSum (u.val : ℤ) (v.val : ℤ) c) * star (kSum (u.val : ℤ) (v.val : ℤ) c) := by
    simp only [Complex.ofReal_sum, hl]
  rw [hlhs, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast]
  simp_rw [kSum_eq_sum_units, star_sum, ← eChar_neg]
  let S := Finset.univ.filter (fun q : (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ =>
    (q.1 : ZMod c) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
    (↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ = ↑q.2.2.1⁻¹ + ↑q.2.2.2⁻¹)
  have hprod4 : ∀ u v : ZMod c,
      (∑ x : (ZMod c)ˣ, eChar (((↑u.val * ↑(x : ZMod c).val + ↑v.val * ↑(↑x⁻¹ : ZMod c).val : ℤ) : ℝ) / ↑c)) *
      (∑ x : (ZMod c)ˣ, eChar (((↑u.val * ↑(x : ZMod c).val + ↑v.val * ↑(↑x⁻¹ : ZMod c).val : ℤ) : ℝ) / ↑c)) *
      (∑ x : (ZMod c)ˣ, eChar (-(((↑u.val * ↑(x : ZMod c).val + ↑v.val * ↑(↑x⁻¹ : ZMod c).val : ℤ) : ℝ) / ↑c))) *
      (∑ x : (ZMod c)ˣ, eChar (-(((↑u.val * ↑(x : ZMod c).val + ↑v.val * ↑(↑x⁻¹ : ZMod c).val : ℤ) : ℝ) / ↑c))) =
      ∑ q : (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ,
        eChar ((((u.val * ((q.1 : ZMod c) + q.2.1 - q.2.2.1 - q.2.2.2).val : ℕ) : ℤ) : ℝ) / c) *
        eChar ((((v.val * ((↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ - ↑q.2.2.1⁻¹ - ↑q.2.2.2⁻¹).val : ℕ) : ℤ) : ℝ) / c) := by
    intro u v
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have h4mul : ∀ (A B C D : (ZMod c)ˣ → ℂ),
        (∑ x, A x) * (∑ x, B x) * (∑ x, C x) * (∑ x, D x) =
        ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, A x₁ * B x₂ * C x₃ * D x₄ := fun A B C D => by
      have h12 : (∑ x, A x) * (∑ x, B x) = ∑ x₁, ∑ x₂, A x₁ * B x₂ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      have h123 : (∑ x₁, ∑ x₂, A x₁ * B x₂) * (∑ x₃, C x₃) =
          ∑ x₁, ∑ x₂, ∑ x₃, A x₁ * B x₂ * C x₃ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
      rw [h12, h123, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    rw [h4mul]
    refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ =>
      Finset.sum_congr rfl (fun x₃ _ => Finset.sum_congr rfl (fun x₄ _ => ?_))))
    simp_rw [← eChar_add]
    have hEq :
        (((u.val : ℤ) * (x₁ : ZMod c).val + (v.val : ℤ) * (↑x₁⁻¹ : ZMod c).val : ℤ) : ℝ) / c +
        (((u.val : ℤ) * (x₂ : ZMod c).val + (v.val : ℤ) * (↑x₂⁻¹ : ZMod c).val : ℤ) : ℝ) / c +
        -((((u.val : ℤ) * (x₃ : ZMod c).val + (v.val : ℤ) * (↑x₃⁻¹ : ZMod c).val : ℤ) : ℝ) / c) +
        -((((u.val : ℤ) * (x₄ : ZMod c).val + (v.val : ℤ) * (↑x₄⁻¹ : ZMod c).val : ℤ) : ℝ) / c) =
        (((u.val : ℤ) * ((x₁ : ZMod c).val + (x₂ : ZMod c).val - (x₃ : ZMod c).val - (x₄ : ZMod c).val) +
          (v.val : ℤ) * ((↑x₁⁻¹ : ZMod c).val + (↑x₂⁻¹ : ZMod c).val -
            (↑x₃⁻¹ : ZMod c).val - (↑x₄⁻¹ : ZMod c).val) : ℤ) : ℝ) / c := by
      push_cast; ring
    have hEq2 :
        ((((u.val * ((x₁ : ZMod c) + x₂ - x₃ - x₄).val : ℕ) : ℤ) : ℝ) / c) +
        ((((v.val * ((↑x₁⁻¹ : ZMod c) + ↑x₂⁻¹ - ↑x₃⁻¹ - ↑x₄⁻¹).val : ℕ) : ℤ) : ℝ) / c) =
        ((((u.val * ((x₁ : ZMod c) + x₂ - x₃ - x₄).val +
            v.val * ((↑x₁⁻¹ : ZMod c) + ↑x₂⁻¹ - ↑x₃⁻¹ - ↑x₄⁻¹).val : ℕ) : ℤ) : ℝ) / c) := by
      push_cast; ring
    rw [hEq, hEq2]
    apply eChar_zmod_eq
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp [ZMod.natCast_zmod_val]
  trans ∑ q : (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ,
      (∑ u : ZMod c, eChar ((((u.val * ((q.1 : ZMod c) + q.2.1 - q.2.2.1 - q.2.2.2).val : ℕ) : ℤ) : ℝ) / c)) *
      (∑ v : ZMod c, eChar ((((v.val * ((↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ - ↑q.2.2.1⁻¹ - ↑q.2.2.2⁻¹).val : ℕ) : ℤ) : ℝ) / c))
  · simp_rw [hprod4]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp_rw [sum_zmod_eChar, sub_eq_zero]
    have hcond : ∀ q : (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ,
        ((q.1 : ZMod c) + q.2.1 - q.2.2.1 = q.2.2.2 ↔ (q.1 : ZMod c) + q.2.1 = q.2.2.1 + q.2.2.2) ∧
        ((↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ - ↑q.2.2.1⁻¹ = ↑q.2.2.2⁻¹ ↔
          (↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ = ↑q.2.2.1⁻¹ + ↑q.2.2.2⁻¹) := by
      intro q
      exact ⟨⟨fun h => by linear_combination h, fun h => by linear_combination h⟩,
             ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩⟩
    have : ∀ q : (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ × (ZMod c)ˣ,
        (if (q.1 : ZMod c) + q.2.1 - q.2.2.1 = q.2.2.2 then (c : ℂ) else 0) *
        (if (↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ - ↑q.2.2.1⁻¹ = ↑q.2.2.2⁻¹ then (c : ℂ) else 0) =
        if q ∈ S then (c : ℂ) ^ 2 else 0 := by
      intro q
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, (hcond q).1, (hcond q).2]
      by_cases h1 : (q.1 : ZMod c) + q.2.1 = q.2.2.1 + q.2.2.2 <;>
        by_cases h2 : (↑q.1⁻¹ : ZMod c) + ↑q.2.1⁻¹ = ↑q.2.2.1⁻¹ + ↑q.2.2.2⁻¹ <;>
        simp [h1, h2, sq]
    simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

lemma card_zmod_dvd_le {n d : ℕ} [NeZero n] (hd : d ∣ n) (x₀ : ZMod n) :
    ((Finset.univ.filter (fun x : ZMod n => (d : ℤ) ∣ ((x - x₀).val : ℤ))).card) ≤ n / d := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  rcases hd with ⟨q, hq⟩
  have hdiv : n / d = q := by rw [hq, Nat.mul_div_cancel_left _ hd0]
  rw [hdiv]
  have hle : (Finset.univ.filter (fun x : ZMod n => (d : ℤ) ∣ ((x - x₀).val : ℤ))).card ≤
      (Finset.range q).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x - x₀).val / d) ?_ ?_
    · intro x _
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr
        (Nat.div_lt_of_lt_mul (hq ▸ ZMod.val_lt (x - x₀))))
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1m : x₁ ∈ Finset.univ.filter (fun x : ZMod n => (d : ℤ) ∣ ((x - x₀).val : ℤ)) := hx₁
      have h2m : x₂ ∈ Finset.univ.filter (fun x : ZMod n => (d : ℤ) ∣ ((x - x₀).val : ℤ)) := hx₂
      have hx₁ := (Finset.mem_filter.mp h1m).2
      have hx₂ := (Finset.mem_filter.mp h2m).2
      have hd1 : d ∣ (x₁ - x₀).val := Int.ofNat_dvd.mp hx₁
      have hd2 : d ∣ (x₂ - x₀).val := Int.ofNat_dvd.mp hx₂
      have hv : (x₁ - x₀).val = (x₂ - x₀).val := by
        dsimp at heq; rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      have hsub : x₁ - x₀ = x₂ - x₀ := ZMod.val_injective n hv
      linear_combination hsub
  exact le_trans hle (Finset.card_range q).le


lemma prime_pow_quad_card_le {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) :
    letI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ((Finset.univ.filter (fun q : (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ ×
          (ZMod (p ^ k))ˣ × (ZMod (p ^ k))ˣ =>
        (q.1 : ZMod (p ^ k)) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
        (↑q.1⁻¹ : ZMod (p ^ k)) + ↑q.2.1⁻¹ = ↑q.2.2.1⁻¹ + ↑q.2.2.2⁻¹)).card : ℝ) ≤
      8 * ((p ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let n := p ^ k
  let S := Finset.univ.filter (fun q : (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ × (ZMod n)ˣ =>
    (q.1 : ZMod n) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
    (↑q.1⁻¹ : ZMod n) + ↑q.2.1⁻¹ = ↑q.2.2.1⁻¹ + ↑q.2.2.2⁻¹)
  let rOf : ZMod n → ℕ := fun s => if s.val = 0 then k else min k (padicValNat p s.val)
  have hpart : (S.card : ℝ) = ∑ r ∈ Finset.range (k + 1),
      ((S.filter (fun q => rOf ((q.1 : ZMod n) + q.2.1) = r)).card : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem]
    intro q _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by dsimp [rOf]; split_ifs; exact le_rfl; exact min_le_left _ _))
  have hterm : ∀ r ∈ Finset.range (k + 1),
      ((S.filter (fun q => rOf ((q.1 : ZMod n) + q.2.1) = r)).card : ℝ) ≤
        2 * (p : ℝ) ^ (((5 * k - r : ℕ) : ℝ) / 2) := by
    intro r hr
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    let m := (k - r + 1) / 2
    have hmk : m ≤ k := by omega
    have h2m : k - r ≤ m + m := by omega
    have hpr_dvd : ∀ q ∈ S.filter (fun q => rOf ((q.1 : ZMod n) + q.2.1) = r),
        ((p ^ r : ℕ) : ℤ) ∣ (((q.1 : ZMod n) + q.2.1).val : ℤ) := by
      intro q hq
      have hrf : rOf ((q.1 : ZMod n) + q.2.1) = r := (Finset.mem_filter.mp hq).2
      apply Int.ofNat_dvd.mpr
      by_cases h0 : ((q.1 : ZMod n) + q.2.1).val = 0
      · simp [h0]
      · haveI : Fact p.Prime := ⟨hp⟩
        have hle : r ≤ padicValNat p ((q.1 : ZMod n) + q.2.1).val := by
          rw [← hrf]; dsimp [rOf]; rw [if_neg h0]; exact min_le_right _ _
        exact (padicValNat_dvd_iff_le h0).mpr hle
    have hx3_cond : ∀ q ∈ S.filter (fun q => rOf ((q.1 : ZMod n) + q.2.1) = r),
        ((p ^ m : ℕ) : ℤ) ∣ (((q.2.2.1 : ZMod n) - q.1).val : ℤ) ∨
        ((p ^ m : ℕ) : ℤ) ∣ (((q.2.2.1 : ZMod n) - q.2.1).val : ℤ) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hrf⟩
      rcases (Finset.mem_filter.mp hqS).2 with ⟨hsum, hinv⟩
      rcases eq_or_lt_of_le hrk with hreq | hrlt
      · left; have : m = 0 := by change (k - r + 1) / 2 = 0; omega
        simp [this]
      · set s : ZMod n := (q.1 : ZMod n) + q.2.1
        have hs0 : s.val ≠ 0 := by
          intro h0; dsimp [rOf] at hrf; rw [if_pos h0] at hrf; omega
        haveI : Fact p.Prime := ⟨hp⟩
        have hpv : padicValNat p s.val = r := by
          dsimp [rOf] at hrf; rw [if_neg hs0] at hrf; omega
        have hmul : s * ((q.2.2.1 : ZMod n) * q.2.2.2 - (q.1 : ZMod n) * q.2.1) = 0 := by
          have h1 : (q.1 : ZMod n) * q.2.1 * ((↑q.1⁻¹ : ZMod n) + ↑q.2.1⁻¹) = s := by
            rw [mul_add]
            have ha : (q.1 : ZMod n) * q.2.1 * ↑q.1⁻¹ = q.2.1 := by
              rw [mul_right_comm, Units.mul_inv, one_mul]
            have hb : (q.1 : ZMod n) * q.2.1 * ↑q.2.1⁻¹ = q.1 := by
              rw [mul_assoc, Units.mul_inv, mul_one]
            rw [ha, hb, add_comm]
          have h2 : (q.2.2.1 : ZMod n) * q.2.2.2 * ((↑q.2.2.1⁻¹ : ZMod n) + ↑q.2.2.2⁻¹) = s := by
            rw [mul_add]
            have ha : (q.2.2.1 : ZMod n) * q.2.2.2 * ↑q.2.2.1⁻¹ = q.2.2.2 := by
              rw [mul_right_comm, Units.mul_inv, one_mul]
            have hb : (q.2.2.1 : ZMod n) * q.2.2.2 * ↑q.2.2.2⁻¹ = q.2.2.1 := by
              rw [mul_assoc, Units.mul_inv, mul_one]
            rw [ha, hb, add_comm, ← hsum]
          calc s * ((q.2.2.1 : ZMod n) * q.2.2.2 - (q.1 : ZMod n) * q.2.1)
              = (q.2.2.1 : ZMod n) * q.2.2.2 * s - (q.1 : ZMod n) * q.2.1 * s := by ring
            _ = (q.2.2.1 : ZMod n) * q.2.2.2 * ((q.1 : ZMod n) * q.2.1 * ((↑q.1⁻¹ : ZMod n) + ↑q.2.1⁻¹)) -
                (q.1 : ZMod n) * q.2.1 * ((q.2.2.1 : ZMod n) * q.2.2.2 * ((↑q.2.2.1⁻¹ : ZMod n) + ↑q.2.2.2⁻¹)) := by
                rw [h1, h2]
            _ = (q.2.2.1 : ZMod n) * q.2.2.2 * ((q.1 : ZMod n) * q.2.1 * ((↑q.2.2.1⁻¹ : ZMod n) + ↑q.2.2.2⁻¹)) -
                (q.1 : ZMod n) * q.2.1 * ((q.2.2.1 : ZMod n) * q.2.2.2 * ((↑q.2.2.1⁻¹ : ZMod n) + ↑q.2.2.2⁻¹)) := by
                rw [hinv]
            _ = 0 := by ring
        have hquad : s * (((q.2.2.1 : ZMod n) - q.1) * ((q.2.2.1 : ZMod n) - q.2.1)) = 0 := by
          have hq4 : (q.2.2.2 : ZMod n) = (q.1 : ZMod n) + q.2.1 - q.2.2.1 := by
            dsimp [s] at hsum; linear_combination -hsum
          have : ((q.2.2.1 : ZMod n) - q.1) * ((q.2.2.1 : ZMod n) - q.2.1) =
              -((q.2.2.1 : ZMod n) * q.2.2.2 - (q.1 : ZMod n) * q.2.1) := by
            rw [hq4]; ring
          rw [this, mul_neg, hmul, neg_zero]
        have hdvdn : p ^ k ∣ s.val * (((q.2.2.1 : ZMod n) - q.1).val * ((q.2.2.1 : ZMod n) - q.2.1).val) := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [ZMod.natCast_zmod_val, mul_assoc] using hquad
        have hsd : p ^ r ∣ s.val := (padicValNat_dvd_iff_le hs0).mpr hpv.ge
        rcases hsd with ⟨s₀, hs₀⟩
        have hcop : Nat.Coprime s₀ p := by
          rw [Nat.coprime_comm]
          refine hp.coprime_iff_not_dvd.mpr (fun hpd => ?_)
          have : p ^ (r + 1) ∣ s.val := by
            rcases hpd with ⟨t, ht⟩
            exact ⟨t, by rw [hs₀, ht]; ring⟩
          have := (padicValNat_dvd_iff_le hs0).mp this
          omega
        have hpk_split : p ^ k = p ^ r * p ^ (k - r) := by rw [← pow_add]; congr 1; omega
        rw [hpk_split, hs₀, mul_assoc] at hdvdn
        have hdvd2 : p ^ (k - r) ∣ s₀ * (((q.2.2.1 : ZMod n) - q.1).val * ((q.2.2.1 : ZMod n) - q.2.1).val) :=
          Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos r) hdvdn
        have hdvd3 : p ^ (k - r) ∣ ((q.2.2.1 : ZMod n) - q.1).val * ((q.2.2.1 : ZMod n) - q.2.1).val :=
          (hcop.symm.pow_left (k - r)).dvd_of_dvd_mul_left hdvd2
        set a := ((q.2.2.1 : ZMod n) - q.1).val
        set b := ((q.2.2.1 : ZMod n) - q.2.1).val
        by_cases ha : p ^ m ∣ a
        · left; exact Int.ofNat_dvd.mpr ha
        · right; apply Int.ofNat_dvd.mpr
          by_cases hb0 : b = 0
          · simp [hb0]
          · have ha0 : a ≠ 0 := fun h0 => ha (by simp [h0])
            have hlt_a : padicValNat p a < m := by
              by_contra hge; push_neg at hge
              exact ha ((padicValNat_dvd_iff_le ha0).mpr hge)
            have hsum_pv : k - r ≤ padicValNat p a + padicValNat p b := by
              rw [← padicValNat.mul ha0 hb0]
              exact (padicValNat_dvd_iff_le (mul_ne_zero ha0 hb0)).mp hdvd3
            exact (padicValNat_dvd_iff_le hb0).mpr (by omega)
    -- Inject into triples (x₁, x₂, x₃) ∈ (ZMod n)³ since x₄ is determined by x₁ + x₂ - x₃
    let T := (Finset.univ : Finset (ZMod n)).sigma (fun x₁ =>
      (Finset.univ.filter (fun x₂ : ZMod n => ((p ^ r : ℕ) : ℤ) ∣ ((x₂ - (-x₁)).val : ℤ))).sigma
        (fun x₂ => Finset.univ.filter (fun x₃ : ZMod n =>
          ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₁).val : ℤ) ∨ ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₂).val : ℤ))))
    have hleT : (S.filter (fun q => rOf ((q.1 : ZMod n) + q.2.1) = r)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun q => ⟨(q.1 : ZMod n), ⟨(q.2.1 : ZMod n), (q.2.2.1 : ZMod n)⟩⟩) ?_ ?_
      · intro q hq
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_neg_eq_add]
          rw [add_comm]; exact hpr_dvd q hq
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hx3_cond q hq
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨h1, h2, h3⟩
        have hu1 : q₁.1 = q₂.1 := Units.ext h1
        have hu2 : q₁.2.1 = q₂.2.1 := Units.ext h2
        have hu3 : q₁.2.2.1 = q₂.2.2.1 := Units.ext h3
        have hs1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2.1
        have hs2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.1
        have h4 : (q₁.2.2.2 : ZMod n) = q₂.2.2.2 := by
          rw [h1, h2, h3] at hs1; linear_combination hs2 - hs1
        exact Prod.ext hu1 (Prod.ext hu2 (Prod.ext hu3 (Units.ext h4)))
    have hTcard : T.card ≤ p ^ k * (p ^ (k - r) * (2 * p ^ (k - m))) := by
      simp only [T, Finset.card_sigma]
      calc ∑ x₁ : ZMod n, ∑ x₂ ∈ Finset.univ.filter (fun x₂ : ZMod n =>
              ((p ^ r : ℕ) : ℤ) ∣ ((x₂ - (-x₁)).val : ℤ)),
            (Finset.univ.filter (fun x₃ : ZMod n =>
              ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₁).val : ℤ) ∨
              ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₂).val : ℤ))).card
          ≤ ∑ x₁ : ZMod n, ∑ _x₂ ∈ Finset.univ.filter (fun x₂ : ZMod n =>
              ((p ^ r : ℕ) : ℤ) ∣ ((x₂ - (-x₁)).val : ℤ)), (2 * p ^ (k - m)) := by
            refine Finset.sum_le_sum (fun x₁ _ => Finset.sum_le_sum (fun x₂ _ => ?_))
            have hunion : (Finset.univ.filter (fun x₃ : ZMod n =>
                ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₁).val : ℤ) ∨
                ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₂).val : ℤ))).card ≤
                (Finset.univ.filter (fun x₃ : ZMod n => ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₁).val : ℤ))).card +
                (Finset.univ.filter (fun x₃ : ZMod n => ((p ^ m : ℕ) : ℤ) ∣ ((x₃ - x₂).val : ℤ))).card := by
              rw [Finset.filter_or]; exact Finset.card_union_le _ _
            have hc1 := card_zmod_dvd_le (pow_dvd_pow p hmk) x₁
            have hc2 := card_zmod_dvd_le (pow_dvd_pow p hmk) x₂
            have hdiv : n / p ^ m = p ^ (k - m) := Nat.pow_div hmk hp.pos
            rw [hdiv] at hc1 hc2; linarith
        _ ≤ ∑ _x₁ : ZMod n, p ^ (k - r) * (2 * p ^ (k - m)) := by
            refine Finset.sum_le_sum (fun x₁ _ => ?_)
            rw [Finset.sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ ?_
            have hc := card_zmod_dvd_le (pow_dvd_pow p hrk) (-x₁)
            rwa [Nat.pow_div hrk hp.pos] at hc
        _ = p ^ k * (p ^ (k - r) * (2 * p ^ (k - m))) := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card]
    have hcomb : (T.card : ℝ) ≤ 2 * (p : ℝ) ^ (((5 * k - r : ℕ) : ℝ) / 2) := by
      have h1 : p ^ k * (p ^ (k - r) * (2 * p ^ (k - m))) = 2 * p ^ (k + (k - r) + (k - m)) := by
        rw [pow_add, pow_add]; ring
      have hle' : (T.card : ℝ) ≤ 2 * (p : ℝ) ^ ((k + (k - r) + (k - m) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast (le_trans hTcard h1.le)
      refine le_trans hle' (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) ?_
      have hexp : 2 * (k + (k - r) + (k - m)) ≤ 5 * k - r := by omega
      have hexp' : (2 : ℝ) * ((k + (k - r) + (k - m) : ℕ) : ℝ) ≤ ((5 * k - r : ℕ) : ℝ) := by
        exact_mod_cast hexp
      linarith
    exact le_trans (by exact_mod_cast hleT) hcomb
  rw [hpart]
  calc ∑ r ∈ Finset.range (k + 1), ((S.filter (fun q => rOf ((q.1 : ZMod n) + q.2.1) = r)).card : ℝ)
      ≤ ∑ r ∈ Finset.range (k + 1), 2 * (p : ℝ) ^ (((5 * k - r : ℕ) : ℝ) / 2) :=
        Finset.sum_le_sum hterm
    _ = 2 * ((p ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 2) *
          ∑ r ∈ Finset.range (k + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0.le,
          ← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp0.le, mul_assoc,
          ← Real.rpow_add hp0]
        congr 2
        have : ((5 * k - r : ℕ) : ℝ) = 5 * (k : ℝ) - (r : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]; ring
    _ ≤ 8 * ((p ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by
        have hq0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        have hqp : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by norm_num))
        have hqlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
          rw [Real.rpow_neg (by norm_num)]
          exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
        have hgeom : ∑ r ∈ Finset.range (k + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ r ≤ 4 := by
          calc ∑ r ∈ Finset.range (k + 1), ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ r
              ≤ ∑ r ∈ Finset.range (k + 1), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ r :=
                Finset.sum_le_sum (fun r _ => pow_le_pow_left₀ (by positivity) hqp r)
            _ ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
                have hq := (2 : ℝ) ^ (-(1 / 2 : ℝ))
                rw [geom_sum_eq hqlt.ne]
                have hsub : 1 - ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) ≤ 1 := by linarith [pow_nonneg hq0 (k + 1)]
                have hden : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
                calc (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1) - 1) / ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1)
                    = (1 - ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (k + 1)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [← neg_div_neg_eq]; congr 1 <;> ring
                  _ ≤ 1 / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
                      (div_le_div_iff_of_pos_right hden).mpr hsub
                  _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := one_div _
            _ ≤ 4 := by
                have h34 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
                  have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 : ℝ) / 2 := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                  nlinarith [hq0]
                rw [inv_le_comm₀ (by linarith) (by norm_num)]
                linarith
        have hpk0 : (0 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 2) := by positivity
        nlinarith

lemma norm_kSum_prime_pow_le {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) {a : ℤ}
    (ha : IsCoprime a ((p ^ k : ℕ) : ℤ)) :
    ‖kSum a a (p ^ k)‖ ≤ 2 * ((p ^ k : ℕ) : ℝ) ^ ((7 : ℝ) / 8) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let n := p ^ k
  have hau : IsUnit (a : ZMod n) := zmod_isUnit_of_isCoprime ha
  let ua : (ZMod n)ˣ := hau.unit
  have hterm : ∀ v : (ZMod n)ˣ,
      kSum ((((ua * v : (ZMod n)ˣ) : ZMod n).val : ℕ) : ℤ)
           ((((ua * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℕ) : ℤ) n = kSum a a n := by
    intro v
    rw [← kSum_scale a a n v]
    unfold kSum
    refine Finset.sum_congr rfl (fun x _ => ?_)
    apply eChar_zmod_eq
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have hua : ((ua : ZMod n) : ZMod n) = (a : ZMod n) := IsUnit.unit_spec hau
    simp [ZMod.natCast_zmod_val, hua, mul_assoc]
  have hsum_le : ((Fintype.card (ZMod n)ˣ : ℕ) : ℝ) * ‖kSum a a n‖ ^ 4 ≤
      ∑ u : ZMod n, ∑ v : ZMod n, ‖kSum (u.val : ℤ) (v.val : ℤ) n‖ ^ 4 := by
    have h1 : ((Fintype.card (ZMod n)ˣ : ℕ) : ℝ) * ‖kSum a a n‖ ^ 4 =
        ∑ v : (ZMod n)ˣ, ‖kSum ((((ua * v : (ZMod n)ˣ) : ZMod n).val : ℕ) : ℤ)
          ((((ua * v⁻¹ : (ZMod n)ˣ) : ZMod n).val : ℕ) : ℤ) n‖ ^ 4 := by
      simp_rw [hterm]; simp
    rw [h1, ← Fintype.sum_prod_type']
    let f : (ZMod n)ˣ → ZMod n × ZMod n := fun v => ((ua * v : (ZMod n)ˣ), (ua * v⁻¹ : (ZMod n)ˣ))
    have hinj : Function.Injective f := by
      intro v₁ v₂ h
      have h1' : ((ua * v₁ : (ZMod n)ˣ) : ZMod n) = ((ua * v₂ : (ZMod n)ˣ) : ZMod n) :=
        congrArg Prod.fst h
      exact mul_left_cancel (Units.ext h1')
    rw [← Finset.sum_image (f := fun p : ZMod n × ZMod n => ‖kSum (p.1.val : ℤ) (p.2.val : ℤ) n‖ ^ 4)
      (fun x _ y _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hcard : ((n : ℝ) / 2) ≤ (Fintype.card (ZMod n)ˣ : ℝ) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega)]
    have hpk : n = p ^ (k - 1) * p := by
      dsimp [n]; rw [← pow_succ]; congr 1; omega
    have hp2 : 2 ≤ p := hp.two_le
    have h2 : p ≤ 2 * (p - 1) := by omega
    have h3 : n ≤ 2 * (p ^ (k - 1) * (p - 1)) := by
      rw [hpk]
      calc p ^ (k - 1) * p ≤ p ^ (k - 1) * (2 * (p - 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 * (p ^ (k - 1) * (p - 1)) := by ring
    have h3r : (n : ℝ) ≤ 2 * ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) := by exact_mod_cast h3
    linarith
  have h4m : ∑ u : ZMod n, ∑ v : ZMod n, ‖kSum (u.val : ℤ) (v.val : ℤ) n‖ ^ 4 ≤
      8 * (n : ℝ) ^ ((9 : ℝ) / 2) := by
    rw [fourth_moment_kSum]
    have hqc := prime_pow_quad_card_le hp hk
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (pow_pos hp.pos k)
    have hpow : (n : ℝ) ^ 2 * (8 * (n : ℝ) ^ ((5 : ℝ) / 2)) = 8 * (n : ℝ) ^ ((9 : ℝ) / 2) := by
      rw [← mul_left_comm, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn0]; norm_num
    nlinarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (pow_pos hp.pos k)
  have h4 : ‖kSum a a n‖ ^ 4 ≤ (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) ^ 4 := by
    have hstep : (n : ℝ) / 2 * ‖kSum a a n‖ ^ 4 ≤ 8 * (n : ℝ) ^ ((9 : ℝ) / 2) :=
      le_trans (mul_le_mul_of_nonneg_right hcard (by positivity)) (le_trans hsum_le h4m)
    have hrhs : (2 * (n : ℝ) ^ ((7 : ℝ) / 8)) ^ 4 = 16 * (n : ℝ) ^ ((7 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]; norm_num
    have hsplit : (n : ℝ) ^ ((9 : ℝ) / 2) = (n : ℝ) * (n : ℝ) ^ ((7 : ℝ) / 2) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]; norm_num
    rw [hrhs]; rw [hsplit] at hstep
    nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h4

lemma kSum_twisted_mul {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hcop : Nat.Coprime c₁ c₂)
    (a b : ℤ) :
    kSum a b (c₁ * c₂) =
      kSum (a * (invZ c₂ c₁ : ℤ)) (b * (invZ c₂ c₁ : ℤ)) c₁ *
      kSum (a * (invZ c₁ c₂ : ℤ)) (b * (invZ c₁ c₂ : ℤ)) c₂ := by
  haveI : NeZero c₁ := ⟨by omega⟩
  haveI : NeZero c₂ := ⟨by omega⟩
  haveI : NeZero (c₁ * c₂) := ⟨by positivity⟩
  rw [kSum_eq_sum_units, kSum_eq_sum_units, kSum_eq_sum_units, Fintype.sum_mul_sum]
  let e : (ZMod c₁)ˣ × (ZMod c₂)ˣ ≃ (ZMod (c₁ * c₂))ˣ :=
    (MulEquiv.prodUnits.symm.trans (Units.mapEquiv (ZMod.chineseRemainder hcop).symm.toMulEquiv))
  rw [← e.sum_comp, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← eChar_add]
  have h1 : (((a * (invZ c₂ c₁ : ℤ) * ((p.1 : ZMod c₁).val : ℤ) +
      b * (invZ c₂ c₁ : ℤ) * (((↑p.1⁻¹ : ZMod c₁).val : ℕ) : ℤ) : ℤ) : ℝ) / c₁) +
      (((a * (invZ c₁ c₂ : ℤ) * ((p.2 : ZMod c₂).val : ℤ) +
      b * (invZ c₁ c₂ : ℤ) * (((↑p.2⁻¹ : ZMod c₂).val : ℕ) : ℤ) : ℤ) : ℝ) / c₂) =
      (((c₂ : ℤ) * (a * (invZ c₂ c₁ : ℤ) * ((p.1 : ZMod c₁).val : ℤ) +
          b * (invZ c₂ c₁ : ℤ) * (((↑p.1⁻¹ : ZMod c₁).val : ℕ) : ℤ)) +
        (c₁ : ℤ) * (a * (invZ c₁ c₂ : ℤ) * ((p.2 : ZMod c₂).val : ℤ) +
          b * (invZ c₁ c₂ : ℤ) * (((↑p.2⁻¹ : ZMod c₂).val : ℕ) : ℤ)) : ℤ) : ℝ) / ((c₁ * c₂ : ℕ) : ℝ) := by
    have hc1' : (c₁ : ℝ) ≠ 0 := by positivity
    have hc2' : (c₂ : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hc1', hc2']
  rw [h1]
  apply eChar_zmod_eq
  rw [← ZMod.intCast_eq_intCast_iff]
  apply (ZMod.chineseRemainder hcop).injective
  have he1 : (ZMod.chineseRemainder hcop) ((e p : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) =
      ((p.1 : ZMod c₁), (p.2 : ZMod c₂)) := by
    change (ZMod.chineseRemainder hcop) ((ZMod.chineseRemainder hcop).symm ((p.1 : ZMod c₁), (p.2 : ZMod c₂))) = _
    exact (ZMod.chineseRemainder hcop).apply_symm_apply _
  have he2 : (ZMod.chineseRemainder hcop) ((↑(e p)⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) =
      ((↑p.1⁻¹ : ZMod c₁), (↑p.2⁻¹ : ZMod c₂)) := by
    have hmul : ((e p : ZMod (c₁ * c₂)) * (↑(e p)⁻¹ : ZMod (c₁ * c₂))) = 1 := Units.mul_inv _
    have hmap := congrArg (ZMod.chineseRemainder hcop) hmul
    rw [map_mul, map_one, he1] at hmap
    ext
    · have hf : (p.1 : ZMod c₁) * ((ZMod.chineseRemainder hcop) (↑(e p)⁻¹ : ZMod (c₁ * c₂))).1 =
          (p.1 : ZMod c₁) * (↑p.1⁻¹ : ZMod c₁) := by
        rw [Units.mul_inv]; exact congrArg Prod.fst hmap
      exact p.1.isUnit.mul_left_cancel hf
    · have hs : (p.2 : ZMod c₂) * ((ZMod.chineseRemainder hcop) (↑(e p)⁻¹ : ZMod (c₁ * c₂))).2 =
          (p.2 : ZMod c₂) * (↑p.2⁻¹ : ZMod c₂) := by
        rw [Units.mul_inv]; exact congrArg Prod.snd hmap
      exact p.2.isUnit.mul_left_cancel hs
  have hi1 : (c₂ : ZMod c₁) * ((invZ c₂ c₁ : ℕ) : ZMod c₁) = 1 := by
    exact_mod_cast zmod_mul_invZ (c := c₁) (x := (c₂ : ℤ)) (Nat.coprime_comm.mp hcop).isCoprime
  have hi2 : (c₁ : ZMod c₂) * ((invZ c₁ c₂ : ℕ) : ZMod c₂) = 1 := by
    exact_mod_cast zmod_mul_invZ (c := c₂) (x := (c₁ : ℤ)) hcop.isCoprime
  have hcr_fst : ∀ z : ZMod (c₁ * c₂), ((ZMod.chineseRemainder hcop) z).1 =
      ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) z := fun z => by
    simp [ZMod.chineseRemainder]
  have hcr_snd : ∀ z : ZMod (c₁ * c₂), ((ZMod.chineseRemainder hcop) z).2 =
      ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) z := fun z => by
    simp [ZMod.chineseRemainder]
  have hf1 : ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) (e p : ZMod (c₁ * c₂)) = p.1 := by
    rw [← hcr_fst]; exact congrArg Prod.fst he1
  have hf2 : ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) (↑(e p)⁻¹ : ZMod (c₁ * c₂)) = ↑p.1⁻¹ := by
    rw [← hcr_fst]; exact congrArg Prod.fst he2
  have hs1 : ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) (e p : ZMod (c₁ * c₂)) = p.2 := by
    rw [← hcr_snd]; exact congrArg Prod.snd he1
  have hs2 : ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) (↑(e p)⁻¹ : ZMod (c₁ * c₂)) = ↑p.2⁻¹ := by
    rw [← hcr_snd]; exact congrArg Prod.snd he2
  ext
  · rw [hcr_fst, hcr_fst]; simp only [map_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, map_add, map_mul, map_natCast]
    have hv1 : (((e p : ZMod (c₁ * c₂)).val : ℕ) : ZMod c₁) = p.1 := by
      have := congrArg (ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁)) (ZMod.natCast_zmod_val (e p : ZMod (c₁ * c₂))); rwa [map_natCast, hf1] at this
    have hv2 : (((↑(e p)⁻¹ : ZMod (c₁ * c₂)).val : ℕ) : ZMod c₁) = ↑p.1⁻¹ := by
      have := congrArg (ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁)) (ZMod.natCast_zmod_val (↑(e p)⁻¹ : ZMod (c₁ * c₂))); rwa [map_natCast, hf2] at this
    rw [hv1, hv2, ZMod.natCast_self, zero_mul, add_zero]
    calc (a : ZMod c₁) * (p.1 : ZMod c₁) + (b : ZMod c₁) * (↑p.1⁻¹ : ZMod c₁)
        = ((c₂ : ZMod c₁) * (invZ c₂ c₁ : ZMod c₁)) *
            ((a : ZMod c₁) * (p.1 : ZMod c₁) + (b : ZMod c₁) * (↑p.1⁻¹ : ZMod c₁)) := by
            rw [hi1, one_mul]
      _ = _ := by rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  · rw [hcr_snd, hcr_snd]; simp only [map_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, map_add, map_mul, map_natCast]
    have hv1 : (((e p : ZMod (c₁ * c₂)).val : ℕ) : ZMod c₂) = p.2 := by
      have := congrArg (ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂)) (ZMod.natCast_zmod_val (e p : ZMod (c₁ * c₂))); rwa [map_natCast, hs1] at this
    have hv2 : (((↑(e p)⁻¹ : ZMod (c₁ * c₂)).val : ℕ) : ZMod c₂) = ↑p.2⁻¹ := by
      have := congrArg (ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂)) (ZMod.natCast_zmod_val (↑(e p)⁻¹ : ZMod (c₁ * c₂))); rwa [map_natCast, hs2] at this
    rw [hv1, hv2, ZMod.natCast_self, zero_mul, zero_add]
    calc (a : ZMod c₂) * (p.2 : ZMod c₂) + (b : ZMod c₂) * (↑p.2⁻¹ : ZMod c₂)
        = ((c₁ : ZMod c₂) * (invZ c₁ c₂ : ZMod c₂)) *
            ((a : ZMod c₂) * (p.2 : ZMod c₂) + (b : ZMod c₂) * (↑p.2⁻¹ : ZMod c₂)) := by
            rw [hi2, one_mul]
      _ = _ := by rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring

lemma norm_kSum_diag_le : ∀ {c : ℕ}, 1 ≤ c → ∀ {a : ℤ}, IsCoprime a (c : ℤ) →
    ‖kSum a a c‖ ≤ ((Nat.divisors c).card : ℝ) * (c : ℝ) ^ ((7 : ℝ) / 8) := by
  intro c hc
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro a ha
    by_cases hc1 : c = 1
    · subst hc1
      have : ‖kSum a a 1‖ ≤ 1 := by
        unfold kSum
        calc ‖∑ x ∈ (Finset.range 1).filter (fun x => Nat.Coprime x 1), _‖
            ≤ ∑ _x ∈ (Finset.range 1).filter (fun x => Nat.Coprime x 1), (1 : ℝ) := by
              simpa [norm_eChar] using norm_sum_le ((Finset.range 1).filter (fun x => Nat.Coprime x 1))
                (fun x => eChar (((a * (x : ℤ) + a * (invZ (x : ℤ) 1 : ℤ) : ℤ) : ℝ) / 1))
          _ ≤ 1 := by simp
      simpa using this
    · let p := c.minFac
      have hp : Nat.Prime p := Nat.minFac_prime hc1
      let k := c.factorization p
      have hk : 1 ≤ k :=
        Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd c)
      let c' := c / p ^ k
      have hdvd : p ^ k ∣ c := Nat.ordProj_dvd c p
      have hmul : p ^ k * c' = c := Nat.mul_div_cancel' hdvd
      have hcop : Nat.Coprime (p ^ k) c' := (Nat.coprime_ordCompl hp (by omega : c ≠ 0)).pow_left k
      by_cases hc'1 : c' = 1
      · have hceq : c = p ^ k := by rw [← hmul, hc'1, mul_one]
        rw [hceq] at ha ⊢
        have h1 := norm_kSum_prime_pow_le hp hk ha
        have h2 : (2 : ℝ) ≤ ((Nat.divisors (p ^ k)).card : ℝ) := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          exact_mod_cast (show 2 ≤ k + 1 by omega)
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
      · have hc'pos : 1 ≤ c' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
        have hc'lt : c' < c := by
          rw [← hmul]
          exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ hp.one_lt (by omega))
        rw [← hmul] at ha
        rw [← hmul, kSum_twisted_mul (Nat.one_le_pow k p hp.pos) hc'pos hcop, norm_mul]
        have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        have : NeZero c' := ⟨by omega⟩
        have ha' : IsCoprime a (((p ^ k : ℕ) : ℤ) * (c' : ℤ)) := by exact_mod_cast ha
        have ha1 : IsCoprime (a * (invZ c' (p ^ k) : ℤ)) ((p ^ k : ℕ) : ℤ) := by
          refine IsCoprime.mul_left ha'.of_mul_right_left ?_
          have hci : (invZ c' (p ^ k) : ZMod (p ^ k)) * (c' : ZMod (p ^ k)) = 1 := by
            rw [mul_comm]; simpa using zmod_mul_invZ (c := p ^ k) (x := c') hcop.symm.isCoprime
          have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (invZ c' (p ^ k) : ℤ) * (c' : ℤ) - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hci, sub_self]
          rcases hdvd with ⟨q, hq⟩
          exact ⟨(c' : ℤ), -q, by linarith⟩
        have ha2 : IsCoprime (a * (invZ (p ^ k) c' : ℤ)) (c' : ℤ) := by
          refine IsCoprime.mul_left ha'.of_mul_right_right ?_
          have hci : (invZ (p ^ k) c' : ZMod c') * ((p ^ k : ℕ) : ZMod c') = 1 := by
            rw [mul_comm]; simpa using zmod_mul_invZ (c := c') (x := (p ^ k : ℕ)) hcop.isCoprime
          have hdvd : (c' : ℤ) ∣ (invZ (p ^ k) c' : ℤ) * ((p ^ k : ℕ) : ℤ) - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, hci, sub_self]
          rcases hdvd with ⟨q, hq⟩
          exact ⟨((p ^ k : ℕ) : ℤ), -q, by linarith⟩
        have hb1 := norm_kSum_prime_pow_le hp hk ha1
        have hb2 := ih c' hc'lt hc'pos ha2
        have h2d : (2 : ℝ) ≤ ((Nat.divisors (p ^ k)).card : ℝ) := by
          rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
          exact_mod_cast (show 2 ≤ k + 1 by omega)
        have hdiv_mul : (Nat.divisors (p ^ k * c')).card =
            (Nat.divisors (p ^ k)).card * (Nat.divisors c').card :=
          hcop.card_divisors_mul
        rw [hdiv_mul, Nat.cast_mul, Nat.cast_mul,
          Real.mul_rpow (by positivity) (by positivity)]
        calc ‖kSum (a * ↑(invZ (↑c') (p ^ k))) (a * ↑(invZ (↑c') (p ^ k))) (p ^ k)‖ *
              ‖kSum (a * ↑(invZ (↑(p ^ k)) c')) (a * ↑(invZ (↑(p ^ k)) c')) c'‖
            ≤ (((Nat.divisors (p ^ k)).card : ℝ) * ((p ^ k : ℕ) : ℝ) ^ ((7 : ℝ) / 8)) *
              (((Nat.divisors c').card : ℝ) * (c' : ℝ) ^ ((7 : ℝ) / 8)) :=
              mul_le_mul (le_trans hb1 (mul_le_mul_of_nonneg_right h2d (by positivity)))
                hb2 (by positivity) (by positivity)
          _ = _ := by ring

/-! ### Section 3: Ramanujan sums and bilinear modular-inverse exponential sums -/

lemma ramanujan_eq (m : ℕ) (hm : 1 ≤ m) (t : ℤ) :
    ∑ v ∈ (Finset.range m).filter (fun v => Nat.Coprime v m), eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) =
      ∑ f ∈ m.divisors, (ArithmeticFunction.moebius (m / f) : ℂ) *
        (if (f : ℤ) ∣ t then (f : ℂ) else 0) := by
  have hmoeb : ∀ v : ℕ, (if Nat.Coprime v m then (1 : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd v m).divisors, (ArithmeticFunction.moebius d : ℂ) := by
    intro v
    exact (sum_moebius_divisors_eq _ (Nat.gcd_pos_of_pos_right v (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))).symm
  have hstep1 : ∑ v ∈ (Finset.range m).filter (fun v => Nat.Coprime v m),
        eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ v ∈ (Finset.range m).filter (fun v => d ∣ v), eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) := by
    rw [Finset.sum_filter]
    have hrw : ∀ v ∈ Finset.range m,
        (if Nat.Coprime v m then eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) else 0) =
        ∑ d ∈ m.divisors, if d ∣ v then
          (ArithmeticFunction.moebius d : ℂ) * eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) else 0 := by
      intro v _
      have h0 : (if Nat.Coprime v m then eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) else 0) =
          (if Nat.Coprime v m then (1 : ℂ) else 0) * eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) := by
        split_ifs <;> simp
      rw [h0, hmoeb v, Finset.sum_mul, ← Finset.sum_filter]
      congr 1; ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hm0 : m ≠ 0 := by omega
      have : Nat.gcd v m ≠ 0 := Nat.gcd_ne_zero_right hm0
      tauto
    rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum, Finset.sum_filter]
  rw [hstep1]
  have hinner : ∀ d ∈ m.divisors,
      ∑ v ∈ (Finset.range m).filter (fun v => d ∣ v), eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) =
        if ((m / d : ℕ) : ℤ) ∣ t then ((m / d : ℕ) : ℂ) else 0 := by
    intro d hd
    have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
    let f := m / d
    have hdf : d * f = m := Nat.mul_div_cancel' hdm
    have hf0 : 0 < f := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hdf; omega)
    have hbij : ∑ v ∈ (Finset.range m).filter (fun v => d ∣ v), eChar (((t * (v : ℤ) : ℤ) : ℝ) / m) =
        ∑ j ∈ Finset.range f, eChar (((t * (j : ℤ) : ℤ) : ℝ) / f) := by
      refine (Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right d j⟩
        rw [← hdf]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hd0
      · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd0 h
      · intro v hv
        rcases Finset.mem_filter.mp hv with ⟨hvr, hdv⟩
        rcases hdv with ⟨j, rfl⟩
        refine ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        rw [← hdf] at hvr
        exact lt_of_mul_lt_mul_left (Finset.mem_range.mp hvr) hd0.le
      · intro j _
        congr 1
        rw [← hdf]
        have hd' : (d : ℝ) ≠ 0 := by positivity
        have hf' : (f : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hd', hf']
    rw [hbij]
    change _ = if (f : ℤ) ∣ t then (f : ℂ) else 0
    split_ifs with hft
    · rcases hft with ⟨q, rfl⟩
      have h1 : ∀ j ∈ Finset.range f, eChar (((f * q * (j : ℤ) : ℤ) : ℝ) / f) = 1 := by
        intro j _
        have hf' : (f : ℝ) ≠ 0 := by positivity
        have : (((f * q * (j : ℤ) : ℤ) : ℝ) / f) = ((q * (j : ℤ) : ℤ) : ℝ) := by
          have h1 : (((f : ℤ) * q * (j : ℤ) : ℤ) : ℝ) = (f : ℝ) * ((q * (j : ℤ) : ℤ) : ℝ) := by
            simp only [Int.cast_mul, Int.cast_natCast, mul_assoc]
          rw [h1, mul_div_cancel_left₀ _ hf']
        rw [this, eChar_int]
      rw [Finset.sum_congr rfl h1]; simp
    · have hne : eChar ((t : ℝ) / f) ≠ 1 := by
        intro h1
        rcases (eChar_eq_one_iff _).mp h1 with ⟨k, hkr⟩
        have hf' : (f : ℝ) ≠ 0 := by positivity
        have htr : (t : ℝ) = (f : ℝ) * (k : ℝ) := by field_simp [hf'] at hkr; linarith
        exact hft ⟨k, by exact_mod_cast htr⟩
      have hgeom : ∑ j ∈ Finset.range f, eChar (((t * (j : ℤ) : ℤ) : ℝ) / f) =
          ∑ j ∈ Finset.range f, eChar ((t : ℝ) / f) ^ j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [← eChar_nat_mul]; congr 1; push_cast; ring
      rw [hgeom, geom_sum_eq hne]
      have hpow : eChar ((t : ℝ) / f) ^ f = 1 := by
        rw [← eChar_nat_mul]
        have hf' : (f : ℝ) ≠ 0 := by positivity
        have : (f : ℝ) * ((t : ℝ) / f) = (t : ℝ) := by field_simp [hf']
        rw [this, eChar_int]
      simp [hpow]
  have hrw2 : ∀ d ∈ m.divisors,
      (ArithmeticFunction.moebius d : ℂ) *
        (∑ v ∈ (Finset.range m).filter (fun v => d ∣ v), eChar (((t * (v : ℤ) : ℤ) : ℝ) / m)) =
      (ArithmeticFunction.moebius d : ℂ) * (if ((m / d : ℕ) : ℤ) ∣ t then ((m / d : ℕ) : ℂ) else 0) :=
    fun d hd => by rw [hinner d hd]
  rw [Finset.sum_congr rfl hrw2]
  refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
  · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.div_div_self (Nat.mem_divisors.mp hd₁).1 (by omega)
    have h2 := Nat.div_div_self (Nat.mem_divisors.mp hd₂).1 (by omega)
    rw [← h1, heq, h2]
  · intro f hf
    exact ⟨m / f, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hf).1, by omega⟩,
      Nat.div_div_self (Nat.mem_divisors.mp hf).1 (by omega)⟩
  · intro d hd
    rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (by omega)]

noncomputable def kSet (m : ℕ) : Finset ℤ :=
  Finset.Ioc (-(((m + 1) / 2 : ℕ) : ℤ)) (((m / 2 : ℕ) : ℤ))

lemma mem_kSet_iff {m : ℕ} {k : ℤ} :
    k ∈ kSet m ↔ -(((m + 1) / 2 : ℕ) : ℤ) < k ∧ k ≤ ((m / 2 : ℕ) : ℤ) :=
  Finset.mem_Ioc

lemma kSet_halves (m : ℕ) : ((m + 1) / 2 : ℕ) + (m / 2 : ℕ) = m := by omega

lemma card_kSet (m : ℕ) : (kSet m).card = m := by
  unfold kSet; rw [Int.card_Ioc]
  have h := kSet_halves m
  set p := (m + 1) / 2; set q := m / 2; omega

lemma zero_mem_kSet {m : ℕ} (hm : 1 ≤ m) : (0 : ℤ) ∈ kSet m := by
  rw [mem_kSet_iff]
  have hp : (1 : ℤ) ≤ (((m + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast (show 1 ≤ (m + 1) / 2 by omega)
  have hq : (0 : ℤ) ≤ ((m / 2 : ℕ) : ℤ) := Int.natCast_nonneg _
  constructor <;> linarith

lemma abs_le_half_of_mem_kSet {m : ℕ} {k : ℤ} (hk : k ∈ kSet m) :
    |(k : ℝ)| ≤ (m : ℝ) / 2 := by
  rw [mem_kSet_iff] at hk
  have hlo : -((m : ℤ)) ≤ 2 * k := by
    have : 2 * (((m + 1) / 2 : ℕ) : ℤ) - 2 ≤ (m : ℤ) := by
      have hn : 2 * ((m + 1) / 2) ≤ m + 1 := Nat.mul_div_le (m + 1) 2
      have hz : 2 * (((m + 1) / 2 : ℕ) : ℤ) ≤ (m : ℤ) + 1 := by exact_mod_cast hn
      linarith
    have hk1 : -(((m + 1) / 2 : ℕ) : ℤ) + 1 ≤ k := hk.1
    linarith
  have hhi : 2 * k ≤ (m : ℤ) := by
    have hz : 2 * ((m / 2 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.mul_div_le m 2
    linarith [hk.2]
  rw [abs_le]
  have hr1 : -(m : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hlo
  have hr2 : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhi
  constructor <;> linarith

lemma sum_kSet_eChar {m : ℕ} (hm : 1 ≤ m) (s : ℤ) :
    ∑ k ∈ kSet m, eChar (((k * s : ℤ) : ℝ) / m) =
      if (m : ℤ) ∣ s then (m : ℂ) else 0 := by
  let p0 : ℤ := (((m + 1) / 2 : ℕ) : ℤ)
  let q0 : ℤ := ((m / 2 : ℕ) : ℤ)
  let a : ℤ := -p0 + 1
  have hsum_pq : p0 + q0 = (m : ℤ) := by
    dsimp [p0, q0]; exact_mod_cast kSet_halves m
  have hbij : ∑ k ∈ kSet m, eChar (((k * s : ℤ) : ℝ) / m) =
      eChar (((a * s : ℤ) : ℝ) / m) * ∑ j ∈ Finset.range m, eChar ((s : ℝ) / m) ^ j := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun (j : ℕ) _ => a + (j : ℤ)) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [mem_kSet_iff]; change -p0 < -p0 + 1 + (j : ℤ) ∧ -p0 + 1 + (j : ℤ) ≤ q0
      have hj' : (j : ℤ) ≤ (m : ℤ) - 1 := by have := Finset.mem_range.mp hj; omega
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      constructor <;> linarith
    · intro j₁ _ j₂ _ h; omega
    · intro k hk
      have hk' : -p0 < k ∧ k ≤ q0 := mem_kSet_iff.mp hk
      have hka0 : 0 ≤ k - a := by change 0 ≤ k - (-p0 + 1); linarith [hk'.1]
      have hkam : k - a < (m : ℤ) := by change k - (-p0 + 1) < (m : ℤ); linarith [hk'.2, hsum_pq]
      have h1 : (k - a).toNat < m := (Int.toNat_lt hka0).mpr hkam
      have h2 : a + ((k - a).toNat : ℤ) = k := by rw [Int.toNat_of_nonneg hka0]; ring
      exact ⟨(k - a).toNat, Finset.mem_range.mpr h1, h2⟩
    · intro j _
      rw [← eChar_nat_mul, ← eChar_add]; congr 1; push_cast; ring
  rw [hbij]
  split_ifs with hms
  · rcases hms with ⟨q, rfl⟩
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have h1 : eChar (((m * q : ℤ) : ℝ) / m) = 1 := by
      have : (((m * q : ℤ) : ℝ) / m) = (q : ℝ) := by push_cast; field_simp [hm']
      rw [this, eChar_int]
    have h2 : eChar (((a * (m * q) : ℤ) : ℝ) / m) = 1 := by
      have : (((a * (m * q) : ℤ) : ℝ) / m) = ((a * q : ℤ) : ℝ) := by push_cast; field_simp [hm']
      rw [this, eChar_int]
    rw [h2]; push_cast at h1; simp [h1]
  · have hne : eChar ((s : ℝ) / m) ≠ 1 := by
      intro h1; rcases (eChar_eq_one_iff _).mp h1 with ⟨q, hqr⟩
      have hm' : (m : ℝ) ≠ 0 := by positivity
      have hsr : (s : ℝ) = (m : ℝ) * (q : ℝ) := by field_simp [hm'] at hqr; linarith
      exact hms ⟨q, by exact_mod_cast hsr⟩
    rw [geom_sum_eq hne]
    have hpow : eChar ((s : ℝ) / m) ^ m = 1 := by
      rw [← eChar_nat_mul]
      have hm' : (m : ℝ) ≠ 0 := by positivity
      have : (m : ℝ) * ((s : ℝ) / m) = (s : ℝ) := by field_simp [hm']
      rw [this, eChar_int]
    simp [hpow]

lemma sum_kSet_dvd_inv_le {m g : ℕ} (hm : 1 ≤ m) (hg : 1 ≤ g) :
    ∑ k ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) ≤
      ((m : ℝ) / g) * (1 + Real.log m) := by
  let N := m / (2 * g)
  have hsplit : ∑ k ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) =
      ∑ k ∈ (kSet m).filter (fun k => 0 < k ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) +
      ∑ k ∈ (kSet m).filter (fun k => k < 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) := by
    rw [← Finset.sum_union]
    · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨a, b, c⟩ => (lt_or_gt_of_ne b).elim (fun h => Or.inr ⟨a, h, c⟩) (fun h => Or.inl ⟨a, h, c⟩),
        fun h => h.elim (fun ⟨a, b, c⟩ => ⟨a, ne_of_gt b, c⟩) (fun ⟨a, b, c⟩ => ⟨a, ne_of_lt b, c⟩)⟩
    · refine Finset.disjoint_left.mpr (fun k h1 h2 => ?_)
      simp only [Finset.mem_filter] at h1 h2; omega
  have hpos : ∑ k ∈ (kSet m).filter (fun k => 0 < k ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) ≤
      ((m : ℝ) / (2 * g)) * ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) := by
    rw [Finset.mul_sum]
    let img := (Finset.Icc 1 N).image (fun t : ℕ => ((g * t : ℕ) : ℤ))
    have hsub : (kSet m).filter (fun k => 0 < k ∧ (g : ℤ) ∣ k) ⊆ img := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hks, hkp, q, rfl⟩
      have hqp : 0 < q := by nlinarith [show (0 : ℤ) < g by exact_mod_cast hg]
      have h2k : 2 * ((g : ℤ) * q) ≤ m := by
        have h := (abs_le.mp (abs_le_half_of_mem_kSet hks)).2
        have hr : 2 * ((g : ℝ) * (q : ℝ)) ≤ (m : ℝ) := by push_cast at h; linarith
        exact_mod_cast hr
      refine Finset.mem_image.mpr ⟨q.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by
        push_cast; rw [Int.toNat_of_nonneg hqp.le]⟩
      refine Nat.le_div_iff_mul_le (by positivity) |>.mpr ?_
      have : q.toNat * (2 * g) ≤ m := by
        have h' : (q : ℤ) * (2 * (g : ℤ)) ≤ m := by linarith
        zify; rw [Int.toNat_of_nonneg hqp.le]; exact h'
      exact this
    calc ∑ k ∈ (kSet m).filter (fun k => 0 < k ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|))
        ≤ ∑ k ∈ img, ((m : ℝ) / (2 * |(k : ℝ)|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ t ∈ Finset.Icc 1 N, ((m : ℝ) / (2 * (g : ℝ)) * (1 / (t : ℝ))) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl (fun t ht => ?_)
              -- (g * t : ℝ) > 0
            have htp : 0 < t := (Finset.mem_Icc.mp ht).1
            have hgt : (0 : ℝ) < ((g * t : ℕ) : ℝ) := by positivity
            have : |(((g * t : ℕ) : ℤ) : ℝ)| = (g : ℝ) * (t : ℝ) := by
              rw [Int.cast_natCast, abs_of_pos hgt]; push_cast; ring
            rw [this]; ring
          · intro t₁ _ t₂ _ h
            exact Nat.eq_of_mul_eq_mul_left hg (Int.ofNat.inj h)
  have hneg : ∑ k ∈ (kSet m).filter (fun k => k < 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) ≤
      ((m : ℝ) / (2 * g)) * ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) := by
    rw [Finset.mul_sum]
    let img := (Finset.Icc 1 N).image (fun t : ℕ => -((g * t : ℕ) : ℤ))
    have hsub : (kSet m).filter (fun k => k < 0 ∧ (g : ℤ) ∣ k) ⊆ img := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hks, hkn, q, rfl⟩
      have hqn : q < 0 := by nlinarith [show (0 : ℤ) < g by exact_mod_cast hg]
      have h2k : 2 * ((g : ℤ) * (-q)) ≤ m := by
        have h := (abs_le.mp (abs_le_half_of_mem_kSet hks)).1
        have hr : 2 * ((g : ℝ) * (-(q : ℝ))) ≤ (m : ℝ) := by push_cast at h; linarith
        exact_mod_cast hr
      refine Finset.mem_image.mpr ⟨(-q).toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by
        change -(((g : ℤ) * ((-q).toNat : ℤ))) = (g : ℤ) * q
        rw [Int.toNat_of_nonneg (by omega)]; ring⟩
      refine Nat.le_div_iff_mul_le (by positivity) |>.mpr ?_
      zify; rw [Int.toNat_of_nonneg (by omega)]; linarith
    calc ∑ k ∈ (kSet m).filter (fun k => k < 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|))
        ≤ ∑ k ∈ img, ((m : ℝ) / (2 * |(k : ℝ)|)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ t ∈ Finset.Icc 1 N, ((m : ℝ) / (2 * (g : ℝ)) * (1 / (t : ℝ))) := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl (fun t ht => ?_)
            have htp : 0 < t := (Finset.mem_Icc.mp ht).1
            have hgt : (0 : ℝ) < ((g * t : ℕ) : ℝ) := by positivity
            have : |((-((g * t : ℕ) : ℤ)) : ℝ)| = (g : ℝ) * (t : ℝ) := by
              push_cast; rw [abs_neg, abs_of_pos (by positivity)]
            push_cast at this ⊢; rw [this]; ring
          · intro t₁ _ t₂ _ h
            dsimp at h
            exact Nat.eq_of_mul_eq_mul_left hg (Int.ofNat.inj (neg_inj.mp h))
  have hlog : ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) ≤ 1 + Real.log m := by
    refine le_trans (sum_inv_Icc_le N) ?_
    rcases eq_or_ne N 0 with hN0 | hN0
    · rw [hN0]; simp; exact Real.log_nonneg (by exact_mod_cast hm)
    · have hNm : N ≤ m := Nat.div_le_self m (2 * g)
      have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
      have hNmr : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hNm
      linarith [Real.log_le_log hNp hNmr]
  have hcomb : ∑ k ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k : ℝ)|)) ≤
      ((m : ℝ) / g) * ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) := by
    rw [hsplit]
    calc _ ≤ ((m : ℝ) / (2 * g)) * ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) +
            ((m : ℝ) / (2 * g)) * ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) := add_le_add hpos hneg
      _ = ((m : ℝ) / g) * ∑ t ∈ Finset.Icc 1 N, (1 / (t : ℝ)) := by ring
  exact le_trans hcomb (mul_le_mul_of_nonneg_left hlog (by positivity))

lemma card_linear_congr_le {m f : ℕ} (hm : 1 ≤ m) (hfm : f ∣ m) (k₁ k₂ : ℤ) :
    let g := Nat.gcd k₁.natAbs f
    (((Finset.range m).filter (fun w => Nat.Coprime w m ∧ (f : ℤ) ∣ k₁ * (w : ℤ) + k₂)).card) ≤
      if (g : ℤ) ∣ k₂ then (m * g) / f else 0 := by
  intro g
  have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfm (by omega)
  have hgf : g ∣ f := Nat.gcd_dvd_right _ _
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgf hf0
  have hgk1 : (g : ℤ) ∣ k₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  split_ifs with hgk2
  · let f' := f / g
    have hgf' : g * f' = f := Nat.mul_div_cancel' hgf
    have hf'0 : 0 < f' := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hgf'; omega)
    have hf'm : f' ∣ m := dvd_trans ⟨g, by rw [← hgf', mul_comm]⟩ hfm
    have hdiv_eq : (m * g) / f = m / f' := by
      rw [← hgf', mul_comm m g, Nat.mul_div_mul_left _ _ hg0]
    rw [hdiv_eq]
    rcases hf'm with ⟨q, hmq⟩
    rw [hmq, Nat.mul_div_cancel_left _ hf'0]
    rcases hgk1 with ⟨k₁', hk₁'⟩
    rcases hgk2 with ⟨k₂', hk₂'⟩
    have hcop' : IsCoprime k₁' (f' : ℤ) := by
      have habs : k₁.natAbs = g * k₁'.natAbs := by
        have := congrArg Int.natAbs hk₁'
        simpa [Int.natAbs_mul] using this
      have hgcd : g * Nat.gcd k₁'.natAbs f' = g * 1 := by
        rw [mul_one, ← Nat.gcd_mul_left, ← habs, hgf']
      have h1 : Int.gcd k₁' (f' : ℤ) = 1 := by
        simpa [Int.gcd] using Nat.eq_of_mul_eq_mul_left hg0 hgcd
      exact Int.isCoprime_iff_gcd_eq_one.mpr h1
    let S := (Finset.range (f' * q)).filter
      (fun w => Nat.Coprime w (f' * q) ∧ (f : ℤ) ∣ k₁ * (w : ℤ) + k₂)
    refine le_trans (Finset.card_le_card_of_injOn (fun w => w / f')
      (s := S) (t := Finset.range q) ?_ ?_) (by simp)
    · intro w hw
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (Finset.mem_range.mp (Finset.mem_filter.mp hw).1))
    · intro w₁ hw₁ w₂ hw₂ hq_eq
      have hd1 := (Finset.mem_filter.mp hw₁).2.2
      have hd2 := (Finset.mem_filter.mp hw₂).2.2
      have hdiff : (f : ℤ) ∣ k₁ * ((w₁ : ℤ) - (w₂ : ℤ)) := by
        have : k₁ * ((w₁ : ℤ) - (w₂ : ℤ)) = (k₁ * (w₁ : ℤ) + k₂) - (k₁ * (w₂ : ℤ) + k₂) := by ring
        rw [this]; exact dvd_sub hd1 hd2
      have hdiff' : (g : ℤ) * (f' : ℤ) ∣ (g : ℤ) * (k₁' * ((w₁ : ℤ) - (w₂ : ℤ))) := by
        have hf_eq : (f : ℤ) = (g : ℤ) * (f' : ℤ) := by exact_mod_cast hgf'.symm
        rw [← hf_eq]
        have : (g : ℤ) * (k₁' * ((w₁ : ℤ) - (w₂ : ℤ))) = k₁ * ((w₁ : ℤ) - (w₂ : ℤ)) := by
          rw [hk₁']; ring
        rwa [this]
      have hf'd : (f' : ℤ) ∣ (w₁ : ℤ) - (w₂ : ℤ) :=
        hcop'.symm.dvd_of_dvd_mul_left (Int.dvd_of_mul_dvd_mul_left (by positivity) hdiff')
      have hmod : w₁ % f' = w₂ % f' :=
        Int.natCast_modEq_iff.mp ((Int.modEq_iff_dvd.mpr hf'd).symm)
      dsimp at hq_eq
      have hw1 := (Nat.div_add_mod w₁ f').symm
      have hw2 := (Nat.div_add_mod w₂ f').symm
      rw [hw1, hw2, hq_eq, hmod]
  · simp only [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ ⟨_, hdf⟩
    apply hgk2
    have hgfz : (g : ℤ) ∣ (f : ℤ) := Int.ofNat_dvd.mpr hgf
    have h1 : (g : ℤ) ∣ k₁ * (w : ℤ) + k₂ := dvd_trans hgfz hdf
    have h2 : (g : ℤ) ∣ k₁ * (w : ℤ) := dvd_mul_of_dvd_left hgk1 _
    simpa using dvd_sub h1 h2

noncomputable def bSum (σ : ℤ) (m a₁ b₁ a₂ b₂ : ℕ) : ℂ :=
  ∑ r₁ ∈ (Finset.Ioc a₁ b₁).filter (fun r => Nat.Coprime r m),
    ∑ r₂ ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
      eChar (((-σ) * ((r₁ * invZ r₂ m + r₂ * invZ r₁ m : ℕ) : ℤ) : ℤ) / (m : ℝ))

lemma norm_bSum_le {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {m : ℕ} (hm : 1 ≤ m)
    (a₁ b₁ a₂ b₂ : ℕ) {L : ℝ} (hL0 : 0 ≤ L)
    (hL1 : ((b₁ - a₁ : ℕ) : ℝ) ≤ L) (hL2 : ((b₂ - a₂ : ℕ) : ℝ) ≤ L) :
    ‖bSum σ m a₁ b₁ a₂ b₂‖ ≤
      L ^ 2 * ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ)) +
      2 * ((Nat.divisors m).card : ℝ) * L * (1 + Real.log m) +
      ((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) * (1 + Real.log m) ^ 2 := by
  haveI : NeZero m := ⟨by omega⟩
  let U := (Finset.range m).filter (fun u => Nat.Coprime u m)
  let hat1 : ℤ → ℂ := fun k => ∑ r ∈ Finset.Ioc a₁ b₁, eChar ((r : ℝ) * ((k : ℝ) / m))
  let hat2 : ℤ → ℂ := fun k => ∑ r ∈ Finset.Ioc a₂ b₂, eChar ((r : ℝ) * ((k : ℝ) / m))
  let W : ℤ → ℤ → ℂ := fun k₁ k₂ =>
    ∑ u ∈ U, ∑ v ∈ U,
      eChar (((-(k₁ * (u : ℤ) + k₂ * (v : ℤ)) +
        (-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) : ℝ) / m)
  have hcomplete : bSum σ m a₁ b₁ a₂ b₂ =
      ((1 : ℝ) / ((m : ℝ) ^ 2) : ℂ) *
        ∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m, hat1 k₁ * hat2 k₂ * W k₁ k₂ := by
    have hind : ∀ r : ℕ,
        (if Nat.Coprime r m then (1 : ℂ) else 0) *
          (∑ s ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
            eChar (((-σ) * ((r * invZ s m + s * invZ r m : ℕ) : ℤ) : ℤ) / (m : ℝ))) =
        ∑ u ∈ U, (if (m : ℤ) ∣ ((r : ℤ) - (u : ℤ)) then (1 : ℂ) else 0) *
          ∑ v ∈ U, ∑ s ∈ Finset.Ioc a₂ b₂,
            (if (m : ℤ) ∣ ((s : ℤ) - (v : ℤ)) then (1 : ℂ) else 0) *
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) := by
      intro r
      have huniq : ∀ x : ℕ, ∀ f : ℕ → ℂ,
          (∀ u ∈ U, (m : ℤ) ∣ ((x : ℤ) - (u : ℤ)) → f u = f x) →
          ∑ u ∈ U, (if (m : ℤ) ∣ ((x : ℤ) - (u : ℤ)) then f u else 0) =
            if Nat.Coprime x m then f x else 0 := by
        intro x f hf
        split_ifs with hxc
        · have hmem : x % m ∈ U := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.mod_lt x (by omega)),
             coprime_mod_left.mpr hxc⟩
          rw [Finset.sum_eq_single (x % m)]
          · have hd : (m : ℤ) ∣ ((x : ℤ) - ((x % m : ℕ) : ℤ)) := by
              refine ⟨(x / m : ℕ), ?_⟩
              have := (Nat.div_add_mod x m).symm
              zify at this ⊢; linarith
            rw [if_pos hd, hf _ hmem hd]
          · intro u hu hne
            rw [if_neg]; intro hd
            apply hne
            have hmod : u ≡ x [MOD m] :=
              Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)
            have hm' : u % m = x % m := hmod
            rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)] at hm'
          · intro h; exact False.elim (h hmem)
        · refine Finset.sum_eq_zero (fun u hu => ?_)
          rw [if_neg]; intro hd
          apply hxc
          have hmod : x ≡ u [MOD m] :=
            Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa using dvd_neg.mpr hd))
          have huc := (Finset.mem_filter.mp hu).2
          rwa [Nat.Coprime, hmod.gcd_eq]
      have hphase_eq : ∀ x u y v : ℕ,
          (m : ℤ) ∣ ((x : ℤ) - (u : ℤ)) → (m : ℤ) ∣ ((y : ℤ) - (v : ℤ)) →
          eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) =
          eChar (((-σ) * ((x * invZ y m + y * invZ x m : ℕ) : ℤ) : ℤ) / (m : ℝ)) := by
        intro x u y v hxu hyv
        apply eChar_zmod_eq
        rw [← ZMod.intCast_eq_intCast_iff]
        have hx : (x : ZMod m) = (u : ZMod m) := by
          rw [← sub_eq_zero]
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hxu
        have hy : (y : ZMod m) = (v : ZMod m) := by
          rw [← sub_eq_zero]
          exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hyv
        have hix : invZ x m = invZ u m := by unfold invZ; exact_mod_cast congrArg (fun z : ZMod m => z⁻¹.val) hx
        have hiy : invZ y m = invZ v m := by unfold invZ; exact_mod_cast congrArg (fun z : ZMod m => z⁻¹.val) hy
        push_cast; simp [hx, hy, hix, hiy]
      have hrhs : ∀ u ∈ U,
          (∑ v ∈ U, ∑ s ∈ Finset.Ioc a₂ b₂,
            (if (m : ℤ) ∣ ((s : ℤ) - (v : ℤ)) then (1 : ℂ) else 0) *
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ))) =
          ∑ s ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
            eChar (((-σ) * ((u * invZ s m + s * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) := by
        intro u _
        rw [Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp_rw [ite_mul, one_mul, zero_mul]
        exact huniq s _ (fun v _ hsv => hphase_eq u u s v (by simp) hsv)
      have hstep : ∑ u ∈ U, (if (m : ℤ) ∣ ((r : ℤ) - (u : ℤ)) then (1 : ℂ) else 0) *
          (∑ v ∈ U, ∑ s ∈ Finset.Ioc a₂ b₂,
            (if (m : ℤ) ∣ ((s : ℤ) - (v : ℤ)) then (1 : ℂ) else 0) *
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ))) =
          ∑ u ∈ U, if (m : ℤ) ∣ ((r : ℤ) - (u : ℤ)) then
            (∑ s ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
              eChar (((-σ) * ((u * invZ s m + s * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ))) else 0 := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [hrhs u hu]; split_ifs <;> simp
      rw [hstep, huniq r]
      · split_ifs <;> simp
      · intro u _ hru
        refine Finset.sum_congr rfl (fun s _ => hphase_eq r u s s hru (by simp))
    unfold bSum
    rw [Finset.sum_filter]
    have hlhs : ∀ r ∈ Finset.Ioc a₁ b₁,
        (if Nat.Coprime r m then
          ∑ r₂ ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
            eChar (((-σ) * ((r * invZ r₂ m + r₂ * invZ r m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0) =
        ∑ u ∈ U, ∑ v ∈ U, ∑ s ∈ Finset.Ioc a₂ b₂,
          ((1 : ℂ) / m * ∑ k₁ ∈ kSet m, eChar (((k₁ * ((r : ℤ) - (u : ℤ)) : ℤ) : ℝ) / m)) *
          ((1 : ℂ) / m * ∑ k₂ ∈ kSet m, eChar (((k₂ * ((s : ℤ) - (v : ℤ)) : ℤ) : ℝ) / m)) *
          eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) := by
      intro r _
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h0 : (if Nat.Coprime r m then
          ∑ r₂ ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
            eChar (((-σ) * ((r * invZ r₂ m + r₂ * invZ r m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0) =
          (if Nat.Coprime r m then (1 : ℂ) else 0) *
            ∑ r₂ ∈ (Finset.Ioc a₂ b₂).filter (fun r => Nat.Coprime r m),
              eChar (((-σ) * ((r * invZ r₂ m + r₂ * invZ r m : ℕ) : ℤ) : ℤ) / (m : ℝ)) := by
        split_ifs <;> simp
      rw [h0, hind r]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      simp_rw [sum_kSet_eChar hm]
      by_cases h1 : (m : ℤ) ∣ (r : ℤ) - (u : ℤ) <;>
        by_cases h2 : (m : ℤ) ∣ (s : ℤ) - (v : ℤ) <;>
        simp [h1, h2, hm']
    rw [Finset.sum_congr rfl hlhs]
    -- Rearrange sums in fixed clean order
    have hfactor : ∀ (r : ℕ) (u v s : ℕ),
        ((1 : ℂ) / m * ∑ k₁ ∈ kSet m, eChar (((k₁ * ((r : ℤ) - (u : ℤ)) : ℤ) : ℝ) / m)) *
        ((1 : ℂ) / m * ∑ k₂ ∈ kSet m, eChar (((k₂ * ((s : ℤ) - (v : ℤ)) : ℤ) : ℝ) / m)) *
        eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) =
        ((1 : ℝ) / ((m : ℝ) ^ 2) : ℂ) * ∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m,
          eChar ((r : ℝ) * ((k₁ : ℝ) / m)) * eChar ((s : ℝ) * ((k₂ : ℝ) / m)) *
          eChar (((-(k₁ * (u : ℤ) + k₂ * (v : ℤ)) +
            (-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) : ℝ) / m) := by
      intro r u v s
      have hc : ((1 : ℂ) / m) * ((1 : ℂ) / m) = ((1 : ℝ) / ((m : ℝ) ^ 2) : ℂ) := by
        push_cast; ring
      calc _ = (((1 : ℂ) / m) * ((1 : ℂ) / m)) *
            ((∑ k₁ ∈ kSet m, eChar (((k₁ * ((r : ℤ) - (u : ℤ)) : ℤ) : ℝ) / m)) *
             (∑ k₂ ∈ kSet m, eChar (((k₂ * ((s : ℤ) - (v : ℤ)) : ℤ) : ℝ) / m)) *
             eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ))) := by ring
        _ = _ := by
          rw [hc]; congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
          simp_rw [← eChar_add]; congr 1; push_cast; ring
    simp_rw [hfactor, ← Finset.mul_sum]
    congr 1
    trans ∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m, ∑ r ∈ Finset.Ioc a₁ b₁, ∑ s ∈ Finset.Ioc a₂ b₂,
      ∑ u ∈ U, ∑ v ∈ U,
        eChar ((r : ℝ) * ((k₁ : ℝ) / m)) * eChar ((s : ℝ) * ((k₂ : ℝ) / m)) *
        eChar (((-(k₁ * (u : ℤ) + k₂ * (v : ℤ)) +
          (-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) : ℝ) / m)
    · conv_lhs =>
        arg 2; ext r; arg 2; ext u; arg 2; ext v
        rw [Finset.sum_comm]
        arg 2; ext k₁; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext r; arg 2; ext u
        rw [Finset.sum_comm]
        arg 2; ext k₁; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext r
        rw [Finset.sum_comm]
        arg 2; ext k₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k₂ _ => Finset.sum_congr rfl (fun r _ => ?_))
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
    · refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
      dsimp [hat1, hat2, W]
      have hA : (∑ r ∈ Finset.Ioc a₁ b₁, eChar ((r : ℝ) * ((k₁ : ℝ) / m))) *
          (∑ s ∈ Finset.Ioc a₂ b₂, eChar ((s : ℝ) * ((k₂ : ℝ) / m))) =
          ∑ r ∈ Finset.Ioc a₁ b₁, ∑ s ∈ Finset.Ioc a₂ b₂,
            eChar ((r : ℝ) * ((k₁ : ℝ) / m)) * eChar ((s : ℝ) * ((k₂ : ℝ) / m)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun u _ => ?_); rw [Finset.mul_sum]
      rw [hA, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_); rw [Finset.mul_sum]
  -- Change variables u = w * v mod m in W k₁ k₂
  have hW_eq : ∀ k₁ k₂ : ℤ,
      W k₁ k₂ = ∑ w ∈ U, eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ)) *
        ∑ v ∈ U, eChar (((-(k₁ * (w : ℤ) + k₂)) * (v : ℤ) : ℤ) / (m : ℝ)) := by
    intro k₁ k₂
    dsimp [W]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_congr rfl (fun w _ => Finset.mul_sum _ _ _)]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    have hvc : Nat.Coprime v m := (Finset.mem_filter.mp hv).2
    refine (Finset.sum_bij (fun w _ => (w * v) % m) ?_ ?_ ?_ ?_).symm
    · intro w hw
      have hwc := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        coprime_mod_left.mpr (hwc.mul_left hvc)⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hr1 := Finset.mem_range.mp (Finset.mem_filter.mp hw₁).1
      have hr2 := Finset.mem_range.mp (Finset.mem_filter.mp hw₂).1
      have hm1 : ((w₁ : ZMod m) * (v : ZMod m)) = ((w₂ : ZMod m) * (v : ZMod m)) := by
        have := congrArg (fun n : ℕ => (n : ZMod m)) heq
        simpa using this
      have hvu : IsUnit (v : ZMod m) := zmod_isUnit_of_coprime hvc
      have hw12 : (w₁ : ZMod m) = (w₂ : ZMod m) := hvu.mul_right_cancel hm1
      have : w₁ % m = w₂ % m := by
        simpa [ZMod.val_natCast] using congrArg ZMod.val hw12
      rwa [Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at this
    · intro u hu
      have huc := (Finset.mem_filter.mp hu).2
      let w := (u * invZ v m) % m
      have hivc : Nat.Coprime (invZ v m) m := by
        have hvi : (v : ZMod m) * ((invZ v m : ℕ) : ZMod m) = 1 := by
          simpa using zmod_mul_invZ (c := m) (x := (v : ℤ)) hvc.isCoprime
        have hd : (m : ℤ) ∣ (invZ v m : ℤ) * (v : ℤ) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, mul_comm, hvi, sub_self]
        rcases hd with ⟨q, hq⟩
        exact Int.isCoprime_iff_gcd_eq_one.mp (show IsCoprime (invZ v m : ℤ) (m : ℤ) from ⟨(v : ℤ), -q, by linarith⟩)
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
        coprime_mod_left.mpr (huc.mul_left hivc)⟩, ?_⟩
      have hmod : ((w * v : ℕ) : ZMod m) = (u : ZMod m) := by
        have h1 : (v : ZMod m) * ((invZ v m : ℕ) : ZMod m) = 1 := by
          simpa using zmod_mul_invZ (c := m) (x := (v : ℤ)) hvc.isCoprime
        simp only [w, Nat.cast_mul, ZMod.natCast_mod]
        calc (u : ZMod m) * ((invZ v m : ℕ) : ZMod m) * (v : ZMod m)
            = (u : ZMod m) * ((v : ZMod m) * ((invZ v m : ℕ) : ZMod m)) := by ring
          _ = (u : ZMod m) := by rw [h1, mul_one]
      have hval := congrArg ZMod.val hmod
      simp only [ZMod.val_natCast, Nat.mod_mul_mod,
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)] at hval
      exact hval
    · intro w hw
      have hwc := (Finset.mem_filter.mp hw).2
      rw [← eChar_add]
      have hsum : (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) : ℝ) / m +
          (((-(k₁ * (w : ℤ) + k₂)) * (v : ℤ) : ℤ) : ℝ) / m =
          ((((-σ) * ((w + invZ w m : ℕ) : ℤ) + (-(k₁ * (w : ℤ) + k₂)) * (v : ℤ)) : ℤ) : ℝ) / m := by
        push_cast; ring
      clear hsum
      trans eChar (((((-σ) * ((w + invZ w m : ℕ) : ℤ) + (-(k₁ * (w : ℤ) + k₂)) * (v : ℤ)) : ℤ) : ℝ) / m)
      · congr 1; push_cast; rw [add_div]
      · apply eChar_zmod_eq; rw [← ZMod.intCast_eq_intCast_iff]
        have hvi : (v : ZMod m) * ((invZ v m : ℕ) : ZMod m) = 1 := by
          simpa using zmod_mul_invZ (c := m) (x := (v : ℤ)) hvc.isCoprime
        have hwi : (w : ZMod m) * ((invZ w m : ℕ) : ZMod m) = 1 := by
          simpa using zmod_mul_invZ (c := m) (x := (w : ℤ)) hwc.isCoprime
        have hwvi : ((invZ (((w * v) % m : ℕ) : ℤ) m : ℕ) : ZMod m) =
            ((invZ w m : ℕ) : ZMod m) * ((invZ v m : ℕ) : ZMod m) := by
          have h1 : (((w * v) % m : ℕ) : ZMod m) * ((invZ (((w * v) % m : ℕ) : ℤ) m : ℕ) : ZMod m) = 1 := by
            simpa using zmod_mul_invZ (c := m) (x := (((w * v) % m : ℕ) : ℤ))
              (coprime_mod_left.mpr (hwc.mul_left hvc)).isCoprime
          have h2 : (((w * v) % m : ℕ) : ZMod m) = (w : ZMod m) * (v : ZMod m) := by simp
          rw [h2] at h1
          have h3 : ((w : ZMod m) * (v : ZMod m)) * (((invZ w m : ℕ) : ZMod m) * ((invZ v m : ℕ) : ZMod m)) = 1 := by
            calc _ = ((w : ZMod m) * ((invZ w m : ℕ) : ZMod m)) * ((v : ZMod m) * ((invZ v m : ℕ) : ZMod m)) := by ring
              _ = 1 := by rw [hwi, hvi, one_mul]
          have hu' : IsUnit ((w : ZMod m) * (v : ZMod m)) := IsUnit.of_mul_eq_one _ h3
          exact hu'.mul_left_cancel (h1.trans h3.symm)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Nat.cast_add,
          Nat.cast_mul, hwvi, ZMod.natCast_mod]
        have hc1 : (w : ZMod m) * (v : ZMod m) * ((invZ v m : ℕ) : ZMod m) = (w : ZMod m) := by
          rw [mul_assoc, hvi, mul_one]
        have hc2 : (v : ZMod m) * (((invZ w m : ℕ) : ZMod m) * ((invZ v m : ℕ) : ZMod m)) =
            ((invZ w m : ℕ) : ZMod m) := by
          calc _ = ((invZ w m : ℕ) : ZMod m) * ((v : ZMod m) * ((invZ v m : ℕ) : ZMod m)) := by ring
            _ = _ := by rw [hvi, mul_one]
        rw [hc1, hc2]; ring
        -- Bound ‖W 0 0‖
  have hW00 : ‖W 0 0‖ ≤ ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ ((15 : ℝ) / 8) := by
    rw [hW_eq 0 0]
    have h1 : ∀ w ∈ U, (∑ v ∈ U, eChar (((-(0 * (w : ℤ) + 0)) * (v : ℤ) : ℤ) / (m : ℝ))) = (U.card : ℂ) := by
      intro w _; simp [eChar_zero]
    rw [Finset.sum_congr rfl (fun w hw => by rw [h1 w hw]), ← Finset.sum_mul, norm_mul]
    have hks : (∑ w ∈ U, eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ))) =
        kSum (-σ) (-σ) m := by
      unfold kSum; refine Finset.sum_congr rfl (fun w _ => by congr 1; push_cast; ring)
    rw [hks]
    have hcopσ : IsCoprime (-σ) (m : ℤ) := by
      rcases hσ with rfl | rfl; exact IsCoprime.neg_left isCoprime_one_left; simpa using isCoprime_one_left
    have hkb := norm_kSum_diag_le hm hcopσ
    have hUc : ‖(U.card : ℂ)‖ ≤ (m : ℝ) := by
      rw [Complex.norm_natCast]
      exact_mod_cast le_trans (Finset.card_filter_le _ _) (Finset.card_range m).le
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    calc ‖kSum (-σ) (-σ) m‖ * ‖(U.card : ℂ)‖
        ≤ (((Nat.divisors m).card : ℝ) * (m : ℝ) ^ ((7 : ℝ) / 8)) * (m : ℝ) :=
          mul_le_mul hkb hUc (by positivity) (by positivity)
      _ = ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ ((15 : ℝ) / 8) := by
          rw [mul_assoc]; congr 1
          conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
          rw [← Real.rpow_add hm0]; norm_num
  -- Bound ‖W k₁ k₂‖ for general (k₁, k₂) via Ramanujan
  have hW_gen : ∀ k₁ k₂ : ℤ,
      ‖W k₁ k₂‖ ≤ ∑ f ∈ m.divisors,
        if ((Nat.gcd k₁.natAbs f : ℕ) : ℤ) ∣ k₂ then
          (m : ℝ) * (Nat.gcd k₁.natAbs f : ℝ) else 0 := by
    intro k₁ k₂
    rw [hW_eq k₁ k₂]
    have hr : ∀ w ∈ U,
        eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ)) *
          (∑ v ∈ U, eChar (((-(k₁ * (w : ℤ) + k₂)) * (v : ℤ) : ℤ) / (m : ℝ))) =
        ∑ f ∈ m.divisors, (ArithmeticFunction.moebius (m / f) : ℂ) *
          (if (f : ℤ) ∣ k₁ * (w : ℤ) + k₂ then
            (f : ℂ) * eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0) := by
      intro w _
      have hram := ramanujan_eq m hm (-(k₁ * (w : ℤ) + k₂))
      have hram' : (∑ v ∈ U, eChar (((-(k₁ * (w : ℤ) + k₂)) * (v : ℤ) : ℤ) / (m : ℝ))) =
          ∑ f ∈ m.divisors, (ArithmeticFunction.moebius (m / f) : ℂ) *
            (if (f : ℤ) ∣ -(k₁ * (w : ℤ) + k₂) then (f : ℂ) else 0) := by
        rw [← hram]
      rw [hram', Finset.mul_sum]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      by_cases hd : (f : ℤ) ∣ k₁ * (w : ℤ) + k₂
      · have hdn : (f : ℤ) ∣ -(k₁ * (w : ℤ) + k₂) := dvd_neg.mpr hd
        rw [if_pos hd, if_pos hdn]; ring
      · have hdn : ¬((f : ℤ) ∣ -(k₁ * (w : ℤ) + k₂)) := fun h => hd (dvd_neg.mp h)
        rw [if_neg hd, if_neg hdn, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hr, Finset.sum_comm]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun f hf => ?_))
    rw [← Finset.mul_sum, norm_mul]
    have hmu : ‖(ArithmeticFunction.moebius (m / f) : ℂ)‖ ≤ 1 := by
      have : |(ArithmeticFunction.moebius (m / f) : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast this
    have hsum_le : ‖∑ w ∈ U, if (f : ℤ) ∣ k₁ * (w : ℤ) + k₂ then
        (f : ℂ) * eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0‖ ≤
        (f : ℝ) * ((Finset.filter (fun w : ℕ => (f : ℤ) ∣ k₁ * (w : ℤ) + k₂) U).card : ℝ) := by
      calc ‖∑ w ∈ U, if (f : ℤ) ∣ k₁ * (w : ℤ) + k₂ then
              (f : ℂ) * eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0‖
          ≤ ∑ w ∈ U, ‖if (f : ℤ) ∣ k₁ * (w : ℤ) + k₂ then
              (f : ℂ) * eChar (((-σ) * ((w + invZ w m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0‖ :=
            norm_sum_le _ _
        _ = ∑ w ∈ U, if (f : ℤ) ∣ k₁ * (w : ℤ) + k₂ then (f : ℝ) else 0 := by
            refine Finset.sum_congr rfl (fun w _ => ?_)
            split_ifs
            · rw [norm_mul, Complex.norm_natCast, norm_eChar, mul_one]
            · exact norm_zero
        _ = (f : ℝ) * (((Finset.filter (fun w : ℕ => (f : ℤ) ∣ k₁ * (w : ℤ) + k₂) U).card : ℕ) : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfm : f ∣ m := (Nat.mem_divisors.mp hf).1
    have hf0 : 0 < f := Nat.pos_of_dvd_of_pos hfm (by omega)
    have hcc := card_linear_congr_le hm hfm k₁ k₂
    have hflt : Finset.filter (fun w : ℕ => (f : ℤ) ∣ k₁ * (w : ℤ) + k₂) U =
        Finset.filter (fun w : ℕ => Nat.Coprime w m ∧ (f : ℤ) ∣ k₁ * (w : ℤ) + k₂) (Finset.range m) := by
      ext w; simp [U, and_assoc]
    rw [hflt] at hsum_le
    calc _ ≤ 1 * ((f : ℝ) * (((Finset.range m).filter
            (fun w => Nat.Coprime w m ∧ (f : ℤ) ∣ k₁ * (w : ℤ) + k₂)).card : ℝ)) :=
          mul_le_mul hmu hsum_le (by positivity) (by norm_num)
      _ ≤ _ := by
          rw [one_mul]
          have hcc' : ((Finset.filter (fun w : ℕ => Nat.Coprime w m ∧ (f : ℤ) ∣ k₁ * (w : ℤ) + k₂)
              (Finset.range m)).card) ≤
              if ((Nat.gcd k₁.natAbs f : ℕ) : ℤ) ∣ k₂ then (m * Nat.gcd k₁.natAbs f) / f else 0 := hcc
          split_ifs with hgk2
          · rw [if_pos hgk2] at hcc'
            have h1 : (f : ℝ) * (((m * Nat.gcd k₁.natAbs f) / f : ℕ) : ℝ) ≤
                (m : ℝ) * (Nat.gcd k₁.natAbs f : ℝ) := by
              exact_mod_cast Nat.mul_div_le (m * Nat.gcd k₁.natAbs f) f
            exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcc') (by positivity)) h1
          · rw [if_neg hgk2] at hcc'
            have h0 : (Finset.filter (fun w : ℕ => Nat.Coprime w m ∧ (f : ℤ) ∣ k₁ * (w : ℤ) + k₂) (Finset.range m)).card = 0 := Nat.eq_zero_of_le_zero hcc'
            simp [h0]
  -- Bounds on hat1 and hat2
  have hhat1_0 : ‖hat1 0‖ ≤ L := le_trans (norm_sum_Ioc_eChar_le a₁ b₁ _) hL1
  have hhat2_0 : ‖hat2 0‖ ≤ L := le_trans (norm_sum_Ioc_eChar_le a₂ b₂ _) hL2
  have hhat1_nz : ∀ k ∈ kSet m, k ≠ 0 → ‖hat1 k‖ ≤ (m : ℝ) / (2 * |(k : ℝ)|) := by
    intro k hk hknz
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hx0 : (k : ℝ) / m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hknz) hm0.ne'
    have hx : |(k : ℝ) / m| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hm0, div_le_div_iff₀ hm0 (by norm_num)]
      linarith [abs_le_half_of_mem_kSet hk]
    refine le_trans (norm_sum_Ioc_eChar_le_inv a₁ b₁ hx0 hx) (le_of_eq ?_)
    rw [abs_div, abs_of_pos hm0]; field_simp [hm0.ne', abs_ne_zero.mpr (Int.cast_ne_zero.mpr hknz)]
  have hhat2_nz : ∀ k ∈ kSet m, k ≠ 0 → ‖hat2 k‖ ≤ (m : ℝ) / (2 * |(k : ℝ)|) := by
    intro k hk hknz
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hx0 : (k : ℝ) / m ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hknz) hm0.ne'
    have hx : |(k : ℝ) / m| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hm0, div_le_div_iff₀ hm0 (by norm_num)]
      linarith [abs_le_half_of_mem_kSet hk]
    refine le_trans (norm_sum_Ioc_eChar_le_inv a₂ b₂ hx0 hx) (le_of_eq ?_)
    rw [abs_div, abs_of_pos hm0]; field_simp [hm0.ne', abs_ne_zero.mpr (Int.cast_ne_zero.mpr hknz)]
  -- Split (k₁, k₂) ∈ kSet m × kSet m into 4 parts
  rw [hcomplete, norm_mul]
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hinv_norm : ‖((1 : ℝ) / ((m : ℝ) ^ 2) : ℂ)‖ = 1 / (m : ℝ) ^ 2 := by
    have : (((1 : ℝ) / (m : ℝ) ^ 2 : ℝ) : ℂ) = ((1 : ℝ) / ((m : ℝ) ^ 2) : ℂ) := by push_cast; rfl
    rw [← this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hinv_norm]
  let Kz := (kSet m).erase 0
  have hsplitK : ∀ F : ℤ → ℝ, ∑ k ∈ kSet m, F k = F 0 + ∑ k ∈ Kz, F k :=
    fun F => (Finset.add_sum_erase _ F (zero_mem_kSet hm)).symm
  have htri : ‖∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m, hat1 k₁ * hat2 k₂ * W k₁ k₂‖ ≤
      ‖hat1 0‖ * ‖hat2 0‖ * ‖W 0 0‖ +
      ‖hat1 0‖ * (∑ k₂ ∈ Kz, ‖hat2 k₂‖ * ‖W 0 k₂‖) +
      ‖hat2 0‖ * (∑ k₁ ∈ Kz, ‖hat1 k₁‖ * ‖W k₁ 0‖) +
      ∑ k₁ ∈ Kz, ∑ k₂ ∈ Kz, ‖hat1 k₁‖ * ‖hat2 k₂‖ * ‖W k₁ k₂‖ := by
    calc ‖∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m, hat1 k₁ * hat2 k₂ * W k₁ k₂‖
        ≤ ∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m, ‖hat1 k₁‖ * ‖hat2 k₂‖ * ‖W k₁ k₂‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k₁ _ => ?_))
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k₂ _ => ?_))
          rw [norm_mul, norm_mul]
      _ = _ := by
          rw [hsplitK]
          simp_rw [hsplitK (fun k₂ => ‖hat1 _‖ * ‖hat2 k₂‖ * ‖W _ k₂‖)]
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          have hc1 : (∑ x ∈ Kz, ‖hat1 0‖ * ‖hat2 x‖ * ‖W 0 x‖) =
              ∑ x ∈ Kz, ‖hat1 0‖ * (‖hat2 x‖ * ‖W 0 x‖) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
          have hc2 : (∑ x ∈ Kz, ‖hat1 x‖ * ‖hat2 0‖ * ‖W x 0‖) =
              ∑ x ∈ Kz, ‖hat2 0‖ * (‖hat1 x‖ * ‖W x 0‖) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
          rw [hc1, hc2]; ring
  have hp00 : (1 / (m : ℝ) ^ 2) * (‖hat1 0‖ * ‖hat2 0‖ * ‖W 0 0‖) ≤
      L ^ 2 * ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ)) := by
    have h1 : ‖hat1 0‖ * ‖hat2 0‖ * ‖W 0 0‖ ≤
        L * L * (((Nat.divisors m).card : ℝ) * (m : ℝ) ^ ((15 : ℝ) / 8)) :=
      mul_le_mul (mul_le_mul hhat1_0 hhat2_0 (by positivity) hL0) hW00 (by positivity) (by positivity)
    calc _ ≤ (1 / (m : ℝ) ^ 2) * (L * L * (((Nat.divisors m).card : ℝ) * (m : ℝ) ^ ((15 : ℝ) / 8))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = L ^ 2 * ((Nat.divisors m).card : ℝ) * ((m : ℝ) ^ ((15 : ℝ) / 8) * (m : ℝ) ^ (-(2 : ℝ))) := by
          rw [Real.rpow_neg hm0.le, show (m : ℝ) ^ (2 : ℝ) = (m : ℝ) ^ 2 by norm_cast]; ring
      _ = _ := by rw [← Real.rpow_add hm0]; norm_num
  have hp01 : (1 / (m : ℝ) ^ 2) * (‖hat1 0‖ * (∑ k₂ ∈ Kz, ‖hat2 k₂‖ * ‖W 0 k₂‖)) ≤
      ((Nat.divisors m).card : ℝ) * L * (1 + Real.log m) := by
    have hsum : ∑ k₂ ∈ Kz, ‖hat2 k₂‖ * ‖W 0 k₂‖ ≤
        ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ 2 * (1 + Real.log m) := by
      calc ∑ k₂ ∈ Kz, ‖hat2 k₂‖ * ‖W 0 k₂‖
          ≤ ∑ k₂ ∈ Kz, ((m : ℝ) / (2 * |(k₂ : ℝ)|)) *
              (∑ f ∈ m.divisors, if (f : ℤ) ∣ k₂ then (m : ℝ) * (f : ℝ) else 0) := by
            refine Finset.sum_le_sum (fun k₂ hk₂ => ?_)
            rcases Finset.mem_erase.mp hk₂ with ⟨hne, hks⟩
            refine mul_le_mul (hhat2_nz k₂ hks hne) ?_ (by positivity) (by positivity)
            simpa using hW_gen 0 k₂
        _ = ∑ f ∈ m.divisors, ((m : ℝ) * (f : ℝ)) *
              ∑ k₂ ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (f : ℤ) ∣ k), ((m : ℝ) / (2 * |(k₂ : ℝ)|)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun f _ => ?_)
            have hkz : ∀ F : ℤ → ℝ, ∑ k ∈ Kz, F k = ∑ k ∈ kSet m, if k ≠ 0 then F k else 0 := by
              intro F; rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext k; simp [Kz, and_comm]) (fun _ _ => rfl)
            rw [hkz]; conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases h1 : k ≠ 0 <;> by_cases h2 : (f : ℤ) ∣ k <;> simp [h1, h2, mul_comm]
        _ ≤ ∑ f ∈ m.divisors, (m : ℝ) ^ 2 * (1 + Real.log m) := by
            refine Finset.sum_le_sum (fun f hf => ?_)
            have hf0 : 1 ≤ f := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hf).1 (by omega)
            have hf' : (f : ℝ) ≠ 0 := by positivity
            calc ((m : ℝ) * (f : ℝ)) * _
                ≤ ((m : ℝ) * (f : ℝ)) * (((m : ℝ) / f) * (1 + Real.log m)) :=
                  mul_le_mul_of_nonneg_left (sum_kSet_dvd_inv_le hm hf0) (by positivity)
              _ = (m : ℝ) ^ 2 * (1 + Real.log m) := by field_simp [hf']
        _ = _ := by simp [mul_assoc]
    calc _ ≤ (1 / (m : ℝ) ^ 2) * (L * (((Nat.divisors m).card : ℝ) * (m : ℝ) ^ 2 * (1 + Real.log m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hhat1_0 hsum (by positivity) hL0) (by positivity)
      _ = _ := by field_simp [hm0.ne']
  have hp10 : (1 / (m : ℝ) ^ 2) * (‖hat2 0‖ * (∑ k₁ ∈ Kz, ‖hat1 k₁‖ * ‖W k₁ 0‖)) ≤
      ((Nat.divisors m).card : ℝ) * L * (1 + Real.log m) := by
    have hsum : ∑ k₁ ∈ Kz, ‖hat1 k₁‖ * ‖W k₁ 0‖ ≤
        ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ 2 * (1 + Real.log m) := by
      -- For k₂ = 0: f ∣ k₁ * w with (w, f) = 1 iff f ∣ k₁
      have hW10 : ∀ k₁ : ℤ, ‖W k₁ 0‖ ≤ ∑ f ∈ m.divisors,
          if (f : ℤ) ∣ k₁ then (m : ℝ) * (f : ℝ) else 0 := by
        intro k₁
        have hsym : W k₁ 0 = W 0 k₁ := by
          dsimp [W]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
          congr 1; push_cast; ring
        rw [hsym]; simpa using hW_gen 0 k₁
      calc ∑ k₁ ∈ Kz, ‖hat1 k₁‖ * ‖W k₁ 0‖
          ≤ ∑ k₁ ∈ Kz, ((m : ℝ) / (2 * |(k₁ : ℝ)|)) *
              (∑ f ∈ m.divisors, if (f : ℤ) ∣ k₁ then (m : ℝ) * (f : ℝ) else 0) := by
            refine Finset.sum_le_sum (fun k₁ hk₁ => ?_)
            rcases Finset.mem_erase.mp hk₁ with ⟨hne, hks⟩
            exact mul_le_mul (hhat1_nz k₁ hks hne) (hW10 k₁) (by positivity) (by positivity)
        _ = ∑ f ∈ m.divisors, ((m : ℝ) * (f : ℝ)) *
              ∑ k₁ ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (f : ℤ) ∣ k), ((m : ℝ) / (2 * |(k₁ : ℝ)|)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun f _ => ?_)
            have hkz : ∀ F : ℤ → ℝ, ∑ k ∈ Kz, F k = ∑ k ∈ kSet m, if k ≠ 0 then F k else 0 := by
              intro F; rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext k; simp [Kz, and_comm]) (fun _ _ => rfl)
            rw [hkz]; conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            by_cases h1 : k ≠ 0 <;> by_cases h2 : (f : ℤ) ∣ k <;> simp [h1, h2, mul_comm]
        _ ≤ ∑ f ∈ m.divisors, (m : ℝ) ^ 2 * (1 + Real.log m) := by
            refine Finset.sum_le_sum (fun f hf => ?_)
            have hf0 : 1 ≤ f := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hf).1 (by omega)
            have hf' : (f : ℝ) ≠ 0 := by positivity
            calc ((m : ℝ) * (f : ℝ)) * _
                ≤ ((m : ℝ) * (f : ℝ)) * (((m : ℝ) / f) * (1 + Real.log m)) :=
                  mul_le_mul_of_nonneg_left (sum_kSet_dvd_inv_le hm hf0) (by positivity)
              _ = (m : ℝ) ^ 2 * (1 + Real.log m) := by field_simp [hf']
        _ = _ := by simp [mul_assoc]
    calc _ ≤ (1 / (m : ℝ) ^ 2) * (L * (((Nat.divisors m).card : ℝ) * (m : ℝ) ^ 2 * (1 + Real.log m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hhat2_0 hsum (by positivity) hL0) (by positivity)
      _ = _ := by field_simp [hm0.ne']
  have hp11 : (1 / (m : ℝ) ^ 2) * (∑ k₁ ∈ Kz, ∑ k₂ ∈ Kz, ‖hat1 k₁‖ * ‖hat2 k₂‖ * ‖W k₁ k₂‖) ≤
      ((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) * (1 + Real.log m) ^ 2 := by
    have hsum : ∑ k₁ ∈ Kz, ∑ k₂ ∈ Kz, ‖hat1 k₁‖ * ‖hat2 k₂‖ * ‖W k₁ k₂‖ ≤
        ((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) ^ 3 * (1 + Real.log m) ^ 2 := by
      have hle_g : ∀ f ∈ m.divisors, ∀ k₁ k₂ : ℤ,
          (if ((Nat.gcd k₁.natAbs f : ℕ) : ℤ) ∣ k₂ then (m : ℝ) * (Nat.gcd k₁.natAbs f : ℝ) else 0) ≤
          ∑ g ∈ f.divisors, if (g : ℤ) ∣ k₁ ∧ (g : ℤ) ∣ k₂ then (m : ℝ) * (g : ℝ) else 0 := by
        intro f hf k₁ k₂
        have hf0 : f ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hf).1 (by omega)).ne'
        let g₀ := Nat.gcd k₁.natAbs f
        have hg₀_mem : g₀ ∈ f.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hf0⟩
        have hg₀_k1 : (g₀ : ℤ) ∣ k₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        refine le_trans ?_ (Finset.single_le_sum (f := fun g : ℕ =>
          if (g : ℤ) ∣ k₁ ∧ (g : ℤ) ∣ k₂ then (m : ℝ) * (g : ℝ) else 0)
          (fun g _ => by by_cases h : (g : ℤ) ∣ k₁ ∧ (g : ℤ) ∣ k₂; (rw [if_pos h]; exact mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg g)); simp [h]) hg₀_mem)
        by_cases h2 : (g₀ : ℤ) ∣ k₂ <;> simp [g₀, hg₀_k1, h2]
      calc ∑ k₁ ∈ Kz, ∑ k₂ ∈ Kz, ‖hat1 k₁‖ * ‖hat2 k₂‖ * ‖W k₁ k₂‖
          ≤ ∑ k₁ ∈ Kz, ∑ k₂ ∈ Kz,
              ((m : ℝ) / (2 * |(k₁ : ℝ)|)) * ((m : ℝ) / (2 * |(k₂ : ℝ)|)) *
              ∑ f ∈ m.divisors, ∑ g ∈ f.divisors,
                if (g : ℤ) ∣ k₁ ∧ (g : ℤ) ∣ k₂ then (m : ℝ) * (g : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun k₁ hk₁ => Finset.sum_le_sum (fun k₂ hk₂ => ?_))
            rcases Finset.mem_erase.mp hk₁ with ⟨hn1, hs1⟩
            rcases Finset.mem_erase.mp hk₂ with ⟨hn2, hs2⟩
            refine mul_le_mul (mul_le_mul (hhat1_nz k₁ hs1 hn1) (hhat2_nz k₂ hs2 hn2)
              (by positivity) (by positivity))
              (le_trans (hW_gen k₁ k₂) (Finset.sum_le_sum (fun f hf => hle_g f hf k₁ k₂)))
              (by positivity) (by positivity)
        _ = ∑ f ∈ m.divisors, ∑ g ∈ f.divisors, ((m : ℝ) * (g : ℝ)) *
              (∑ k₁ ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k₁ : ℝ)|))) *
              (∑ k₂ ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (g : ℤ) ∣ k), ((m : ℝ) / (2 * |(k₂ : ℝ)|))) := by
            trans ∑ f ∈ m.divisors, ∑ g ∈ f.divisors, ∑ k₁ ∈ Kz, ∑ k₂ ∈ Kz,
              ((m : ℝ) / (2 * |(k₁ : ℝ)|)) * ((m : ℝ) / (2 * |(k₂ : ℝ)|)) *
              (if (g : ℤ) ∣ k₁ ∧ (g : ℤ) ∣ k₂ then (m : ℝ) * (g : ℝ) else 0)
            · simp_rw [Finset.mul_sum]
              conv_lhs => arg 2; ext k₁; rw [Finset.sum_comm]; arg 2; ext f; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun f _ => ?_)
              rw [Finset.sum_comm]
            · refine Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun g _ => ?_))
              simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter, Kz, ← Finset.filter_ne',
                Finset.sum_filter]
              refine Finset.sum_congr rfl (fun k₁ _ => ?_)
              by_cases a : k₁ ≠ 0 <;> by_cases c : (g : ℤ) ∣ k₁ <;> simp [a, c]
              refine Finset.sum_congr rfl (fun k₂ _ => ?_)
              by_cases b : k₂ ≠ 0 <;> by_cases d : (g : ℤ) ∣ k₂ <;> simp [b, d]; ring
        _ ≤ ∑ f ∈ m.divisors, ∑ _g ∈ f.divisors, (m : ℝ) ^ 3 * (1 + Real.log m) ^ 2 := by
            refine Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun g hg => ?_))
            have hf0 : 1 ≤ f := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hf).1 (by omega)
            have hg0 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hg).1 (by omega)
            have hsg := sum_kSet_dvd_inv_le hm hg0
            have hg' : (g : ℝ) ≠ 0 := by positivity
            have hlog0 : 0 ≤ 1 + Real.log m := by linarith [Real.log_nonneg (by exact_mod_cast hm : (1 : ℝ) ≤ m)]
            calc ((m : ℝ) * (g : ℝ)) * _ * _
                ≤ ((m : ℝ) * (g : ℝ)) * (((m : ℝ) / g) * (1 + Real.log m)) *
                    (((m : ℝ) / g) * (1 + Real.log m)) := by
                  have h0 : 0 ≤ ∑ k ∈ (kSet m).filter (fun k => k ≠ 0 ∧ (g : ℤ) ∣ k),
                      ((m : ℝ) / (2 * |(k : ℝ)|)) := Finset.sum_nonneg (fun _ _ => by positivity)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hsg (by positivity)) hsg h0 (by positivity)
              _ = ((m : ℝ) ^ 3 / g) * (1 + Real.log m) ^ 2 := by field_simp [hg']
              _ ≤ (m : ℝ) ^ 3 * (1 + Real.log m) ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact div_le_self (by positivity) (by exact_mod_cast hg0)
        _ ≤ _ := by
            calc ∑ f ∈ m.divisors, ∑ _g ∈ f.divisors, (m : ℝ) ^ 3 * (1 + Real.log m) ^ 2
                ≤ ∑ _f ∈ m.divisors, ((Nat.divisors m).card : ℝ) * ((m : ℝ) ^ 3 * (1 + Real.log m) ^ 2) := by
                  refine Finset.sum_le_sum (fun f hf => ?_)
                  rw [Finset.sum_const, nsmul_eq_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact_mod_cast Finset.card_le_card
                    (Nat.divisors_subset_of_dvd (by omega) (Nat.mem_divisors.mp hf).1)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    calc _ ≤ (1 / (m : ℝ) ^ 2) * (((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) ^ 3 * (1 + Real.log m) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp [hm0.ne']
  calc (1 / (m : ℝ) ^ 2) * ‖∑ k₁ ∈ kSet m, ∑ k₂ ∈ kSet m, hat1 k₁ * hat2 k₂ * W k₁ k₂‖
      ≤ (1 / (m : ℝ) ^ 2) * _ := mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ _ := by linarith


/-! ### Section 4: 2D Abel summation, smooth phase variation, and Möbius sieve -/

lemma sum_Ioc_by_parts (A B : ℕ) (f g : ℕ → ℂ) :
    ∑ x ∈ Finset.Ioc A B, f x * g x =
      (if A < B then f B * ∑ x ∈ Finset.Ioc A B, g x else 0) -
      ∑ u ∈ Finset.Ico (A + 1) B, (f (u + 1) - f u) * ∑ x ∈ Finset.Ioc A u, g x := by
  by_cases hAB : A < B
  · obtain ⟨K, rfl⟩ : ∃ K, B = A + 1 + K := ⟨B - (A + 1), by omega⟩
    induction K with
    | zero =>
      have h1 : Finset.Ioc A (A + 1 + 0) = {A + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have h2 : Finset.Ico (A + 1) (A + 1 + 0) = ∅ := by
        ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
      rw [h1, h2]; simp
    | succ K ih =>
      have hlt1 : A < A + 1 + K := by omega
      have hlt2 : A < A + 1 + (K + 1) := by omega
      have hIoc : Finset.Ioc A (A + 1 + (K + 1)) =
          insert (A + 1 + K + 1) (Finset.Ioc A (A + 1 + K)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (A + 1) (A + 1 + (K + 1)) =
          insert (A + 1 + K) (Finset.Ico (A + 1) (A + 1 + K)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hadd : A + 1 + (K + 1) = A + 1 + K + 1 := by omega
      rw [hIoc, Finset.sum_insert (by simp), ih hlt1, if_pos hlt1, if_pos hlt2,
        Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), hadd]
      ring
  · have h1 : Finset.Ioc A B = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    have h2 : Finset.Ico (A + 1) B = ∅ := by
      ext x; simp only [Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, if_neg hAB]; simp

lemma norm_sum_2d_abel (A B : ℕ) (f g : ℕ → ℕ → ℂ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ u ∈ Finset.Ioc A B, ∀ v ∈ Finset.Ioc A B,
      ‖∑ x ∈ Finset.Ioc A u, ∑ y ∈ Finset.Ioc A v, g x y‖ ≤ M) :
    ‖∑ x ∈ Finset.Ioc A B, ∑ y ∈ Finset.Ioc A B, f x y * g x y‖ ≤
      M * (‖f B B‖ +
        (∑ u ∈ Finset.Ico (A + 1) B, ‖f (u + 1) B - f u B‖) +
        (∑ v ∈ Finset.Ico (A + 1) B, ‖f B (v + 1) - f B v‖) +
        ∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
          ‖f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v‖) := by
  by_cases hAB : A < B
  · let S : ℕ → ℕ → ℂ := fun u v => ∑ x ∈ Finset.Ioc A u, ∑ y ∈ Finset.Ioc A v, g x y
    have hrow : ∀ x : ℕ, ∑ y ∈ Finset.Ioc A B, f x y * g x y =
        f x B * (∑ y ∈ Finset.Ioc A B, g x y) -
        ∑ v ∈ Finset.Ico (A + 1) B, (f x (v + 1) - f x v) * (∑ y ∈ Finset.Ioc A v, g x y) := by
      intro x; rw [sum_Ioc_by_parts, if_pos hAB]
    simp_rw [hrow, Finset.sum_sub_distrib]
    have hfirst : ∑ x ∈ Finset.Ioc A B, f x B * (∑ y ∈ Finset.Ioc A B, g x y) =
        f B B * S B B - ∑ u ∈ Finset.Ico (A + 1) B, (f (u + 1) B - f u B) * S u B := by
      rw [sum_Ioc_by_parts (f := fun x => f x B), if_pos hAB]
    have hsecond : ∑ x ∈ Finset.Ioc A B, ∑ v ∈ Finset.Ico (A + 1) B,
          (f x (v + 1) - f x v) * (∑ y ∈ Finset.Ioc A v, g x y) =
        (∑ v ∈ Finset.Ico (A + 1) B, (f B (v + 1) - f B v) * S B v) -
        ∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
          (f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v) * S u v := by
      rw [Finset.sum_comm]
      have hv : ∀ v ∈ Finset.Ico (A + 1) B,
          ∑ x ∈ Finset.Ioc A B, (f x (v + 1) - f x v) * (∑ y ∈ Finset.Ioc A v, g x y) =
          (f B (v + 1) - f B v) * S B v -
          ∑ u ∈ Finset.Ico (A + 1) B,
            (f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v) * S u v := by
        intro v _
        rw [sum_Ioc_by_parts (f := fun x => f x (v + 1) - f x v), if_pos hAB]
        congr 1; refine Finset.sum_congr rfl (fun u _ => by ring)
      rw [Finset.sum_congr rfl hv, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_comm
    rw [hfirst, hsecond]
    have halg : ∀ a b c d : ℂ, a - b - (c - d) = a - b - c + d := fun _ _ _ _ => by ring
    rw [halg]
    have hB : B ∈ Finset.Ioc A B := Finset.mem_Ioc.mpr ⟨hAB, le_rfl⟩
    have hmem : ∀ w ∈ Finset.Ico (A + 1) B, w ∈ Finset.Ioc A B := fun w hw => by
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at hw ⊢; omega
    have h1 : ‖f B B * S B B‖ ≤ M * ‖f B B‖ := by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM B hB B hB) (norm_nonneg (f B B))
    have h2 : ‖∑ u ∈ Finset.Ico (A + 1) B, (f (u + 1) B - f u B) * S u B‖ ≤
        M * ∑ u ∈ Finset.Ico (A + 1) B, ‖f (u + 1) B - f u B‖ := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun u hu => ?_))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM u (hmem u hu) B hB) (norm_nonneg (f (u + 1) B - f u B))
    have h3 : ‖∑ v ∈ Finset.Ico (A + 1) B, (f B (v + 1) - f B v) * S B v‖ ≤
        M * ∑ v ∈ Finset.Ico (A + 1) B, ‖f B (v + 1) - f B v‖ := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun v hv => ?_))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM B hB v (hmem v hv)) (norm_nonneg (f B (v + 1) - f B v))
    have h4 : ‖∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
          (f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v) * S u v‖ ≤
        M * ∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
          ‖f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v‖ := by
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun u hu => ?_))
      rw [Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun v hv => ?_))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM u (hmem u hu) v (hmem v hv))
        (norm_nonneg (f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v))
    have htri : ∀ a b c d : ℂ, ‖a - b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
      calc ‖a - b - c + d‖ ≤ ‖a - b - c‖ + ‖d‖ := norm_add_le _ _
        _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by linarith [norm_sub_le (a - b) c]
        _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by linarith [norm_sub_le a b]
    linarith [htri (f B B * S B B)
      (∑ u ∈ Finset.Ico (A + 1) B, (f (u + 1) B - f u B) * S u B)
      (∑ v ∈ Finset.Ico (A + 1) B, (f B (v + 1) - f B v) * S B v)
      (∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
        (f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v) * S u v)]
  · have h1 : Finset.Ioc A B = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [h1]; simp
    exact mul_nonneg hM0 (by
      refine add_nonneg (add_nonneg (add_nonneg (norm_nonneg _)
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))))

lemma norm_eChar_mixed_diff_le (θ₀₀ θ₁₀ θ₀₁ θ₁₁ : ℝ) :
    ‖eChar θ₁₁ - eChar θ₁₀ - eChar θ₀₁ + eChar θ₀₀‖ ≤
      4 * Real.pi ^ 2 * |θ₁₀ - θ₀₀| * |θ₀₁ - θ₀₀| +
      2 * Real.pi * |θ₁₁ - θ₁₀ - θ₀₁ + θ₀₀| := by
  set dx := θ₁₀ - θ₀₀
  set dy := θ₀₁ - θ₀₀
  set dxy := θ₁₁ - θ₁₀ - θ₀₁ + θ₀₀
  have hfac : eChar θ₁₁ - eChar θ₁₀ - eChar θ₀₁ + eChar θ₀₀ =
      eChar θ₀₀ * ((eChar dx - 1) * (eChar dy - 1) + eChar (dx + dy) * (eChar dxy - 1)) := by
    have h10 : θ₁₀ = θ₀₀ + dx := by dsimp [dx]; ring
    have h01 : θ₀₁ = θ₀₀ + dy := by dsimp [dy]; ring
    have h11 : θ₁₁ = θ₀₀ + (dx + dy) + dxy := by dsimp [dx, dy, dxy]; ring
    rw [h11, h10, h01]
    simp_rw [eChar_add]; ring
  rw [hfac, norm_mul, norm_eChar, one_mul]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_mul, norm_eChar, one_mul]
  have hx := norm_eChar_sub_one_le dx
  have hy := norm_eChar_sub_one_le dy
  have hxy := norm_eChar_sub_one_le dxy
  have hprod : ‖eChar dx - 1‖ * ‖eChar dy - 1‖ ≤ (2 * Real.pi * |dx|) * (2 * Real.pi * |dy|) :=
    mul_le_mul hx hy (norm_nonneg _) (by positivity)
  linarith [show (2 * Real.pi * |dx|) * (2 * Real.pi * |dy|) = 4 * Real.pi ^ 2 * |dx| * |dy| by ring]

noncomputable def smoothPhase (c : ℤ) (h' d u v : ℕ) : ℝ :=
  (c : ℝ) / ((d : ℝ) * v) + (c : ℝ) / ((d : ℝ) * u) +
  (c : ℝ) * (h' : ℝ) / ((d : ℝ) ^ 2 * u * v) +
  (u : ℝ) / ((c : ℝ) * v) + (v : ℝ) / ((c : ℝ) * u)

set_option maxHeartbeats 800000 in
lemma smoothPhase_variation {Q : ℝ} (hQ : 1 ≤ Q) {c : ℤ} {h' d : ℕ} {K : ℝ} (hK : 1 ≤ K)
    (hc0 : c ≠ 0) (hm_hi : |(c : ℝ)| ≤ K * Q) (hm_lo : Q / K ≤ |(c : ℝ)|)
    (hh' : (h' : ℝ) ≤ 3 * Q) (hd : 1 ≤ d) :
    let A := ⌊Q⌋₊ / d
    let B := ⌊2 * Q⌋₊ / d
    let f : ℕ → ℕ → ℂ := fun u v => eChar (smoothPhase c h' d u v)
    ‖f B B‖ +
      (∑ u ∈ Finset.Ico (A + 1) B, ‖f (u + 1) B - f u B‖) +
      (∑ v ∈ Finset.Ico (A + 1) B, ‖f B (v + 1) - f B v‖) +
      (∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
        ‖f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v‖) ≤
      20000 * K ^ 2 := by
  intro A B f
  have hQ0 : 0 < Q := by linarith
  have hK0 : 0 < K := by linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hcabs : 0 < |(c : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hc0)
  have hcinv : 1 / |(c : ℝ)| ≤ K / Q := by
    rw [div_le_div_iff₀ hcabs hQ0]
    have := (div_le_iff₀ (by linarith : 0 < K)).mp hm_lo
    nlinarith
  have hlo : ∀ w : ℕ, A + 1 ≤ w → Q < (d : ℝ) * (w : ℝ) := by
    intro w hw
    have h1 : ⌊Q⌋₊ < d * w := by
      have : ⌊Q⌋₊ / d < w := by dsimp [A] at hw; omega
      rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd).mp this
    exact lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast h1)
  have hhi : ∀ w : ℕ, w ≤ B → (d : ℝ) * (w : ℝ) ≤ 2 * Q := by
    intro w hw
    have h1 : d * w ≤ ⌊2 * Q⌋₊ := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hw
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
  have hdx : ∀ u v : ℕ, A + 1 ≤ u → u < B → A + 1 ≤ v → v ≤ B →
      |smoothPhase c h' d (u + 1) v - smoothPhase c h' d u v| ≤ 7 * (d : ℝ) * K / Q := by
    intro u v hu1 hu2 hv1 hv2
    have hdu : Q < (d : ℝ) * u := hlo u hu1
    have hdu1 : Q < (d : ℝ) * ((u + 1 : ℕ) : ℝ) := hlo (u + 1) (by omega)
    have hdv : Q < (d : ℝ) * v := hlo v hv1
    have hdv_hi : (d : ℝ) * v ≤ 2 * Q := hhi v hv2
    have hu0 : (0 : ℝ) < (u : ℝ) := by nlinarith
    have hu10 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
    have hv0 : (0 : ℝ) < (v : ℝ) := by nlinarith
    have hdiff : smoothPhase c h' d (u + 1) v - smoothPhase c h' d u v =
        -(c : ℝ) * (d : ℝ) / (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))) +
        -(c : ℝ) * (h' : ℝ) * (d : ℝ) /
          (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) * ((d : ℝ) * v)) +
        (d : ℝ) / ((c : ℝ) * ((d : ℝ) * v)) +
        -((d : ℝ) * v) * (d : ℝ) / ((c : ℝ) * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))) := by
      unfold smoothPhase
      have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      field_simp [hd0.ne', hu0.ne', hu10.ne', hv0.ne', hc']
      push_cast; ring
    rw [hdiff]
    have hdu0 : 0 < (d : ℝ) * u := lt_trans hQ0 hdu
    have hdu10 : 0 < (d : ℝ) * ((u + 1 : ℕ) : ℝ) := lt_trans hQ0 hdu1
    have hdv0 : 0 < (d : ℝ) * v := lt_trans hQ0 hdv
    have ht1 : |-(c : ℝ) * (d : ℝ) / (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)))| ≤
        (d : ℝ) * K / Q := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hd0, abs_of_pos (mul_pos hdu0 hdu10)]
      calc |(c : ℝ)| * (d : ℝ) / (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)))
          ≤ (K * Q) * (d : ℝ) / (Q * Q) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hm_hi hd0.le)
              (by positivity) (mul_le_mul hdu.le hdu1.le hQ0.le hdu0.le)
        _ = (d : ℝ) * K / Q := by field_simp [hQ0.ne']
    have ht2 : |-(c : ℝ) * (h' : ℝ) * (d : ℝ) /
        (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) * ((d : ℝ) * v))| ≤
        3 * (d : ℝ) * K / Q := by
      have hnum_eq : |-(c : ℝ) * (h' : ℝ) * (d : ℝ)| = |(c : ℝ)| * (h' : ℝ) * (d : ℝ) := by
        have : -(c : ℝ) * (h' : ℝ) * (d : ℝ) = -((c : ℝ) * (h' : ℝ) * (d : ℝ)) := by ring
        have hh0 : |(h' : ℝ)| = (h' : ℝ) := abs_of_nonneg (Nat.cast_nonneg h')
        have hdabs : |(d : ℝ)| = (d : ℝ) := abs_of_pos hd0
        rw [this, abs_neg, abs_mul, abs_mul, hh0, hdabs]
      rw [abs_div, hnum_eq, abs_of_pos (mul_pos (mul_pos hdu0 hdu10) hdv0)]
      have hch : |(c : ℝ)| * (h' : ℝ) * (d : ℝ) ≤ 3 * (d : ℝ) * K * Q ^ 2 := by
        have h1 : |(c : ℝ)| * (h' : ℝ) ≤ (K * Q) * (3 * Q) :=
          mul_le_mul hm_hi hh' (Nat.cast_nonneg h') (mul_nonneg hK0.le hQ0.le)
        have h2 := mul_le_mul_of_nonneg_right h1 hd0.le
        linarith [show (K * Q) * (3 * Q) * (d : ℝ) = 3 * (d : ℝ) * K * Q ^ 2 by ring]
      have hden : Q ^ 3 ≤ ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) * ((d : ℝ) * v) := by
        have h1 : Q * Q ≤ ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) :=
          mul_le_mul hdu.le hdu1.le hQ0.le hdu0.le
        calc Q ^ 3 = (Q * Q) * Q := by ring
          _ ≤ _ := mul_le_mul h1 hdv.le hQ0.le (by positivity)
      calc _ ≤ (3 * (d : ℝ) * K * Q ^ 2) / Q ^ 3 :=
            div_le_div₀ (by positivity) hch (by positivity) hden
        _ = 3 * (d : ℝ) * K / Q := by field_simp [hQ0.ne']
    have ht3 : |(d : ℝ) / ((c : ℝ) * ((d : ℝ) * v))| ≤ (d : ℝ) * K / Q := by
      rw [abs_div, abs_mul, abs_of_pos hd0, abs_of_pos hdv0]
      calc (d : ℝ) / (|(c : ℝ)| * ((d : ℝ) * v))
          ≤ (d : ℝ) / ((Q / K) * Q) :=
            div_le_div_of_nonneg_left hd0.le (by positivity)
              (mul_le_mul hm_lo hdv.le hQ0.le hcabs.le)
        _ = (d : ℝ) * K / Q ^ 2 := by field_simp [hQ0.ne', hK0.ne']
        _ ≤ (d : ℝ) * K / Q :=
            div_le_div_of_nonneg_left (by positivity) hQ0 (by nlinarith)
    have ht4 : |-((d : ℝ) * v) * (d : ℝ) /
        ((c : ℝ) * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)))| ≤
        2 * (d : ℝ) * K / Q := by
      have hnum_eq : |-((d : ℝ) * v) * (d : ℝ)| = ((d : ℝ) * v) * (d : ℝ) := by
        rw [show -((d : ℝ) * v) * (d : ℝ) = -(((d : ℝ) * v) * (d : ℝ)) by ring,
          abs_neg, abs_of_pos (mul_pos hdv0 hd0)]
      have hden_eq : |(c : ℝ) * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))| =
          |(c : ℝ)| * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos hdu0, abs_of_pos hdu10]
      rw [abs_div, hnum_eq, hden_eq]
      calc ((d : ℝ) * v) * (d : ℝ) / (|(c : ℝ)| * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)))
          ≤ (2 * Q) * (d : ℝ) / ((Q / K) * Q * Q) := by
            refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) ?_
            have h1 : (Q / K) * Q ≤ |(c : ℝ)| * ((d : ℝ) * u) :=
              mul_le_mul hm_lo hdu.le hQ0.le hcabs.le
            exact mul_le_mul h1 hdu1.le hQ0.le (by positivity)
        _ = 2 * (d : ℝ) * K / Q ^ 2 := by
            field_simp [hQ0.ne', (show (0 : ℝ) < K by linarith).ne']
        _ ≤ 2 * (d : ℝ) * K / Q :=
            div_le_div_of_nonneg_left (by positivity) hQ0 (by nlinarith)
    have habs4 : ∀ a b e g : ℝ, |a + b + e + g| ≤ |a| + |b| + |e| + |g| := fun a b e g => by
      calc |a + b + e + g| ≤ |a + b + e| + |g| := abs_add_le _ _
        _ ≤ |a + b| + |e| + |g| := by linarith [abs_add_le (a + b) e]
        _ ≤ |a| + |b| + |e| + |g| := by linarith [abs_add_le a b]
    have hsum7 : (d : ℝ) * K / Q + 3 * (d : ℝ) * K / Q + (d : ℝ) * K / Q + 2 * (d : ℝ) * K / Q =
        7 * (d : ℝ) * K / Q := by ring
    linarith [hsum7, habs4
      (-(c : ℝ) * (d : ℝ) / (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))))
      (-(c : ℝ) * (h' : ℝ) * (d : ℝ) /
        (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) * ((d : ℝ) * v)))
      ((d : ℝ) / ((c : ℝ) * ((d : ℝ) * v)))
      (-((d : ℝ) * v) * (d : ℝ) / ((c : ℝ) * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))))]
  have hsym : ∀ u v : ℕ, smoothPhase c h' d u v = smoothPhase c h' d v u := by
    intro u v; unfold smoothPhase; ring
  have hdy : ∀ u v : ℕ, A + 1 ≤ u → u ≤ B → A + 1 ≤ v → v < B →
      |smoothPhase c h' d u (v + 1) - smoothPhase c h' d u v| ≤ 7 * (d : ℝ) * K / Q := by
    intro u v hu1 hu2 hv1 hv2
    rw [hsym u (v + 1), hsym u v]
    exact hdx v u hv1 hv2 hu1 hu2
  have hdxy : ∀ u v : ℕ, A + 1 ≤ u → u < B → A + 1 ≤ v → v < B →
      |smoothPhase c h' d (u + 1) (v + 1) - smoothPhase c h' d (u + 1) v -
        smoothPhase c h' d u (v + 1) + smoothPhase c h' d u v| ≤
        5 * (d : ℝ) ^ 2 * K / Q ^ 2 := by
    intro u v hu1 hu2 hv1 hv2
    have hdu : Q < (d : ℝ) * u := hlo u hu1
    have hdu1 : Q < (d : ℝ) * ((u + 1 : ℕ) : ℝ) := hlo (u + 1) (by omega)
    have hdv : Q < (d : ℝ) * v := hlo v hv1
    have hdv1 : Q < (d : ℝ) * ((v + 1 : ℕ) : ℝ) := hlo (v + 1) (by omega)
    have hu0 : (0 : ℝ) < (u : ℝ) := by nlinarith
    have hu10 : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) := by positivity
    have hv0 : (0 : ℝ) < (v : ℝ) := by nlinarith
    have hv10 : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) := by positivity
    have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    have hdiff : smoothPhase c h' d (u + 1) (v + 1) - smoothPhase c h' d (u + 1) v -
        smoothPhase c h' d u (v + 1) + smoothPhase c h' d u v =
        (c : ℝ) * (h' : ℝ) * (d : ℝ) ^ 2 /
          (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) *
            ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ))) +
        -(d : ℝ) ^ 2 / ((c : ℝ) * ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ))) +
        -(d : ℝ) ^ 2 / ((c : ℝ) * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))) := by
      unfold smoothPhase
      field_simp [hd0.ne', hu0.ne', hu10.ne', hv0.ne', hv10.ne', hc']
      push_cast; ring
    rw [hdiff]
    have ht1 : |(c : ℝ) * (h' : ℝ) * (d : ℝ) ^ 2 /
        (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) *
          ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ)))| ≤
        3 * (d : ℝ) ^ 2 * K / Q ^ 2 := by
      have hden_pos : 0 < ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) *
          ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ)) :=
        mul_pos (mul_pos (mul_pos (lt_trans hQ0 hdu) (lt_trans hQ0 hdu1)) (lt_trans hQ0 hdv)) (lt_trans hQ0 hdv1)
      have hnum_eq : |(c : ℝ) * (h' : ℝ) * (d : ℝ) ^ 2| = |(c : ℝ)| * (h' : ℝ) * (d : ℝ) ^ 2 := by
        have hh0 : |(h' : ℝ)| = (h' : ℝ) := abs_of_nonneg (Nat.cast_nonneg h')
        have hd2abs : |(d : ℝ) ^ 2| = (d : ℝ) ^ 2 := abs_of_pos (pow_pos hd0 2)
        rw [abs_mul, abs_mul, hh0, hd2abs]
      rw [abs_div, hnum_eq, abs_of_pos hden_pos]
      have hch : |(c : ℝ)| * (h' : ℝ) ≤ 3 * K * Q ^ 2 := by
        calc |(c : ℝ)| * (h' : ℝ) ≤ (K * Q) * (3 * Q) :=
              mul_le_mul hm_hi hh' (Nat.cast_nonneg h') (mul_nonneg hK0.le hQ0.le)
          _ = 3 * K * Q ^ 2 := by ring
      have hden : Q ^ 4 ≤ ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) *
          ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ)) := by
        have h1 : Q * Q ≤ ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) :=
          mul_le_mul hdu.le hdu1.le hQ0.le (lt_trans hQ0 hdu).le
        have h2 : Q * Q ≤ ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ)) :=
          mul_le_mul hdv.le hdv1.le hQ0.le (lt_trans hQ0 hdv).le
        calc Q ^ 4 = (Q * Q) * (Q * Q) := by ring
          _ ≤ (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ))) *
                (((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ))) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = _ := by ring
      calc |(c : ℝ)| * (h' : ℝ) * (d : ℝ) ^ 2 / _
          ≤ (3 * K * Q ^ 2) * (d : ℝ) ^ 2 / Q ^ 4 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hch (by positivity))
              (by positivity) hden
        _ = 3 * (d : ℝ) ^ 2 * K / Q ^ 2 := by field_simp [hQ0.ne']
    have ht2 : ∀ w : ℕ, Q < (d : ℝ) * w → Q < (d : ℝ) * ((w + 1 : ℕ) : ℝ) →
        |-(d : ℝ) ^ 2 / ((c : ℝ) * ((d : ℝ) * w) * ((d : ℝ) * ((w + 1 : ℕ) : ℝ)))| ≤
        (d : ℝ) ^ 2 * K / Q ^ 2 := by
      intro w hw hw1
      rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (pow_pos hd0 2),
        abs_of_pos (lt_trans hQ0 hw), abs_of_pos (lt_trans hQ0 hw1)]
      calc (d : ℝ) ^ 2 / (|(c : ℝ)| * ((d : ℝ) * w) * ((d : ℝ) * ((w + 1 : ℕ) : ℝ)))
          ≤ (d : ℝ) ^ 2 / ((Q / K) * Q * Q) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            exact mul_le_mul (mul_le_mul hm_lo hw.le hQ0.le hcabs.le) hw1.le hQ0.le (by positivity)
        _ = (d : ℝ) ^ 2 * K / Q ^ 3 := by
            field_simp [hQ0.ne', (show (0 : ℝ) < K by linarith).ne']
        _ ≤ (d : ℝ) ^ 2 * K / Q ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have habs3 : ∀ a b g : ℝ, |a + b + g| ≤ |a| + |b| + |g| := fun a b g =>
      le_trans (abs_add_le _ _) (by linarith [abs_add_le a b])
    have hsum5 : 3 * (d : ℝ) ^ 2 * K / Q ^ 2 + (d : ℝ) ^ 2 * K / Q ^ 2 + (d : ℝ) ^ 2 * K / Q ^ 2 =
        5 * (d : ℝ) ^ 2 * K / Q ^ 2 := by ring
    linarith [hsum5, habs3
      ((c : ℝ) * (h' : ℝ) * (d : ℝ) ^ 2 /
        (((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)) *
          ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ))))
      (-(d : ℝ) ^ 2 / ((c : ℝ) * ((d : ℝ) * v) * ((d : ℝ) * ((v + 1 : ℕ) : ℝ))))
      (-(d : ℝ) ^ 2 / ((c : ℝ) * ((d : ℝ) * u) * ((d : ℝ) * ((u + 1 : ℕ) : ℝ)))),
      ht2 v hdv hdv1, ht2 u hdu hdu1]
  have hcard : ((Finset.Ico (A + 1) B).card : ℝ) ≤ 2 * Q / (d : ℝ) := by
    rw [Nat.card_Ico]
    have hle : ((B - (A + 1) : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B (A + 1)
    have hB : (B : ℝ) ≤ 2 * Q / (d : ℝ) := by
      rw [le_div_iff₀ hd0]; rw [mul_comm]; exact hhi B le_rfl
    linarith
  have hpi : Real.pi ≤ 4 := Real.pi_le_four
  have hs1 : ∑ u ∈ Finset.Ico (A + 1) B, ‖f (u + 1) B - f u B‖ ≤ 112 * K := by
    calc ∑ u ∈ Finset.Ico (A + 1) B, ‖f (u + 1) B - f u B‖
        ≤ ∑ _u ∈ Finset.Ico (A + 1) B, (2 * Real.pi * (7 * (d : ℝ) * K / Q)) := by
          refine Finset.sum_le_sum (fun u hu => ?_)
          rcases Finset.mem_Ico.mp hu with ⟨hu1, hu2⟩
          exact le_trans (norm_eChar_sub_le _ _)
            (mul_le_mul_of_nonneg_left (hdx u B hu1 hu2 (by omega) le_rfl) (by positivity))
      _ = ((Finset.Ico (A + 1) B).card : ℝ) * (2 * Real.pi * (7 * (d : ℝ) * K / Q)) := by simp
      _ ≤ (2 * Q / (d : ℝ)) * (2 * 4 * (7 * (d : ℝ) * K / Q)) := by
          refine mul_le_mul hcard ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 112 * K := by field_simp [hd0.ne', hQ0.ne']; ring
  have hs2 : ∑ v ∈ Finset.Ico (A + 1) B, ‖f B (v + 1) - f B v‖ ≤ 112 * K := by
    calc ∑ v ∈ Finset.Ico (A + 1) B, ‖f B (v + 1) - f B v‖
        ≤ ∑ _v ∈ Finset.Ico (A + 1) B, (2 * Real.pi * (7 * (d : ℝ) * K / Q)) := by
          refine Finset.sum_le_sum (fun v hv => ?_)
          rcases Finset.mem_Ico.mp hv with ⟨hv1, hv2⟩
          exact le_trans (norm_eChar_sub_le _ _)
            (mul_le_mul_of_nonneg_left (hdy B v (by omega) le_rfl hv1 hv2) (by positivity))
      _ = ((Finset.Ico (A + 1) B).card : ℝ) * (2 * Real.pi * (7 * (d : ℝ) * K / Q)) := by simp
      _ ≤ (2 * Q / (d : ℝ)) * (2 * 4 * (7 * (d : ℝ) * K / Q)) := by
          refine mul_le_mul hcard ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 112 * K := by field_simp [hd0.ne', hQ0.ne']; ring
  have hs3 : ∑ u ∈ Finset.Ico (A + 1) B, ∑ v ∈ Finset.Ico (A + 1) B,
      ‖f (u + 1) (v + 1) - f (u + 1) v - f u (v + 1) + f u v‖ ≤ 13000 * K ^ 2 := by
    let step := 4 * (4 : ℝ) ^ 2 * (7 * (d : ℝ) * K / Q) * (7 * (d : ℝ) * K / Q) +
        2 * 4 * (5 * (d : ℝ) ^ 2 * K / Q ^ 2)
    calc _ ≤ ∑ _u ∈ Finset.Ico (A + 1) B, ∑ _v ∈ Finset.Ico (A + 1) B, step := by
          refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => ?_))
          rcases Finset.mem_Ico.mp hu with ⟨hu1, hu2⟩
          rcases Finset.mem_Ico.mp hv with ⟨hv1, hv2⟩
          refine le_trans (norm_eChar_mixed_diff_le _ _ _ _) ?_
          have h1 := hdx u v hu1 hu2 hv1 hv2.le
          have h2 := hdy u v hu1 hu2.le hv1 hv2
          have h3 := hdxy u v hu1 hu2 hv1 hv2
          have hpi2 : Real.pi ^ 2 ≤ 4 ^ 2 :=
            pow_le_pow_left₀ Real.pi_pos.le hpi 2
          have ha : 4 * Real.pi ^ 2 * |smoothPhase c h' d (u + 1) v - smoothPhase c h' d u v| *
              |smoothPhase c h' d u (v + 1) - smoothPhase c h' d u v| ≤
              4 * 4 ^ 2 * (7 * (d : ℝ) * K / Q) * (7 * (d : ℝ) * K / Q) := by
            have ha1 : 4 * Real.pi ^ 2 * |smoothPhase c h' d (u + 1) v - smoothPhase c h' d u v| ≤
                4 * 4 ^ 2 * (7 * (d : ℝ) * K / Q) :=
              mul_le_mul (by linarith) h1 (abs_nonneg _) (by positivity)
            exact mul_le_mul ha1 h2 (abs_nonneg _) (by positivity)
          have hb : 2 * Real.pi *
              |smoothPhase c h' d (u + 1) (v + 1) - smoothPhase c h' d (u + 1) v -
                smoothPhase c h' d u (v + 1) + smoothPhase c h' d u v| ≤
              2 * 4 * (5 * (d : ℝ) ^ 2 * K / Q ^ 2) :=
            mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
          dsimp [step]; linarith
      _ = ((Finset.Ico (A + 1) B).card : ℝ) ^ 2 * step := by simp [sq, mul_assoc]
      _ ≤ (2 * Q / (d : ℝ)) ^ 2 * step :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2) (by dsimp [step]; positivity)
      _ = 12544 * K ^ 2 + 160 * K := by dsimp [step]; field_simp [hd0.ne', hQ0.ne']; ring
      _ ≤ 13000 * K ^ 2 := by nlinarith
  have h00 : ‖f B B‖ = 1 := norm_eChar _
  nlinarith

/-! ### Section 5: Regime-2 medium-`c` bound, CRT factorization, reciprocity, and assembly -/

lemma exists_medConst : ∃ C : ℝ, 0 < C ∧ 200000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 = C :=
  ⟨_, by have := divConst_pos; positivity, rfl⟩

noncomputable def medConst : ℝ := exists_medConst.choose

lemma medConst_pos : 0 < medConst := exists_medConst.choose_spec.1

lemma medConst_eq : medConst = 200000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 :=
  exists_medConst.choose_spec.2.symm

lemma exists_bigQ : ∃ Q₀ : ℝ, 4 ≤ Q₀ ∧ (256 : ℝ) ≤ Q₀ ^ ((1 : ℝ) / 128) := by
  refine ⟨(2 : ℝ) ^ (1024 : ℕ), ?_, ?_⟩
  · have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (1024 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact le_trans (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ)) this
  · rw [← Real.rpow_natCast (2 : ℝ) 1024, ← Real.rpow_mul (by norm_num)]
    norm_num

noncomputable def bigQ : ℝ := exists_bigQ.choose
lemma bigQ_ge_four : 4 ≤ bigQ := exists_bigQ.choose_spec.1
lemma bigQ_rpow : (256 : ℝ) ≤ bigQ ^ ((1 : ℝ) / 128) := exists_bigQ.choose_spec.2

set_option maxHeartbeats 800000 in
lemma regime2_single_bound {Q : ℝ} (hQ : bigQ ≤ Q) {c : ℤ} {h' : ℕ}
    (hm_lo : Q ^ ((1 : ℝ) - 1 / 128) ≤ |(c : ℝ)|)
    (hm_hi : |(c : ℝ)| ≤ Q ^ ((1 : ℝ) + 3 / 128))
    (hh' : (h' : ℝ) ≤ 3 * Q) :
    let I := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
    let m := c.natAbs
    let σ : ℤ := if 0 < c then 1 else -1
    ‖∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
      if Nat.Coprime m (q₁ * q₂) then
        eChar (smoothPhase c h' 1 q₁ q₂) *
        eChar (((-σ) * ((q₁ * invZ q₂ m + q₂ * invZ q₁ m : ℕ) : ℤ) : ℤ) / (m : ℝ))
      else 0‖ ≤ medConst * Q ^ ((2 : ℝ) - 5 / 128) := by
  intro I m σ
  have hQ1 : 1 ≤ Q := by linarith [bigQ_ge_four]
  have hQ0 : 0 < Q := by linarith
  have habs_m : (m : ℝ) = |(c : ℝ)| := by
    have : ((c.natAbs : ℤ) : ℝ) = |(c : ℝ)| := by simpa using natCast_natAbs_real c
    simpa [m] using this
  have hm_pos_r : 1 ≤ (m : ℝ) := by
    rw [habs_m]; exact le_trans (Real.one_le_rpow hQ1 (by norm_num)) hm_lo
  have hm1 : 1 ≤ m := by exact_mod_cast hm_pos_r
  have hc0 : c ≠ 0 := by
    intro h0; subst h0; simp [m] at hm1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  haveI : NeZero m := ⟨by omega⟩
  -- Möbius expansion of Coprime q₁ q₂
  have hmoeb_eq :
      (∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
        if Nat.Coprime m (q₁ * q₂) then
          eChar (smoothPhase c h' 1 q₁ q₂) *
          eChar (((-σ) * ((q₁ * invZ q₂ m + q₂ * invZ q₁ m : ℕ) : ℤ) : ℤ) / (m : ℝ))
        else 0) =
      ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m),
        (ArithmeticFunction.moebius d : ℂ) *
          ∑ u ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
            ∑ v ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
              eChar (smoothPhase c h' d u v) *
              (if Nat.Coprime u m ∧ Nat.Coprime v m then
                eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ))
              else 0) := by
    let term : ℕ → ℕ → ℂ := fun q₁ q₂ =>
      if Nat.Coprime m (q₁ * q₂) then
        eChar (smoothPhase c h' 1 q₁ q₂) *
        eChar (((-σ) * ((q₁ * invZ q₂ m + q₂ * invZ q₁ m : ℕ) : ℤ) : ℤ) / (m : ℝ))
      else 0
    have hlhs : (∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂), term q₁ q₂) =
        ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (ArithmeticFunction.moebius d : ℂ) *
          ∑ q₁ ∈ I.filter (fun q => d ∣ q), ∑ q₂ ∈ I.filter (fun q => d ∣ q), term q₁ q₂ := by
      have hm12 : ∀ q₁ ∈ I, ∀ q₂ ∈ I,
          (if Nat.Coprime q₁ q₂ then term q₁ q₂ else 0) =
          ∑ d ∈ Finset.Icc 1 ⌊2 * Q⌋₊,
            if d ∣ q₁ ∧ d ∣ q₂ then (ArithmeticFunction.moebius d : ℂ) * term q₁ q₂ else 0 := by
        intro q₁ hq₁ q₂ _
        have hq1_pos : 0 < q₁ := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hq₁).1
        have hq1_hi : q₁ ≤ ⌊2 * Q⌋₊ := (Finset.mem_Ioc.mp hq₁).2
        have hg0 : 0 < Nat.gcd q₁ q₂ := Nat.gcd_pos_of_pos_left q₂ hq1_pos
        have h' : (∑ d ∈ (Nat.gcd q₁ q₂).divisors, (ArithmeticFunction.moebius d : ℂ)) =
            if Nat.Coprime q₁ q₂ then 1 else 0 := by
          exact sum_moebius_divisors_eq _ hg0
        rw [← Finset.sum_filter, ← Finset.sum_mul]
        have hset : (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => d ∣ q₁ ∧ d ∣ q₂) =
            (Nat.gcd q₁ q₂).divisors := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
          have hne0 : Nat.gcd q₁ q₂ ≠ 0 := hg0.ne'
          exact ⟨fun h => ⟨h.2, hne0⟩, fun h =>
            ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hq1_pos, le_trans (Nat.le_of_dvd hq1_pos h.1.1) hq1_hi⟩, h.1⟩⟩
        rw [hset, h']; split_ifs <;> simp
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl (fun q₁ hq₁ => Finset.sum_congr rfl (fun q₂ hq₂ => hm12 q₁ hq₁ q₂ hq₂))]
      conv_lhs => arg 2; ext q₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      calc (∑ q₁ ∈ I, ∑ q₂ ∈ I, if d ∣ q₁ ∧ d ∣ q₂ then (ArithmeticFunction.moebius d : ℂ) * term q₁ q₂ else 0)
          = (ArithmeticFunction.moebius d : ℂ) *
              ∑ q₁ ∈ I, if d ∣ q₁ then (∑ q₂ ∈ I, if d ∣ q₂ then term q₁ q₂ else 0) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q₁ _ => ?_)
            by_cases h1 : d ∣ q₁
            · rw [if_pos h1, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun q₂ _ => by by_cases h2 : d ∣ q₂ <;> simp [h1, h2])
            · rw [if_neg h1, mul_zero]
              exact Finset.sum_eq_zero (fun q₂ _ => by simp [h1])
        _ = _ := rfl
    rw [hlhs, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hbij_I : ∀ F : ℕ → ℂ,
        ∑ q ∈ I.filter (fun q => d ∣ q), F q =
          ∑ u ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d), F (d * u) := by
      intro F
      refine (Finset.sum_bij (fun u _ => d * u) ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro u hu
        rcases Finset.mem_Ioc.mp hu with ⟨hu1, hu2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd1).mp hu1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hu2⟩,
          dvd_mul_right d u⟩
      · intro u₁ _ u₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd1 h
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqI, u, rfl⟩
        rcases Finset.mem_Ioc.mp hqI with ⟨hq1, hq2⟩
        exact ⟨u, Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd1).mpr (by rwa [mul_comm]),
          (Nat.le_div_iff_mul_le hd1).mpr (by rwa [mul_comm])⟩, rfl⟩
    split_ifs with hdm
    · congr 1
      rw [hbij_I]; refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [hbij_I]; refine Finset.sum_congr rfl (fun v _ => ?_)
      dsimp [term]
      have hcop_iff : Nat.Coprime m (d * u * (d * v)) ↔ Nat.Coprime u m ∧ Nat.Coprime v m := by
        rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
        exact ⟨fun ⟨⟨_, hu⟩, ⟨_, hv⟩⟩ => ⟨hu.symm, hv.symm⟩,
          fun ⟨hu, hv⟩ => ⟨⟨hdm.symm, hu.symm⟩, ⟨hdm.symm, hv.symm⟩⟩⟩
      by_cases huv : Nat.Coprime u m ∧ Nat.Coprime v m
      · have hcm : Nat.Coprime m (d * u * (d * v)) := hcop_iff.mpr huv
        rw [if_pos hcm, if_pos huv]
        rcases huv with ⟨hum, hvm⟩
        congr 1
        · unfold smoothPhase
          have hd' : (d : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hd']
        · apply eChar_zmod_eq
          rw [← ZMod.intCast_eq_intCast_iff]
          have hdi : (d : ZMod m) * ((invZ d m : ℕ) : ZMod m) = 1 := by
            simpa using zmod_mul_invZ (c := m) (x := (d : ℤ)) hdm.isCoprime
          have hdu_inv : ∀ w : ℕ, Nat.Coprime w m →
              ((invZ ((d * w : ℕ) : ℤ) m : ℕ) : ZMod m) = ((invZ d m : ℕ) : ZMod m) * ((invZ w m : ℕ) : ZMod m) := by
            intro w hwm
            have hwi : (w : ZMod m) * ((invZ w m : ℕ) : ZMod m) = 1 := by
              simpa using zmod_mul_invZ (c := m) (x := (w : ℤ)) hwm.isCoprime
            have h1 : (((d * w : ℕ) : ℤ) : ZMod m) * ((invZ ((d * w : ℕ) : ℤ) m : ℕ) : ZMod m) = 1 :=
              zmod_mul_invZ (c := m) (x := ((d * w : ℕ) : ℤ)) (hdm.mul_left hwm).isCoprime
            have h2 : (((d * w : ℕ) : ℤ) : ZMod m) * (((invZ d m : ℕ) : ZMod m) * ((invZ w m : ℕ) : ZMod m)) = 1 := by
              push_cast
              calc (d : ZMod m) * (w : ZMod m) * (((invZ d m : ℕ) : ZMod m) * ((invZ w m : ℕ) : ZMod m))
                  = ((d : ZMod m) * ((invZ d m : ℕ) : ZMod m)) * ((w : ZMod m) * ((invZ w m : ℕ) : ZMod m)) := by ring
                _ = 1 := by rw [hdi, hwi, one_mul]
            exact (IsUnit.of_mul_eq_one _ h2).mul_left_cancel (h1.trans h2.symm)
          have h1 := hdu_inv v hvm
          have h2 := hdu_inv u hum
          rw [Nat.cast_mul] at h1 h2
          simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h1, h2]
          have hc1 : (d : ZMod m) * (u : ZMod m) * ((invZ d m : ZMod m) * (invZ v m : ZMod m)) =
              (u : ZMod m) * (invZ v m : ZMod m) := by
            calc _ = ((d : ZMod m) * (invZ d m : ZMod m)) * ((u : ZMod m) * (invZ v m : ZMod m)) := by ring
              _ = _ := by rw [hdi, one_mul]
          have hc2 : (d : ZMod m) * (v : ZMod m) * ((invZ d m : ZMod m) * (invZ u m : ZMod m)) =
              (v : ZMod m) * (invZ u m : ZMod m) := by
            calc _ = ((d : ZMod m) * (invZ d m : ZMod m)) * ((v : ZMod m) * (invZ u m : ZMod m)) := by ring
              _ = _ := by rw [hdi, one_mul]
          rw [hc1, hc2]
      · have hcm : ¬Nat.Coprime m (d * u * (d * v)) := fun h => huv (hcop_iff.mp h)
        rw [if_neg hcm, if_neg huv, mul_zero]
    · have hzero : ∀ q₁ ∈ I.filter (fun q => d ∣ q), ∀ q₂ ∈ I.filter (fun q => d ∣ q), term q₁ q₂ = 0 := by
        intro q₁ hq₁ q₂ _
        rcases (Finset.mem_filter.mp hq₁).2 with ⟨u, rfl⟩
        dsimp [term]; rw [if_neg]; intro hcop
        exact hdm ((hcop.coprime_mul_right_right).coprime_mul_right_right.symm)
      rw [Finset.sum_eq_zero (fun q₁ hq₁ => Finset.sum_eq_zero (fun q₂ hq₂ => hzero q₁ hq₁ q₂ hq₂)), mul_zero]
  rw [hmoeb_eq]
  -- Split d at D = ⌊Q ^ (6 / 128)⌋₊
  let D : ℕ := ⌊Q ^ ((6 : ℝ) / 128)⌋₊
  let innerD : ℕ → ℂ := fun d =>
    (ArithmeticFunction.moebius d : ℂ) *
      ∑ u ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
        ∑ v ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
          eChar (smoothPhase c h' d u v) *
          (if Nat.Coprime u m ∧ Nat.Coprime v m then
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ))
          else 0)
  have hmu_le : ∀ d : ℕ, ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := fun d => by
    have : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact_mod_cast this
  -- Tail d > D: trivial bound ≤ 16 * Q ^ (2 - 6/128)
  have hD_pos : 1 ≤ D := Nat.one_le_floor_iff _ |>.mpr (Real.one_le_rpow hQ1 (by norm_num))
  have hD_ge : Q ^ ((6 : ℝ) / 128) / 2 ≤ (D : ℝ) := by
    have h1 : Q ^ ((6 : ℝ) / 128) ≤ (D : ℝ) + 1 := (Nat.lt_floor_add_one (Q ^ ((6 : ℝ) / 128))).le
    have h2 : (2 : ℝ) ≤ Q ^ ((6 : ℝ) / 128) := by
      have h0 : 0 ≤ bigQ := by linarith [bigQ_ge_four]
      calc (2 : ℝ) ≤ 256 := by norm_num
        _ ≤ bigQ ^ ((1 : ℝ) / 128) := bigQ_rpow
        _ ≤ Q ^ ((1 : ℝ) / 128) := Real.rpow_le_rpow h0 hQ (by norm_num)
        _ ≤ Q ^ ((6 : ℝ) / 128) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    linarith
  have htail_sum : ∀ d : ℕ, 1 ≤ d → ‖innerD d‖ ≤ 4 * Q ^ 2 / (d : ℝ) ^ 2 := by
    intro d hd
    dsimp [innerD]; rw [norm_mul]
    have hcard : (((Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d)).card : ℕ) : ℝ) ≤ 2 * Q / (d : ℝ) := by
      rw [Nat.card_Ioc]
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      calc (((⌊2 * Q⌋₊ / d - ⌊Q⌋₊ / d : ℕ) : ℝ))
          ≤ ((⌊2 * Q⌋₊ / d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
        _ ≤ 2 * Q / (d : ℝ) := by
            rw [le_div_iff₀ hd0]
            have : (⌊2 * Q⌋₊ / d) * d ≤ ⌊2 * Q⌋₊ := Nat.div_mul_le_self _ _
            exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
    have hnorm1 : ∀ u v : ℕ,
        ‖eChar (smoothPhase c h' d u v) *
          (if Nat.Coprime u m ∧ Nat.Coprime v m then
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0)‖ ≤ 1 := by
      intro u v; rw [norm_mul, norm_eChar, one_mul]; split_ifs <;> simp [norm_eChar]
    have hdb : ‖∑ u ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
        ∑ v ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
          eChar (smoothPhase c h' d u v) *
          (if Nat.Coprime u m ∧ Nat.Coprime v m then
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0)‖ ≤
        (2 * Q / (d : ℝ)) ^ 2 := by
      calc _ ≤ ∑ _u ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d),
              ∑ _v ∈ Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d), (1 : ℝ) :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun u _ =>
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun v _ => hnorm1 u v))))
        _ = (((Finset.Ioc (⌊Q⌋₊ / d) (⌊2 * Q⌋₊ / d)).card : ℕ) : ℝ) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sq]
        _ ≤ (2 * Q / (d : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    calc _ ≤ 1 * (2 * Q / (d : ℝ)) ^ 2 := mul_le_mul (hmu_le d) hdb (by positivity) (by norm_num)
      _ = 4 * Q ^ 2 / (d : ℝ) ^ 2 := by ring
  have hinv_sq_tail : ∀ a b : ℕ, 1 ≤ a → ∑ d ∈ Finset.Ioc a b, (1 / (d : ℝ) ^ 2) ≤ 1 / (a : ℝ) := by
    intro a b ha
    have htel : ∀ n : ℕ, ∑ d ∈ Finset.Ioc a (a + n), (1 / (d : ℝ) ^ 2) ≤
        1 / (a : ℝ) - 1 / ((a + n : ℕ) : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        have hrw' : Finset.Ioc a (a + (n + 1)) = insert (a + n + 1) (Finset.Ioc a (a + n)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hrw', Finset.sum_insert (by simp)]
        have h1 : (0 : ℝ) < ((a + n : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((a + n + 1 : ℕ) : ℝ) := by positivity
        have hs : 1 / ((a + n + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / ((a + n : ℕ) : ℝ) - 1 / ((a + n + 1 : ℕ) : ℝ) := by
          have hsub : 1 / ((a + n : ℕ) : ℝ) - 1 / ((a + n + 1 : ℕ) : ℝ) =
              1 / (((a + n : ℕ) : ℝ) * ((a + n + 1 : ℕ) : ℝ)) := by
            field_simp [h1.ne', h2.ne']; push_cast; ring
          rw [hsub]; exact one_div_le_one_div_of_le (mul_pos h1 h2) (by push_cast; nlinarith)
        have heqn : ((a + (n + 1) : ℕ) : ℝ) = ((a + n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [heqn]; linarith
    by_cases hab : a ≤ b
    · have hb : b = a + (b - a) := by omega
      rw [hb]; linarith [htel (b - a), show (0 : ℝ) ≤ 1 / ((a + (b - a) : ℕ) : ℝ) by positivity]
    · have : Finset.Ioc a b = ∅ := by ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [this, Finset.sum_empty]; positivity
  have htail : ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m ∧ D < d), ‖innerD d‖ ≤
      8 * Q ^ ((2 : ℝ) - 6 / 128) := by
    calc _ ≤ ∑ d ∈ Finset.Ioc D ⌊2 * Q⌋₊, (4 * Q ^ 2 / (d : ℝ) ^ 2) := by
          calc _ ≤ ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m ∧ D < d),
                  (4 * Q ^ 2 / (d : ℝ) ^ 2) :=
                Finset.sum_le_sum (fun d hd => htail_sum d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
                rcases Finset.mem_filter.mp hd with ⟨h1, _, h2⟩
                exact Finset.mem_Ioc.mpr ⟨h2, (Finset.mem_Icc.mp h1).2⟩) (fun _ _ _ => div_nonneg (mul_nonneg (by norm_num) (sq_nonneg Q)) (sq_nonneg _))
      _ = 4 * Q ^ 2 * ∑ d ∈ Finset.Ioc D ⌊2 * Q⌋₊, (1 / (d : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
      _ ≤ 4 * Q ^ 2 * (1 / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (hinv_sq_tail D ⌊2 * Q⌋₊ hD_pos) (by positivity)
      _ ≤ 4 * Q ^ 2 * (1 / (Q ^ ((6 : ℝ) / 128) / 2)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hD_ge) (by positivity)
      _ = 8 * (Q ^ (2 : ℝ) * Q ^ (-(6 / 128 : ℝ))) := by
          rw [Real.rpow_neg hQ0.le, show Q ^ (2 : ℝ) = Q ^ 2 by norm_cast]
          field_simp [(Real.rpow_pos_of_pos hQ0 _).ne']; ring
      _ = 8 * Q ^ ((2 : ℝ) - 6 / 128) := by rw [← Real.rpow_add hQ0]; norm_num
  -- Head d ≤ D: Abel summation + norm_bSum_le
  have hhead : ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m ∧ d ≤ D), ‖innerD d‖ ≤
      160000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * Q ^ ((2 : ℝ) - 5 / 128) := by
    let K := Q ^ ((3 : ℝ) / 128)
    have hK1 : 1 ≤ K := Real.one_le_rpow hQ1 (by norm_num)
    have hm_hi' : |(c : ℝ)| ≤ K * Q := by
      refine le_trans hm_hi (le_of_eq ?_)
      dsimp [K]; conv_rhs => arg 2; rw [← Real.rpow_one Q]
      rw [← Real.rpow_add hQ0]; norm_num
    have hm_lo' : Q / K ≤ |(c : ℝ)| := by
      refine le_trans ?_ hm_lo
      have h1 : Q / K = Q ^ ((1 : ℝ) - 3 / 128) := by
        dsimp [K]; rw [div_eq_mul_inv, ← Real.rpow_neg hQ0.le]
        conv_lhs => arg 1; rw [← Real.rpow_one Q]
        rw [← Real.rpow_add hQ0]; norm_num
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    have hdm_b : ((Nat.divisors m).card : ℝ) ≤ divConst * (m : ℝ) ^ ((1 : ℝ) / 128) :=
      card_divisors_le_rpow hm1
    have hlog_b : 1 + Real.log (m : ℝ) ≤ 128 * (m : ℝ) ^ ((1 : ℝ) / 128) :=
      one_add_log_le_rpow hm1
    have hm_r : (m : ℝ) ≤ Q ^ ((131 : ℝ) / 128) := by
      rw [habs_m]; convert hm_hi using 2; norm_num
    have hm_l : Q ^ ((127 : ℝ) / 128) ≤ (m : ℝ) := by
      rw [habs_m]; convert hm_lo using 2; norm_num
    have hper_d : ∀ d : ℕ, 1 ≤ d → d ≤ D →
        ‖innerD d‖ ≤ 80000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 *
          (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
      intro d hd hdD
      dsimp [innerD]; rw [norm_mul]
      let A := ⌊Q⌋₊ / d
      let B := ⌊2 * Q⌋₊ / d
      let L := 2 * Q / (d : ℝ)
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      let M := L ^ 2 * ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ)) +
          2 * ((Nat.divisors m).card : ℝ) * L * (1 + Real.log m) +
          ((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) * (1 + Real.log m) ^ 2
      have hM_bound : ∀ u ∈ Finset.Ioc A B, ∀ v ∈ Finset.Ioc A B,
          ‖∑ x ∈ Finset.Ioc A u, ∑ y ∈ Finset.Ioc A v,
            (if Nat.Coprime x m ∧ Nat.Coprime y m then
              eChar (((-σ) * ((x * invZ y m + y * invZ x m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0)‖ ≤ M := by
        intro u hu v hv
        have heq_b : (∑ x ∈ Finset.Ioc A u, ∑ y ∈ Finset.Ioc A v,
            (if Nat.Coprime x m ∧ Nat.Coprime y m then
              eChar (((-σ) * ((x * invZ y m + y * invZ x m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0)) =
            bSum σ m A u A v := by
          unfold bSum; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : Nat.Coprime x m
          · rw [if_pos hx, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun y _ => by by_cases hy : Nat.Coprime y m; (rw [if_pos ⟨hx, hy⟩, if_pos hy]); (rw [if_neg (fun h => hy h.2), if_neg hy]))
          · rw [if_neg hx]; exact Finset.sum_eq_zero (fun y _ => by simp [hx])
        rw [heq_b]
        have hLu : ((u - A : ℕ) : ℝ) ≤ L := by
          have : u ≤ B := (Finset.mem_Ioc.mp hu).2
          calc ((u - A : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (Nat.sub_le u A) this
            _ ≤ L := by
                dsimp [L, B]; rw [le_div_iff₀ hd0]
                exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊2 * Q⌋₊ d)
                  (Nat.floor_le (by positivity))
        have hLv : ((v - A : ℕ) : ℝ) ≤ L := by
          have : v ≤ B := (Finset.mem_Ioc.mp hv).2
          calc ((v - A : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans (Nat.sub_le v A) this
            _ ≤ L := by
                dsimp [L, B]; rw [le_div_iff₀ hd0]
                exact le_trans (by exact_mod_cast Nat.div_mul_le_self ⌊2 * Q⌋₊ d)
                  (Nat.floor_le (by positivity))
        exact norm_bSum_le hσ hm1 A u A v (by positivity) hLu hLv
      have hM0 : 0 ≤ M := by
        have h1 : 0 ≤ 1 + Real.log (m : ℝ) := by linarith [Real.log_nonneg hm_pos_r]
        have h2 : 0 ≤ ((Nat.divisors m).card : ℝ) := Nat.cast_nonneg _
        have h3 : 0 ≤ (m : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
        have h4 : 0 ≤ L := div_nonneg (by linarith) hd0.le
        have h5 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp [M]
        exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg L) h2) h3)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2) h4) h1))
          (mul_nonneg (mul_nonneg (sq_nonneg _) h5) (sq_nonneg _))
      have habel := norm_sum_2d_abel A B (fun u v => eChar (smoothPhase c h' d u v)) _ hM0 hM_bound
      have hvar := smoothPhase_variation hQ1 hK1 hc0 hm_hi' hm_lo' hh' hd
      -- Bound K^2 * M
      have hd_r : (d : ℝ) ≤ Q ^ ((6 : ℝ) / 128) :=
        le_trans (by exact_mod_cast hdD) (Nat.floor_le (by positivity))
      have hm_neg : (m : ℝ) ^ ((1 : ℝ) / 128) * (m : ℝ) ^ (-(1 / 8 : ℝ)) ≤ Q ^ (-(14 / 128 : ℝ)) := by
        have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
        rw [← Real.rpow_add hm0]
        calc (m : ℝ) ^ ((1 : ℝ) / 128 + -(1 / 8 : ℝ))
            = (m : ℝ) ^ (-(15 / 128 : ℝ)) := by norm_num
          _ ≤ (Q ^ ((127 : ℝ) / 128)) ^ (-(15 / 128 : ℝ)) := by
              rw [Real.rpow_neg hm0.le, Real.rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hm_l (by norm_num))
          _ = Q ^ (-((127 * 15 : ℝ) / (128 * 128))) := by rw [← Real.rpow_mul hQ0.le]; norm_num
          _ ≤ Q ^ (-(14 / 128 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have ht1 : K ^ 2 * (L ^ 2 * ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ))) ≤
          4 * divConst * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
        calc _ ≤ K ^ 2 * (L ^ 2 * (divConst * (m : ℝ) ^ ((1 : ℝ) / 128)) * (m : ℝ) ^ (-(1 / 8 : ℝ))) := by
              gcongr
          _ = 4 * divConst * (1 / (d : ℝ) ^ 2) * (K ^ 2 * Q ^ 2 *
                ((m : ℝ) ^ ((1 : ℝ) / 128) * (m : ℝ) ^ (-(1 / 8 : ℝ)))) := by
              dsimp [L]; ring
          _ ≤ 4 * divConst * (1 / (d : ℝ) ^ 2) * (K ^ 2 * Q ^ 2 * Q ^ (-(14 / 128 : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm_neg (by positivity))
                (have := divConst_pos; by positivity)
          _ ≤ 4 * divConst * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
              refine mul_le_mul_of_nonneg_left ?_ (have := divConst_pos; by positivity)
              have heqK : K ^ 2 * Q ^ 2 * Q ^ (-(14 / 128 : ℝ)) = Q ^ ((2 : ℝ) - 8 / 128) := by
                dsimp [K]
                rw [← Real.rpow_natCast (Q ^ _) 2, ← Real.rpow_mul hQ0.le,
                  ← Real.rpow_natCast Q 2, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]
                norm_num
              rw [heqK]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have hdm_Q : ((Nat.divisors m).card : ℝ) ≤ divConst * Q ^ ((2 : ℝ) / 128) := by
        refine le_trans hdm_b (mul_le_mul_of_nonneg_left ?_ divConst_pos.le)
        calc (m : ℝ) ^ ((1 : ℝ) / 128) ≤ (Q ^ ((131 : ℝ) / 128)) ^ ((1 : ℝ) / 128) :=
              Real.rpow_le_rpow (by positivity) hm_r (by norm_num)
          _ ≤ Q ^ ((2 : ℝ) / 128) := by
              rw [← Real.rpow_mul hQ0.le]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have hlog_Q : 1 + Real.log (m : ℝ) ≤ 128 * Q ^ ((2 : ℝ) / 128) := by
        refine le_trans hlog_b (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        calc (m : ℝ) ^ ((1 : ℝ) / 128) ≤ (Q ^ ((131 : ℝ) / 128)) ^ ((1 : ℝ) / 128) :=
              Real.rpow_le_rpow (by positivity) hm_r (by norm_num)
          _ ≤ Q ^ ((2 : ℝ) / 128) := by
              rw [← Real.rpow_mul hQ0.le]; exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have ht2 : K ^ 2 * (2 * ((Nat.divisors m).card : ℝ) * L * (1 + Real.log m)) ≤
          4 * divConst * 128 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
        have hlog0 : 0 ≤ 1 + Real.log (m : ℝ) := by linarith [Real.log_nonneg hm_pos_r]
        calc _ ≤ K ^ 2 * (2 * (divConst * Q ^ ((2 : ℝ) / 128)) * L * (128 * Q ^ ((2 : ℝ) / 128))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdm_Q (by norm_num)) (by positivity))
                  hlog_Q hlog0 (have := divConst_pos; by positivity)) (by positivity)
          _ = 4 * divConst * 128 * (1 / (d : ℝ) ^ 2) *
                ((d : ℝ) * (K ^ 2 * Q * Q ^ ((2 : ℝ) / 128) * Q ^ ((2 : ℝ) / 128))) := by
              dsimp [L]; field_simp [hd0.ne']; ring
          _ ≤ 4 * divConst * 128 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
              refine mul_le_mul_of_nonneg_left ?_ (have := divConst_pos; by positivity)
              calc (d : ℝ) * (K ^ 2 * Q * Q ^ ((2 : ℝ) / 128) * Q ^ ((2 : ℝ) / 128))
                  ≤ Q ^ ((6 : ℝ) / 128) * (K ^ 2 * Q * Q ^ ((2 : ℝ) / 128) * Q ^ ((2 : ℝ) / 128)) :=
                    mul_le_mul_of_nonneg_right hd_r (by positivity)
                _ = Q ^ ((144 : ℝ) / 128) := by
                    dsimp [K]
                    rw [← Real.rpow_natCast (Q ^ _) 2, ← Real.rpow_mul hQ0.le]
                    conv_lhs => arg 2; arg 1; arg 1; arg 2; rw [← Real.rpow_one Q]
                    simp_rw [← Real.rpow_add hQ0]; norm_num
                _ ≤ Q ^ ((2 : ℝ) - 5 / 128) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have ht3 : K ^ 2 * (((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) * (1 + Real.log m) ^ 2) ≤
          divConst ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
        have hlog0 : 0 ≤ 1 + Real.log (m : ℝ) := by linarith [Real.log_nonneg hm_pos_r]
        have hd2 : (d : ℝ) ^ 2 ≤ Q ^ ((12 : ℝ) / 128) := by
          calc (d : ℝ) ^ 2 ≤ (Q ^ ((6 : ℝ) / 128)) ^ 2 := pow_le_pow_left₀ (by positivity) hd_r 2
            _ = Q ^ ((12 : ℝ) / 128) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
        calc _ ≤ K ^ 2 * ((divConst * Q ^ ((2 : ℝ) / 128)) ^ 2 * Q ^ ((131 : ℝ) / 128) *
                (128 * Q ^ ((2 : ℝ) / 128)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hdm_Q 2) hm_r
                (by positivity) (have := divConst_pos; by positivity))
                (pow_le_pow_left₀ hlog0 hlog_Q 2) (by positivity)
                (have := divConst_pos; by positivity)
          _ = divConst ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) *
                ((d : ℝ) ^ 2 * (K ^ 2 * (Q ^ ((2 : ℝ) / 128)) ^ 2 * Q ^ ((131 : ℝ) / 128) *
                  (Q ^ ((2 : ℝ) / 128)) ^ 2)) := by
              field_simp [hd0.ne']
          _ ≤ divConst ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
              refine mul_le_mul_of_nonneg_left ?_ (have := divConst_pos; by positivity)
              calc _ ≤ Q ^ ((12 : ℝ) / 128) * (K ^ 2 * (Q ^ ((2 : ℝ) / 128)) ^ 2 *
                      Q ^ ((131 : ℝ) / 128) * (Q ^ ((2 : ℝ) / 128)) ^ 2) :=
                    mul_le_mul_of_nonneg_right hd2 (by positivity)
                _ = Q ^ ((157 : ℝ) / 128) := by
                    dsimp [K]
                    have hk2 : (Q ^ ((3 : ℝ) / 128)) ^ 2 = Q ^ ((6 : ℝ) / 128) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
                    have hq2 : (Q ^ ((2 : ℝ) / 128)) ^ 2 = Q ^ ((4 : ℝ) / 128) := by
                      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
                    rw [hk2, hq2, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0,
                      ← Real.rpow_add hQ0]
                    norm_num
                _ ≤ Q ^ ((2 : ℝ) - 5 / 128) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
      have hKM : M * (20000 * K ^ 2) ≤
          80000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
        have hsum3 : K ^ 2 * M ≤ 4 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 *
            (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by
          have hdc : 0 < divConst := divConst_pos
          have hfac_pos : 0 ≤ (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) := by positivity
          have hcoef : 4 * divConst + 4 * divConst * 128 + divConst ^ 2 * (128 : ℝ) ^ 2 ≤
              4 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 := by
            have : 0 ≤ (3 * divConst ^ 2 + 8 * divConst + 4) * (128 : ℝ) ^ 2 - 4 * divConst * 129 := by
              nlinarith [sq_nonneg divConst]
            linarith
          have haddM : K ^ 2 * M ≤ (4 * divConst + 4 * divConst * 128 + divConst ^ 2 * (128 : ℝ) ^ 2) *
              ((1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128)) := by
            have hdist : K ^ 2 * M =
                K ^ 2 * (L ^ 2 * ((Nat.divisors m).card : ℝ) * (m : ℝ) ^ (-(1 / 8 : ℝ))) +
                K ^ 2 * (2 * ((Nat.divisors m).card : ℝ) * L * (1 + Real.log m)) +
                K ^ 2 * (((Nat.divisors m).card : ℝ) ^ 2 * (m : ℝ) * (1 + Real.log m) ^ 2) := by
              dsimp [M]; ring
            rw [hdist]
            have hsum123 := add_le_add (add_le_add ht1 ht2) ht3
            have hrhs_eq :
                4 * divConst * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) +
                4 * divConst * 128 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) +
                divConst ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128) =
                (4 * divConst + 4 * divConst * 128 + divConst ^ 2 * (128 : ℝ) ^ 2) *
                  ((1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128)) := by ring
            rwa [← hrhs_eq]
          exact le_trans haddM (by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hfac_pos)
        linarith

      have hprod : ‖∑ u ∈ Finset.Ioc A B, ∑ v ∈ Finset.Ioc A B,
          eChar (smoothPhase c h' d u v) *
          (if Nat.Coprime u m ∧ Nat.Coprime v m then
            eChar (((-σ) * ((u * invZ v m + v * invZ u m : ℕ) : ℤ) : ℤ) / (m : ℝ)) else 0)‖ ≤
          M * (20000 * K ^ 2) :=
        le_trans habel (mul_le_mul_of_nonneg_left hvar hM0)
      calc _ ≤ 1 * (M * (20000 * K ^ 2)) :=
            mul_le_mul (hmu_le d) hprod (by positivity) (by norm_num)
        _ ≤ _ := by linarith
    have hsum_inv2 : ∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ) ^ 2) ≤ 2 := by
      have hrw : Finset.Icc 1 D = insert 1 (Finset.Ioc 1 D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hrw, Finset.sum_insert (by simp)]
      have := hinv_sq_tail 1 D le_rfl
      norm_num at this ⊢; linarith
    calc _ ≤ ∑ d ∈ Finset.Icc 1 D,
            (80000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) * Q ^ ((2 : ℝ) - 5 / 128)) := by
          calc _ ≤ ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m ∧ d ≤ D),
                  (80000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) *
                    Q ^ ((2 : ℝ) - 5 / 128)) :=
                Finset.sum_le_sum (fun d hd => by
                  rcases Finset.mem_filter.mp hd with ⟨h1, _, h2⟩
                  exact hper_d d (Finset.mem_Icc.mp h1).1 h2)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => by
                rcases Finset.mem_filter.mp hd with ⟨h1, _, h2⟩
                exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, h2⟩)
                (fun _ _ _ => have := divConst_pos; by positivity)
      _ = 80000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * Q ^ ((2 : ℝ) - 5 / 128) *
            ∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun d _ => by ring)
      _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left hsum_inv2
            (show 0 ≤ 80000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * Q ^ ((2 : ℝ) - 5 / 128) by
              have := divConst_pos; positivity)
          linarith
  -- Combine head and tail
  calc ‖∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m), innerD d‖
      ≤ ∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m), ‖innerD d‖ :=
        norm_sum_le _ _
    _ = (∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m ∧ d ≤ D), ‖innerD d‖) +
        (∑ d ∈ (Finset.Icc 1 ⌊2 * Q⌋₊).filter (fun d => Nat.Coprime d m ∧ D < d), ‖innerD d‖) := by
        rw [← Finset.sum_union]
        · congr 1; ext d; simp only [Finset.mem_filter, Finset.mem_union]
          exact ⟨fun ⟨a, b⟩ => (le_or_gt d D).elim (fun h => Or.inl ⟨a, b, h⟩) (fun h => Or.inr ⟨a, b, h⟩),
            fun h => h.elim (fun ⟨a, b, _⟩ => ⟨a, b⟩) (fun ⟨a, b, _⟩ => ⟨a, b⟩)⟩
        · refine Finset.disjoint_left.mpr (fun d h1 h2 => ?_)
          simp only [Finset.mem_filter] at h1 h2; omega
    _ ≤ 160000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 * Q ^ ((2 : ℝ) - 5 / 128) +
        8 * Q ^ ((2 : ℝ) - 5 / 128) := by
        refine add_le_add hhead (le_trans htail ?_)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)) (by norm_num)
    _ = (160000 * (divConst + 1) ^ 2 * (128 : ℝ) ^ 2 + 8) * Q ^ ((2 : ℝ) - 5 / 128) := by ring
    _ ≤ medConst * Q ^ ((2 : ℝ) - 5 / 128) := by
        rw [medConst_eq]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hQ0.le _)
        have : 0 < divConst := divConst_pos
        nlinarith

/-! ### Section 6: CRT + reciprocity for Kloosterman product, Parseval edge smoothing, main theorem -/

noncomputable def kSumNat (m n q : ℕ) : ℂ :=
  ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((m * a + n * ((a : ZMod q)⁻¹).val : ℕ) : ℂ) / (q : ℂ))

lemma kSumNat_eq_eChar (m n q : ℕ) :
    kSumNat m n q = ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      eChar (((m * a + n * invZ a q : ℕ) : ℝ) / q) := by
  unfold kSumNat eChar invZ
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1; push_cast; ring

lemma crt_kloosterman_product {q₁ q₂ : ℕ} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂)
    (hcop : Nat.Coprime q₁ q₂) (h' : ℕ) :
    let N := q₁ * q₂
    kSumNat (q₁ + h') 1 q₂ * kSumNat (q₂ + h') 1 q₁ =
      ∑ c ∈ (kSet N).filter (fun c : ℤ => Nat.Coprime c.natAbs N),
        let m := c.natAbs
        let σ : ℤ := if 0 < c then 1 else -1
        eChar (smoothPhase c h' 1 q₁ q₂) *
        eChar (((-σ) * ((q₁ * invZ q₂ m + q₂ * invZ q₁ m : ℕ) : ℤ) : ℤ) / (m : ℝ)) := by
  intro N
  have hN : 4 ≤ N := by dsimp [N]; nlinarith
  haveI : NeZero q₁ := ⟨by omega⟩
  haveI : NeZero q₂ := ⟨by omega⟩
  haveI : NeZero N := ⟨by omega⟩
  rw [kSumNat_eq_eChar, kSumNat_eq_eChar, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let U₂ := (Finset.range q₂).filter (fun a => Nat.Coprime a q₂)
  let U₁ := (Finset.range q₁).filter (fun b => Nat.Coprime b q₁)
  let toK : ℕ → ℤ := fun r =>
    if (r : ℤ) ≤ ((N / 2 : ℕ) : ℤ) then (r : ℤ) else (r : ℤ) - (N : ℤ)
  have hN_pq : (((N + 1) / 2 : ℕ) : ℤ) + ((N / 2 : ℕ) : ℤ) = (N : ℤ) := by
    exact_mod_cast kSet_halves N
  have htoK_mem : ∀ r < N, toK r ∈ kSet N := fun r hr => by
    let pN : ℤ := (((N + 1) / 2 : ℕ) : ℤ)
    let qN : ℤ := ((N / 2 : ℕ) : ℤ)
    have hpq : pN + qN = (N : ℤ) := hN_pq
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hrN : (r : ℤ) ≤ (N : ℤ) - 1 := by omega
    have hp1 : (1 : ℤ) ≤ pN := by dsimp [pN]; exact_mod_cast (show 1 ≤ (N + 1) / 2 by omega)
    rw [mem_kSet_iff]; change -pN < toK r ∧ toK r ≤ qN
    by_cases hle : (r : ℤ) ≤ qN
    · have ht : toK r = (r : ℤ) := if_pos hle
      rw [ht]; exact ⟨by linarith, hle⟩
    · have ht : toK r = (r : ℤ) - (N : ℤ) := if_neg hle
      have hgt : qN < (r : ℤ) := not_le.mp hle
      rw [ht]; exact ⟨by linarith, by linarith⟩
  have htoK_mod : ∀ r : ℕ, (toK r : ZMod N) = (r : ZMod N) := fun r => by
    dsimp [toK]; split_ifs <;> simp
  refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => toK ((p.1 * q₁ + p.2 * q₂) % N)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have hac : Nat.Coprime p.1 q₂ := (Finset.mem_filter.mp ha).2
    have hbc : Nat.Coprime p.2 q₁ := (Finset.mem_filter.mp hb).2
    let r := (p.1 * q₁ + p.2 * q₂) % N
    refine Finset.mem_filter.mpr ⟨htoK_mem r (Nat.mod_lt _ (by omega)), ?_⟩
    have hrc : Nat.Coprime r N := by
      rw [coprime_mod_left]
      refine Nat.Coprime.mul_right ?_ ?_
      · have : p.1 * q₁ + p.2 * q₂ = p.2 * q₂ + p.1 * q₁ := by ring
        rw [this, Nat.coprime_add_mul_right_left]
        exact hbc.mul_left hcop.symm
      · rw [Nat.coprime_add_mul_right_left]
        exact hac.mul_left hcop
    have hmod : (toK r : ZMod N) = (r : ZMod N) := htoK_mod r
    have hunit : IsUnit (toK r : ZMod N) := by
      rw [hmod]; exact zmod_isUnit_of_coprime hrc
    rcases hunit with ⟨u, hu⟩
    have h1 : (toK r : ZMod N) * (↑u⁻¹ : ZMod N) = 1 := by rw [← hu, Units.mul_inv]
    have hdvd : (N : ℤ) ∣ toK r * (((↑u⁻¹ : ZMod N).val : ℕ) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, h1, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hisc : IsCoprime (toK r) (N : ℤ) := ⟨(((↑u⁻¹ : ZMod N).val : ℕ) : ℤ), -q, by linarith⟩
    exact Int.isCoprime_iff_gcd_eq_one.mp hisc
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
    have hz : ((p₁.1 * q₁ + p₁.2 * q₂ : ℕ) : ZMod N) = ((p₂.1 * q₁ + p₂.2 * q₂ : ℕ) : ZMod N) := by
      have := congrArg (fun z : ℤ => (z : ZMod N)) heq
      simpa [htoK_mod] using this
    have hz2 : ((p₁.1 * q₁ : ℕ) : ZMod q₂) = ((p₂.1 * q₁ : ℕ) : ZMod q₂) := by
      have := congrArg (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) hz
      simpa using this
    have hz1 : ((p₁.2 * q₂ : ℕ) : ZMod q₁) = ((p₂.2 * q₂ : ℕ) : ZMod q₁) := by
      have := congrArg (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) hz
      simpa using this
    have hu1 : IsUnit (q₁ : ZMod q₂) := zmod_isUnit_of_coprime hcop
    have hu2 : IsUnit (q₂ : ZMod q₁) := zmod_isUnit_of_coprime hcop.symm
    have ha_eq : (p₁.1 : ZMod q₂) = (p₂.1 : ZMod q₂) :=
      hu1.mul_right_cancel (by simpa using hz2)
    have hb_eq : (p₁.2 : ZMod q₁) = (p₂.2 : ZMod q₁) :=
      hu2.mul_right_cancel (by simpa using hz1)
    ext
    · have := congrArg ZMod.val ha_eq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)] using this
    · have := congrArg ZMod.val hb_eq
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1),
        Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1)] using this
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hck, hcc⟩
    have hisc : IsCoprime c (N : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hcc
    have hisc2 : IsCoprime c (q₂ : ℤ) :=
      (show IsCoprime c ((q₁ : ℤ) * (q₂ : ℤ)) by exact_mod_cast hisc).of_mul_right_right
    have hisc1 : IsCoprime c (q₁ : ℤ) :=
      (show IsCoprime c ((q₁ : ℤ) * (q₂ : ℤ)) by exact_mod_cast hisc).of_mul_right_left
    let a := ((c : ZMod q₂) * ((q₁ : ZMod q₂)⁻¹)).val
    let b := ((c : ZMod q₁) * ((q₂ : ZMod q₁)⁻¹)).val
    have ha_eq : (a : ZMod q₂) * (q₁ : ZMod q₂) = (c : ZMod q₂) := by
      dsimp [a]; rw [ZMod.natCast_zmod_val, mul_assoc,
        ZMod.inv_mul_of_unit _ (zmod_isUnit_of_coprime hcop), mul_one]
    have hb_eq : (b : ZMod q₁) * (q₂ : ZMod q₁) = (c : ZMod q₁) := by
      dsimp [b]; rw [ZMod.natCast_zmod_val, mul_assoc,
        ZMod.inv_mul_of_unit _ (zmod_isUnit_of_coprime hcop.symm), mul_one]
    have hac : Nat.Coprime a q₂ := by
      have hu : IsUnit (a : ZMod q₂) :=
        isUnit_of_mul_isUnit_left (by rw [ha_eq]; exact zmod_isUnit_of_isCoprime hisc2)
      have hv : (hu.unit : ZMod q₂).val = a := by
        rw [IsUnit.unit_spec hu, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      rw [← hv]; exact ZMod.val_coe_unit_coprime hu.unit
    have hbc : Nat.Coprime b q₁ := by
      have hu : IsUnit (b : ZMod q₁) :=
        isUnit_of_mul_isUnit_left (by rw [hb_eq]; exact zmod_isUnit_of_isCoprime hisc1)
      have hv : (hu.unit : ZMod q₁).val = b := by
        rw [IsUnit.unit_spec hu, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
      rw [← hv]; exact ZMod.val_coe_unit_coprime hu.unit
    refine ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hac⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), hbc⟩⟩, ?_⟩
    have hcrt : ((toK ((a * q₁ + b * q₂) % N) : ℤ) : ZMod N) = (c : ZMod N) := by
      rw [htoK_mod]; apply (ZMod.chineseRemainder hcop).injective
      ext
      · simp only [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
          ZMod.cast_intCast, ZMod.cast_natCast, ZMod.natCast_mod]
        push_cast; simp [ZMod.natCast_self, hb_eq]
      · simp only [ZMod.chineseRemainder, RingEquiv.coe_mk, Equiv.coe_fn_mk, ZMod.castHom_apply,
          ZMod.cast_intCast, ZMod.cast_natCast, ZMod.natCast_mod]
        push_cast; simp [ZMod.natCast_self, ha_eq]
    have hdvd : (N : ℤ) ∣ toK ((a * q₁ + b * q₂) % N) - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcrt, sub_self]
    have hmem1 := mem_kSet_iff.mp (htoK_mem ((a * q₁ + b * q₂) % N) (Nat.mod_lt _ (by omega)))
    have hmem2 := mem_kSet_iff.mp hck
    rcases hdvd with ⟨q, hq⟩
    have hlt1 : toK ((a * q₁ + b * q₂) % N) - c < (N : ℤ) := by linarith [hmem1.2, hmem2.1, hN_pq]
    have hgt1 : -(N : ℤ) < toK ((a * q₁ + b * q₂) % N) - c := by linarith [hmem1.1, hmem2.2, hN_pq]
    have hq0 : q = 0 := by
      by_contra hqn
      rcases lt_or_gt_of_ne hqn with hql | hqg
      · have : (N : ℤ) * q ≤ (N : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      · have : (N : ℤ) * 1 ≤ (N : ℤ) * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
    rw [hq0, mul_zero] at hq; linarith
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have hac : Nat.Coprime p.1 q₂ := (Finset.mem_filter.mp ha).2
    have hbc : Nat.Coprime p.2 q₁ := (Finset.mem_filter.mp hb).2
    set c : ℤ := toK ((p.1 * q₁ + p.2 * q₂) % N)
    have hcz : (c : ZMod N) = ((p.1 * q₁ + p.2 * q₂ : ℕ) : ZMod N) := by
      dsimp [c]; rw [htoK_mod]; simp
    have hcdvd : (N : ℤ) ∣ ((p.1 * q₁ + p.2 * q₂ : ℕ) : ℤ) - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp only [Int.cast_sub, Int.cast_natCast, hcz, sub_self]
    have hcq2 : (c : ZMod q₂) = (p.1 : ZMod q₂) * (q₁ : ZMod q₂) := by
      have := congrArg (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) hcz
      simpa using this
    have hcq1 : (c : ZMod q₁) = (p.2 : ZMod q₁) * (q₂ : ZMod q₁) := by
      have := congrArg (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) hcz
      simpa using this
    set m : ℕ := c.natAbs
    set σ : ℤ := if 0 < c then 1 else -1
    have hcop_m2 : Nat.Coprime m q₂ := by
      have hu : IsUnit (c : ZMod q₂) := by
        rw [hcq2]
        exact (zmod_isUnit_of_coprime hac).mul (zmod_isUnit_of_coprime hcop)
      rcases hu with ⟨u, hu⟩
      have h1 : (c : ZMod q₂) * (↑u⁻¹ : ZMod q₂) = 1 := by rw [← hu, Units.mul_inv]
      have hd : (q₂ : ℤ) ∣ c * (((↑u⁻¹ : ZMod q₂).val : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, h1, sub_self]
      rcases hd with ⟨q, hq⟩
      exact Int.isCoprime_iff_gcd_eq_one.mp (show IsCoprime c (q₂ : ℤ) from ⟨(((↑u⁻¹ : ZMod q₂).val : ℕ) : ℤ), -q, by linarith⟩)
    have hcop_m1 : Nat.Coprime m q₁ := by
      have hu : IsUnit (c : ZMod q₁) := by
        rw [hcq1]
        exact (zmod_isUnit_of_coprime hbc).mul (zmod_isUnit_of_coprime hcop.symm)
      rcases hu with ⟨u, hu⟩
      have h1 : (c : ZMod q₁) * (↑u⁻¹ : ZMod q₁) = 1 := by rw [← hu, Units.mul_inv]
      have hd : (q₁ : ℤ) ∣ c * (((↑u⁻¹ : ZMod q₁).val : ℕ) : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val, h1, sub_self]
      rcases hd with ⟨q, hq⟩
      exact Int.isCoprime_iff_gcd_eq_one.mp (show IsCoprime c (q₁ : ℤ) from ⟨(((↑u⁻¹ : ZMod q₁).val : ℕ) : ℤ), -q, by linarith⟩)
    have hc0 : c ≠ 0 := by
      intro h0; have : m = 0 := by simp [m, h0]
      rw [this, Nat.coprime_zero_left] at hcop_m2; omega
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hc0)
    have hc_eq : c = σ * (m : ℤ) := by
      dsimp [σ, m]; split_ifs with hpos
      · simp [Int.natAbs_of_nonneg hpos.le]
      · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc0
        have := Int.ofNat_natAbs_of_nonpos hneg.le
        omega
    have hσ2 : σ * σ = 1 := by dsimp [σ]; split_ifs <;> norm_num
    -- Reciprocity helper: eChar (invZ a q / q) = eChar (q' / (c * q) - σ * q' * invZ q m / m)
    have hrecip : ∀ (q q' a : ℕ), 2 ≤ q → Nat.Coprime a q → Nat.Coprime m q →
        (c : ZMod q) = (a : ZMod q) * (q' : ZMod q) →
        eChar ((invZ a q : ℝ) / q) =
          eChar ((q' : ℝ) / ((c : ℝ) * q) + (-σ : ℝ) * ((q' * invZ q m : ℕ) : ℝ) / m) := by
      intro q q' a hq haq hmq hcaq
      haveI : NeZero q := ⟨by omega⟩
      haveI : NeZero m := ⟨by omega⟩
      haveI : NeZero (m * q) := ⟨by positivity⟩
      -- First: invZ a q ≡ σ * q' * invZ m q (mod q)
      have hainv : eChar ((invZ a q : ℝ) / q) =
          eChar (((σ * (q' : ℤ) * (invZ m q : ℤ) : ℤ) : ℝ) / q) := by
        apply eChar_zmod_eq
        rw [← ZMod.intCast_eq_intCast_iff]
        have hai : (a : ZMod q) * ((invZ a q : ℕ) : ZMod q) = 1 := by
          simpa using zmod_mul_invZ (c := q) (x := (a : ℤ)) haq.isCoprime
        have hmi : (m : ZMod q) * ((invZ m q : ℕ) : ZMod q) = 1 := by
          simpa using zmod_mul_invZ (c := q) (x := (m : ℤ)) hmq.isCoprime
        have h2 : (a : ZMod q) * ((σ : ZMod q) * (q' : ZMod q) * (invZ m q : ZMod q)) = 1 := by
          calc _ = ((a : ZMod q) * (q' : ZMod q)) * (σ : ZMod q) * (invZ m q : ZMod q) := by ring
            _ = (c : ZMod q) * (σ : ZMod q) * (invZ m q : ZMod q) := by rw [hcaq]
            _ = ((σ * σ : ℤ) : ZMod q) * ((m : ZMod q) * (invZ m q : ZMod q)) := by
                rw [hc_eq]; push_cast; ring
            _ = 1 := by rw [hσ2, hmi]; simp
        have hau : IsUnit (a : ZMod q) := zmod_isUnit_of_coprime haq
        push_cast
        exact hau.mul_left_cancel (hai.trans h2.symm)
      rw [hainv]
      -- Bezout identity: m * invZ m q + q * invZ q m ≡ 1 (mod m * q)
      have hbez : ((m * q : ℕ) : ℤ) ∣ (m : ℤ) * (invZ m q : ℤ) + (q : ℤ) * (invZ q m : ℤ) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        apply (ZMod.chineseRemainder hmq).injective
        ext
        · simp only [map_zero, Prod.fst_zero, ZMod.chineseRemainder, RingEquiv.coe_mk,
            Equiv.coe_fn_mk, ZMod.castHom_apply, ZMod.cast_intCast]
          push_cast
          have hqi : (q : ZMod m) * ((invZ q m : ℕ) : ZMod m) = 1 := by
            simpa using zmod_mul_invZ (c := m) (x := (q : ℤ)) hmq.symm.isCoprime
          simp [ZMod.natCast_self, hqi]
        · simp only [map_zero, Prod.snd_zero, ZMod.chineseRemainder, RingEquiv.coe_mk,
            Equiv.coe_fn_mk, ZMod.castHom_apply, ZMod.cast_intCast]
          push_cast
          have hmi : (m : ZMod q) * ((invZ m q : ℕ) : ZMod q) = 1 := by
            simpa using zmod_mul_invZ (c := q) (x := (m : ℤ)) hmq.isCoprime
          simp [ZMod.natCast_self, hmi]
      rcases hbez with ⟨k, hk⟩
      apply eChar_eq_of_sub_int (k := σ * (q' : ℤ) * k)
      have hm' : (m : ℝ) ≠ 0 := by positivity
      have hq' : (q : ℝ) ≠ 0 := by positivity
      have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
      have hc_r : (c : ℝ) = (σ : ℝ) * (m : ℝ) := by exact_mod_cast hc_eq
      have hσ_r : (σ : ℝ) * (σ : ℝ) = 1 := by exact_mod_cast hσ2
      have hσ_ne : (σ : ℝ) ≠ 0 := fun h0 => by rw [h0, mul_zero] at hσ_r; norm_num at hσ_r
      have hk_r : (m : ℝ) * (invZ m q : ℝ) + (q : ℝ) * (invZ q m : ℝ) - 1 =
          (m : ℝ) * (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hσc : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
        dsimp [σ]; split_ifs <;> simp
      rw [hc_r]; field_simp [hm', hq', hσ_ne]; push_cast
      rcases hσc with hs1 | hs1
      · rw [hs1]; linear_combination (q' : ℝ) * hk_r
      · rw [hs1]; linear_combination (q' : ℝ) * hk_r
    -- Decompose both phases and combine
    have hq1' : (q₁ : ℝ) ≠ 0 := by positivity
    have hq2' : (q₂ : ℝ) ≠ 0 := by positivity
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have hsplit : eChar ((((q₁ + h') * p.1 + 1 * invZ p.1 q₂ : ℕ) : ℝ) / q₂) *
        eChar ((((q₂ + h') * p.2 + 1 * invZ p.2 q₁ : ℕ) : ℝ) / q₁) =
        eChar (((q₁ * p.1 : ℕ) : ℝ) / q₂) * eChar (((q₂ * p.2 : ℕ) : ℝ) / q₁) *
        eChar ((h' : ℝ) * ((p.1 * q₁ + p.2 * q₂ : ℕ) : ℝ) / ((q₁ : ℝ) * q₂)) *
        eChar ((invZ p.1 q₂ : ℝ) / q₂) * eChar ((invZ p.2 q₁ : ℝ) / q₁) := by
      simp_rw [← eChar_add]; congr 1
      field_simp [hq1', hq2']; push_cast; ring
    have he1 : eChar (((q₁ * p.1 : ℕ) : ℝ) / q₂) = eChar ((c : ℝ) / q₂) := by
      have : (((q₁ * p.1 : ℕ) : ℝ) / q₂) = ((((q₁ * p.1 : ℕ) : ℤ) : ℝ) / q₂) := by simp
      rw [this]; apply eChar_zmod_eq; rw [← ZMod.intCast_eq_intCast_iff]
      push_cast; rw [hcq2, mul_comm]
    have he2 : eChar (((q₂ * p.2 : ℕ) : ℝ) / q₁) = eChar ((c : ℝ) / q₁) := by
      have : (((q₂ * p.2 : ℕ) : ℝ) / q₁) = ((((q₂ * p.2 : ℕ) : ℤ) : ℝ) / q₁) := by simp
      rw [this]; apply eChar_zmod_eq; rw [← ZMod.intCast_eq_intCast_iff]
      push_cast; rw [hcq1, mul_comm]
    have he3 : eChar ((h' : ℝ) * ((p.1 * q₁ + p.2 * q₂ : ℕ) : ℝ) / ((q₁ : ℝ) * q₂)) =
        eChar ((c : ℝ) * (h' : ℝ) / ((q₁ : ℝ) * q₂)) := by
      rcases hcdvd with ⟨k, hk⟩
      apply eChar_eq_of_sub_int (k := (h' : ℤ) * k)
      have hk_r : ((p.1 * q₁ + p.2 * q₂ : ℕ) : ℝ) - (c : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) * (k : ℝ) := by
        have : (N : ℝ) = (q₁ : ℝ) * (q₂ : ℝ) := by dsimp [N]; push_cast; ring
        rw [← this]; exact_mod_cast hk
      have h1 : (h' : ℝ) * ((p.1 * q₁ + p.2 * q₂ : ℕ) : ℝ) / ((q₁ : ℝ) * q₂) -
          (c : ℝ) * (h' : ℝ) / ((q₁ : ℝ) * q₂) =
          (h' : ℝ) * (((p.1 * q₁ + p.2 * q₂ : ℕ) : ℝ) - (c : ℝ)) / ((q₁ : ℝ) * q₂) := by ring
      rw [h1, hk_r]; push_cast; field_simp [hq1', hq2']
    rw [hsplit, he1, he2, he3,
      hrecip q₂ q₁ p.1 hq₂ hac hcop_m2 hcq2,
      hrecip q₁ q₂ p.2 hq₁ hbc hcop_m1 hcq1]
    simp_rw [← eChar_add]; congr 1
    unfold smoothPhase
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have hc' : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
    push_cast; field_simp [hq1', hq2', hm', hc']; ring

lemma parseval_kSumNat_sq {q : ℕ} (hq : 1 ≤ q) :
    ∑ r ∈ Finset.range q, ‖kSumNat r 1 q‖ ^ 2 ≤ (q : ℝ) ^ 2 := by
  haveI : NeZero q := ⟨by omega⟩
  have hcast : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
    change _ = z * (starRingEnd ℂ) z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  let U := (Finset.range q).filter (fun a => Nat.Coprime a q)
  have heq : ∑ r ∈ Finset.range q, ‖kSumNat r 1 q‖ ^ 2 = (q : ℝ) * (U.card : ℝ) := by
    apply Complex.ofReal_injective
    have hstar_sum : ∀ r : ℕ,
        ((‖kSumNat r 1 q‖ ^ 2 : ℝ) : ℂ) =
        (∑ a ∈ U, eChar (((r * a + 1 * invZ a q : ℕ) : ℝ) / q)) *
        (∑ b ∈ U, eChar (-(((r * b + 1 * invZ b q : ℕ) : ℝ) / q))) := fun r => by
      rw [hcast, kSumNat_eq_eChar, star_sum]
      congr 1; exact Finset.sum_congr rfl (fun b _ => (eChar_neg _).symm)
    simp only [Complex.ofReal_sum, hstar_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
    trans ∑ a ∈ U, ∑ b ∈ U,
        eChar (((invZ a q : ℝ) - (invZ b q : ℝ)) / q) *
        ∑ r ∈ Finset.range q, eChar ((((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ) / q)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [← eChar_add, ← eChar_add]; congr 1; push_cast; ring
    · have horth : ∀ a ∈ U, ∀ b ∈ U,
          ∑ r ∈ Finset.range q, eChar ((((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ) / q) =
            if a = b then (q : ℂ) else 0 := by
        intro a ha b hb
        have har := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have hbr := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        split_ifs with hab
        · subst hab; simp [eChar_zero]
        · have hne : eChar (((a : ℝ) - (b : ℝ)) / q) ≠ 1 := by
            intro h1; unfold eChar at h1; rw [Complex.exp_eq_one_iff] at h1
            rcases h1 with ⟨k, hk⟩
            have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
              simp [Real.pi_ne_zero, Complex.I_ne_zero]
            have hk' : (((a : ℝ) - (b : ℝ)) / q : ℂ) = (k : ℂ) := by
              apply mul_left_cancel₀ hpi
              calc (2 : ℂ) * Real.pi * Complex.I * (((a : ℝ) - (b : ℝ)) / q : ℂ)
                  = 2 * Real.pi * Complex.I * ((((a : ℝ) - (b : ℝ)) / q : ℝ) : ℂ) := by push_cast; ring
                _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
                _ = (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) := by ring
            have hkr : ((a : ℝ) - (b : ℝ)) / q = (k : ℝ) := by exact_mod_cast hk'
            have hq' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
            have hab_r : (a : ℝ) - (b : ℝ) = (q : ℝ) * (k : ℝ) := by
              field_simp [hq'.ne'] at hkr; linarith
            have hab_z : (a : ℤ) - (b : ℤ) = (q : ℤ) * k := by exact_mod_cast hab_r
            have hk0 : k = 0 := by
              by_contra hkn
              rcases lt_or_gt_of_ne hkn with hkl | hkg
              · have : (q : ℤ) * k ≤ (q : ℤ) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
                omega
              · have : (q : ℤ) * 1 ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left (by omega) (by omega)
                omega
            rw [hk0, mul_zero] at hab_z; exact hab (by omega)
          have hgeom : ∑ r ∈ Finset.range q, eChar ((((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ) / q) =
              ∑ r ∈ Finset.range q, eChar (((a : ℝ) - (b : ℝ)) / q) ^ r := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            rw [← eChar_nat_mul]; congr 1; push_cast; ring
          rw [hgeom, geom_sum_eq hne]
          have hpow : eChar (((a : ℝ) - (b : ℝ)) / q) ^ q = 1 := by
            rw [← eChar_nat_mul]
            have hq' : (q : ℝ) ≠ 0 := by positivity
            have : (q : ℝ) * (((a : ℝ) - (b : ℝ)) / q) = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) := by
              push_cast; field_simp [hq']
            rw [this, eChar_int]
          simp [hpow]
      have hrow : ∀ a ∈ U, ∑ b ∈ U,
          eChar (((invZ a q : ℝ) - (invZ b q : ℝ)) / q) *
          (∑ r ∈ Finset.range q, eChar ((((r : ℤ) * ((a : ℤ) - (b : ℤ)) : ℤ) : ℝ) / q)) = (q : ℂ) := by
        intro a ha
        rw [Finset.sum_congr rfl (fun b hb => by rw [horth a ha b hb])]
        simp [ha, eChar_zero]
      rw [Finset.sum_congr rfl hrow]; simp [mul_comm]
  rw [heq, sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast le_trans (Finset.card_filter_le _ _) (Finset.card_range q).le

lemma single_h_bound {Q : ℝ} (hQ : 1 < Q) (h' : ℕ) :
    let I := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
    ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
      ‖kSumNat (q₁ + h') 1 q₂ * kSumNat (q₂ + h') 1 q₁‖ ≤ 8 * Q ^ 3 := by
  intro I
  have h1 : ∀ q₂ ∈ I, ∑ q₁ ∈ I, ‖kSumNat (q₁ + h') 1 q₂‖ ^ 2 ≤ 4 * Q ^ 2 := by
    intro q₂ hq₂
    rcases Finset.mem_Ioc.mp hq₂ with ⟨hq2_lo, hq2_hi⟩
    have hq2_gt : Q < (q₂ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast hq2_lo)
    have hq2_le : (q₂ : ℝ) ≤ 2 * Q := le_trans (by exact_mod_cast hq2_hi) (Nat.floor_le (by positivity))
    have hq2_1 : 1 ≤ q₂ := by
      have : (1 : ℝ) < (q₂ : ℝ) := lt_trans hQ hq2_gt
      exact_mod_cast this.le
    have hmod_eq : ∀ q₁ : ℕ, kSumNat (q₁ + h') 1 q₂ = kSumNat ((q₁ + h') % q₂) 1 q₂ := by
      intro q₁; simp_rw [kSumNat_eq_eChar]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hcast : ∀ m : ℕ, (((m * a + 1 * invZ a q₂ : ℕ) : ℝ) / q₂) =
          ((((m * a + 1 * invZ a q₂ : ℕ) : ℤ) : ℝ) / q₂) := fun _ => by simp
      rw [hcast, hcast]; apply eChar_zmod_eq; rw [← ZMod.intCast_eq_intCast_iff]
      push_cast; simp
    have hinj : Set.InjOn (fun q₁ => (q₁ + h') % q₂) (I : Set ℕ) := by
      intro x hx y hy heq
      rcases Finset.mem_Ioc.mp hx with ⟨hx1, hx2⟩
      rcases Finset.mem_Ioc.mp hy with ⟨hy1, hy2⟩
      have hxr : Q < (x : ℝ) ∧ (x : ℝ) ≤ 2 * Q :=
        ⟨lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast hx1),
         le_trans (by exact_mod_cast hx2) (Nat.floor_le (by positivity))⟩
      have hyr : Q < (y : ℝ) ∧ (y : ℝ) ≤ 2 * Q :=
        ⟨lt_of_lt_of_le (Nat.lt_floor_add_one Q) (by exact_mod_cast hy1),
         le_trans (by exact_mod_cast hy2) (Nat.floor_le (by positivity))⟩
      have hdiff_lt : |(x : ℝ) - (y : ℝ)| < (q₂ : ℝ) := by rw [abs_lt]; constructor <;> linarith
      have hdvd : (q₂ : ℤ) ∣ (x : ℤ) - (y : ℤ) := by
        have hm : x ≡ y [MOD q₂] := Nat.ModEq.add_right_cancel' h' heq
        exact Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hm.symm)
      rcases hdvd with ⟨k, hk⟩
      have hkr : |(q₂ : ℝ) * (k : ℝ)| < (q₂ : ℝ) := by
        have : (x : ℝ) - (y : ℝ) = (q₂ : ℝ) * (k : ℝ) := by exact_mod_cast hk
        rwa [← this]
      rw [abs_mul, abs_of_pos (by linarith)] at hkr
      have hk1 : |(k : ℝ)| < 1 := by nlinarith
      have hk1z : |k| < 1 := by exact_mod_cast hk1
      have hk0 : k = 0 := by
        rcases abs_lt.mp hk1z with ⟨a, b⟩; omega
      rw [hk0, mul_zero] at hk; omega
    calc ∑ q₁ ∈ I, ‖kSumNat (q₁ + h') 1 q₂‖ ^ 2
        = ∑ q₁ ∈ I, ‖kSumNat ((q₁ + h') % q₂) 1 q₂‖ ^ 2 :=
          Finset.sum_congr rfl (fun q₁ _ => by rw [hmod_eq])
      _ = ∑ r ∈ I.image (fun q₁ => (q₁ + h') % q₂), ‖kSumNat r 1 q₂‖ ^ 2 :=
          (Finset.sum_image (f := fun r => ‖kSumNat r 1 q₂‖ ^ 2) (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ r ∈ Finset.range q₂, ‖kSumNat r 1 q₂‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => by
            rcases Finset.mem_image.mp hr with ⟨q₁, _, rfl⟩
            exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))) (fun _ _ _ => by positivity)
      _ ≤ (q₂ : ℝ) ^ 2 := parseval_kSumNat_sq hq2_1
      _ ≤ (2 * Q) ^ 2 := pow_le_pow_left₀ (by positivity) hq2_le 2
      _ = 4 * Q ^ 2 := by ring
  have hIcard : (I.card : ℝ) ≤ 2 * Q := by
    dsimp [I]; rw [Nat.card_Ioc]
    exact le_trans (by exact_mod_cast Nat.sub_le ⌊2 * Q⌋₊ ⌊Q⌋₊) (Nat.floor_le (by positivity))
  calc ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
        ‖kSumNat (q₁ + h') 1 q₂ * kSumNat (q₂ + h') 1 q₁‖
      ≤ ∑ q₁ ∈ I, ∑ q₂ ∈ I,
          ((‖kSumNat (q₁ + h') 1 q₂‖ ^ 2 + ‖kSumNat (q₂ + h') 1 q₁‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum (fun q₁ _ => ?_)
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => norm_nonneg _)) (Finset.sum_le_sum (fun q₂ _ => ?_))
        rw [norm_mul]
        nlinarith [sq_nonneg (‖kSumNat (q₁ + h') 1 q₂‖ - ‖kSumNat (q₂ + h') 1 q₁‖)]
    _ = ∑ q₂ ∈ I, ∑ q₁ ∈ I, ‖kSumNat (q₁ + h') 1 q₂‖ ^ 2 := by
        have hsplit2 : (∑ q₁ ∈ I, ∑ q₂ ∈ I,
              (‖kSumNat (q₁ + h') 1 q₂‖ ^ 2 + ‖kSumNat (q₂ + h') 1 q₁‖ ^ 2) / 2) =
            ((∑ q₁ ∈ I, ∑ q₂ ∈ I, ‖kSumNat (q₁ + h') 1 q₂‖ ^ 2) +
             (∑ q₁ ∈ I, ∑ q₂ ∈ I, ‖kSumNat (q₂ + h') 1 q₁‖ ^ 2)) / 2 := by
          simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        rw [hsplit2]
        have hswap : (∑ q₁ ∈ I, ∑ q₂ ∈ I, ‖kSumNat (q₁ + h') 1 q₂‖ ^ 2) =
            ∑ q₂ ∈ I, ∑ q₁ ∈ I, ‖kSumNat (q₁ + h') 1 q₂‖ ^ 2 := Finset.sum_comm
        linarith
    _ ≤ ∑ _q₂ ∈ I, (4 * Q ^ 2) := Finset.sum_le_sum h1
    _ = (I.card : ℝ) * (4 * Q ^ 2) := by simp
    _ ≤ (2 * Q) * (4 * Q ^ 2) := mul_le_mul_of_nonneg_right hIcard (by positivity)
    _ = 8 * Q ^ 3 := by ring

lemma exists_r3c : ∃ R : ℝ, 0 < R ∧ (16 : ℝ) ^ (256 : ℕ) = R := ⟨_, by positivity, rfl⟩
noncomputable def r3c : ℝ := exists_r3c.choose
lemma r3c_pos : 0 < r3c := exists_r3c.choose_spec.1
lemma r3c_eq : (16 : ℝ) ^ (256 : ℕ) = r3c := exists_r3c.choose_spec.2

noncomputable def mainConst : ℝ :=
  max (16 * bigQ ^ 4) (100000 + 8 * medConst + 64 * r3c)

set_option maxHeartbeats 800000 in
theorem main_bound :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 < Q →
      let interval := Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
      ‖∑ h ∈ interval, ∑ q₁ ∈ interval,
        ∑ q₂ ∈ interval.filter (fun q₂ => Nat.Coprime q₁ q₂),
          kSumNat (q₁ + h) 1 q₂ * kSumNat (q₂ + h) 1 q₁‖ ≤
        C * Q ^ (4 - δ) := by
  refine ⟨1 / 128, by norm_num, mainConst, ?_, ?_⟩
  · unfold mainConst; exact lt_max_of_lt_left (by have := bigQ_ge_four; positivity)
  intro Q hQ
  intro I
  have hQ0 : 0 < Q := by linarith
  by_cases hsmall : Q < bigQ
  · -- Trivial bound for 1 < Q < 2^1024
    have hcard : (I.card : ℝ) ≤ 2 * Q := by
      dsimp [I]; rw [Nat.card_Ioc]
      exact le_trans (by exact_mod_cast Nat.sub_le ⌊2 * Q⌋₊ ⌊Q⌋₊) (Nat.floor_le (by positivity))
    have htriv : ‖∑ h ∈ I, ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
        kSumNat (q₁ + h) 1 q₂ * kSumNat (q₂ + h) 1 q₁‖ ≤ 16 * Q ^ 4 := by
      calc _ ≤ ∑ h ∈ I, ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
              ‖kSumNat (q₁ + h) 1 q₂ * kSumNat (q₂ + h) 1 q₁‖ :=
            le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun h _ =>
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q₁ _ => norm_sum_le _ _))))
        _ ≤ ∑ _h ∈ I, (8 * Q ^ 3) := Finset.sum_le_sum (fun h _ => single_h_bound hQ h)
        _ = (I.card : ℝ) * (8 * Q ^ 3) := by simp
        _ ≤ (2 * Q) * (8 * Q ^ 3) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 16 * Q ^ 4 := by ring
    have hbq0 : 0 < 16 * bigQ ^ 4 := by have := bigQ_ge_four; positivity
    calc _ ≤ 16 * Q ^ 4 := htriv
      _ ≤ (16 * bigQ ^ 4) * 1 := by
          have : Q ^ 4 ≤ bigQ ^ 4 := pow_le_pow_left₀ hQ0.le hsmall.le 4
          linarith
      _ ≤ mainConst * Q ^ ((4 : ℝ) - 1 / 128) :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow hQ.le (by norm_num))
            (by norm_num) (le_trans hbq0.le (le_max_left _ _))
  · -- Main analytic case Q ≥ 2^1024
    have hQbig : bigQ ≤ Q := not_lt.mp hsmall
    have hQ1 : 1 ≤ Q := hQ.le
    let F : ℕ → ℂ := fun h' => ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
      kSumNat (q₁ + h') 1 q₂ * kSumNat (q₂ + h') 1 q₁
    let H : ℕ := ⌊Q ^ ((1 : ℝ) - 2 / 128)⌋₊
    obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = 256 := ⟨256, rfl⟩
    have hQd : (256 : ℝ) ≤ Q ^ ((1 : ℝ) / 128) :=
      le_trans bigQ_rpow (Real.rpow_le_rpow (by linarith [bigQ_ge_four]) hQbig (by norm_num))
    have hH_hi : (H : ℝ) ≤ Q ^ ((1 : ℝ) - 2 / 128) := Nat.floor_le (by positivity)
    have hH_lo : Q ^ ((1 : ℝ) - 2 / 128) / 2 ≤ (H : ℝ) := by
      have h1 : Q ^ ((1 : ℝ) - 2 / 128) ≤ (H : ℝ) + 1 :=
        (Nat.lt_floor_add_one (Q ^ ((1 : ℝ) - 2 / 128))).le
      have h2 : (2 : ℝ) ≤ Q ^ ((1 : ℝ) - 2 / 128) :=
        le_trans (by norm_num) (le_trans hQd (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)))
      linarith
    have hH_pos : 1 ≤ H := Nat.one_le_floor_iff _ |>.mpr (Real.one_le_rpow hQ1 (by norm_num))
    have hMH_le_Q : (M : ℝ) * (H : ℝ) ≤ Q := by
      calc (M : ℝ) * (H : ℝ) ≤ 256 * Q ^ ((1 : ℝ) - 2 / 128) := by
            rw [hMdef]; exact mul_le_mul_of_nonneg_left hH_hi (by norm_num)
        _ ≤ Q ^ ((1 : ℝ) / 128) * Q ^ ((1 : ℝ) - 2 / 128) :=
            mul_le_mul_of_nonneg_right hQd (by positivity)
        _ = Q ^ ((127 : ℝ) / 128) := by rw [← Real.rpow_add hQ0]; norm_num
        _ ≤ Q := by
            conv_rhs => rw [← Real.rpow_one Q]
            exact Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
    -- Step A: Edge smoothing via M-fold moving average
    let avg : ℂ := (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
      ∑ t : Fin M → Fin H, ∑ h ∈ I, F (h + ∑ i, (t i).val)
    have hshift_diff : ∀ s : ℕ, ‖(∑ h ∈ I, F (h + s)) - (∑ h ∈ I, F h)‖ ≤
        16 * (s : ℝ) * Q ^ 3 := by
      intro s
      have hFs : ∀ h' : ℕ, ‖F h'‖ ≤ 8 * Q ^ 3 := fun h' =>
        le_trans (norm_sum_le _ _) (le_trans
          (Finset.sum_le_sum (fun q₁ _ => norm_sum_le _ _)) (single_h_bound hQ h'))
      induction s with
      | zero => simp
      | succ k ih =>
        have hstep : ‖(∑ h ∈ I, F (h + (k + 1))) - (∑ h ∈ I, F (h + k))‖ ≤ 16 * Q ^ 3 := by
          by_cases hne : ⌊Q⌋₊ < ⌊2 * Q⌋₊
          · have h1 : ∑ h ∈ I, F (h + (k + 1)) =
                (∑ h ∈ Finset.Ioc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, F (h + k)) + F (⌊2 * Q⌋₊ + 1 + k) := by
              have hrw : Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ =
                  insert ⌊2 * Q⌋₊ (Finset.Ioc ⌊Q⌋₊ (⌊2 * Q⌋₊ - 1)) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              dsimp [I]; rw [hrw, Finset.sum_insert (by rw [Finset.mem_Ioc]; omega), add_comm (F _)]
              congr 1
              · refine Finset.sum_bij (fun h _ => h + 1) ?_ ?_ ?_ ?_
                · intro h hh; simp only [Finset.mem_Ioc] at hh ⊢; omega
                · intro a _ b _ h; omega
                · intro h hh; simp only [Finset.mem_Ioc] at hh
                  exact ⟨h - 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro h _; congr 1; omega
              · congr 1; omega
            have h2 : ∑ h ∈ I, F (h + k) =
                F (⌊Q⌋₊ + 1 + k) + ∑ h ∈ Finset.Ioc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, F (h + k) := by
              have hrw : Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊ =
                  insert (⌊Q⌋₊ + 1) (Finset.Ioc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊) := by
                ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
              dsimp [I]; rw [hrw, Finset.sum_insert (by rw [Finset.mem_Ioc]; omega)]
            rw [h1, h2]
            have : (∑ h ∈ Finset.Ioc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, F (h + k)) + F (⌊2 * Q⌋₊ + 1 + k) -
                (F (⌊Q⌋₊ + 1 + k) + ∑ h ∈ Finset.Ioc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊, F (h + k)) =
                F (⌊2 * Q⌋₊ + 1 + k) - F (⌊Q⌋₊ + 1 + k) := by ring
            rw [this]
            linarith [norm_sub_le (F (⌊2 * Q⌋₊ + 1 + k)) (F (⌊Q⌋₊ + 1 + k)),
              hFs (⌊2 * Q⌋₊ + 1 + k), hFs (⌊Q⌋₊ + 1 + k)]
          · have : I = ∅ := by
              dsimp [I]; ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
            rw [this]; simp; positivity
        calc ‖(∑ h ∈ I, F (h + (k + 1))) - (∑ h ∈ I, F h)‖
            = ‖((∑ h ∈ I, F (h + (k + 1))) - (∑ h ∈ I, F (h + k))) +
                ((∑ h ∈ I, F (h + k)) - (∑ h ∈ I, F h))‖ := by congr 1; ring
          _ ≤ 16 * Q ^ 3 + 16 * (k : ℝ) * Q ^ 3 := le_trans (norm_add_le _ _) (add_le_add hstep ih)
          _ = 16 * ((k + 1 : ℕ) : ℝ) * Q ^ 3 := by push_cast; ring
    have hedge : ‖(∑ h ∈ I, F h) - avg‖ ≤ 4096 * Q ^ ((4 : ℝ) - 1 / 128) := by
      have hHM : (0 : ℝ) < (H : ℝ) ^ M := by positivity
      have hcard_t : (Fintype.card (Fin M → Fin H) : ℝ) = (H : ℝ) ^ M := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      have hrew : (∑ h ∈ I, F h) - avg = (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
          ∑ t : Fin M → Fin H, ((∑ h ∈ I, F h) - (∑ h ∈ I, F (h + ∑ i, (t i).val))) := by
        dsimp [avg]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub]
        have : (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) * ((Fintype.card (Fin M → Fin H) : ℂ) * ∑ h ∈ I, F h) =
            ∑ h ∈ I, F h := by
          have hHc : (H : ℂ) ^ M ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr (by omega))
          have hc : (Fintype.card (Fin M → Fin H) : ℂ) = (H : ℂ) ^ M := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
          have h1c : (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) = 1 / (H : ℂ) ^ M := by push_cast; rfl
          rw [hc, h1c, ← mul_assoc, one_div_mul_cancel hHc, one_mul]
        have h1c : (1 : ℂ) / (H : ℂ) ^ M = (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) := by push_cast; rfl
        simp_rw [h1c, this]
      have hnr : ‖(1 : ℂ) / ((H : ℂ) ^ M)‖ = 1 / (H : ℝ) ^ M := by
        rw [one_div, norm_inv, norm_pow, Complex.norm_natCast, one_div]
      rw [hrew, norm_mul]; push_cast; rw [hnr]
      have hst : ∀ t : Fin M → Fin H, ((∑ i, (t i).val : ℕ) : ℝ) ≤ (M : ℝ) * (H : ℝ) := fun t => by
        have : ∑ i : Fin M, (t i).val ≤ M * H := by
          calc ∑ i : Fin M, (t i).val ≤ ∑ _i : Fin M, H := Finset.sum_le_sum (fun i _ => (t i).isLt.le)
            _ = M * H := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact_mod_cast this
      calc (1 / (H : ℝ) ^ M) * ‖∑ t : Fin M → Fin H, _‖
          ≤ (1 / (H : ℝ) ^ M) * ∑ _t : Fin M → Fin H, (16 * ((M : ℝ) * (H : ℝ)) * Q ^ 3) := by
            refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum (fun t _ => ?_))) (by positivity)
            rw [norm_sub_rev]
            exact le_trans (hshift_diff _)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hst t) (by norm_num)) (by positivity))
        _ = 16 * (M : ℝ) * (H : ℝ) * Q ^ 3 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_t]
            field_simp [hHM.ne']
        _ ≤ 4096 * (Q ^ ((1 : ℝ) - 2 / 128) * Q ^ 3) := by
            rw [hMdef]
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH_hi (by norm_num : (0 : ℝ) ≤ 4096))
              (show (0 : ℝ) ≤ Q ^ 3 by positivity)
            linarith
        _ = 4096 * Q ^ ((4 : ℝ) - 2 / 128) := by
            congr 1; rw [← Real.rpow_natCast Q 3, ← Real.rpow_add hQ0]; norm_num
        _ ≤ 4096 * Q ^ ((4 : ℝ) - 1 / 128) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)) (by norm_num)
    -- Step B: Split avg into 3 regimes of |c| using CRT + reciprocity!
    let cLo : ℝ := Q ^ ((1 : ℝ) - 1 / 128)
    let cHi : ℝ := Q ^ ((1 : ℝ) + 3 / 128)
    let gTerm : ℕ → ℕ → ℕ → ℤ → ℂ := fun h' q₁ q₂ c =>
      let m := c.natAbs
      let σ : ℤ := if 0 < c then 1 else -1
      eChar (smoothPhase c h' 1 q₁ q₂) *
      eChar (((-σ) * ((q₁ * invZ q₂ m + q₂ * invZ q₁ m : ℕ) : ℤ) : ℤ) / (m : ℝ))
    have hq_ge2 : ∀ q ∈ I, 2 ≤ q := fun q hq => by
      have : Q < (q : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Q)
        (by exact_mod_cast (Finset.mem_Ioc.mp hq).1)
      have h2 : (2 : ℝ) < (q : ℝ) := by linarith [bigQ_ge_four]
      exact_mod_cast h2.le

    let r1 : ℂ := (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) * ∑ t : Fin M → Fin H, ∑ h ∈ I,
      ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
        ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ |(c : ℝ)| < cLo),
          gTerm (h + ∑ i, (t i).val) q₁ q₂ c
    let r2 : ℂ := (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) * ∑ t : Fin M → Fin H, ∑ h ∈ I,
      ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
        ∑ c ∈ (kSet (q₁ * q₂)).filter
            (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cLo ≤ |(c : ℝ)| ∧ |(c : ℝ)| ≤ cHi),
          gTerm (h + ∑ i, (t i).val) q₁ q₂ c
    let r3 : ℂ := (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) * ∑ t : Fin M → Fin H, ∑ h ∈ I,
      ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
        ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
          gTerm (h + ∑ i, (t i).val) q₁ q₂ c
    have havg_split : avg = r1 + r2 + r3 := by
      dsimp [avg, r1, r2, r3, F]
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun h _ =>
        Finset.sum_congr rfl (fun q₁ hq₁ => Finset.sum_congr rfl (fun q₂ hq₂ => ?_))))
      rcases Finset.mem_filter.mp hq₂ with ⟨hq₂I, hcop⟩
      rw [crt_kloosterman_product (hq_ge2 q₁ hq₁) (hq_ge2 q₂ hq₂I) hcop]
      let S0 := (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂))
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : Nat.Coprime c.natAbs (q₁ * q₂)
      · by_cases h1 : |(c : ℝ)| < cLo
        · have h2 : ¬(cLo ≤ |(c : ℝ)|) := not_le.mpr h1
          have h3 : ¬(cHi < |(c : ℝ)|) := not_lt.mpr (le_trans h1.le
            (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)))
          simp [hc, h1, h2, h3, gTerm]
        · have h1' : cLo ≤ |(c : ℝ)| := not_lt.mp h1
          by_cases h3 : |(c : ℝ)| ≤ cHi
          · have h3' : ¬(cHi < |(c : ℝ)|) := not_lt.mpr h3
            simp [hc, h1, h1', h3, h3', gTerm]
          · have h3' : cHi < |(c : ℝ)| := not_le.mp h3
            simp [hc, h1, h3, h3', gTerm]
      · simp [hc]
    have hIcard : (I.card : ℝ) ≤ 2 * Q := by
      dsimp [I]; rw [Nat.card_Ioc]
      exact le_trans (by exact_mod_cast Nat.sub_le ⌊2 * Q⌋₊ ⌊Q⌋₊) (Nat.floor_le (by positivity))
    have hg_norm : ∀ h' q₁ q₂ c, ‖gTerm h' q₁ q₂ c‖ = 1 := fun _ _ _ _ => by
      dsimp [gTerm]; rw [norm_mul, norm_eChar, norm_eChar, one_mul]
    have hHM : (0 : ℝ) < (H : ℝ) ^ M := by positivity
    have hcard_t : (Fintype.card (Fin M → Fin H) : ℝ) = (H : ℝ) ^ M := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    -- Bound ‖r1‖ ≤ 32 * Q ^ (4 - 1/128)
    have hr1 : ‖r1‖ ≤ 32 * Q ^ ((4 : ℝ) - 1 / 128) := by
      have hc1_card : ∀ N : ℕ,
          (((kSet N).filter (fun c : ℤ => Nat.Coprime c.natAbs N ∧ |(c : ℝ)| < cLo)).card : ℝ) ≤ 4 * cLo := by
        intro N
        let L0 : ℕ := ⌊cLo⌋₊
        have hsub : (kSet N).filter (fun c : ℤ => Nat.Coprime c.natAbs N ∧ |(c : ℝ)| < cLo) ⊆
            Finset.Icc (-(L0 : ℤ)) (L0 : ℤ) := by
          intro c hc
          have habs := (Finset.mem_filter.mp hc).2.2
          have hna : (c.natAbs : ℝ) < cLo := by
            have : (c.natAbs : ℝ) = |(c : ℝ)| := by simpa using natCast_natAbs_real c
            rwa [this]
          have hle : c.natAbs ≤ L0 := by
            by_contra hgt
            have : L0 + 1 ≤ c.natAbs := by omega
            have : (L0 : ℝ) + 1 ≤ (c.natAbs : ℝ) := by exact_mod_cast this
            linarith [Nat.lt_floor_add_one cLo]
          rw [Finset.mem_Icc]; omega
        calc _ ≤ ((Finset.Icc (-(L0 : ℤ)) (L0 : ℤ)).card : ℝ) :=
              by exact_mod_cast Finset.card_le_card hsub
          _ = 2 * (L0 : ℝ) + 1 := by
              rw [Int.card_Icc]; have : ((L0 : ℤ) + 1 - -(L0 : ℤ)).toNat = 2 * L0 + 1 := by omega
              rw [this]; push_cast; ring
          _ ≤ 4 * cLo := by
              have h1 : (L0 : ℝ) ≤ cLo := Nat.floor_le (by positivity)
              have h2 : (1 : ℝ) ≤ cLo := Real.one_le_rpow hQ1 (by norm_num)
              linarith
      have hnr : ‖(1 : ℂ) / ((H : ℂ) ^ M)‖ = 1 / (H : ℝ) ^ M := by
        rw [one_div, norm_inv, norm_pow, Complex.norm_natCast, one_div]
      dsimp [r1]; rw [norm_mul]; push_cast; rw [hnr]
      calc (1 / (H : ℝ) ^ M) * _
          ≤ (1 / (H : ℝ) ^ M) * ∑ _t : Fin M → Fin H, ∑ _h ∈ I, ∑ _q₁ ∈ I, ∑ _q₂ ∈ I, (4 * cLo) := by
            refine mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum (fun t _ => le_trans (norm_sum_le _ _)
                (Finset.sum_le_sum (fun h _ => le_trans (norm_sum_le _ _)
                  (Finset.sum_le_sum (fun q₁ _ => ?_))))))) (by positivity)
            refine le_trans (norm_sum_le _ _) (le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => norm_nonneg _)) (Finset.sum_le_sum (fun q₂ _ => ?_)))
            refine le_trans (norm_sum_le _ _) ?_
            rw [Finset.sum_congr rfl (fun c _ => hg_norm _ _ _ c), Finset.sum_const, nsmul_eq_mul, mul_one]; exact hc1_card (q₁ * q₂)
        _ = (I.card : ℝ) ^ 3 * (4 * cLo) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_t]; field_simp [hHM.ne']
        _ ≤ (2 * Q) ^ 3 * (4 * cLo) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hIcard 3) (by positivity)
        _ = 32 * Q ^ ((4 : ℝ) - 1 / 128) := by
            dsimp [cLo]
            have : (2 * Q) ^ 3 * (4 * Q ^ ((1 : ℝ) - 1 / 128)) =
                32 * (Q ^ (3 : ℝ) * Q ^ ((1 : ℝ) - 1 / 128)) := by
              have hq3 : Q ^ (3 : ℝ) = Q ^ (3 : ℕ) := Real.rpow_natCast Q 3
              rw [hq3]; ring
            rw [this, ← Real.rpow_add hQ0]; norm_num
    -- Bound ‖r2‖ ≤ 8 * medConst * Q ^ (4 - 1/128)
    have hr2 : ‖r2‖ ≤ 8 * medConst * Q ^ ((4 : ℝ) - 1 / 128) := by
      let Lhi : ℕ := ⌊cHi⌋₊
      let Cmed := (Finset.Icc (-(Lhi : ℤ)) (Lhi : ℤ)).filter
        (fun c : ℤ => cLo ≤ |(c : ℝ)| ∧ |(c : ℝ)| ≤ cHi)
      have hmed_in_kSet : ∀ q₁ ∈ I, ∀ q₂ ∈ I, ∀ c : ℤ,
          c ∈ (kSet (q₁ * q₂)).filter
            (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cLo ≤ |(c : ℝ)| ∧ |(c : ℝ)| ≤ cHi) ↔
          c ∈ Cmed ∧ Nat.Coprime c.natAbs (q₁ * q₂) := by
        intro q₁ hq₁ q₂ hq₂ c
        have hq1_gt : Q < (q₁ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Q)
          (by exact_mod_cast (Finset.mem_Ioc.mp hq₁).1)
        have hq2_gt : Q < (q₂ : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Q)
          (by exact_mod_cast (Finset.mem_Ioc.mp hq₂).1)
        have hN_gt : Q ^ 2 < ((q₁ * q₂ : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hcHi_lt : 2 * cHi + 4 < Q ^ 2 := by
          have h1 : cHi * 4 ≤ Q ^ 2 := by
            dsimp [cHi]
            calc Q ^ ((1 : ℝ) + 3 / 128) * 4
                ≤ Q ^ ((1 : ℝ) + 3 / 128) * Q ^ ((1 : ℝ) / 128) :=
                  mul_le_mul_of_nonneg_left (le_trans (by norm_num) hQd) (by positivity)
              _ = Q ^ ((132 : ℝ) / 128) := by rw [← Real.rpow_add hQ0]; norm_num
              _ ≤ Q ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
              _ = Q ^ 2 := by norm_cast
          have h2 : (4 : ℝ) ≤ cHi := le_trans (by norm_num)
            (le_trans hQd (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)))
          linarith
        simp only [Finset.mem_filter, Cmed]
        constructor
        · rintro ⟨_, hcop, hlo, hhi⟩
          have hle : c.natAbs ≤ Lhi := Nat.le_floor (by
            have : (c.natAbs : ℝ) = |(c : ℝ)| := by simpa using natCast_natAbs_real c
            rwa [this])
          exact ⟨⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hlo, hhi⟩, hcop⟩
        · rintro ⟨⟨_, hlo, hhi⟩, hcop⟩
          refine ⟨?_, hcop, hlo, hhi⟩
          have h2c : 2 * |(c : ℝ)| + 4 < ((q₁ * q₂ : ℕ) : ℝ) := by linarith
          have h2cz : 2 * (c.natAbs : ℤ) + 4 ≤ ((q₁ * q₂ : ℕ) : ℤ) := by
            have : 2 * (c.natAbs : ℝ) + 4 < ((q₁ * q₂ : ℕ) : ℝ) := by
              have hc' : (c.natAbs : ℝ) = |(c : ℝ)| := by simpa using natCast_natAbs_real c
              rwa [hc']
            have hz : 2 * (c.natAbs : ℤ) + 4 < ((q₁ * q₂ : ℕ) : ℤ) := by exact_mod_cast this
            omega
          rw [mem_kSet_iff]
          have hqN : ((q₁ * q₂ : ℕ) : ℤ) ≤ 2 * ((q₁ * q₂ / 2 : ℕ) : ℤ) + 1 := by
            exact_mod_cast (show q₁ * q₂ ≤ 2 * (q₁ * q₂ / 2) + 1 by omega)
          have hpN : ((q₁ * q₂ : ℕ) : ℤ) ≤ 2 * (((q₁ * q₂ + 1) / 2 : ℕ) : ℤ) := by
            exact_mod_cast (show q₁ * q₂ ≤ 2 * ((q₁ * q₂ + 1) / 2) by omega)
          have hca : -(c.natAbs : ℤ) ≤ c ∧ c ≤ (c.natAbs : ℤ) := by
            rcases le_or_gt 0 c with h | h
            · have := Int.natAbs_of_nonneg h; omega
            · have := Int.ofNat_natAbs_of_nonpos h.le; omega
          have hca1 := hca.1; have hca2 := hca.2
          constructor <;> linarith
      have hCmed_card : (Cmed.card : ℝ) ≤ 4 * cHi := by
        calc (Cmed.card : ℝ) ≤ ((Finset.Icc (-(Lhi : ℤ)) (Lhi : ℤ)).card : ℝ) :=
              by exact_mod_cast Finset.card_filter_le _ _
          _ = 2 * (Lhi : ℝ) + 1 := by
              rw [Int.card_Icc]; have : ((Lhi : ℤ) + 1 - -(Lhi : ℤ)).toNat = 2 * Lhi + 1 := by omega
              rw [this]; push_cast; ring
          _ ≤ 4 * cHi := by
              have h1 : (Lhi : ℝ) ≤ cHi := Nat.floor_le (by positivity)
              have h2 : (1 : ℝ) ≤ cHi := Real.one_le_rpow hQ1 (by norm_num)
              linarith
      have hth_bound : ∀ (t : Fin M → Fin H), ∀ h ∈ I,
          ‖∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
            ∑ c ∈ (kSet (q₁ * q₂)).filter
              (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cLo ≤ |(c : ℝ)| ∧ |(c : ℝ)| ≤ cHi),
              gTerm (h + ∑ i, (t i).val) q₁ q₂ c‖ ≤
          (4 * cHi) * (medConst * Q ^ ((2 : ℝ) - 5 / 128)) := by
        intro t h hh
        have hswap : (∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
            ∑ c ∈ (kSet (q₁ * q₂)).filter
              (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cLo ≤ |(c : ℝ)| ∧ |(c : ℝ)| ≤ cHi),
              gTerm (h + ∑ i, (t i).val) q₁ q₂ c) =
            ∑ c ∈ Cmed, ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
              if Nat.Coprime c.natAbs (q₁ * q₂) then gTerm (h + ∑ i, (t i).val) q₁ q₂ c else 0 := by
          have hrw : ∀ q₁ ∈ I, ∀ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
              (∑ c ∈ (kSet (q₁ * q₂)).filter
                (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cLo ≤ |(c : ℝ)| ∧ |(c : ℝ)| ≤ cHi),
                gTerm (h + ∑ i, (t i).val) q₁ q₂ c) =
              ∑ c ∈ Cmed, if Nat.Coprime c.natAbs (q₁ * q₂) then
                gTerm (h + ∑ i, (t i).val) q₁ q₂ c else 0 := by
            intro q₁ hq₁ q₂ hq₂
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext c
            rw [hmed_in_kSet q₁ hq₁ q₂ (Finset.mem_filter.mp hq₂).1 c]
            exact (@Finset.mem_filter ℤ (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂)) _ Cmed c).symm
          rw [Finset.sum_congr rfl (fun q₁ hq₁ => Finset.sum_congr rfl (fun q₂ hq₂ => hrw q₁ hq₁ q₂ hq₂))]
          conv_lhs => arg 2; ext q₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [hswap]
        have hh' : ((h + ∑ i, (t i).val : ℕ) : ℝ) ≤ 3 * Q := by
          have hh2 : (h : ℝ) ≤ 2 * Q :=
            le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hh).2) (Nat.floor_le (by positivity))
          have ht2 : ((∑ i, (t i).val : ℕ) : ℝ) ≤ (M : ℝ) * (H : ℝ) := by
            have : ∑ i : Fin M, (t i).val ≤ M * H := by
              calc ∑ i : Fin M, (t i).val ≤ ∑ _i : Fin M, H := Finset.sum_le_sum (fun i _ => (t i).isLt.le)
                _ = M * H := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            exact_mod_cast this
          rw [Nat.cast_add]; linarith
        calc _ ≤ ∑ _c ∈ Cmed, (medConst * Q ^ ((2 : ℝ) - 5 / 128)) :=
              le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun c hc => by
                rcases (Finset.mem_filter.mp hc).2 with ⟨hlo, hhi⟩
                exact regime2_single_bound hQbig hlo hhi hh'))
          _ = (Cmed.card : ℝ) * (medConst * Q ^ ((2 : ℝ) - 5 / 128)) := by simp
          _ ≤ (4 * cHi) * (medConst * Q ^ ((2 : ℝ) - 5 / 128)) :=
              mul_le_mul_of_nonneg_right hCmed_card
                (mul_nonneg medConst_pos.le (by positivity))
      have hnr : ‖(1 : ℂ) / ((H : ℂ) ^ M)‖ = 1 / (H : ℝ) ^ M := by
        rw [one_div, norm_inv, norm_pow, Complex.norm_natCast, one_div]
      dsimp [r2]; rw [norm_mul]; push_cast; rw [hnr]
      calc (1 / (H : ℝ) ^ M) * _
          ≤ (1 / (H : ℝ) ^ M) * ∑ _t : Fin M → Fin H, ∑ _h ∈ I,
              ((4 * cHi) * (medConst * Q ^ ((2 : ℝ) - 5 / 128))) :=
            mul_le_mul_of_nonneg_left (le_trans (norm_sum_le _ _)
              (Finset.sum_le_sum (fun t _ => le_trans (norm_sum_le _ _)
                (Finset.sum_le_sum (fun h hh => hth_bound t h hh))))) (by positivity)
        _ = (I.card : ℝ) * (4 * cHi) * (medConst * Q ^ ((2 : ℝ) - 5 / 128)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_t]; field_simp [hHM.ne']
        _ ≤ (2 * Q) * (4 * cHi) * (medConst * Q ^ ((2 : ℝ) - 5 / 128)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hIcard (by positivity))
              (mul_nonneg medConst_pos.le (by positivity))
        _ = 8 * medConst * Q ^ ((4 : ℝ) - 2 / 128) := by
            dsimp [cHi]
            have : (2 * Q) * (4 * Q ^ ((1 : ℝ) + 3 / 128)) *
                (medConst * Q ^ ((2 : ℝ) - 5 / 128)) =
                8 * medConst * (Q ^ (1 : ℝ) * Q ^ ((1 : ℝ) + 3 / 128) * Q ^ ((2 : ℝ) - 5 / 128)) := by
              rw [Real.rpow_one]; ring
            rw [this, ← Real.rpow_add hQ0, ← Real.rpow_add hQ0]; norm_num
        _ ≤ 8 * medConst * Q ^ ((4 : ℝ) - 1 / 128) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num))
              (mul_nonneg (by norm_num) medConst_pos.le)
    -- Bound ‖r3‖ ≤ 64 * 16^256 * Q^3 ≤ 64 * 16^256 * Q ^ (4 - 1/128)
    have hr3 : ‖r3‖ ≤ 64 * r3c * Q ^ ((4 : ℝ) - 1 / 128) := by
      -- Swap (t, h) inside and factor M-fold moving average
      have hr3_eq : r3 = ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
          ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
            gTerm 0 q₁ q₂ c *
            (∑ h ∈ I, eChar ((h : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) *
            ((((1 : ℝ) / (H : ℝ)) : ℂ) *
              ∑ r ∈ Finset.range H, eChar ((r : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) ^ M := by
        have hg_split : ∀ h' q₁ q₂ c,
            gTerm h' q₁ q₂ c = gTerm 0 q₁ q₂ c * eChar ((h' : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂))) := by
          intro h' q₁ q₂ c
          dsimp [gTerm]
          have : eChar (smoothPhase c h' 1 q₁ q₂) =
              eChar (smoothPhase c 0 1 q₁ q₂) * eChar ((h' : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂))) := by
            rw [← eChar_add]; congr 1; unfold smoothPhase; simp; ring
          rw [this]; ring
        have hpow_avg : ∀ α : ℝ,
            (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
              (∑ t : Fin M → Fin H, eChar (((∑ i, (t i).val : ℕ) : ℝ) * α)) =
            ((((1 : ℝ) / (H : ℝ)) : ℂ) * ∑ r ∈ Finset.range H, eChar ((r : ℝ) * α)) ^ M := by
          intro α
          rw [mul_pow]
          congr 1
          · push_cast; exact (one_div_pow (H : ℂ) M).symm
          · have hprod : ∀ t : Fin M → Fin H,
                eChar (((∑ i, (t i).val : ℕ) : ℝ) * α) = ∏ i : Fin M, eChar (((t i).val : ℝ) * α) := by
              intro t
              have : ∀ (s : Finset (Fin M)),
                  eChar (((∑ i ∈ s, (t i).val : ℕ) : ℝ) * α) = ∏ i ∈ s, eChar (((t i).val : ℝ) * α) := by
                intro s; refine Finset.induction_on s (by simp [eChar_zero]) (fun i s hi ih => ?_)
                rw [Finset.sum_insert hi, Finset.prod_insert hi, Nat.cast_add, add_mul, eChar_add, ih]
              exact this Finset.univ
            simp_rw [hprod]
            rw [(Fintype.prod_sum (fun (_ : Fin M) (r : Fin H) => eChar ((r.val : ℝ) * α))).symm,
              Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1; exact Fin.sum_univ_eq_sum_range (fun r : ℕ => eChar ((r : ℝ) * α)) H
        dsimp [r3]
        have hgs : ∀ (t : Fin M → Fin H) (h q₁ q₂ : ℕ) (c : ℤ),
            gTerm (h + ∑ i, (t i).val) q₁ q₂ c =
            gTerm 0 q₁ q₂ c * eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂))) :=
          fun t h q₁ q₂ c => hg_split _ q₁ q₂ c
        conv_lhs => arg 2; arg 2; ext t; arg 2; ext h; arg 2; ext q₁; arg 2; ext q₂; arg 2; ext c; rw [hgs]
        trans ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
          ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
            (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
              ∑ t : Fin M → Fin H, ∑ h ∈ I,
                gTerm 0 q₁ q₂ c *
                eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))
        · have hsw1 : ∀ t : Fin M → Fin H,
              (∑ h ∈ I, ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
                ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
                  (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
                    (gTerm 0 q₁ q₂ c * eChar ((h + ∑ i, (t i).val : ℕ) * ((c : ℝ) / ((q₁ : ℝ) * q₂))))) =
              ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
                ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
                  ∑ h ∈ I, (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
                    (gTerm 0 q₁ q₂ c * eChar ((h + ∑ i, (t i).val : ℕ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) := by
            intro t; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun q₁ _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun q₂ _ => Finset.sum_comm)
          have h1 : (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
              (∑ t : Fin M → Fin H, ∑ h ∈ I, ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
                ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
                  gTerm 0 q₁ q₂ c * eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) =
              ∑ t : Fin M → Fin H, ∑ q₁ ∈ I, ∑ q₂ ∈ I.filter (fun q₂ => Nat.Coprime q₁ q₂),
                ∑ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
                  ∑ h ∈ I, (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
                    (gTerm 0 q₁ q₂ c * eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun t _ => ?_)
            rw [Finset.mul_sum]
            conv_lhs => arg 2; ext h; rw [Finset.mul_sum]; arg 2; ext q₁; rw [Finset.mul_sum]; arg 2; ext q₂; rw [Finset.mul_sum]
            exact hsw1 t
          refine Eq.trans h1 ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun q₁ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun q₂ _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => (Finset.mul_sum _ _ _).symm))
        · refine Finset.sum_congr rfl (fun q₁ _ => Finset.sum_congr rfl (fun q₂ _ =>
            Finset.sum_congr rfl (fun c _ => ?_)))
          set α0 : ℝ := (c : ℝ) / ((q₁ : ℝ) * q₂)
          have hfact : ∀ (t : Fin M → Fin H),
              (∑ h ∈ I, gTerm 0 q₁ q₂ c * eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * α0)) =
              (gTerm 0 q₁ q₂ c * ∑ h ∈ I, eChar ((h : ℝ) * α0)) *
                eChar (((∑ i, (t i).val : ℕ) : ℝ) * α0) := fun t => by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun h _ => ?_)
            change gTerm 0 q₁ q₂ c * eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * α0) = _
            rw [Nat.cast_add, add_mul, eChar_add, ← mul_assoc]
          have hpa := hpow_avg α0
          calc (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
                ∑ t : Fin M → Fin H, ∑ h ∈ I,
                  gTerm 0 q₁ q₂ c * eChar (((h + ∑ i, (t i).val : ℕ) : ℝ) * α0)
              = (((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
                  ((gTerm 0 q₁ q₂ c * ∑ h ∈ I, eChar ((h : ℝ) * α0)) *
                    ∑ t : Fin M → Fin H, eChar (((∑ i, (t i).val : ℕ) : ℝ) * α0)) := by
                rw [Finset.sum_congr rfl (fun t _ => hfact t), ← Finset.mul_sum]
            _ = (gTerm 0 q₁ q₂ c * ∑ h ∈ I, eChar ((h : ℝ) * α0)) *
                  ((((1 : ℝ) / ((H : ℝ) ^ M)) : ℂ) *
                    ∑ t : Fin M → Fin H, eChar (((∑ i, (t i).val : ℕ) : ℝ) * α0)) := by ring
            _ = (gTerm 0 q₁ q₂ c * ∑ h ∈ I, eChar ((h : ℝ) * α0)) *
                  ((((1 : ℝ) / (H : ℝ)) : ℂ) *
                    ∑ r ∈ Finset.range H, eChar ((r : ℝ) * α0)) ^ M := by exact congrArg _ hpa
      rw [hr3_eq]
      have hterm3 : ∀ q₁ ∈ I, ∀ q₂ ∈ I,
          ∀ c ∈ (kSet (q₁ * q₂)).filter (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
          ‖gTerm 0 q₁ q₂ c *
            (∑ h ∈ I, eChar ((h : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) *
            ((((1 : ℝ) / (H : ℝ)) : ℂ) *
              ∑ r ∈ Finset.range H, eChar ((r : ℝ) * ((c : ℝ) / ((q₁ : ℝ) * q₂)))) ^ M‖ ≤
          2 * r3c * Q ^ (-(1 : ℝ)) := by
        intro q₁ hq₁ q₂ hq₂ c hc
        rcases Finset.mem_filter.mp hc with ⟨hck, _, hgt⟩
        set α : ℝ := (c : ℝ) / ((q₁ : ℝ) * q₂)
        have hq1_le : (q₁ : ℝ) ≤ 2 * Q :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq₁).2) (Nat.floor_le (by positivity))
        have hq2_le : (q₂ : ℝ) ≤ 2 * Q :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq₂).2) (Nat.floor_le (by positivity))
        have hq1_pos : (0 : ℝ) < q₁ := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hq_ge2 q₁ hq₁)
        have hq2_pos : (0 : ℝ) < q₂ := by exact_mod_cast lt_of_lt_of_le (by norm_num) (hq_ge2 q₂ hq₂)
        have hN_le : (q₁ : ℝ) * q₂ ≤ 4 * Q ^ 2 := by nlinarith
        have hqq_pos : (0 : ℝ) < (q₁ : ℝ) * q₂ := mul_pos hq1_pos hq2_pos
        have hcHi_pos : (0 : ℝ) < cHi := Real.rpow_pos_of_pos hQ0 _
        have hα_lo : cHi / (4 * Q ^ 2) ≤ |α| := by
          dsimp [α]; rw [abs_div, abs_of_pos hqq_pos]
          exact div_le_div₀ (abs_nonneg (c : ℝ)) hgt.le hqq_pos hN_le
        have hα0 : α ≠ 0 := abs_pos.mp (lt_of_lt_of_le (div_pos hcHi_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hQ0))) hα_lo)
        have hα_half : |α| ≤ 1 / 2 := by
          dsimp [α]; rw [abs_div, abs_of_pos hqq_pos, div_le_div_iff₀ hqq_pos (by norm_num)]
          have := abs_le_half_of_mem_kSet hck; rw [Nat.cast_mul] at this; linarith
        have hHα : Q ^ ((1 : ℝ) / 128) / 16 ≤ 2 * (H : ℝ) * |α| := by
          calc Q ^ ((1 : ℝ) / 128) / 16
              ≤ Q ^ ((1 : ℝ) / 128) / 4 := by
                have hp : 0 ≤ Q ^ ((1 : ℝ) / 128) := Real.rpow_nonneg hQ0.le _
                linarith
            _ = 2 * (Q ^ ((1 : ℝ) - 2 / 128) / 2) * (cHi / (4 * Q ^ 2)) := by
                have hmulQ : Q ^ ((1 : ℝ) - 2 / 128) * cHi = Q ^ ((1 : ℝ) / 128) * Q ^ 2 := by
                  dsimp [cHi]; rw [← Real.rpow_add hQ0, ← Real.rpow_natCast Q 2, ← Real.rpow_add hQ0]; norm_num
                calc Q ^ ((1 : ℝ) / 128) / 4
                    = (Q ^ ((1 : ℝ) / 128) * Q ^ 2) / (4 * Q ^ 2) := by
                      have hq2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ0.ne'; field_simp [hq2]
                  _ = (Q ^ ((1 : ℝ) - 2 / 128) * cHi) / (4 * Q ^ 2) := by rw [hmulQ]
                  _ = 2 * (Q ^ ((1 : ℝ) - 2 / 128) / 2) * (cHi / (4 * Q ^ 2)) := by ring
            _ ≤ 2 * (H : ℝ) * |α| :=
                mul_le_mul (mul_le_mul_of_nonneg_left hH_lo (by norm_num)) hα_lo
                  (by positivity) (by positivity)
        have havg1 : ‖(((1 : ℝ) / (H : ℝ)) : ℂ) * ∑ r ∈ Finset.range H, eChar ((r : ℝ) * α)‖ ≤
            16 * Q ^ (-(1 / 128 : ℝ)) := by
          have hnr1 : ‖(1 : ℂ) / (H : ℂ)‖ = 1 / (H : ℝ) := by
            rw [one_div, norm_inv, Complex.norm_natCast, one_div]
          rw [norm_mul]; push_cast; rw [hnr1]
          calc (1 / (H : ℝ)) * ‖∑ r ∈ Finset.range H, eChar ((r : ℝ) * α)‖
              ≤ (1 / (H : ℝ)) * (1 / (2 * |α|)) :=
                mul_le_mul_of_nonneg_left (norm_sum_range_eChar_le_inv H hα0 hα_half) (by positivity)
            _ = 1 / (2 * (H : ℝ) * |α|) := by rw [one_div_mul_one_div]; ring
            _ ≤ 1 / (Q ^ ((1 : ℝ) / 128) / 16) :=
                one_div_le_one_div_of_le (by positivity) hHα
            _ = 16 * Q ^ (-(1 / 128 : ℝ)) := by
                rw [Real.rpow_neg hQ0.le]; field_simp [(Real.rpow_pos_of_pos hQ0 _).ne']
        rw [norm_mul, norm_mul, hg_norm, one_mul, norm_pow]
        have hI_le : ‖∑ h ∈ I, eChar ((h : ℝ) * α)‖ ≤ 2 * Q := by
          refine le_trans (norm_sum_Ioc_eChar_le ⌊Q⌋₊ ⌊2 * Q⌋₊ α) ?_
          rwa [show (⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) = I.card from (Nat.card_Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).symm]
        calc _ ≤ (2 * Q) * (16 * Q ^ (-(1 / 128 : ℝ))) ^ M :=
              mul_le_mul hI_le (pow_le_pow_left₀ (norm_nonneg _) havg1 M)
                (pow_nonneg (norm_nonneg _) M) (by linarith)
          _ = 2 * r3c * Q ^ (-(1 : ℝ)) := by
              have hqm : (Q ^ (-(1 / 128 : ℝ))) ^ M = Q ^ (-(2 : ℝ)) := by
                rw [hMdef, ← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]; norm_num
              have hq12 : Q * Q ^ (-(2 : ℝ)) = Q ^ (-(1 : ℝ)) := by
                conv_lhs => arg 1; rw [← Real.rpow_one Q]
                rw [← Real.rpow_add hQ0]; norm_num
              have h16m : (16 : ℝ) ^ M = r3c := by rw [hMdef]; exact r3c_eq
              rw [mul_pow, hqm, h16m]
              calc 2 * Q * (r3c * Q ^ (-(2 : ℝ))) = 2 * r3c * (Q * Q ^ (-(2 : ℝ))) := by ring
                _ = 2 * r3c * Q ^ (-(1 : ℝ)) := by rw [hq12]
      have hkSet_card : ∀ q₁ ∈ I, ∀ q₂ ∈ I, ((kSet (q₁ * q₂)).card : ℝ) ≤ 4 * Q ^ 2 := by
        intro q₁ hq₁ q₂ hq₂
        have h1 : (q₁ : ℝ) ≤ 2 * Q :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq₁).2) (Nat.floor_le (by positivity))
        have h2 : (q₂ : ℝ) ≤ 2 * Q :=
          le_trans (by exact_mod_cast (Finset.mem_Ioc.mp hq₂).2) (Nat.floor_le (by positivity))
        have hc : (kSet (q₁ * q₂)).card = q₁ * q₂ := by
          exact card_kSet (q₁ * q₂)
        rw [hc, Nat.cast_mul]; nlinarith
      calc _ ≤ ∑ q₁ ∈ I, ∑ q₂ ∈ I, ((4 * Q ^ 2) * (2 * r3c * Q ^ (-(1 : ℝ)))) := by
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun q₁ hq₁ => ?_))
            refine le_trans (norm_sum_le _ _) (le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => norm_nonneg _)) (Finset.sum_le_sum (fun q₂ hq₂ => ?_)))
            refine le_trans (norm_sum_le _ _) ?_
            calc _ ≤ ∑ _c ∈ (kSet (q₁ * q₂)).filter
                    (fun c : ℤ => Nat.Coprime c.natAbs (q₁ * q₂) ∧ cHi < |(c : ℝ)|),
                    (2 * r3c * Q ^ (-(1 : ℝ))) :=
                  Finset.sum_le_sum (fun c hc => hterm3 q₁ hq₁ q₂ hq₂ c hc)
              _ ≤ (4 * Q ^ 2) * (2 * r3c * Q ^ (-(1 : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right
                    (le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hkSet_card q₁ hq₁ q₂ hq₂))
                    (mul_nonneg (mul_nonneg (by norm_num) r3c_pos.le) (Real.rpow_nonneg hQ0.le _))
        _ = (I.card : ℝ) ^ 2 * (8 * r3c * Q) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Real.rpow_neg_one]
            have hqinv : Q ^ 2 * Q⁻¹ = Q := by rw [sq, mul_assoc, mul_inv_cancel₀ hQ0.ne', mul_one]
            calc (I.card : ℝ) * ((I.card : ℝ) * (4 * Q ^ 2 * (2 * r3c * Q⁻¹)))
                = (I.card : ℝ) ^ 2 * (8 * r3c * (Q ^ 2 * Q⁻¹)) := by ring
              _ = (I.card : ℝ) ^ 2 * (8 * r3c * Q) := by rw [hqinv]
        _ ≤ (2 * Q) ^ 2 * (8 * r3c * Q) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hIcard 2)
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) r3c_pos.le) hQ0.le)
        _ = 32 * r3c * Q ^ (3 : ℝ) := by
            have hq3 : Q ^ (3 : ℝ) = Q ^ (3 : ℕ) := Real.rpow_natCast Q 3
            rw [hq3]; ring
        _ ≤ 64 * r3c * Q ^ ((4 : ℝ) - 1 / 128) := by
            have hq34 : Q ^ (3 : ℝ) ≤ Q ^ ((4 : ℝ) - 1 / 128) :=
              Real.rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
            have hstep1 : 32 * r3c * Q ^ (3 : ℝ) ≤ 32 * r3c * Q ^ ((4 : ℝ) - 1 / 128) :=
              mul_le_mul_of_nonneg_left hq34 (mul_nonneg (by norm_num) r3c_pos.le)
            have hstep2 : 32 * r3c * Q ^ ((4 : ℝ) - 1 / 128) ≤ 64 * r3c * Q ^ ((4 : ℝ) - 1 / 128) :=
              mul_le_mul_of_nonneg_right (by linarith [r3c_pos]) (Real.rpow_nonneg hQ0.le _)
            exact le_trans hstep1 hstep2
    -- Final triangle inequality
    have htot : ‖∑ h ∈ I, F h‖ ≤ ‖(∑ h ∈ I, F h) - avg‖ + ‖r1‖ + ‖r2‖ + ‖r3‖ := by
      have : ∑ h ∈ I, F h = ((∑ h ∈ I, F h) - avg) + r1 + r2 + r3 := by
        rw [havg_split]; ring
      conv_lhs => rw [this]
      calc ‖((∑ h ∈ I, F h) - avg) + r1 + r2 + r3‖
          ≤ ‖((∑ h ∈ I, F h) - avg) + r1 + r2‖ + ‖r3‖ := norm_add_le _ _
        _ ≤ ‖((∑ h ∈ I, F h) - avg) + r1‖ + ‖r2‖ + ‖r3‖ := by linarith [norm_add_le (((∑ h ∈ I, F h) - avg) + r1) r2]
        _ ≤ _ := by linarith [norm_add_le ((∑ h ∈ I, F h) - avg) r1]
    calc ‖∑ h ∈ I, F h‖
        ≤ (4096 + 32 + 8 * medConst + 64 * r3c) * Q ^ ((4 : ℝ) - 1 / 128) := by
          linarith
      _ ≤ mainConst * Q ^ ((4 : ℝ) - 1 / 128) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans ?_ (le_max_right _ _)
          linarith

end Mo460610

theorem OMA.solution : type_of% @OMA.S_mo_460610.main :=
  Mo460610.main_bound
