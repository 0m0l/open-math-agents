import OMAStatements.S_mo_388852

open OMA.S_mo_388852 Real Filter

lemma gauss_summable (c : ℝ) (hc : 0 < c) : Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have h := (summable_jacobiTheta₂_term_iff (0 : ℂ) ((c / π : ℝ) * Complex.I)).2 (by simp; positivity)
  have h2 := h.norm
  refine h2.congr (fun n => ?_)
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp
  field_simp

lemma theta_poisson (s x : ℝ) (hs : 0 < s) :
    ∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x) =
      1 / Real.sqrt (4 * π * s) * ∑' m : ℤ, Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s)) := by
  have ha : 0 < ((4 * π * s : ℝ) : ℂ).re := by simp; positivity
  have h := Complex.tsum_exp_neg_quadratic ha ((x : ℂ) * Complex.I)
  have hterm : ∀ n : ℤ, Complex.exp (-π * ((4 * π * s : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * ((x : ℂ) * Complex.I) * n)
      = ((Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) : ℝ) : ℂ) * Complex.exp (((2 * π * n * x : ℝ) : ℂ) * Complex.I) := by
    intro n
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : Summable (fun n : ℤ => Complex.exp (-π * ((4 * π * s : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * ((x : ℂ) * Complex.I) * n)) := by
    refine Summable.of_norm ?_
    refine (gauss_summable (4 * π ^ 2 * s) (by positivity)).congr (fun n => ?_)
    rw [hterm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hL : (∑' n : ℤ, Complex.exp (-π * ((4 * π * s : ℝ) : ℂ) * (n : ℂ) ^ 2 + 2 * π * ((x : ℂ) * Complex.I) * n)).re
      = ∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x) := by
    rw [Complex.re_tsum hsum]
    refine tsum_congr (fun n => ?_)
    rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hR : (1 / ((4 * π * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, Complex.exp (-π / ((4 * π * s : ℝ) : ℂ) * ((n : ℂ) + Complex.I * ((x : ℂ) * Complex.I)) ^ 2))
      = (((1 / Real.sqrt (4 * π * s) * ∑' m : ℤ, Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s)) : ℝ)) : ℂ) := by
    have h1 : (((4 * π * s : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (4 * π * s) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast
      rfl
    rw [h1]
    push_cast
    congr 1
    refine tsum_congr (fun n => ?_)
    congr 1
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have hI : Complex.I * (x * Complex.I) = -x := by
      rw [← mul_assoc, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    rw [hI]
    field_simp
    ring
  rw [← hL, h, hR, Complex.ofReal_re]


lemma tail_sum (c0 c : ℝ) (h0 : 0 < c0) (hc : c0 ≤ c) :
    Summable (fun n : ℤ => if n = 0 then (0 : ℝ) else Real.exp (-c * (n : ℝ) ^ 2)) ∧
    ∑' n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-c * (n : ℝ) ^ 2)) ≤
      Real.exp (c0 - c) * ∑' n : ℤ, Real.exp (-c0 * (n : ℝ) ^ 2) := by
  have hS := (gauss_summable c0 h0).mul_left (Real.exp (c0 - c))
  have hle : ∀ n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-c * (n : ℝ) ^ 2)) ≤
      Real.exp (c0 - c) * Real.exp (-c0 * (n : ℝ) ^ 2) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]; positivity
    · rw [if_neg hn, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ n ^ 2 := by nlinarith [Int.one_le_abs hn, sq_abs n]
        exact_mod_cast this
      nlinarith
  have hnn : ∀ n : ℤ, 0 ≤ (if n = 0 then (0 : ℝ) else Real.exp (-c * (n : ℝ) ^ 2)) := by
    intro n; split_ifs <;> positivity
  have hsum := Summable.of_nonneg_of_le hnn hle hS
  refine ⟨hsum, ?_⟩
  calc _ ≤ ∑' n : ℤ, Real.exp (c0 - c) * Real.exp (-c0 * (n : ℝ) ^ 2) :=
        hsum.tsum_le_tsum hle hS
    _ = _ := tsum_mul_left

lemma theta_sin_zero (s x : ℝ) :
    ∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.sin (2 * π * n * x) = 0 := by
  have h := (Equiv.neg ℤ).tsum_eq (fun n : ℤ => Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.sin (2 * π * n * x))
  have h2 : ∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (((-n : ℤ) : ℝ)) ^ 2) * Real.sin (2 * π * ((-n : ℤ) : ℝ) * x) =
      - ∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.sin (2 * π * n * x) := by
    rw [← tsum_neg]
    refine tsum_congr (fun n => ?_)
    push_cast
    rw [neg_sq, show 2 * π * -(n : ℝ) * x = -(2 * π * n * x) by ring, Real.sin_neg]
    ring
  simp only [Equiv.neg_apply] at h
  linarith

lemma T_sub_one_le (s x : ℝ) (hs : 1 ≤ s) :
    |∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x) - 1| ≤
      Real.exp (4 * π ^ 2) * (∑' n : ℤ, Real.exp (-(4 * π ^ 2) * (n : ℝ) ^ 2)) * Real.exp (-(4 * π ^ 2 * s)) := by
  have hc0 : (0 : ℝ) < 4 * π ^ 2 := by positivity
  have hc : 4 * π ^ 2 ≤ 4 * π ^ 2 * s := by nlinarith
  obtain ⟨hsm, hbd⟩ := tail_sum (4 * π ^ 2) (4 * π ^ 2 * s) hc0 hc
  have hsm0 : Summable (fun n : ℤ => Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x)) := by
    refine Summable.of_norm_bounded (gauss_summable (4 * π ^ 2 * s) (by positivity)) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = _ := mul_one _
  have h0 := hsm0.tsum_eq_add_tsum_ite 0
  have hz : Real.exp (-(4 * π ^ 2 * s) * (((0 : ℤ) : ℝ)) ^ 2) * Real.cos (2 * π * ((0 : ℤ) : ℝ) * x) = 1 := by simp
  rw [hz] at h0
  rw [h0, add_sub_cancel_left]
  have hs2 : Summable (fun n : ℤ => |if n = (0 : ℤ) then (0 : ℝ) else Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x)|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hsm
    by_cases hn : n = 0
    · simp [hn]
    · simp only [if_neg hn]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
        _ = _ := mul_one _
  calc _ ≤ ∑' n : ℤ, |if n = (0 : ℤ) then (0 : ℝ) else Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x)| :=
        by simpa using norm_tsum_le_tsum_norm (f := fun n : ℤ => if n = (0 : ℤ) then (0 : ℝ) else Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x)) hs2
    _ ≤ ∑' n : ℤ, (if n = 0 then (0 : ℝ) else Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2)) := by
        refine hs2.tsum_le_tsum (fun n => ?_) hsm
        by_cases hn : n = 0
        · simp [hn]
        · simp only [if_neg hn]
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc _ ≤ Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
            _ = _ := mul_one _
    _ ≤ _ := hbd
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring


noncomputable def Tf (s x : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x)

noncomputable def Af (s x : ℝ) : ℝ := ∑' m : ℤ, Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s))

noncomputable def Ap (s x : ℝ) : ℝ :=
  ∑' m : ℤ, if m = 0 then (0 : ℝ) else Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s))

lemma Tf_eq (s x : ℝ) (hs : 0 < s) : Tf s x = 1 / Real.sqrt (4 * π * s) * Af s x :=
  theta_poisson s x hs

lemma shift_summable (s x : ℝ) (hs : 0 < s) :
    Summable (fun m : ℤ => Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s))) := by
  have hS := (gauss_summable (1 / (8 * s)) (by positivity)).mul_left (Real.exp (x ^ 2 / (4 * s)))
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_) hS
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h2 : x ^ 2 / (4 * s) + -(1 / (8 * s)) * (m : ℝ) ^ 2 - (-((m : ℝ) - x) ^ 2 / (4 * s)) =
      (((m : ℝ) - x) ^ 2 + x ^ 2 - (m : ℝ) ^ 2 / 2) / (4 * s) := by
    field_simp
    ring
  have h3 : 0 ≤ (((m : ℝ) - x) ^ 2 + x ^ 2 - (m : ℝ) ^ 2 / 2) / (4 * s) := by
    apply div_nonneg _ (by positivity)
    nlinarith [sq_nonneg ((m : ℝ) - 2 * x)]
  linarith

lemma Af_split (s x : ℝ) (hs : 0 < s) : Af s x = Real.exp (-x ^ 2 / (4 * s)) + Ap s x := by
  unfold Af Ap
  rw [(shift_summable s x hs).tsum_eq_add_tsum_ite 0]
  simp

lemma Ap_bound (s x : ℝ) (hs0 : 0 < s) (hs1 : s ≤ 1) (hx : |x| ≤ 1 / 4) :
    0 ≤ Ap s x ∧ Ap s x ≤ Real.exp (9 / 64) * (∑' n : ℤ, Real.exp (-(9 / 64) * (n : ℝ) ^ 2)) *
      Real.exp (-(9 / (64 * s))) := by
  have hc : (9 / 64 : ℝ) ≤ 9 / (64 * s) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  obtain ⟨hsm, hbd⟩ := tail_sum (9 / 64) (9 / (64 * s)) (by norm_num) hc
  have hle : ∀ m : ℤ, (if m = 0 then (0 : ℝ) else Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s))) ≤
      if m = 0 then (0 : ℝ) else Real.exp (-(9 / (64 * s)) * (m : ℝ) ^ 2) := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [if_neg hm]
      apply Real.exp_le_exp.2
      have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have := Int.one_le_abs hm
        have h' : (1 : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast this
        simpa using h'
      have h2 : (3 / 4) * |(m : ℝ)| ≤ |(m : ℝ) - x| := by
        have := abs_sub_abs_le_abs_sub (m : ℝ) x
        have h3 := abs_sub_abs_le_abs_sub (m : ℝ) x
        nlinarith [abs_nonneg x]
      have h4 : (9 / 16) * (m : ℝ) ^ 2 ≤ ((m : ℝ) - x) ^ 2 := by
        have : ((3 / 4) * |(m : ℝ)|) ^ 2 ≤ |(m : ℝ) - x| ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        rw [sq_abs, mul_pow, sq_abs] at this
        nlinarith
      have h5 : -((m : ℝ) - x) ^ 2 / (4 * s) ≤ -(9 / (64 * s)) * (m : ℝ) ^ 2 := by
        have : -(9 / (64 * s)) * (m : ℝ) ^ 2 - (-((m : ℝ) - x) ^ 2 / (4 * s)) =
            (((m : ℝ) - x) ^ 2 - (9 / 16) * (m : ℝ) ^ 2) / (4 * s) := by
          field_simp
          ring
        have h6 : 0 ≤ (((m : ℝ) - x) ^ 2 - (9 / 16) * (m : ℝ) ^ 2) / (4 * s) :=
          div_nonneg (by linarith) (by positivity)
        linarith
      exact h5
  have hnn : ∀ m : ℤ, 0 ≤ (if m = 0 then (0 : ℝ) else Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s))) := by
    intro m; split_ifs <;> positivity
  have hsm2 : Summable (fun m : ℤ => if m = 0 then (0 : ℝ) else Real.exp (-((m : ℝ) - x) ^ 2 / (4 * s))) :=
    Summable.of_nonneg_of_le hnn hle hsm
  refine ⟨tsum_nonneg hnn, ?_⟩
  calc Ap s x ≤ ∑' m : ℤ, (if m = 0 then (0 : ℝ) else Real.exp (-(9 / (64 * s)) * (m : ℝ) ^ 2)) :=
        hsm2.tsum_le_tsum hle hsm
    _ ≤ _ := hbd
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring


lemma inv_mul_exp_le (s : ℝ) (hs : 0 < s) :
    1 / s * Real.exp (-(9 / (64 * s))) ≤ 64 / 9 := by
  set q : ℝ := 9 / (64 * s) with hq
  have hq0 : 0 < q := by positivity
  have h1 : 1 / s = 64 / 9 * q := by rw [hq]; field_simp
  have h2 : q * Real.exp (-q) ≤ 1 := by
    have := Real.add_one_le_exp q
    have h3 : q * Real.exp (-q) ≤ Real.exp q * Real.exp (-q) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add] at h3
    simpa using h3
  rw [h1]
  nlinarith [h2]

lemma R_bound : ∃ K : ℝ, ∀ a b s : ℝ, |a| ≤ 1 / 4 → |b| ≤ 1 / 4 → 0 < s → s ≤ 1 →
    0 ≤ Tf s a * Tf s b - 1 / (4 * π * s) * Real.exp (-(a ^ 2 + b ^ 2) / (4 * s)) ∧
    Tf s a * Tf s b - 1 / (4 * π * s) * Real.exp (-(a ^ 2 + b ^ 2) / (4 * s)) ≤ K := by
  set M : ℝ := Real.exp (9 / 64) * (∑' n : ℤ, Real.exp (-(9 / 64) * (n : ℝ) ^ 2)) with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ ∑' n : ℤ, Real.exp (-(9 / 64) * (n : ℝ) ^ 2) := tsum_nonneg (fun n => (Real.exp_pos _).le)
    positivity
  refine ⟨(1 + M) * 2 * M / (4 * π) * (64 / 9), fun a b s ha hb hs0 hs1 => ?_⟩
  obtain ⟨hA0, hA1⟩ := Ap_bound s a hs0 hs1 ha
  obtain ⟨hB0, hB1⟩ := Ap_bound s b hs0 hs1 hb
  have hsq : 1 / Real.sqrt (4 * π * s) * (1 / Real.sqrt (4 * π * s)) = 1 / (4 * π * s) := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by positivity)]
  have hE : Real.exp (-(a ^ 2 + b ^ 2) / (4 * s)) = Real.exp (-a ^ 2 / (4 * s)) * Real.exp (-b ^ 2 / (4 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  set Ea := Real.exp (-a ^ 2 / (4 * s))
  set Eb := Real.exp (-b ^ 2 / (4 * s))
  set A := Ap s a
  set B := Ap s b
  have hEa : 0 < Ea := Real.exp_pos _
  have hEb : 0 < Eb := Real.exp_pos _
  have hEa1 : Ea ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ a ^ 2 / (4 * s) := by positivity
    have h' : -a ^ 2 / (4 * s) = -(a ^ 2 / (4 * s)) := by ring
    linarith)
  have hEb1 : Eb ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ b ^ 2 / (4 * s) := by positivity
    have h' : -b ^ 2 / (4 * s) = -(b ^ 2 / (4 * s)) := by ring
    linarith)
  have hprod : Tf s a * Tf s b - 1 / (4 * π * s) * Real.exp (-(a ^ 2 + b ^ 2) / (4 * s)) =
      1 / (4 * π * s) * (Ea * B + A * Eb + A * B) := by
    rw [Tf_eq s a hs0, Tf_eq s b hs0, Af_split s a hs0, Af_split s b hs0, hE, ← hsq]
    ring
  rw [hprod]
  have hc : 0 < 1 / (4 * π * s) := by positivity
  refine ⟨by positivity, ?_⟩
  set q := Real.exp (-(9 / (64 * s))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq9 : 0 < 9 / (64 * s) := by positivity
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hA2 : A ≤ M * q := by rw [hM]; exact hA1
  have hB2 : B ≤ M * q := by rw [hM]; exact hB1
  have hAM : A ≤ M := by nlinarith
  have hsum : Ea * B + A * Eb + A * B ≤ (1 + M) * 2 * M * q := by
    have h1 : Ea * B ≤ B := by nlinarith
    have h2 : A * Eb ≤ A := by nlinarith
    have h3 : A * B ≤ M * B := by nlinarith
    nlinarith
  have hfin := inv_mul_exp_le s hs0
  calc 1 / (4 * π * s) * (Ea * B + A * Eb + A * B)
      ≤ 1 / (4 * π * s) * ((1 + M) * 2 * M * q) := mul_le_mul_of_nonneg_left hsum hc.le
    _ = (1 + M) * 2 * M / (4 * π) * (1 / s * q) := by field_simp
    _ ≤ (1 + M) * 2 * M / (4 * π) * (64 / 9) := by
        apply mul_le_mul_of_nonneg_left hfin
        positivity


open MeasureTheory intervalIntegral in
lemma P_integral (s0 : ℝ) (h0 : 0 < s0) (h1 : s0 ≤ 1 / 64) :
    IntervalIntegrable (fun s : ℝ => 1 / (4 * π * s) * Real.exp (-(s0 / s))) volume 0 1 ∧
    |(∫ s in (0 : ℝ)..1, 1 / (4 * π * s) * Real.exp (-(s0 / s))) + 1 / (4 * π) * Real.log s0|
      ≤ 1 / (4 * π) := by
  set p : ℝ → ℝ := fun s => 1 / (4 * π * s) * Real.exp (-(s0 / s)) with hp
  have hpi : 0 < 4 * π := by positivity
  have hp_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ p s := by
    intro s hs
    simp only [hp]
    positivity
  have hp_le : ∀ s : ℝ, 0 < s → p s ≤ 1 / (4 * π * s0) := by
    intro s hs
    simp only [hp]
    have hy : 0 < s0 / s := by positivity
    have h2 : (s0 / s) * Real.exp (-(s0 / s)) ≤ 1 := by
      have := Real.add_one_le_exp (s0 / s)
      have h3 : (s0 / s) * Real.exp (-(s0 / s)) ≤ Real.exp (s0 / s) * Real.exp (-(s0 / s)) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      rw [← Real.exp_add] at h3
      simpa using h3
    have h4 : Real.exp (-(s0 / s)) ≤ s / s0 := by
      have h5 : Real.exp (-(s0 / s)) = (s / s0) * ((s0 / s) * Real.exp (-(s0 / s))) := by
        field_simp
      rw [h5]
      calc _ ≤ (s / s0) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = s / s0 := mul_one _
    calc 1 / (4 * π * s) * Real.exp (-(s0 / s)) ≤ 1 / (4 * π * s) * (s / s0) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 1 / (4 * π * s0) := by field_simp
  have hp_cont : ContinuousOn p (Set.Ioi 0) := by
    intro s hs
    have hs' : s ≠ 0 := ne_of_gt hs
    apply ContinuousAt.continuousWithinAt
    simp only [hp]
    fun_prop (disch := simp [hs'])
  have hint1 : IntervalIntegrable p volume 0 s0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
    refine Measure.integrableOn_of_bounded (M := 1 / (4 * π * s0)) (by simp) ?_ ?_
    · exact (by simp only [hp]; fun_prop : Measurable p).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun s hs => ?_))
      rw [Real.norm_of_nonneg (hp_nonneg s hs.1.le)]
      exact hp_le s hs.1
  have hint2 : IntervalIntegrable p volume s0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply hp_cont.mono
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact lt_of_lt_of_le h0 hs.1
  refine ⟨?_, ?_⟩
  · exact hint1.trans hint2
  rw [← integral_add_adjacent_intervals hint1 hint2]
  -- first piece
  have hI1a : 0 ≤ ∫ s in (0 : ℝ)..s0, p s :=
    intervalIntegral.integral_nonneg h0.le (fun s hs => hp_nonneg s hs.1)
  have hI1b : ∫ s in (0 : ℝ)..s0, p s ≤ 1 / (4 * π) := by
    have hc : IntervalIntegrable (fun _ : ℝ => 1 / (4 * π * s0)) volume 0 s0 := intervalIntegrable_const
    have := intervalIntegral.integral_mono_on h0.le hint1 hc (fun s hs => by
      rcases hs.1.eq_or_lt with h | h
      · rw [← h]; simp only [hp]; simp; positivity
      · exact hp_le s h)
    rw [intervalIntegral.integral_const] at this
    calc _ ≤ _ := this
      _ = 1 / (4 * π) := by simp; field_simp
  -- second piece
  have hu : IntervalIntegrable (fun s : ℝ => 1 / (4 * π) * s⁻¹) volume s0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    have : s ≠ 0 := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact this | exact pow_ne_zero 2 this)
  have hw : IntervalIntegrable (fun s : ℝ => s0 / (4 * π) * (s ^ 2)⁻¹) volume s0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    have : s ≠ 0 := by linarith [hs.1]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := first | exact this | exact pow_ne_zero 2 this)
  have hIu : ∫ s in s0..1, 1 / (4 * π) * s⁻¹ = -(1 / (4 * π) * Real.log s0) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h0 one_pos]
    have hl : Real.log (1 / s0) = - Real.log s0 := by rw [one_div, Real.log_inv]
    rw [hl]; ring
  have hIw : ∫ s in s0..1, s0 / (4 * π) * (s ^ 2)⁻¹ = s0 / (4 * π) * (s0⁻¹ - 1) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s0) (b := 1)
      (f := fun s : ℝ => -s⁻¹) (f' := fun s : ℝ => (s ^ 2)⁻¹) (fun s hs => by
        rw [Set.uIcc_of_le (by linarith)] at hs
        have : s ≠ 0 := by linarith [hs.1]
        have h := (hasDerivAt_inv this).neg
        rw [neg_neg] at h
        exact h)
      (by
        apply ContinuousOn.intervalIntegrable
        intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs
        have : s ≠ 0 := by linarith [hs.1]
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := first | exact this | exact pow_ne_zero 2 this))
    rw [this]
    simp
    ring
  have hup : ∀ s ∈ Set.Icc s0 1, p s ≤ 1 / (4 * π) * s⁻¹ := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le h0 hs.1
    simp only [hp]
    have : Real.exp (-(s0 / s)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < s0 / s := by positivity
      linarith)
    calc 1 / (4 * π * s) * Real.exp (-(s0 / s)) ≤ 1 / (4 * π * s) * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / (4 * π) * s⁻¹ := by field_simp
  have hlow : ∀ s ∈ Set.Icc s0 1, 1 / (4 * π) * s⁻¹ - s0 / (4 * π) * (s ^ 2)⁻¹ ≤ p s := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le h0 hs.1
    simp only [hp]
    have h5 := Real.add_one_le_exp (-(s0 / s))
    have : 1 / (4 * π) * s⁻¹ - s0 / (4 * π) * (s ^ 2)⁻¹ = 1 / (4 * π * s) * (1 - s0 / s) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hI2a := intervalIntegral.integral_mono_on (by linarith : s0 ≤ 1) hint2 hu hup
  have hI2b := intervalIntegral.integral_mono_on (by linarith : s0 ≤ 1) (hu.sub hw) hint2 hlow
  rw [intervalIntegral.integral_sub hu hw, hIu, hIw] at hI2b
  rw [hIu] at hI2a
  have hw1 : s0 / (4 * π) * (s0⁻¹ - 1) ≤ 1 / (4 * π) := by
    have : s0 / (4 * π) * (s0⁻¹ - 1) = (1 - s0) / (4 * π) := by field_simp
    rw [this]
    apply div_le_div_of_nonneg_right (by linarith) hpi.le
  rw [abs_le]
  constructor <;> nlinarith


lemma Tf_continuousOn (x : ℝ) : ContinuousOn (fun s : ℝ => Tf s x) (Set.Ioi 0) := by
  intro s hs
  have hs' : 0 < s := hs
  have hcont : ContinuousOn (fun t : ℝ => Tf t x) (Set.Ici (s / 2)) := by
    unfold Tf
    refine continuousOn_tsum (u := fun n : ℤ => Real.exp (-(4 * π ^ 2 * (s / 2)) * (n : ℝ) ^ 2))
      (fun n => by fun_prop) (gauss_summable (4 * π ^ 2 * (s / 2)) (by positivity)) ?_
    intro n t ht
    have ht' : s / 2 ≤ t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-(4 * π ^ 2 * t) * (n : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = Real.exp (-(4 * π ^ 2 * t) * (n : ℝ) ^ 2) := mul_one _
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have h0 : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
          have h1 : 4 * π ^ 2 * (s / 2) ≤ 4 * π ^ 2 * t := by nlinarith [sq_nonneg π]
          nlinarith [mul_le_mul_of_nonneg_right h1 h0]
  exact (hcont.continuousAt (Ici_mem_nhds (by linarith))).continuousWithinAt

lemma Th_eq (s a b : ℝ) (hs : 0 < s) :
    Tf s a * Tf s b = ∑' k : ℤ × ℤ, Real.exp (-(s * (4 * π ^ 2 * (((k.1 : ℝ)) ^ 2 + ((k.2 : ℝ)) ^ 2)))) *
        Real.cos (2 * π * ((k.1 : ℝ) * a + (k.2 : ℝ) * b)) := by
  have hn : ∀ x : ℝ, Summable (fun n : ℤ => ‖Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.cos (2 * π * n * x)‖) := by
    intro x
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (gauss_summable (4 * π ^ 2 * s) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ = _ := mul_one _
  have hn2 : ∀ x : ℝ, Summable (fun n : ℤ => ‖Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * Real.sin (2 * π * n * x)‖) := by
    intro x
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (gauss_summable (4 * π ^ 2 * s) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ Real.exp (-(4 * π ^ 2 * s) * (n : ℝ) ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le
      _ = _ := mul_one _
  have h1 := tsum_mul_tsum_of_summable_norm (hn a) (hn b)
  have h2 := tsum_mul_tsum_of_summable_norm (hn2 a) (hn2 b)
  have hsin := theta_sin_zero s a
  have hsinb := theta_sin_zero s b
  have hsum1 := summable_mul_of_summable_norm (hn a) (hn b)
  have hsum2 := summable_mul_of_summable_norm (hn2 a) (hn2 b)
  unfold Tf
  rw [h1]
  have h3 : ∑' z : ℤ × ℤ, (Real.exp (-(4 * π ^ 2 * s) * (z.1 : ℝ) ^ 2) * Real.sin (2 * π * z.1 * a)) *
      (Real.exp (-(4 * π ^ 2 * s) * (z.2 : ℝ) ^ 2) * Real.sin (2 * π * z.2 * b)) = 0 := by
    rw [← h2, hsin, zero_mul]
  have h4 := hsum1.tsum_sub hsum2
  rw [h3, sub_zero] at h4
  rw [← h4]
  refine tsum_congr (fun k => ?_)
  have e1 : Real.exp (-(s * (4 * π ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)))) =
      Real.exp (-(4 * π ^ 2 * s) * (k.1 : ℝ) ^ 2) * Real.exp (-(4 * π ^ 2 * s) * (k.2 : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : 2 * π * ((k.1 : ℝ) * a + (k.2 : ℝ) * b) = 2 * π * k.1 * a + 2 * π * k.2 * b := by ring
  rw [e1, e2, Real.cos_add]
  ring

lemma Th_sub_one_large : ∃ K2 : ℝ, ∀ a b s : ℝ, 1 ≤ s →
    |Tf s a * Tf s b - 1| ≤ K2 * Real.exp (-(4 * π ^ 2 * s)) := by
  set K1 : ℝ := Real.exp (4 * π ^ 2) * (∑' n : ℤ, Real.exp (-(4 * π ^ 2) * (n : ℝ) ^ 2)) with hK1
  have hK10 : 0 ≤ K1 := by
    have : 0 ≤ ∑' n : ℤ, Real.exp (-(4 * π ^ 2) * (n : ℝ) ^ 2) := tsum_nonneg (fun n => (Real.exp_pos _).le)
    positivity
  refine ⟨K1 * (2 + K1), fun a b s hs => ?_⟩
  have hq0 : 0 < Real.exp (-(4 * π ^ 2 * s)) := Real.exp_pos _
  have hq1 : Real.exp (-(4 * π ^ 2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 4 * π ^ 2 * s := by positivity
    linarith)
  set q := Real.exp (-(4 * π ^ 2 * s))
  have hA : |Tf s a - 1| ≤ K1 * q := T_sub_one_le s a hs
  have hB : |Tf s b - 1| ≤ K1 * q := T_sub_one_le s b hs
  have hTb : |Tf s b| ≤ 1 + K1 := by
    calc |Tf s b| = |(Tf s b - 1) + 1| := by ring_nf
      _ ≤ |Tf s b - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ ≤ K1 * q + 1 := by rw [abs_one]; linarith
      _ ≤ K1 * 1 + 1 := by nlinarith
      _ = 1 + K1 := by ring
  have : Tf s a * Tf s b - 1 = (Tf s a - 1) * Tf s b + (Tf s b - 1) := by ring
  rw [this]
  calc _ ≤ |(Tf s a - 1) * Tf s b| + |Tf s b - 1| := abs_add_le _ _
    _ = |Tf s a - 1| * |Tf s b| + |Tf s b - 1| := by rw [abs_mul]
    _ ≤ (K1 * q) * (1 + K1) + K1 * q := by
        apply add_le_add _ hB
        exact mul_le_mul hA hTb (abs_nonneg _) (by positivity)
    _ = K1 * (2 + K1) * q := by ring


open MeasureTheory Set in
lemma Phi_facts : ∃ C : ℝ, ∀ a b : ℝ, 0 < a ^ 2 + b ^ 2 → a ^ 2 + b ^ 2 ≤ 1 / 16 →
    IntegrableOn (fun s : ℝ => Tf s a * Tf s b - 1) (Ioi 0) ∧
    |-(∫ s in Ioi (0 : ℝ), (Tf s a * Tf s b - 1)) -
      Real.log (Real.sqrt (a ^ 2 + b ^ 2)) / (2 * π)| ≤ C := by
  obtain ⟨K, hK⟩ := R_bound
  obtain ⟨K2, hK2⟩ := Th_sub_one_large
  set g : ℝ → ℝ := fun s => K2 * Real.exp (-(4 * π ^ 2) * s) with hg
  have hgi : IntegrableOn g (Ioi 1) := by
    have := integrableOn_exp_mul_Ioi (a := -(4 * π ^ 2)) (by nlinarith [Real.pi_pos, sq_nonneg π, mul_pos Real.pi_pos Real.pi_pos]) 1
    exact this.const_mul K2
  set C3 : ℝ := ∫ s in Ioi (1 : ℝ), g s with hC3
  refine ⟨1 / (4 * π) + (|K| + 1) + |C3| + Real.log 4 / (4 * π), fun a b hab0 hab1 => ?_⟩
  have ha : |a| ≤ 1 / 4 := abs_le.2 ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
  have hb : |b| ≤ 1 / 4 := abs_le.2 ⟨by nlinarith [sq_nonneg a], by nlinarith [sq_nonneg a]⟩
  set ρ : ℝ := a ^ 2 + b ^ 2 with hρ
  set s0 : ℝ := ρ / 4 with hs0
  have hs00 : 0 < s0 := by positivity
  have hs01 : s0 ≤ 1 / 64 := by rw [hs0]; linarith
  set P : ℝ → ℝ := fun s => 1 / (4 * π * s) * Real.exp (-(s0 / s)) with hP
  set Φ : ℝ → ℝ := fun s => Tf s a * Tf s b - 1 with hΦ
  have hΦc : ContinuousOn Φ (Ioi 0) :=
    ((Tf_continuousOn a).mul (Tf_continuousOn b)).sub continuousOn_const
  have hPm : Measurable P := by simp only [hP]; fun_prop
  obtain ⟨hPint, hPest⟩ := P_integral s0 hs00 hs01
  have hPio : IntegrableOn P (Ioc 0 1) := by
    have := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).1 hPint
    exact this
  have hQ : ∀ s ∈ Ioc (0 : ℝ) 1, ‖Φ s - P s‖ ≤ |K| + 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hK a b s ha hb hs.1 hs.2
    have hPeq : 1 / (4 * π * s) * Real.exp (-(a ^ 2 + b ^ 2) / (4 * s)) = P s := by
      simp only [hP]
      congr 2
      rw [neg_div, div_div]
    rw [hPeq] at h1 h2
    rw [Real.norm_eq_abs, abs_le]
    have := le_abs_self K
    constructor <;> simp only [hΦ] <;> linarith
  have hQio : IntegrableOn (fun s => Φ s - P s) (Ioc 0 1) := by
    refine Integrable.mono' (g := fun _ => |K| + 1) (integrableOn_const (by simp)) ?_ ?_
    · exact ((hΦc.mono (fun s hs => hs.1)).aestronglyMeasurable measurableSet_Ioc).sub hPm.aestronglyMeasurable
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hQ)
  have hΦio1 : IntegrableOn Φ (Ioc 0 1) := by
    have := hPio.add hQio
    refine this.congr_fun (fun s _ => ?_) measurableSet_Ioc
    simp
  have hΦio2 : IntegrableOn Φ (Ioi 1) := by
    refine Integrable.mono' hgi ?_ ?_
    · exact (hΦc.mono (Set.Ioi_subset_Ioi (zero_le_one' ℝ))).aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun s hs => ?_))
      have := hK2 a b s (le_of_lt hs)
      simp only [hg, hΦ, Real.norm_eq_abs]
      rw [neg_mul]
      exact this
  have hunion : IntegrableOn Φ (Ioi 0) := by
    have := hΦio1.union hΦio2
    rwa [Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)] at this
  refine ⟨hunion, ?_⟩
  have hsplit : ∫ s in Ioi (0 : ℝ), Φ s = (∫ s in Ioc (0 : ℝ) 1, Φ s) + ∫ s in Ioi (1 : ℝ), Φ s := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hΦio1 hΦio2,
      Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  have hsplit2 : ∫ s in Ioc (0 : ℝ) 1, Φ s = (∫ s in Ioc (0 : ℝ) 1, P s) + ∫ s in Ioc (0 : ℝ) 1, (Φ s - P s) := by
    rw [← integral_add hPio hQio]
    congr 1
    funext s
    ring
  have hQb : ‖∫ s in Ioc (0 : ℝ) 1, (Φ s - P s)‖ ≤ |K| + 1 := by
    have := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := Ioc (0 : ℝ) 1) (f := fun s => Φ s - P s)
      (C := |K| + 1) (by simp) (Filter.Eventually.of_forall (fun s hs => hQ s hs))
    simpa using this
  have hFb : ‖∫ s in Ioi (1 : ℝ), Φ s‖ ≤ C3 := by
    refine norm_integral_le_of_norm_le hgi ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun s hs => ?_))
    have := hK2 a b s (le_of_lt hs)
    simp only [hg, hΦ, Real.norm_eq_abs]
    rw [neg_mul]
    exact this
  have hA : ∫ s in Ioc (0 : ℝ) 1, P s = ∫ s in (0 : ℝ)..1, P s := by
    rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  have hlog : Real.log (Real.sqrt ρ) / (2 * π) = Real.log ρ / (4 * π) := by
    rw [Real.log_sqrt (by positivity)]
    field_simp
    ring
  have hlog2 : Real.log s0 = Real.log ρ - Real.log 4 := by
    rw [hs0, Real.log_div (by positivity) (by norm_num)]
  have hpi : 0 < 4 * π := by positivity
  have hl4 : 0 ≤ Real.log 4 / (4 * π) := div_nonneg (Real.log_nonneg (by norm_num)) hpi.le
  have hX : |(∫ s in (0 : ℝ)..1, P s) + 1 / (4 * π) * Real.log s0| ≤ 1 / (4 * π) := hPest
  have hX' := abs_le.1 hX
  have hQb0 : |∫ s in Ioc (0 : ℝ) 1, (Φ s - P s)| ≤ |K| + 1 := by rw [← Real.norm_eq_abs]; exact hQb
  have hFb0 : |∫ s in Ioi (1 : ℝ), Φ s| ≤ C3 := by rw [← Real.norm_eq_abs]; exact hFb
  have hQb' := abs_le.1 hQb0
  have hFb' := abs_le.1 hFb0
  have hC3a : C3 ≤ |C3| := le_abs_self _
  have hkey : -(∫ s in Ioi (0 : ℝ), Φ s) - Real.log (Real.sqrt ρ) / (2 * π) =
      -((∫ s in (0 : ℝ)..1, P s) + 1 / (4 * π) * Real.log s0) - (∫ s in Ioc (0 : ℝ) 1, (Φ s - P s)) -
        (∫ s in Ioi (1 : ℝ), Φ s) - Real.log 4 / (4 * π) := by
    rw [hsplit, hsplit2, hA, hlog, hlog2]
    field_simp
    ring
  show |-(∫ s in Ioi (0 : ℝ), Φ s) - Real.log (Real.sqrt ρ) / (2 * π)| ≤ _
  rw [hkey, abs_le]
  constructor <;> linarith [abs_nonneg C3, abs_nonneg K]


lemma sq_sum_ge_one (k : ℤ × ℤ) (hk : k ≠ 0) : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
  have : (1 : ℤ) ≤ k.1 ^ 2 + k.2 ^ 2 := by
    by_cases h1 : k.1 = 0
    · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
      nlinarith [Int.one_le_abs h2, sq_abs k.2, sq_nonneg k.1]
    · nlinarith [Int.one_le_abs h1, sq_abs k.1, sq_nonneg k.2]
  exact_mod_cast this

lemma sumw (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℤ × ℤ => Real.exp (-(c * (4 * π ^ 2 * (((k.1 : ℝ)) ^ 2 + ((k.2 : ℝ)) ^ 2))))) := by
  have h := Summable.mul_of_nonneg (gauss_summable (4 * π ^ 2 * c) (by positivity))
    (gauss_summable (4 * π ^ 2 * c) (by positivity)) (fun n => (Real.exp_pos _).le) (fun n => (Real.exp_pos _).le)
  refine h.congr (fun k => ?_)
  rw [← Real.exp_add]
  congr 1
  ring

open MeasureTheory Set in
lemma series_eq (a b ε : ℝ) (hε : 0 < ε) :
    ∑' k : {k : ℤ × ℤ // k ≠ 0},
      Real.exp (-ε * (4 * π ^ 2 * (((k.1.1 : ℝ)) ^ 2 + ((k.1.2 : ℝ)) ^ 2))) *
        Real.cos (2 * π * ((k.1.1 : ℝ) * a + (k.1.2 : ℝ) * b)) /
        (4 * π ^ 2 * (((k.1.1 : ℝ)) ^ 2 + ((k.1.2 : ℝ)) ^ 2)) =
    ∫ s in Ioi ε, (Tf s a * Tf s b - 1) := by
  set w : ℤ × ℤ → ℝ := fun k => 4 * π ^ 2 * (((k.1 : ℝ)) ^ 2 + ((k.2 : ℝ)) ^ 2) with hw
  set φ : ℤ × ℤ → ℝ := fun k => 2 * π * ((k.1 : ℝ) * a + (k.2 : ℝ) * b) with hφ
  have hwpos : ∀ k : {k : ℤ × ℤ // k ≠ 0}, 4 * π ^ 2 ≤ w k.1 := by
    intro k
    have := sq_sum_ge_one k.1 k.2
    simp only [hw]
    nlinarith [sq_nonneg π]
  have hwp : ∀ k : {k : ℤ × ℤ // k ≠ 0}, 0 < w k.1 := fun k => by
    have := hwpos k
    have : 0 < 4 * π ^ 2 := by positivity
    linarith
  set F : {k : ℤ × ℤ // k ≠ 0} → ℝ → ℝ := fun k s => Real.exp (-(w k.1) * s) * Real.cos (φ k.1) with hF
  have hFint : ∀ k, IntegrableOn (F k) (Ioi ε) := by
    intro k
    have := (integrableOn_exp_mul_Ioi (a := -(w k.1)) (by linarith [hwp k]) ε)
    exact this.mul_const _
  have hFval : ∀ k, ∫ s in Ioi ε, F k s = Real.exp (-ε * w k.1) * Real.cos (φ k.1) / w k.1 := by
    intro k
    simp only [hF]
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith [hwp k]) ε]
    have := (hwp k).ne'
    field_simp
  have hnorm : ∀ k, ∫ s in Ioi ε, ‖F k s‖ ≤ Real.exp (-ε * w k.1) / w k.1 := by
    intro k
    have h1 := (integrableOn_exp_mul_Ioi (a := -(w k.1)) (by linarith [hwp k]) ε)
    calc ∫ s in Ioi ε, ‖F k s‖ ≤ ∫ s in Ioi ε, Real.exp (-(w k.1) * s) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun s => norm_nonneg _)) h1 ?_
          refine Filter.Eventually.of_forall (fun s => ?_)
          simp only [hF]
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc _ ≤ Real.exp (-(w k.1) * s) * 1 :=
                mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _) (Real.exp_pos _).le
            _ = _ := mul_one _
      _ = Real.exp (-ε * w k.1) / w k.1 := by
          rw [integral_exp_mul_Ioi (by linarith [hwp k]) ε]
          have := (hwp k).ne'
          field_simp
  have hsumm : Summable (fun k : {k : ℤ × ℤ // k ≠ 0} => ∫ s in Ioi ε, ‖F k s‖) := by
    have hs := (sumw ε hε).subtype {k : ℤ × ℤ | k ≠ 0}
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun s => norm_nonneg _)) (fun k => ?_)
      (hs.mul_left (1 / (4 * π ^ 2)))
    calc _ ≤ Real.exp (-ε * w k.1) / w k.1 := hnorm k
      _ ≤ Real.exp (-ε * w k.1) / (4 * π ^ 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (hwpos k)
      _ = 1 / (4 * π ^ 2) * Real.exp (-(ε * w k.1)) := by rw [neg_mul_eq_neg_mul]; ring
  have hhas := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi ε)) hFint hsumm
  have h2 : ∑' k : {k : ℤ × ℤ // k ≠ 0}, ∫ s in Ioi ε, F k s =
      ∫ s in Ioi ε, ∑' k : {k : ℤ × ℤ // k ≠ 0}, F k s := hhas.tsum_eq
  have h3 : ∀ s ∈ Ioi ε, ∑' k : {k : ℤ × ℤ // k ≠ 0}, F k s = Tf s a * Tf s b - 1 := by
    intro s hs
    have hs0 : 0 < s := lt_trans hε hs
    rw [Th_eq s a b hs0]
    set f : ℤ × ℤ → ℝ := fun k => Real.exp (-(s * (4 * π ^ 2 * (((k.1 : ℝ)) ^ 2 + ((k.2 : ℝ)) ^ 2)))) *
        Real.cos (2 * π * ((k.1 : ℝ) * a + (k.2 : ℝ) * b)) with hf
    have hfs : Summable f := by
      refine Summable.of_norm_bounded (sumw s hs0) (fun k => ?_)
      simp only [hf]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
        _ = _ := mul_one _
    have h0 : f 0 = 1 := by simp [hf]
    have h4 := hfs.tsum_eq_add_tsum_ite 0
    rw [h0] at h4
    show _ = (∑' k : ℤ × ℤ, f k) - 1
    rw [h4, add_sub_cancel_left]
    have h5 := tsum_subtype ({k : ℤ × ℤ | k ≠ 0}) f
    have h6 : ∑' k : {k : ℤ × ℤ // k ≠ 0}, F k s = ∑' k : ({k : ℤ × ℤ | k ≠ 0} : Set (ℤ × ℤ)), f k := by
      refine tsum_congr (fun k => ?_)
      simp only [hF, hf, hw, hφ]
      congr 2
      ring
    rw [h6, h5]
    refine tsum_congr (fun k => ?_)
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  have h7 : ∑' k : {k : ℤ × ℤ // k ≠ 0}, Real.exp (-ε * (4 * π ^ 2 * (((k.1.1 : ℝ)) ^ 2 + ((k.1.2 : ℝ)) ^ 2))) *
        Real.cos (2 * π * ((k.1.1 : ℝ) * a + (k.1.2 : ℝ) * b)) /
        (4 * π ^ 2 * (((k.1.1 : ℝ)) ^ 2 + ((k.1.2 : ℝ)) ^ 2)) = ∑' k : {k : ℤ × ℤ // k ≠ 0}, ∫ s in Ioi ε, F k s := by
    refine tsum_congr (fun k => ?_)
    rw [hFval k]
  rw [h7, h2]
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => h3 s hs)


open MeasureTheory Set Filter Topology in
lemma tendsto_Ioi (Φ : ℝ → ℝ) (hΦ : IntegrableOn Φ (Ioi 0)) :
    Tendsto (fun ε : ℝ => ∫ s in Ioi ε, Φ s) (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), Φ s)) := by
  have hmain := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (bound := fun s => ‖Φ s‖) (F := fun (ε : ℝ) s => (Ioi ε).indicator Φ s) (f := Φ) (l := 𝓝[>] (0 : ℝ))
    (Filter.Eventually.of_forall (fun ε => hΦ.1.indicator measurableSet_Ioi))
    (Filter.Eventually.of_forall (fun ε => Filter.Eventually.of_forall (fun s => norm_indicator_le_norm_self _ _)))
    hΦ.norm ?_
  · refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hε'.le)]
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun s hs => ?_))
    have hs' : (0 : ℝ) < s := hs
    refine tendsto_const_nhds.congr' ?_
    have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < s := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs')] with ε hε using hε
    filter_upwards [this] with ε hε
    rw [Set.indicator_of_mem (show s ∈ Ioi ε from hε)]

theorem OMA.solution : type_of% @OMA.S_mo_388852.main := by
  obtain ⟨C, hC⟩ := Phi_facts
  refine ⟨C, fun a b h0 h1 => ?_⟩
  obtain ⟨hint, hbd⟩ := hC a b h0 h1
  refine ⟨-∫ s in Set.Ioi (0 : ℝ), (Tf s a * Tf s b - 1), ?_, hbd⟩
  have ht := (tendsto_Ioi _ hint).neg
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [series_eq a b ε hε']
