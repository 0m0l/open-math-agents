import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

open Finset Real MeasureTheory
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Classical

/-!
# Proof of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1` (MRT `le:renorm`)

Elementary proof via Dirichlet convolution `h = 1 * g` (`g = h * μ`), Euler product bound on
`∑ ‖g(m)‖ / m`, Wirsing/Chebyshev bound on `∑ ‖g(d)‖`, dyadic Lipschitz bound on
`|S₀(v)/v - S₀(u)/u|`, Mertens + Cauchy–Schwarz bound `(855/1000) log log X`, and Abel/partial
summation for `|t - t₁| ≤ (log X)^(1/16)`.
-/

namespace RenormDev

/-- Auxiliary function `F(k) = k log k - k` for elementary Stirling bounds. -/
private noncomputable def stirF (k : ℕ) : ℝ :=
  (k : ℝ) * log (k : ℝ) - (k : ℝ)

private lemma stirF_step_lower (k : ℕ) (hk : 1 ≤ k) :
    stirF k - stirF (k - 1) ≤ log (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [stirF]
  · have hk1 : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog : log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 :=
      log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
    have hmul : ((k - 1 : ℕ) : ℝ) * log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hkm1_pos.le
      have h2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp [hkm1_pos.ne']
        linarith [hcast]
      linarith
    rw [log_div hk_pos.ne' hkm1_pos.ne'] at hmul
    unfold stirF
    rw [hcast] at hmul ⊢
    linarith

private lemma stirF_step_upper (k : ℕ) (hk : 1 ≤ k) :
    log (k : ℝ) ≤ stirF (k + 1) - stirF k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog : log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
    log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
  have hmul : ((k + 1 : ℕ) : ℝ) * log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ -1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog hkp1_pos.le
    have h2 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
      field_simp [hkp1_pos.ne']
      push_cast
      ring
    linarith
  rw [log_div hk_pos.ne' hkp1_pos.ne'] at hmul
  unfold stirF
  push_cast at hmul ⊢
  linarith

private lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ (N : ℝ) * log (N : ℝ) - (N : ℝ) + log (N : ℝ) + 2 := by
  have hlow : ∑ n ∈ Icc 1 N, (stirF n - stirF (n - 1)) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) :=
    sum_le_sum fun k hk => stirF_step_lower k (mem_Icc.mp hk).1
  have hhigh : ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ ∑ n ∈ Icc 1 N, (stirF (n + 1) - stirF n) :=
    sum_le_sum fun k hk => stirF_step_upper k (mem_Icc.mp hk).1
  have htel1_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF n - stirF (n - 1)) = stirF M - stirF 0 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
      simp only [Nat.add_sub_cancel]; ring
  have htel2_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF (n + 1) - stirF n) = stirF (M + 1) - stirF 1 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
      ring
  have htel1 := htel1_all N
  have htel2 := htel2_all N
  have hF0 : stirF 0 = 0 := by simp [stirF]
  have hF1 : stirF 1 = -1 := by simp [stirF]
  constructor
  · rw [htel1, hF0, sub_zero] at hlow
    exact hlow
  · rw [htel2, hF1] at hhigh
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_step : log ((N : ℝ) + 1) - log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← log_div (by positivity) hN_pos.ne']
      have := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hN_pos)
      have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      linarith
    have hN_mul : (N : ℝ) * (log ((N : ℝ) + 1) - log (N : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hN_pos.le
      rwa [mul_one_div_cancel hN_pos.ne'] at this
    have h1N : (1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hN
    unfold stirF at hhigh
    push_cast at hhigh
    nlinarith

/-- Double-counting identity `∑_{n=1}^N log n = ∑_{d=1}^N Λ(d) * ⌊N/d⌋`. -/
private lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Icc 1 N, log (n : ℝ) = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Icc 1 N, log (n : ℝ) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then Λ d else 0 := by
    refine sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ N := (mem_Icc.mp hn).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdn, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, le_trans (Nat.le_of_dvd hn_pos hdn) hn_le⟩, hdn⟩
    · rintro ⟨-, hdn⟩
      exact ⟨hdn, hn_pos.ne'⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hd_pos : 0 < d := (mem_Icc.mp hd).1
  have hcard : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    have hbij : ((Icc 1 N).filter (fun n => d ∣ n)) = (Icc 1 (N / d)).image (fun k => d * k) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hn1
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hkdiv⟩,
          dvd_mul_right d k⟩
    rw [hbij, card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Icc]
    exact Nat.add_sub_cancel (N / d) 1
  exact hcard

/-- Mertens' first theorem for `Λ`: `|∑_{d=1}^N Λ(d)/d - log N| ≤ 12` for all `N ≥ 1`. -/
private lemma mertens_first_vonMangoldt (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)| ≤ 12 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum := sum_log_eq_sum_vonMangoldt_mul_div N
  have hbounds := sum_log_bounds N hN
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ (log 4 + 4) * (N : ℝ) := by
    have hEq : ∑ d ∈ Icc 1 N, Λ d = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine sum_congr ?_ fun _ _ => rfl
      ext d; simp only [mem_Icc, mem_Ioc]; omega
    rw [hEq]
    exact Chebyshev.psi_le_const_mul_self hN_pos.le
  have hlog4 : log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, log_pow]
    push_cast
    have h2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hupper : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (mem_Icc.mp hd).1; positivity
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hΛ
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hlower : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - ∑ d ∈ Icc 1 N, Λ d ≤
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (mem_Icc.mp hd).1; positivity
    have hdiv_ge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have h1 : N < (N / d + 1) * d := by
        have := Nat.div_add_mod N d
        have hmod : N % d < d := Nat.mod_lt N (mem_Icc.mp hd).1
        nlinarith
      have h2 : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have h3 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2
      linarith
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc (N : ℝ) * (Λ d / (d : ℝ)) - Λ d = Λ d * ((N : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ Λ d * ((N / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiv_ge hΛ
  have hlogN_le : log (N : ℝ) ≤ (N : ℝ) := by
    have := log_le_sub_one_of_pos hN_pos; linarith
  have h1 : (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    linarith [hbounds.1, hsum, hupper]
  have h2 : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) ≤
      (N : ℝ) * log (N : ℝ) + 10 * (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    nlinarith [hbounds.2, hsum, hlower, hpsi, hlog4, hlogN_le, h2N]
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (-12) ≤ (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos
  · have : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)) ≤ (N : ℝ) * 12 := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos

/-- Bound on the non-prime contribution `∑_{d ≤ N, ¬d.Prime} Λ(d)/d ≤ 40`. -/
private lemma sum_vonMangoldt_not_prime_div_le (N : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤ 40 := by
  have hcov : (Icc 1 N).filter (fun d => ¬d.Prime) ⊆
      (range (N + 1)).biUnion fun k =>
        (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
    refine ⟨Nat.log 2 d, ?_, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩, hd.2⟩
    have hlt : Nat.log 2 d < d := Nat.log_lt_self 2 (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (range (N + 1) : Set ℕ) fun k =>
      (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro d hda hdb
    simp only [mem_filter, mem_Ico] at hda hdb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      ∑ k ∈ range (N + 1),
        ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcov fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hstep : ∀ k : ℕ,
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hle_div : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        (∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d) / ((2 ^ k : ℕ) : ℝ) := by
      rw [sum_div]
      refine sum_le_sum fun d hd => ?_
      have hd_ge : 2 ^ k ≤ d := (mem_Ico.mp (mem_filter.mp hd).1).1
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpow_pos (by exact_mod_cast hd_ge)
    have hsub_psi : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d ≤
        Chebyshev.psi ((2 ^ (k + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro d hd
      simp only [mem_filter, mem_Ico, mem_Ioc] at hd ⊢
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      exact ⟨⟨by omega, le_of_lt hd.1.2⟩, hd.2⟩
    have hdiff := Chebyshev.psi_sub_theta_le (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    have hlog2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hsqrt_pow_aux : ∀ j : ℕ, sqrt ((2 : ℝ) ^ j) = (sqrt 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_pow : sqrt ((2 ^ (k + 1) : ℕ) : ℝ) = sqrt 2 * (sqrt 2) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', sqrt_mul (by norm_num), hsqrt_pow_aux]
    have hpow2 : ((2 ^ k : ℕ) : ℝ) = (sqrt 2) ^ k * (sqrt 2) ^ k := by
      rw [← mul_pow, mul_self_sqrt (by norm_num)]; norm_cast
    have hlog_pow : log ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
      push_cast
      nlinarith
    have hnum : 2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * log ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ) := by
      rw [hsqrt_pow]
      have hpos1 : 0 ≤ 2 * (sqrt 2 * (sqrt 2) ^ k) := by positivity
      nlinarith
    calc ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)
        ≤ (2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * log ((2 ^ (k + 1) : ℕ) : ℝ)) /
            ((2 ^ k : ℕ) : ℝ) := by
          exact le_trans hle_div (div_le_div_of_nonneg_right (le_trans hsub_psi hdiff) hpow_pos.le)
      _ ≤ (2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hpow_pos.le
      _ = 2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
          rw [hpow2, inv_pow]
          have hs_ne : (sqrt 2) ^ k ≠ 0 := by positivity
          field_simp [hs_ne]
  set r : ℝ := (sqrt 2)⁻¹
  have hs2_gt : (7 : ℝ) / 5 < sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : sqrt 2 < (3 : ℝ) / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 5 / 7 := by
    rw [show r = (sqrt 2)⁻¹ from rfl, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1mr_ge : (2 : ℝ) / 7 < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hident : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, ((k + 1 : ℝ) * r ^ k) =
      (∑ k ∈ range M, r ^ k) - (M : ℝ) * r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hgeom0 : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, r ^ k = 1 - r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom : ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h1mr_pos 2)]
    have hA : (1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤
        ∑ k ∈ range (N + 1), r ^ k := by
      rw [hident]
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
      linarith
    have hB : (1 - r) * ∑ k ∈ range (N + 1), r ^ k ≤ 1 := by
      rw [hgeom0]
      have : (0 : ℝ) ≤ r ^ (N + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA h1mr_pos.le
    calc (∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) * (1 - r) ^ 2
        = (1 - r) * ((1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) := by ring
      _ ≤ (1 - r) * ∑ k ∈ range (N + 1), r ^ k := hmul
      _ ≤ 1 := hB
  have hsum_step : ∑ k ∈ range (N + 1),
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      2 * sqrt 2 * (1 / (1 - r) ^ 2) := by
    calc _ ≤ ∑ k ∈ range (N + 1), (2 * sqrt 2 * ((k + 1 : ℝ) * r ^ k)) :=
            sum_le_sum fun k _ => hstep k
      _ = 2 * sqrt 2 * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) := by
            rw [mul_sum]
      _ ≤ 2 * sqrt 2 * (1 / (1 - r) ^ 2) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hfinal : 2 * sqrt 2 * (1 / (1 - r) ^ 2) ≤ 40 := by
    have hsq : (4 : ℝ) / 49 ≤ (1 - r) ^ 2 := by nlinarith
    have hinv : 1 / (1 - r) ^ 2 ≤ 49 / 4 := by
      rw [div_le_iff₀ (pow_pos h1mr_pos 2)]
      nlinarith
    nlinarith
  exact le_trans (le_trans h1 hsum_step) hfinal

/-- Mertens' first theorem for primes: `|∑_{p ≤ N} log p / p - log N| ≤ 52` for all `N ≥ 1`. -/
lemma mertens_first_nat (N : ℕ) (hN : 1 ≤ N) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ) - log (N : ℝ)| ≤ 52 := by
  have hsplit : ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ)) +
      (∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have h1 := mertens_first_vonMangoldt N hN
  have h2 := sum_vonMangoldt_not_prime_div_le N
  have h3 : 0 ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [hsplit] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-- Mertens' second theorem on an integer interval `(a, b]` (`2 ≤ a ≤ b`):
`|∑_{a < p ≤ b} 1/p - log (log b / log a)| ≤ 160 / log a`. -/
lemma mertens_second_Ioc_nat {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      log (log (b : ℝ) / log (a : ℝ))| ≤ 160 / log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hloga_pos : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hloga_pos.ne']
    positivity
  -- Define `A n = ∑_{p ≤ n} log p / p` and `R n = A n - log n`.
  let A : ℕ → ℝ := fun n => ∑ p ∈ (Icc 1 n).filter Nat.Prime, log (p : ℝ) / (p : ℝ)
  let R : ℕ → ℝ := fun n => A n - log (n : ℝ)
  have hR : ∀ n : ℕ, 1 ≤ n → |R n| ≤ 52 := fun n hn => mertens_first_nat n hn
  have hdiff : ∀ n : ℕ, 2 ≤ n →
      (if n.Prime then (1 : ℝ) / (n : ℝ) else 0) = (A n - A (n - 1)) / log (n : ℝ) := by
    intro n hn
    have hlogn_ne : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hIcc : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n ∉ Icc 1 (n - 1) := by simp only [mem_Icc]; omega
    have hAdiff : A n - A (n - 1) = if n.Prime then log (n : ℝ) / (n : ℝ) else 0 := by
      simp only [A, hIcc]
      by_cases hp : n.Prime
      · rw [filter_insert, if_pos hp, sum_insert]
        · simp [hp]
        · intro h; exact hnotmem (mem_filter.mp h).1
      · rw [filter_insert, if_neg hp]
        simp [hp]
    rw [hAdiff]
    split_ifs with hp
    · field_simp [hlogn_ne]
    · simp
  have hsum_eq : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / log (n : ℝ) := by
    rw [sum_filter]
    have hIoc : Ioc a b = Icc (a + 1) b := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    rw [hIoc]
    refine sum_congr rfl fun n hn => ?_
    exact hdiff n (by have := (mem_Icc.mp hn).1; omega)
  -- Abel summation (summation by parts) on `Icc (a+1) b`:
  have habel_all : ∀ m : ℕ,
      ∑ n ∈ Icc (a + 1) (a + 1 + m), (A n - A (n - 1)) / log (n : ℝ) =
      A (a + 1 + m) / log ((a + 1 + m : ℕ) : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (a + m), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Icc_self, sum_singleton, Nat.add_sub_cancel]
      have hIcc_empty : Icc (a + 1) a = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [hIcc_empty, sum_empty, add_zero]
      ring
    | succ m ih =>
      have h1 : Icc (a + 1) (a + 1 + (m + 1)) = insert (a + 1 + (m + 1)) (Icc (a + 1) (a + 1 + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp only [mem_Icc]; omega), ih]
      rw [h2, sum_insert (by simp only [mem_Icc]; omega)]
      have hsub1 : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hsub1, hadd1]
      ring
  have habel : ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / log (n : ℝ) =
      A b / log (b : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
    have hm := habel_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  -- Substitute `A n = log n + R n` into `habel`:
  have hA_eq : ∀ n, A n = log (n : ℝ) + R n := fun n => by simp [R]
  have hlogb_pos : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogap1_pos : 0 < log ((a + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hstep_pos : ∀ n ∈ Icc (a + 1) (b - 1),
      0 ≤ 1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hln : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hln hle)
  -- Telescoping of `∑_{n=a+1}^{b-1} (1 / log n - 1 / log (n+1)) = 1 / log(a+1) - 1 / log b`:
  have htel_inv_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
      1 / log ((a + 1 : ℕ) : ℝ) - 1 / log ((a + 1 + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_inv : ∑ n ∈ Icc (a + 1) (b - 1),
      (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
      1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ) := by
    have hm := htel_inv_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  -- Telescoping of `∑_{n=a+1}^{b-1} (log(log(n+1)) - log(log n)) = log(log b) - log(log(a+1))`:
  have htel_ll_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
      log (log ((a + 1 + m : ℕ) : ℝ)) - log (log ((a + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_ll : ∑ n ∈ Icc (a + 1) (b - 1),
      (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
      log (log (b : ℝ)) - log (log ((a + 1 : ℕ) : ℝ)) := by
    have hm := htel_ll_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  -- Compare each main term `log n * (1/log n - 1/log(n+1))` with `log(log(n+1)) - log(log n)`:
  have hterm_cmp : ∀ n ∈ Icc (a + 1) (b - 1),
      |log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))| ≤
      1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hln_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1_pos : 0 < log ((n + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hln_le : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    -- Let `u = log(n+1) / log n ≥ 1`. Then `1 - 1/u ≤ log u ≤ u - 1`.
    have hlow : 1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ) ≤
        log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) := by
      rw [← log_div hln1_pos.ne' hln_pos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hln_pos hln1_pos)
      rw [log_div hln_pos.ne' hln1_pos.ne'] at h1
      rw [log_div hln1_pos.ne' hln_pos.ne']
      linarith
    have hhigh : log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) ≤
        log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1 := by
      rw [← log_div hln1_pos.ne' hln_pos.ne']
      exact log_le_sub_one_of_pos (div_pos hln1_pos hln_pos)
    have hLHS : log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
        1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hln_pos.ne', hln1_pos.ne']
    have hgap_log : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ 1 := by
      rw [← log_div (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
      have h1 := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) < (n : ℝ)))
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
      linarith
    have hdiff_bound : (log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1) -
        (1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ)) ≤
        1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
      have hid : (log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1) -
          (1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ)) =
          (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) *
            (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hln_pos.ne', hln1_pos.ne']
      rw [hid]
      have hnonneg : 0 ≤ 1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hln_pos hln_le)
      nlinarith
    rw [hLHS, abs_le]
    constructor <;> linarith
  -- Bound `|log(log(a+1)) - log(log a)| ≤ 1 / log a` and `|1 - log a / log(a+1)| ≤ 1 / log a`:
  have hlog_step_a : log ((a + 1 : ℕ) : ℝ) - log (a : ℝ) ≤ 1 := by
    rw [← log_div (by positivity : ((a + 1 : ℕ) : ℝ) ≠ 0) ha_pos.ne']
    have h1 := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ha_pos)
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      push_cast; linarith [show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha]
    linarith
  have hll_a : 0 ≤ log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)) ∧
      log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)) ≤ 1 / log (a : ℝ) := by
    have hle : log (a : ℝ) ≤ log ((a + 1 : ℕ) : ℝ) :=
      log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · exact sub_nonneg.mpr (log_le_log hloga_pos hle)
    · rw [← log_div hlogap1_pos.ne' hloga_pos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hlogap1_pos hloga_pos)
      have h2 : log ((a + 1 : ℕ) : ℝ) / log (a : ℝ) - 1 =
          (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log (a : ℝ) := by
        field_simp [hloga_pos.ne']
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right hlog_step_a hloga_pos.le)
  have hbd_a : 0 ≤ 1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) ∧
      1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) ≤ 1 / log (a : ℝ) := by
    have hle : log (a : ℝ) ≤ log ((a + 1 : ℕ) : ℝ) :=
      log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · rw [sub_nonneg, div_le_one hlogap1_pos]; exact hle
    · have h1 : 1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) =
          (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log ((a + 1 : ℕ) : ℝ) := by
        field_simp [hlogap1_pos.ne']
      rw [h1]
      calc (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log ((a + 1 : ℕ) : ℝ)
          ≤ 1 / log ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog_step_a hlogap1_pos.le
        _ ≤ 1 / log (a : ℝ) := one_div_le_one_div_of_le hloga_pos hle
  -- Combine all terms cleanly!
  have hlog_div : log (log (b : ℝ) / log (a : ℝ)) =
      log (log (b : ℝ)) - log (log (a : ℝ)) :=
    log_div hlogb_pos.ne' hloga_pos.ne'
  rw [hsum_eq, habel, hlog_div]
  have hdecomp :
      A b / log (b : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
        (∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) -
        (log (log (b : ℝ)) - log (log (a : ℝ))) =
      (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
        ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
      ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
        (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))) +
      ∑ n ∈ Icc (a + 1) (b - 1),
        (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
          (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))) := by
    have hsplit_sum : ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Icc (a + 1) (b - 1), log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [hA_eq n]; ring
    rw [hsplit_sum, sum_sub_distrib, htel_ll, hA_eq b, hA_eq a]
    have hbb : (log (b : ℝ) + R b) / log (b : ℝ) = 1 + R b / log (b : ℝ) := by
      field_simp [hlogb_pos.ne']
    have haa : (log (a : ℝ) + R a) / log ((a + 1 : ℕ) : ℝ) =
        log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) + R a / log ((a + 1 : ℕ) : ℝ) := by
      ring
    rw [hbb, haa]; ring
  rw [hdecomp]
  have hinv_le : 1 / log (b : ℝ) ≤ 1 / log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (log_le_log ha_pos (by exact_mod_cast hab))
  have hinv_ap1_le : 1 / log ((a + 1 : ℕ) : ℝ) ≤ 1 / log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1)))
  have hR_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))| ≤
      52 / log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              52 * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun n hn => ?_
            rw [abs_mul, abs_of_nonneg (hstep_pos n hn)]
            exact mul_le_mul_of_nonneg_right (hR n (by have := (mem_Icc.mp hn).1; omega)) (hstep_pos n hn)
      _ = 52 * (1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ)) := by
            rw [← mul_sum, htel_inv]
      _ ≤ 52 / log (a : ℝ) := by
            have : 0 ≤ 1 / log (b : ℝ) := by positivity
            linarith [show 52 * (1 / log ((a + 1 : ℕ) : ℝ)) ≤ 52 * (1 / log (a : ℝ)) by linarith,
                      show 52 * (1 / log (a : ℝ)) = 52 / log (a : ℝ) by ring]
  have hmain_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))))| ≤
      1 / log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
                (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) :=
            sum_le_sum hterm_cmp
      _ = 1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ) := htel_inv
      _ ≤ 1 / log (a : ℝ) := by
            have : 0 ≤ 1 / log (b : ℝ) := by positivity
            linarith
  have hRb : |R b / log (b : ℝ)| ≤ 52 / log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogb_pos]
    calc |R b| / log (b : ℝ) ≤ 52 / log (b : ℝ) :=
          div_le_div_of_nonneg_right (hR b (by omega)) hlogb_pos.le
      _ ≤ 52 / log (a : ℝ) := by
          have : 52 / log (b : ℝ) = 52 * (1 / log (b : ℝ)) := by ring
          have : 52 / log (a : ℝ) = 52 * (1 / log (a : ℝ)) := by ring
          linarith
  have hRa : |R a / log ((a + 1 : ℕ) : ℝ)| ≤ 52 / log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogap1_pos]
    calc |R a| / log ((a + 1 : ℕ) : ℝ) ≤ 52 / log ((a + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hR a (by omega)) hlogap1_pos.le
      _ ≤ 52 / log (a : ℝ) := by
          have : 52 / log ((a + 1 : ℕ) : ℝ) = 52 * (1 / log ((a + 1 : ℕ) : ℝ)) := by ring
          have : 52 / log (a : ℝ) = 52 * (1 / log (a : ℝ)) := by ring
          linarith
  have hmid : |(1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))| ≤ 1 / log (a : ℝ) := by
    rw [abs_le]; constructor <;> linarith [hbd_a.1, hbd_a.2, hll_a.1, hll_a.2]
  have htri1 := abs_add_le
    ((R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
    ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))))
    (∑ n ∈ Icc (a + 1) (b - 1),
      (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))))
  have htri2 := abs_add_le
    (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)))
    ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ))))
  have htri3 := abs_add_le
    (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ))
    (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)))
  have htri4 := abs_sub (R b / log (b : ℝ)) (R a / log ((a + 1 : ℕ) : ℝ))
  have h160 : 52 / log (a : ℝ) + 52 / log (a : ℝ) + 52 / log (a : ℝ) +
      1 / log (a : ℝ) + 1 / log (a : ℝ) ≤ 160 / log (a : ℝ) := by
    have : 0 ≤ (log (a : ℝ))⁻¹ := by positivity
    ring_nf; linarith
  linarith

/-- Upper bound `∑_{p ≤ N} 1/p ≤ log (log N) + 400` for all `N ≥ 3`. -/
lemma sum_inv_primes_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ log (log (N : ℝ)) + 400 := by
  have hsplit : (Icc 1 N).filter Nat.Prime =
      insert 2 ((Ioc 2 N).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_insert, mem_Ioc]
    constructor
    · rintro ⟨⟨hp1, hpN⟩, hp⟩
      rcases eq_or_lt_of_le hp.two_le with rfl | hgt
      · left; rfl
      · right; exact ⟨⟨hgt, hpN⟩, hp⟩
    · rintro (rfl | ⟨⟨hgt, hpN⟩, hp⟩)
      · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpN⟩, hp⟩
  rw [hsplit, sum_insert (by simp)]
  have hm := mertens_second_Ioc_nat (a := 2) (b := N) le_rfl (by omega)
  rw [abs_le] at hm
  have hlog2_pos : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ log (2 : ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub] at h
    linarith
  have hlog2_le : log (2 : ℝ) ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlogN_pos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hll2 : -log (log (2 : ℝ)) ≤ 1 := by
    have := log_le_sub_one_of_pos (div_pos one_pos hlog2_pos)
    rw [log_div one_ne_zero hlog2_pos.ne', log_one, zero_sub] at this
    have hinv : 1 / log (2 : ℝ) ≤ 2 := by rw [div_le_iff₀ hlog2_pos]; linarith
    linarith
  have hdiv160 : 160 / log (2 : ℝ) ≤ 320 := by
    rw [div_le_iff₀ hlog2_pos]; linarith
  have hlog_div : log (log (N : ℝ) / log (2 : ℝ)) =
      log (log (N : ℝ)) - log (log (2 : ℝ)) :=
    log_div hlogN_pos.ne' hlog2_pos.ne'
  push_cast at hm ⊢
  linarith [hm.2, hlog_div, hll2, hdiv160]

/-! ## Part 2: Elementary Chebyshev `∑_{p^a ≤ z} log(p^a) ≤ 8 z` -/

lemma centralBinom_dvd_prod_primes (n : ℕ) (_hn : 1 ≤ n) :
    ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p ∣ Nat.centralBinom n := by
  refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.1 hp).2.prime) fun p hp => ?_
  have hp_prime : p.Prime := (Finset.mem_filter.1 hp).2
  have hp_lo : n < p := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
  have hp_hi : p ≤ 2 * n := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2
  rw [Nat.centralBinom_eq_two_mul_choose]
  have hdvd_num : p ∣ (2 * n).factorial := hp_prime.dvd_factorial.2 hp_hi
  have hndvd_den : ¬ p ∣ n.factorial := by
    rw [hp_prime.dvd_factorial]; omega
  have hndvd_den2 : ¬ p ∣ n.factorial * n.factorial := by
    intro h; rcases hp_prime.dvd_mul.1 h with h1 | h1 <;> exact hndvd_den h1
  have hmul : (2 * n).choose n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    linarith [mul_assoc ((2 * n).choose n) n.factorial n.factorial]
  rw [← hmul] at hdvd_num
  rcases hp_prime.dvd_mul.1 hdvd_num with h1 | h2
  · exact h1
  · exact absurd h2 hndvd_den2

lemma theta_Ioc_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Ioc n (2 * n)).filter Nat.Prime, log (p : ℝ) ≤ (n : ℝ) * log 4 := by
  have hprod_pos : 0 < ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.pos
  have hdvd := centralBinom_dvd_prod_primes n hn
  have hcb_pos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
  have hle_cb : ∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p ≤ Nat.centralBinom n :=
    Nat.le_of_dvd hcb_pos hdvd
  have hcb_le : Nat.centralBinom n ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
  have hle_R : ((∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast le_trans hle_cb hcb_le
  have hlog_eq : ∑ p ∈ (Ioc n (2 * n)).filter Nat.Prime, log (p : ℝ) =
      log ((∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod fun p hp => by exact_mod_cast (Finset.mem_filter.1 hp).2.pos.ne']
  rw [hlog_eq]
  calc log ((∏ p ∈ (Ioc n (2 * n)).filter Nat.Prime, p : ℕ) : ℝ)
      ≤ log ((4 : ℝ) ^ n) := Real.log_le_log (by exact_mod_cast hprod_pos) hle_R
    _ = (n : ℝ) * log 4 := Real.log_pow 4 n

lemma theta_le (z : ℕ) :
    ∑ p ∈ (Icc 1 z).filter Nat.Prime, log (p : ℝ) ≤ 3 * (z : ℝ) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases hz : z ≤ 1
    · have hempty : (Icc 1 z).filter Nat.Prime = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp
        have := Finset.mem_Icc.1 hp; intro hpr; have := hpr.two_le; omega
      rw [hempty, Finset.sum_empty]; positivity
    · push_neg at hz
      set m := z / 2
      have hm1 : 1 ≤ m := by omega
      have hmz : m < z := by omega
      have hpart : (Icc 1 z).filter Nat.Prime ⊆
          (Icc 1 m).filter Nat.Prime ∪ (Ioc m (2 * m)).filter Nat.Prime ∪
          (if Odd z ∧ z.Prime then {z} else ∅) := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_Icc] at hp
        rw [Finset.mem_union, Finset.mem_union]
        by_cases hpm : p ≤ m
        · left; left; exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp.1.1, hpm⟩, hp.2⟩
        · by_cases hp2m : p ≤ 2 * m
          · left; right; exact Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, hp2m⟩, hp.2⟩
          · right
            have hpz : p = z := by omega
            subst hpz
            have hodd : Odd p := by rw [Nat.odd_iff]; omega
            simp [hodd, hp.2]
      have hlog4 : log (4 : ℝ) ≤ 14 / 10 := by
        have h1 : (4 : ℝ) ≤ Real.exp (14 / 10 : ℝ) := by
          have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 10) 6
          simp [Finset.sum_range_succ, Nat.factorial] at h2
          linarith
        rw [← Real.log_exp (14 / 10 : ℝ)]; exact Real.log_le_log (by norm_num) h1
      have hdisj12 : Disjoint ((Icc 1 m).filter Nat.Prime) ((Ioc m (2 * m)).filter Nat.Prime) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp1).1).2
        have h2 := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp2).1).1
        omega
      have hdisj3 : Disjoint ((Icc 1 m).filter Nat.Prime ∪ (Ioc m (2 * m)).filter Nat.Prime)
          (if Odd z ∧ z.Prime then {z} else ∅) := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        split_ifs at hp2 with h
        · have hpz := Finset.mem_singleton.1 hp2
          subst hpz
          have hodd : p % 2 = 1 := Nat.odd_iff.1 h.1
          rw [Finset.mem_union] at hp1
          rcases hp1 with h1 | h2
          · have := (Finset.mem_Icc.1 (Finset.mem_filter.1 h1).1).2; omega
          · have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1).2; omega
        · simp at hp2
      have hsum_le : ∑ p ∈ (Icc 1 z).filter Nat.Prime, log (p : ℝ) ≤
          (∑ p ∈ (Icc 1 m).filter Nat.Prime, log (p : ℝ)) +
          (∑ p ∈ (Ioc m (2 * m)).filter Nat.Prime, log (p : ℝ)) +
          (if Odd z ∧ z.Prime then log (z : ℝ) else 0) := by
        calc ∑ p ∈ (Icc 1 z).filter Nat.Prime, log (p : ℝ)
            ≤ ∑ p ∈ ((Icc 1 m).filter Nat.Prime ∪ (Ioc m (2 * m)).filter Nat.Prime ∪
                (if Odd z ∧ z.Prime then {z} else ∅)), log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hpart fun p hp _ => by
                apply Real.log_nonneg
                rw [Finset.mem_union, Finset.mem_union] at hp
                rcases hp with (h1 | h2) | h3
                · exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 h1).1).1
                · exact_mod_cast (by have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h2).1).1; omega : 1 ≤ p)
                · split_ifs at h3 with h
                  · rw [Finset.mem_singleton.1 h3]; exact_mod_cast (by omega : 1 ≤ z)
                  · simp at h3
          _ = (∑ p ∈ (Icc 1 m).filter Nat.Prime, log (p : ℝ)) +
                (∑ p ∈ (Ioc m (2 * m)).filter Nat.Prime, log (p : ℝ)) +
                (if Odd z ∧ z.Prime then log (z : ℝ) else 0) := by
              rw [Finset.sum_union hdisj3, Finset.sum_union hdisj12]
              congr 1; split_ifs <;> simp
      have hih := ih m hmz
      have hIoc := theta_Ioc_le m hm1
      have h2m_le : (2 * m : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 2 * m ≤ z by omega)
      -- If z is even, Odd z is false so extra term is 0, and 3*m + 1.4*m = 4.4*m ≤ 2.2*z ≤ 3*z!
      -- If z is odd, z = 2*m + 1, and log z ≤ z * (3 - 2.2) = 0.8 * z for z ≥ 3 (actually log 3 < 1.1, check z = 3: 3*1 + 1.4 + 1.1 = 5.5 ≤ 9)!
      by_cases hodd : Odd z ∧ z.Prime
      · rw [if_pos hodd] at hsum_le
        have hlogz : log (z : ℝ) ≤ 0.8 * (z : ℝ) + 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 0.8 * (z : ℝ) by positivity)
          have he : log (0.8 * (z : ℝ)) = log (0.8 : ℝ) + log (z : ℝ) :=
            Real.log_mul (by norm_num) (by positivity)
          have hl08 : -1 ≤ log (0.8 : ℝ) := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (10 / 8 : ℝ) by norm_num)
            have hinv : -log (0.8 : ℝ) = log (10 / 8 : ℝ) := by
              rw [show (0.8 : ℝ) = (10 / 8 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
            linarith
          linarith
        have hzm : (z : ℝ) = 2 * (m : ℝ) + 1 := by
          have : z = 2 * m + 1 := by rcases hodd.1 with ⟨k, hk⟩; omega
          exact_mod_cast this
        have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        nlinarith
      · rw [if_neg hodd] at hsum_le
        have hm1R : (0 : ℝ) ≤ m := by positivity
        nlinarith

/-! ## Part 3: Dirichlet convolution `h = 1 * g` and Wirsing/Euler bounds -/

/-- Dirichlet convolution `g = h * μ` for completely multiplicative `h`. -/
noncomputable def gConv (h : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, h d * (μ (n / d) : ℂ)

lemma gConv_one (h : ℕ → ℂ) (hh1 : h 1 = 1) : gConv h 1 = 1 := by
  simp [gConv, hh1]

lemma gConv_prime_pow (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
    gConv h (p ^ k) = h (p ^ (k - 1)) * (h p - 1) := by
  rw [gConv, Nat.divisors_prime_pow hp, Finset.sum_map]
  have hsum : ∑ i ∈ Finset.range (k + 1), h (p ^ i) * (μ (p ^ k / p ^ i) : ℂ) =
      h (p ^ k) * (μ 1 : ℂ) + h (p ^ (k - 1)) * (μ p : ℂ) := by
    have hsub : ({k, k - 1} : Finset ℕ) ⊆ Finset.range (k + 1) := by
      intro i hi; rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · have hne : k ≠ k - 1 := by omega
      rw [Finset.sum_pair hne]
      have h1 : p ^ k / p ^ k = 1 := Nat.div_self (pow_pos hp.pos k)
      have h2 : p ^ k / p ^ (k - 1) = p := by
        rw [Nat.pow_div (by omega) hp.pos, show k - (k - 1) = 1 by omega, pow_one]
      rw [h1, h2]
    · intro i hi hi'
      rw [Finset.mem_range] at hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi'
      have hi2 : 2 ≤ k - i := by omega
      rw [Nat.pow_div (by omega) hp.pos]
      have hmu0 : μ (p ^ (k - i)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
        simp [show k - i ≠ 1 by omega]
      simp [hmu0]
  have h1 : ∑ x ∈ Finset.range (k + 1), h (p ^ x) * (μ (p ^ k / p ^ x) : ℂ) =
      h (p ^ k) * (μ 1 : ℂ) + h (p ^ (k - 1)) * (μ p : ℂ) := hsum
  simp only [Function.Embedding.coeFn_mk] at h1 ⊢
  rw [h1, ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]
  have hpk : h (p ^ k) = h (p ^ (k - 1)) * h p := by
    rw [← hmul, ← pow_succ, Nat.sub_add_cancel hk]
  rw [hpk]; push_cast; ring

lemma gConv_mul_coprime (h : ℕ → ℂ) (hmul : ∀ m n, h (m * n) = h m * h n)
    {a b : ℕ} (hcop : Nat.Coprime a b) :
    gConv h (a * b) = gConv h a * gConv h b := by
  simp only [gConv]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hbij : ∑ x ∈ a.divisors ×ˢ b.divisors, h x.1 * (μ (a / x.1) : ℂ) * (h x.2 * (μ (b / x.2) : ℂ)) =
      ∑ d ∈ (a * b).divisors, h d * (μ (a * b / d) : ℂ) := by
    refine Finset.sum_nbij (fun x => x.1 * x.2) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx
      exact Nat.mem_divisors.2 ⟨mul_dvd_mul (Nat.mem_divisors.1 hx.1).1 (Nat.mem_divisors.1 hx.2).1,
        mul_ne_zero (Nat.mem_divisors.1 hx.1).2 (Nat.mem_divisors.1 hx.2).2⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_product] at hx hy
      have h1 : x.1 = y.1 := by
        have hx1 : x.1 ∣ a := (Nat.mem_divisors.1 hx.1).1
        have hy1 : y.1 ∣ a := (Nat.mem_divisors.1 hy.1).1
        have hx2 : x.2 ∣ b := (Nat.mem_divisors.1 hx.2).1
        have hy2 : y.2 ∣ b := (Nat.mem_divisors.1 hy.2).1
        have hc1 : Nat.Coprime x.1 y.2 := hcop.coprime_dvd_left hx1 |>.coprime_dvd_right hy2
        have hc2 : Nat.Coprime y.1 x.2 := hcop.coprime_dvd_left hy1 |>.coprime_dvd_right hx2
        have hd1 : x.1 ∣ y.1 := hc1.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩
        have hd2 : y.1 ∣ x.1 := hc2.dvd_of_dvd_mul_right ⟨y.2, hxy⟩
        exact Nat.dvd_antisymm hd1 hd2
      have h2 : x.2 = y.2 := by
        have hx1 : x.1 ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.1 hx.1).2 (Nat.mem_divisors.1 hx.1).1
        dsimp only at hxy
        rw [h1] at hxy
        exact mul_left_cancel₀ (h1 ▸ hx1) hxy
      exact Prod.ext h1 h2
    · intro d hd
      rcases Nat.mem_divisors.1 hd with ⟨hdvd, hab0⟩
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      refine ⟨(Nat.gcd d a, Nat.gcd d b), Finset.mem_product.2
        ⟨Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right d a, ha0⟩, Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right d b, hb0⟩⟩, ?_⟩
      exact (Nat.Coprime.gcd_mul d hcop).symm.trans (Nat.gcd_eq_left hdvd)
    · intro x hx
      rw [Finset.mem_product] at hx
      have hx1 : x.1 ∣ a := (Nat.mem_divisors.1 hx.1).1
      have hx2 : x.2 ∣ b := (Nat.mem_divisors.1 hx.2).1
      have hdiv : a * b / (x.1 * x.2) = (a / x.1) * (b / x.2) :=
        Nat.mul_div_mul_comm hx1 hx2
      have hcop' : Nat.Coprime (a / x.1) (b / x.2) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hx1)).coprime_dvd_right (Nat.div_dvd_of_dvd hx2)
      rw [hmul, hdiv, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop']
      push_cast; ring
  exact hbij.symm

lemma sum_divisors_gConv (h : ℕ → ℂ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, gConv h d = h n := by
  have h1 : ∑ d ∈ n.divisors, gConv h d =
      ∑ k ∈ n.divisors, h k * ∑ m ∈ (n / k).divisors, (μ m : ℂ) := by
    simp only [gConv]
    -- Standard Möbius inversion on divisors of n
    have hpair : ∑ d ∈ n.divisors, ∑ k ∈ d.divisors, h k * (μ (d / k) : ℂ) =
        ∑ k ∈ n.divisors, ∑ m ∈ (n / k).divisors, h k * (μ m : ℂ) := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij (fun x => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma] at hx ⊢
        have hdn := Nat.mem_divisors.1 hx.1
        have hkd := Nat.mem_divisors.1 hx.2
        have hdiv_dvd : x.1 / x.2 ∣ n / x.2 := by
          rcases hdn.1 with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have hk0 : 0 < x.2 := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hkd.2 hkd.1)
          have h1 : x.2 * (x.1 / x.2 * c) = x.2 * (n / x.2) := by
            rw [← mul_assoc, Nat.mul_div_cancel' hkd.1, ← hc, Nat.mul_div_cancel' (dvd_trans hkd.1 hdn.1)]
          exact (mul_left_cancel₀ hk0.ne' h1).symm
        refine ⟨Nat.mem_divisors.2 ⟨dvd_trans hkd.1 hdn.1, hdn.2⟩,
          Nat.mem_divisors.2 ⟨hdiv_dvd, ?_⟩⟩
        have hk0 : x.2 ≠ 0 := ne_zero_of_dvd_ne_zero hkd.2 hkd.1
        exact (Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_trans hkd.1 hdn.1)) (Nat.pos_of_ne_zero hk0)).ne'
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_sigma] at hx hy
        have h2 : x.2 = y.2 := congrArg Sigma.fst hxy
        have h1 : x.1 / x.2 = y.1 / y.2 := by simpa [h2] using congrArg Sigma.snd hxy
        have hkd1 : x.2 ∣ x.1 := (Nat.mem_divisors.1 hx.2).1
        have hkd2 : y.2 ∣ y.1 := (Nat.mem_divisors.1 hy.2).1
        have hfst : x.1 = y.1 := by
          rw [← Nat.mul_div_cancel' hkd1, ← Nat.mul_div_cancel' hkd2, h1, h2]
        exact Sigma.ext hfst (heq_of_eq h2)
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_sigma] at hy
        have hkn : y.1 ∣ n := (Nat.mem_divisors.1 hy.1).1
        have hmnk : y.2 ∣ n / y.1 := (Nat.mem_divisors.1 hy.2).1
        have hk0 : 0 < y.1 := Nat.pos_of_dvd_of_pos hkn (by omega)
        have hm0 : 0 < y.2 := Nat.pos_of_dvd_of_pos hmnk (Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hk0)
        refine ⟨⟨y.1 * y.2, y.1⟩, Finset.mem_sigma.2
          ⟨Nat.mem_divisors.2 ⟨?_, by omega⟩, Nat.mem_divisors.2 ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hk0 hm0).ne'⟩⟩, ?_⟩
        · rcases hmnk with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have := Nat.mul_div_cancel' hkn
          rw [hc] at this; linarith
        · simp [Nat.mul_div_cancel_left y.2 hk0]
      · intro x _; rfl
    rw [hpair]
    refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  rw [Finset.sum_eq_single n]
  · rw [Nat.div_self (by omega)]; simp
  · intro k hk hkn
    have hkd : k ∣ n := (Nat.mem_divisors.1 hk).1
    have hdiv_gt : 1 < n / k := by
      have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
      have hlt : k < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hkd) hkn
      have hmul : k * (n / k) = n := Nat.mul_div_cancel' hkd
      nlinarith
    have hmu0 : ∑ m ∈ (n / k).divisors, (μ m : ℤ) = 0 := by
      have h := ArithmeticFunction.moebius_mul_coe_zeta
      have hval := congr_fun (congr_arg DFunLike.coe h) (n / k)
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, show n / k ≠ 1 by omega, ite_false] at hval
      have hsum : ∑ x ∈ (n / k).divisorsAntidiagonal, μ x.1 * ↑(if x.2 = 0 then (0 : ℕ) else 1) =
          ∑ m ∈ (n / k).divisors, μ m := by
        rw [← Nat.sum_divisorsAntidiagonal (f := fun a _ => μ a)]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx2 : x.2 ≠ 0 := by
          intro h0; have := (Nat.mem_divisorsAntidiagonal.1 hx).1; rw [h0, mul_zero] at this; omega
        simp [hx2]
      rw [← hsum]; exact hval
    have hcast : (∑ m ∈ (n / k).divisors, (μ m : ℂ)) = ((∑ m ∈ (n / k).divisors, (μ m : ℤ) : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hcast, hmu0, Int.cast_zero, mul_zero]
  · intro h; exact absurd (Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩) h

lemma sum_h_eq_sum_gConv_floor (h : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, h n = ∑ d ∈ Finset.Icc 1 N, gConv h d * ((N / d : ℕ) : ℂ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 N, h n = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, gConv h d :=
    Finset.sum_congr rfl fun n hn => (sum_divisors_gConv h n (Finset.mem_Icc.1 hn).1).symm
  rw [h1]
  have hswap : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, gConv h d =
      ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => d ∣ n), gConv h d := by
    have hL : ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, gConv h d =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then gConv h d else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.1 hn).2
      have hsub : n.divisors ⊆ Finset.Icc 1 N := fun d hd => by
        rcases Nat.mem_divisors.1 hd with ⟨hdn, hn0⟩
        exact Finset.mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos hdn (by omega), le_trans (Nat.le_of_dvd (by omega) hdn) hnN⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun d hd => by rw [if_pos (Nat.mem_divisors.1 hd).1]
      · intro d _ hd'
        have hndvd : ¬ d ∣ n := fun h => hd' (Nat.mem_divisors.2 ⟨h, by omega⟩)
        rw [if_neg hndvd]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_filter]
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hd0 : 0 < d := (Finset.mem_Icc.1 hd).1
  have hcard : ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    have heq : (Finset.Icc 1 N).filter (fun n => d ∣ n) = (Finset.Icc 1 (N / d)).image (fun k => d * k) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
        exact ⟨k, ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * k), (Nat.le_div_iff_mul_le hd0).2 (by linarith)⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd0 hk1, by have := (Nat.le_div_iff_mul_le hd0).1 hkN; linarith⟩, dvd_mul_right d k⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => mul_left_cancel₀ hd0.ne' hab), Nat.card_Icc]
    exact Nat.add_sub_cancel _ _
  exact_mod_cast hcard

/-- Euler-product upper bound: `∑_{m ≤ N} ‖g(m)‖ / m ≤ exp(2 + ∑_{p ≤ N} ‖1 - h p‖ / p)`. -/
lemma sum_norm_gConv_div_le (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ) ≤
      Real.exp (2 + ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, ‖1 - h p‖ / (p : ℝ)) := by
  set P := (Finset.Icc 1 N).filter Nat.Prime
  set K := N + 1
  let phi : ℕ → (P → Fin K) := fun m p => ⟨min (m.factorization p.1) (K - 1), by omega⟩
  have hphi_prod : ∀ m ∈ Finset.Icc 1 N, ∏ p : P, (p.1 : ℕ) ^ (phi m p).1 = m := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.1 hm).2
    have hfac_lt : ∀ p : P, m.factorization p.1 ≤ K - 1 := fun p => by
      have hp : p.1.Prime := (Finset.mem_filter.1 p.2).2
      have hle_m : m.factorization p.1 ≤ m :=
        le_trans (Nat.lt_pow_self hp.one_lt).le (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p.1))
      omega
    have heq : ∏ p : P, (p.1 : ℕ) ^ (phi m p).1 = ∏ p ∈ P, p ^ m.factorization p := by
      rw [← Finset.prod_coe_sort P (fun p => p ^ m.factorization p)]
      refine Finset.prod_congr rfl fun p _ => by simp [phi, Nat.min_eq_left (hfac_lt p)]
    rw [heq]
    have hsub : m.primeFactors ⊆ P := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpr.pos, le_trans (Nat.le_of_dvd (by omega) hdvd) hmN⟩, hpr⟩
    rw [← Finset.prod_subset hsub]
    · have hprod := Nat.factorization_prod_pow_eq_self (by omega : m ≠ 0)
      rw [Finsupp.prod, Nat.support_factorization] at hprod
      exact hprod
    · intro p _ hp'
      have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
      rw [h0, pow_zero]
  have hphi_inj : Set.InjOn phi (Finset.Icc 1 N) := fun a ha b hb hab => by
    rw [← hphi_prod a ha, ← hphi_prod b hb, hab]
  have hg_prod : ∀ m ∈ Finset.Icc 1 N,
      ‖gConv h m‖ / (m : ℝ) ≤ ∏ p : P, (if (phi m p).1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ (phi m p).1) := by
    intro m hm
    have hprod_eq : gConv h (∏ p : P, p.1 ^ (phi m p).1) = ∏ p : P, gConv h (p.1 ^ (phi m p).1) := by
      have hcop : Pairwise fun a b : P => Nat.Coprime (a.1 ^ (phi m a).1) (b.1 ^ (phi m b).1) := by
        intro a b hab
        have hne : a.1 ≠ b.1 := fun heq => hab (Subtype.ext heq)
        exact ((Nat.coprime_primes (Finset.mem_filter.1 a.2).2 (Finset.mem_filter.1 b.2).2).2 hne).pow _ _
      -- Induction over Finset.univ : Finset P
      have hind : ∀ s : Finset P, gConv h (∏ p ∈ s, p.1 ^ (phi m p).1) = ∏ p ∈ s, gConv h (p.1 ^ (phi m p).1) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [gConv_one h hh1]
        | @insert q s hq ih =>
          rw [Finset.prod_insert hq, Finset.prod_insert hq, ← ih]
          refine gConv_mul_coprime h hmul (Nat.Coprime.prod_right fun r hr => ?_)
          exact hcop (fun heq => hq (heq ▸ hr))
      exact hind Finset.univ
    conv_lhs => rw [← hphi_prod m hm, hprod_eq, norm_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    by_cases hk : (phi m p).1 = 0
    · rw [hk, pow_zero, gConv_one h hh1, norm_one, Nat.cast_one, div_one, if_pos rfl]
    · rw [if_neg hk]
      have hk1 : 1 ≤ (phi m p).1 := by omega
      have hpr : p.1.Prime := (Finset.mem_filter.1 p.2).2
      rw [gConv_prime_pow h hh1 hmul p.1 hpr (phi m p).1 hk1, norm_mul, norm_sub_rev]
      have h1 : ‖h (p.1 ^ ((phi m p).1 - 1))‖ ≤ 1 := hb _
      have h2 : ‖h (p.1 ^ ((phi m p).1 - 1))‖ * ‖1 - h p.1‖ ≤ ‖1 - h p.1‖ := by
        nlinarith [norm_nonneg (1 - h p.1)]
      push_cast; gcongr
  have hstep1 : ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ) ≤
      ∑ a : P → Fin K, ∏ p : P, (if (a p).1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ (a p).1) := by
    calc ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)
        ≤ ∑ m ∈ Finset.Icc 1 N, ∏ p : P, (if (phi m p).1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ (phi m p).1) :=
          Finset.sum_le_sum hg_prod
      _ = ∑ a ∈ (Finset.Icc 1 N).image phi,
            ∏ p : P, (if (a p).1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ (a p).1) := by
          rw [Finset.sum_image (fun x hx y hy hxy => hphi_inj hx hy hxy)]
      _ ≤ ∑ a : P → Fin K, ∏ p : P, (if (a p).1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ (a p).1) :=
          Finset.sum_le_univ_sum_of_nonneg fun a => Finset.prod_nonneg fun p _ => by split_ifs <;> positivity
  have hps : (∑ a : P → Fin K, ∏ p : P, (if (a p).1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ (a p).1)) =
      ∏ p : P, ∑ k : Fin K, (if k.1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k.1) :=
    (Fintype.prod_sum (fun (p : P) (k : Fin K) => if k.1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k.1)).symm
  rw [hps] at hstep1
  refine hstep1.trans ?_
  have hsingle : ∀ p : P,
      ∑ k : Fin K, (if k.1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k.1) ≤
        Real.exp (‖1 - h p.1‖ / (p.1 : ℝ) + 2 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1))) := by
    intro p
    have hpr : p.1.Prime := (Finset.mem_filter.1 p.2).2
    have hp2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast hpr.two_le
    have h1 : ∑ k : Fin K, (if k.1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k.1) =
        ∑ k ∈ Finset.range K, (if k = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k) :=
      Fin.sum_univ_eq_sum_range (fun k : ℕ => if k = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k) K
    rw [h1, Finset.sum_range_succ']
    simp only [ite_true, Nat.succ_ne_zero, ite_false]
    have hgeom : ∑ k ∈ Finset.range N, ‖1 - h p.1‖ / (p.1 : ℝ) ^ (k + 1) ≤
        ‖1 - h p.1‖ / ((p.1 : ℝ) - 1) := by
      have hterm : ∀ k ∈ Finset.range N, ‖1 - h p.1‖ / (p.1 : ℝ) ^ (k + 1) =
          (‖1 - h p.1‖ / (p.1 : ℝ)) * ((1 / (p.1 : ℝ)) ^ k) := by
        intro k _; rw [pow_succ', one_div, inv_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hr : (1 / (p.1 : ℝ)) ≠ 1 := by
        intro heq; have : (1 : ℝ) = (p.1 : ℝ) := by field_simp at heq; linarith
        linarith
      rw [geom_sum_eq hr]
      have hden : (1 : ℝ) - 1 / (p.1 : ℝ) = ((p.1 : ℝ) - 1) / (p.1 : ℝ) := by field_simp
      have hle1 : ((1 / (p.1 : ℝ)) ^ N - 1) / (1 / (p.1 : ℝ) - 1) ≤ 1 / (1 - 1 / (p.1 : ℝ)) := by
        have heq : ((1 / (p.1 : ℝ)) ^ N - 1) / (1 / (p.1 : ℝ) - 1) =
            (1 - (1 / (p.1 : ℝ)) ^ N) / (1 - 1 / (p.1 : ℝ)) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [heq]
        have hpos : 0 < 1 - 1 / (p.1 : ℝ) := by rw [hden]; exact div_pos (by linarith) (by linarith)
        have hnn : 0 ≤ (1 / (p.1 : ℝ)) ^ N := by positivity
        gcongr; linarith
      calc (‖1 - h p.1‖ / (p.1 : ℝ)) * (((1 / (p.1 : ℝ)) ^ N - 1) / (1 / (p.1 : ℝ) - 1))
          ≤ (‖1 - h p.1‖ / (p.1 : ℝ)) * (1 / (1 - 1 / (p.1 : ℝ))) := by gcongr
        _ = ‖1 - h p.1‖ / ((p.1 : ℝ) - 1) := by rw [hden]; field_simp
    have hsplit : ‖1 - h p.1‖ / ((p.1 : ℝ) - 1) =
        ‖1 - h p.1‖ / (p.1 : ℝ) + ‖1 - h p.1‖ / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) := by
      have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
      have hp1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hnorm2 : ‖1 - h p.1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hb p.1])
    have hle_sum : 1 + ∑ k ∈ Finset.range N, ‖1 - h p.1‖ / (p.1 : ℝ) ^ (k + 1) ≤
        1 + (‖1 - h p.1‖ / (p.1 : ℝ) + 2 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1))) := by
      have : ‖1 - h p.1‖ / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) ≤ 2 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)) := by
        have : 0 < (p.1 : ℝ) * ((p.1 : ℝ) - 1) := by nlinarith
        gcongr
      linarith
    have hexp_ge := Real.add_one_le_exp (‖1 - h p.1‖ / (p.1 : ℝ) + 2 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1)))
    linarith
  calc ∏ p : P, ∑ k : Fin K, (if k.1 = 0 then (1 : ℝ) else ‖1 - h p.1‖ / (p.1 : ℝ) ^ k.1)
      ≤ ∏ p : P, Real.exp (‖1 - h p.1‖ / (p.1 : ℝ) + 2 / ((p.1 : ℝ) * ((p.1 : ℝ) - 1))) :=
        Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun p _ => hsingle p
    _ = Real.exp (∑ p ∈ P, (‖1 - h p‖ / (p : ℝ) + 2 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
        rw [← Real.exp_sum, ← Finset.sum_coe_sort P]
    _ ≤ Real.exp (2 + ∑ p ∈ P, ‖1 - h p‖ / (p : ℝ)) := by
        apply Real.exp_le_exp.2
        rw [Finset.sum_add_distrib]
        have htail : ∑ p ∈ P, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
          have hsub : P ⊆ Finset.Icc 2 N := fun p hp =>
            Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hp).2.two_le, (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2⟩
          calc ∑ p ∈ P, (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
              ≤ ∑ n ∈ Finset.Icc 2 N, (2 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => by
                  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
                  have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
                  positivity
            _ = 2 * ∑ n ∈ Finset.Icc 2 N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn => ?_
                have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
                have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
                rw [hcast]
                have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
                have hn1 : (n : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
                  linarith
                field_simp; ring
            _ ≤ 2 * 1 := by
                gcongr
                by_cases hN2 : 2 ≤ N
                · have htel : ∀ m : ℕ, 2 ≤ m → ∑ n ∈ Finset.Icc 2 m, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 - 1 / (m : ℝ) := by
                    intro m hm
                    induction m, hm using Nat.le_induction with
                    | base => norm_num
                    | succ k hk ih =>
                      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                      rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
                  rw [htel N hN2]; linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
                · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
            _ = 2 := mul_one 2
        linarith

/-! ### Part 4: Wirsing/Chebyshev bound on `∑ ‖g(d)‖`, Lipschitz bound, Abel summation, and main proof -/

lemma norm_gConv_prime_pow_le (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ‖gConv h (p ^ k)‖ ≤ 2 := by
  rw [gConv_prime_pow h hh1 hmul p hp k hk, norm_mul]
  have h1 : ‖h (p ^ (k - 1))‖ ≤ 1 := hb _
  have h2 : ‖h p - 1‖ ≤ 2 := by
    calc ‖h p - 1‖ ≤ ‖h p‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hb p) (by simp)
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (h (p ^ (k - 1))), norm_nonneg (h p - 1)]

/-- Elementary bound `log x ≤ 4 * x^(1/4)` for all `x ≥ 1`. -/
lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) := by
    have := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hx0 _)] at this
    linarith
  rw [Real.log_rpow hx0] at h1
  linarith

/-- Elementary bound `∑_{p^k ≤ z, k ≥ 1} k log p ≤ 35 * z` for all `z : ℕ`. -/
lemma sum_prime_pow_log_le (z : ℕ) :
    ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
      ∑ k ∈ (Finset.Icc 1 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) ≤
      35 * (z : ℝ) := by
  by_cases hz : z ≤ 1
  · have hempty : (Finset.Icc 1 z).filter Nat.Prime = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro p hp hpr
      have := (Finset.mem_Icc.1 hp).2; have := hpr.two_le; omega
    rw [hempty, Finset.sum_empty]; positivity
  · push_neg at hz
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    have hz0 : (0 : ℝ) < (z : ℝ) := by linarith
    -- Split each inner sum into k = 1 and k ≥ 2
    have hsplit : ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
        ∑ k ∈ (Finset.Icc 1 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) ≤
          Real.log (p : ℝ) +
          ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) := by
      intro p hp
      have hpz : p ≤ z := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2
      have hsub : (Finset.Icc 1 z).filter (fun k => p ^ k ≤ z) ⊆
          insert 1 ((Finset.Icc 2 z).filter (fun k => p ^ k ≤ z)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hk ⊢
        rcases eq_or_lt_of_le hk.1.1 with rfl | hk2
        · left; rfl
        · right; exact ⟨⟨hk2, hk.1.2⟩, hk.2⟩
      calc ∑ k ∈ (Finset.Icc 1 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ)
          ≤ ∑ k ∈ insert 1 ((Finset.Icc 2 z).filter (fun k => p ^ k ≤ z)), (k : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by
              have hpr := (Finset.mem_filter.1 hp).2
              have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
              exact mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hp1)
        _ = Real.log (p : ℝ) +
            ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) := by
            rw [Finset.sum_insert (by simp)]
            simp
    calc ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
            ∑ k ∈ (Finset.Icc 1 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
            (Real.log (p : ℝ) +
             ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ)) :=
          Finset.sum_le_sum hsplit
      _ = (∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime, Real.log (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
            ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_add_distrib
      _ ≤ 3 * (z : ℝ) + 32 * (z : ℝ) := by
          apply add_le_add (theta_le z)
          -- Only primes p ≤ Nat.sqrt z have any k ≥ 2 with p^k ≤ z
          have hzero : ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
              p ∉ Finset.Icc 1 (Nat.sqrt z) →
              ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) = 0 := by
            intro p hp hnot
            rw [Finset.sum_eq_zero]; intro k hk
            exfalso
            have hk2 : 2 ≤ k := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1
            have hpk : p ^ k ≤ z := (Finset.mem_filter.1 hk).2
            have hp1 : 1 ≤ p := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
            have hpsq : p * p ≤ z := le_trans (by rw [← sq]; exact Nat.pow_le_pow_right hp1 hk2) hpk
            have hple : p ≤ Nat.sqrt z := Nat.le_sqrt.2 hpsq
            exact hnot (Finset.mem_Icc.2 ⟨hp1, hple⟩)
          have hsub_sq : ((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z)) ⊆
              Finset.Icc 1 (Nat.sqrt z) := fun p hp => (Finset.mem_filter.1 hp).2
          have hsum_eq : ∑ p ∈ (Finset.Icc 1 z).filter Nat.Prime,
              ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) =
              ∑ p ∈ ((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z)),
              ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) := by
            symm
            exact Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot =>
              hzero p hp (fun hmem => hnot (Finset.mem_filter.2 ⟨hp, hmem⟩))
          rw [hsum_eq]
          -- Each inner sum has at most 2 * log z terms, each ≤ log z
          have hinner : ∀ p ∈ ((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z)),
              ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ) ≤
                2 * (Real.log (z : ℝ)) ^ 2 := by
            intro p hp
            have hpr : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
            have hp2 : 2 ≤ p := hpr.two_le
            have hterm : ∀ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z),
                (k : ℝ) * Real.log (p : ℝ) ≤ Real.log (z : ℝ) := by
              intro k hk
              have hpk : ((p ^ k : ℕ) : ℝ) ≤ (z : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hk).2
              have hpk0 : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by positivity
              calc (k : ℝ) * Real.log (p : ℝ) = Real.log (((p ^ k : ℕ) : ℝ)) := by
                    rw [Nat.cast_pow, Real.log_pow]
                _ ≤ Real.log (z : ℝ) := Real.log_le_log hpk0 hpk
            have hcard : (((Finset.Icc 2 z).filter (fun k => p ^ k ≤ z)).card : ℝ) ≤ 2 * Real.log (z : ℝ) := by
              have hsubk : (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z) ⊆
                  Finset.Icc 1 ⌊2 * Real.log (z : ℝ)⌋₊ := by
                intro k hk
                have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hk).1).1; omega
                have h2k : (2 : ℝ) ^ k ≤ (z : ℝ) := by
                  have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
                  exact_mod_cast le_trans h1 (Finset.mem_filter.1 hk).2
                have hlog2k : (k : ℝ) * Real.log 2 ≤ Real.log (z : ℝ) := by
                  rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2k
                have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
                have hkle : (k : ℝ) ≤ 2 * Real.log (z : ℝ) := by nlinarith
                exact Finset.mem_Icc.2 ⟨hk1, (Nat.le_floor_iff (by positivity)).2 hkle⟩
              have hc1 : ((Finset.Icc 2 z).filter (fun k => p ^ k ≤ z)).card ≤ ⌊2 * Real.log (z : ℝ)⌋₊ := by
                have := Finset.card_le_card hsubk; simpa [Nat.card_Icc] using this
              exact (Nat.cast_le.2 hc1).trans (Nat.floor_le (by positivity))
            calc ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ)
                ≤ ∑ _k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), Real.log (z : ℝ) :=
                  Finset.sum_le_sum hterm
              _ = (((Finset.Icc 2 z).filter (fun k => p ^ k ≤ z)).card : ℝ) * Real.log (z : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * Real.log (z : ℝ)) * Real.log (z : ℝ) :=
                  mul_le_mul_of_nonneg_right hcard (Real.log_nonneg hz1)
              _ = 2 * (Real.log (z : ℝ)) ^ 2 := by ring
          have hcard_p : ((((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z))).card : ℝ) ≤
              Real.sqrt (z : ℝ) := by
            have hc := Finset.card_le_card hsub_sq
            simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
            have hsq_le : ((Nat.sqrt z : ℕ) : ℝ) ≤ Real.sqrt (z : ℝ) := by
              rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
              exact_mod_cast Nat.sqrt_le z
            exact (Nat.cast_le.2 hc).trans hsq_le
          have hlog4 := log_le_four_rpow_quarter hz1
          have hlog_sq : (Real.log (z : ℝ)) ^ 2 ≤ 16 * Real.sqrt (z : ℝ) := by
            have hrpow : ((z : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (z : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz0.le]
              norm_num
            have hnn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg hz1
            nlinarith [sq_nonneg (4 * (z : ℝ) ^ (1 / 4 : ℝ) - Real.log (z : ℝ))]
          calc ∑ p ∈ ((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z)),
                  ∑ k ∈ (Finset.Icc 2 z).filter (fun k => p ^ k ≤ z), (k : ℝ) * Real.log (p : ℝ)
              ≤ ∑ _p ∈ ((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z)),
                  (2 * (Real.log (z : ℝ)) ^ 2) := Finset.sum_le_sum hinner
            _ = ((((Finset.Icc 1 z).filter Nat.Prime).filter (fun p => p ∈ Finset.Icc 1 (Nat.sqrt z))).card : ℝ) *
                  (2 * (Real.log (z : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ Real.sqrt (z : ℝ) * (2 * (16 * Real.sqrt (z : ℝ))) := by
                  gcongr
            _ = 32 * (Real.sqrt (z : ℝ) * Real.sqrt (z : ℝ)) := by ring
            _ = 32 * (z : ℝ) := by rw [Real.mul_self_sqrt hz0.le]
      _ = 35 * (z : ℝ) := by ring

/-- Wirsing/Chebyshev bound: `∑_{d ≤ N} ‖g(d)‖ log d ≤ 70 * N * ∑_{m ≤ N} ‖g(m)‖ / m`. -/
lemma sum_norm_gConv_log_le (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖ * Real.log (d : ℝ) ≤
      70 * (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ) := by
  -- Decompose log d = ∑_{p ∈ d.primeFactors} (d.factorization p) * log p
  have hlog_d : ∀ d ∈ Finset.Icc 1 N,
      ‖gConv h d‖ * Real.log (d : ℝ) =
      ∑ p ∈ d.primeFactors,
        ‖gConv h (p ^ d.factorization p)‖ * ‖gConv h (d / p ^ d.factorization p)‖ *
          ((d.factorization p : ℝ) * Real.log (p : ℝ)) := by
    intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.1 hd).1; omega
    have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      (Nat.factorization_prod_pow_eq_self hd0).symm
    have hlog : Real.log (d : ℝ) = ∑ p ∈ d.primeFactors, (d.factorization p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [hprod]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact_mod_cast pow_ne_zero _ hpr.ne_zero
    rw [hlog, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
    have hcop : Nat.Coprime (p ^ d.factorization p) (d / p ^ d.factorization p) :=
      (Nat.coprime_ordCompl hpr hd0).pow_left _
    have hmul_d : d = p ^ d.factorization p * (d / p ^ d.factorization p) :=
      (Nat.mul_div_cancel' hdvd).symm
    have hg : gConv h d = gConv h (p ^ d.factorization p) * gConv h (d / p ^ d.factorization p) := by
      conv_lhs => rw [hmul_d]
      exact gConv_mul_coprime h hmul hcop
    rw [hg, norm_mul]
  rw [Finset.sum_congr rfl hlog_d]
  -- Bound each term using ‖g(p^k)‖ ≤ 2 and inject (d, p) ↦ (m = d / p^k, p, k = d.factorization p)
  have hstep1 : ∑ d ∈ Finset.Icc 1 N, ∑ p ∈ d.primeFactors,
      ‖gConv h (p ^ d.factorization p)‖ * ‖gConv h (d / p ^ d.factorization p)‖ *
        ((d.factorization p : ℝ) * Real.log (p : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ *
        ∑ p ∈ (Finset.Icc 1 (N / m)).filter Nat.Prime,
          ∑ k ∈ (Finset.Icc 1 (N / m)).filter (fun k => p ^ k ≤ N / m),
            2 * ((k : ℝ) * Real.log (p : ℝ)) := by
    -- Express LHS as a sum over sigma type S_L and RHS as a sum over sigma type S_R
    let SL := (Finset.Icc 1 N).sigma (fun d => d.primeFactors)
    let SR := (Finset.Icc 1 N).sigma (fun m =>
      ((Finset.Icc 1 (N / m)).filter Nat.Prime).sigma (fun p =>
        (Finset.Icc 1 (N / m)).filter (fun k => p ^ k ≤ N / m)))
    have hLHS_eq : ∑ d ∈ Finset.Icc 1 N, ∑ p ∈ d.primeFactors,
        ‖gConv h (p ^ d.factorization p)‖ * ‖gConv h (d / p ^ d.factorization p)‖ *
          ((d.factorization p : ℝ) * Real.log (p : ℝ)) =
        ∑ x ∈ SL, ‖gConv h (x.2 ^ x.1.factorization x.2)‖ *
          ‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
            ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)) :=
      Finset.sum_sigma' (Finset.Icc 1 N) (fun d => d.primeFactors)
        (fun d p => ‖gConv h (p ^ d.factorization p)‖ * ‖gConv h (d / p ^ d.factorization p)‖ *
          ((d.factorization p : ℝ) * Real.log (p : ℝ)))
    rw [hLHS_eq]
    have hRHS_eq : ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ *
        ∑ p ∈ (Finset.Icc 1 (N / m)).filter Nat.Prime,
          ∑ k ∈ (Finset.Icc 1 (N / m)).filter (fun k => p ^ k ≤ N / m),
            2 * ((k : ℝ) * Real.log (p : ℝ)) =
        ∑ x ∈ SR, ‖gConv h x.1‖ * (2 * ((x.2.2 : ℝ) * Real.log (x.2.1 : ℝ))) := by
      simp only [SR, Finset.sum_sigma', Finset.mul_sum]
    rw [hRHS_eq]
    let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
      fun x => ⟨x.1 / x.2 ^ x.1.factorization x.2, ⟨x.2, x.1.factorization x.2⟩⟩
    have hf_maps : ∀ x ∈ SL, f x ∈ SR := by
      intro x hx
      rcases Finset.mem_sigma.1 hx with ⟨hd, hp⟩
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.1 hd).1
      have hdN : x.1 ≤ N := (Finset.mem_Icc.1 hd).2
      have hpr : x.2.Prime := Nat.prime_of_mem_primeFactors hp
      have hk1 : 1 ≤ x.1.factorization x.2 := Nat.Prime.factorization_pos_of_dvd hpr (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
      have hdvd : x.2 ^ x.1.factorization x.2 ∣ x.1 := Nat.ordProj_dvd x.1 x.2
      have hm_mul : x.1 / x.2 ^ x.1.factorization x.2 * x.2 ^ x.1.factorization x.2 = x.1 :=
        Nat.div_mul_cancel hdvd
      have hm1 : 1 ≤ x.1 / x.2 ^ x.1.factorization x.2 := by
        rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
        intro h0
        rw [h0, zero_mul] at hm_mul; omega
      have hmN : x.1 / x.2 ^ x.1.factorization x.2 ≤ N := le_trans (Nat.div_le_self _ _) hdN
      have hpk_le : x.2 ^ x.1.factorization x.2 ≤ N / (x.1 / x.2 ^ x.1.factorization x.2) :=
        (Nat.le_div_iff_mul_le hm1).2 (by rw [mul_comm, hm_mul]; exact hdN)
      have hp_le : x.2 ≤ N / (x.1 / x.2 ^ x.1.factorization x.2) :=
        le_trans (le_self_pow₀ hpr.one_lt.le (by omega)) hpk_le
      have hk_le : x.1.factorization x.2 ≤ N / (x.1 / x.2 ^ x.1.factorization x.2) :=
        le_trans (le_trans (Nat.lt_pow_self hpr.one_lt).le hpk_le) le_rfl
      refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hm1, hmN⟩, ?_⟩
      refine Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpr.one_lt.le, hp_le⟩, hpr⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hk1, hk_le⟩, hpk_le⟩
    have hf_inj : ∀ x ∈ SL, ∀ y ∈ SL, f x = f y → x = y := by
      intro x hx y hy hxy
      have hm_eq : x.1 / x.2 ^ x.1.factorization x.2 = y.1 / y.2 ^ y.1.factorization y.2 :=
        congrArg Sigma.fst hxy
      have h2_eq : (⟨x.2, x.1.factorization x.2⟩ : Σ _ : ℕ, ℕ) = ⟨y.2, y.1.factorization y.2⟩ := by
        have := eq_of_heq (Sigma.mk.inj_iff.1 hxy).2
        exact this
      have hp_eq : x.2 = y.2 := congrArg Sigma.fst h2_eq
      have hk_eq : x.1.factorization x.2 = y.1.factorization y.2 := by
        exact eq_of_heq (Sigma.mk.inj_iff.1 h2_eq).2
      have hd1 : x.1 = x.1 / x.2 ^ x.1.factorization x.2 * x.2 ^ x.1.factorization x.2 :=
        (Nat.div_mul_cancel (Nat.ordProj_dvd x.1 x.2)).symm
      have hd2 : y.1 = y.1 / y.2 ^ y.1.factorization y.2 * y.2 ^ y.1.factorization y.2 :=
        (Nat.div_mul_cancel (Nat.ordProj_dvd y.1 y.2)).symm
      have hd_eq : x.1 = y.1 := by rw [hd1, hd2, hm_eq, hk_eq, hp_eq]
      cases x; cases y; simp only at hd_eq hp_eq; subst hd_eq; subst hp_eq; rfl
    have hle_pt : ∀ x ∈ SL,
        ‖gConv h (x.2 ^ x.1.factorization x.2)‖ * ‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
          ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)) ≤
        ‖gConv h (f x).1‖ * (2 * (((f x).2.2 : ℝ) * Real.log ((f x).2.1 : ℝ))) := by
      intro x hx
      rcases Finset.mem_sigma.1 hx with ⟨hd, hp⟩
      have hd1 : 1 ≤ x.1 := (Finset.mem_Icc.1 hd).1
      have hpr : x.2.Prime := Nat.prime_of_mem_primeFactors hp
      have hk1 : 1 ≤ x.1.factorization x.2 := Nat.Prime.factorization_pos_of_dvd hpr (by omega)
        (Nat.dvd_of_mem_primeFactors hp)
      have hg2 : ‖gConv h (x.2 ^ x.1.factorization x.2)‖ ≤ 2 :=
        norm_gConv_prime_pow_le h hh1 hmul hb hpr hk1
      have hlog0 : 0 ≤ Real.log (x.2 : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hnn : 0 ≤ ‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
          ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ)) := by positivity
      dsimp only [f]
      calc ‖gConv h (x.2 ^ x.1.factorization x.2)‖ * ‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
            ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ))
          = ‖gConv h (x.2 ^ x.1.factorization x.2)‖ *
            (‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
              ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ))) := by ring
        _ ≤ 2 * (‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
              ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ))) :=
            mul_le_mul_of_nonneg_right hg2 hnn
        _ = ‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
              (2 * ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ))) := by ring
    calc ∑ x ∈ SL, ‖gConv h (x.2 ^ x.1.factorization x.2)‖ *
            ‖gConv h (x.1 / x.2 ^ x.1.factorization x.2)‖ *
              ((x.1.factorization x.2 : ℝ) * Real.log (x.2 : ℝ))
        ≤ ∑ x ∈ SL, ‖gConv h (f x).1‖ * (2 * (((f x).2.2 : ℝ) * Real.log ((f x).2.1 : ℝ))) :=
          Finset.sum_le_sum hle_pt
      _ = ∑ y ∈ SL.image f, ‖gConv h y.1‖ * (2 * ((y.2.2 : ℝ) * Real.log (y.2.1 : ℝ))) :=
          (Finset.sum_image (f := fun y : (Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
            ‖gConv h y.1‖ * (2 * ((y.2.2 : ℝ) * Real.log (y.2.1 : ℝ)))) hf_inj).symm
      _ ≤ ∑ y ∈ SR, ‖gConv h y.1‖ * (2 * ((y.2.2 : ℝ) * Real.log (y.2.1 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hf_maps) fun y hy _ => by
            rcases Finset.mem_sigma.1 hy with ⟨_, hy2⟩
            rcases Finset.mem_sigma.1 hy2 with ⟨hp, _⟩
            have hpr : y.2.1.Prime := (Finset.mem_filter.1 hp).2
            have hlog0 : 0 ≤ Real.log (y.2.1 : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
            positivity
  refine hstep1.trans ?_
  calc ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ *
          ∑ p ∈ (Finset.Icc 1 (N / m)).filter Nat.Prime,
            ∑ k ∈ (Finset.Icc 1 (N / m)).filter (fun k => p ^ k ≤ N / m),
              2 * ((k : ℝ) * Real.log (p : ℝ))
      ≤ ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ * (70 * ((N / m : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hpull : ∑ p ∈ (Finset.Icc 1 (N / m)).filter Nat.Prime,
            ∑ k ∈ (Finset.Icc 1 (N / m)).filter (fun k => p ^ k ≤ N / m),
              2 * ((k : ℝ) * Real.log (p : ℝ)) =
            2 * ∑ p ∈ (Finset.Icc 1 (N / m)).filter Nat.Prime,
              ∑ k ∈ (Finset.Icc 1 (N / m)).filter (fun k => p ^ k ≤ N / m),
                (k : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum ..).symm
        rw [hpull]
        linarith [sum_prime_pow_log_le (N / m)]
    _ ≤ ∑ m ∈ Finset.Icc 1 N, 70 * (N : ℝ) * (‖gConv h m‖ / (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hm).1
        have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ hm0]; exact_mod_cast Nat.div_mul_le_self N m
        have h1 : ‖gConv h m‖ * (70 * ((N / m : ℕ) : ℝ)) ≤ ‖gConv h m‖ * (70 * ((N : ℝ) / (m : ℝ))) := by
          gcongr
        linarith [show ‖gConv h m‖ * (70 * ((N : ℝ) / (m : ℝ))) = 70 * (N : ℝ) * (‖gConv h m‖ / (m : ℝ)) by ring]
    _ = 70 * (N : ℝ) * ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ) := (Finset.mul_sum ..).symm

/-- Wirsing/Chebyshev bound: `∑_{d ≤ N} ‖g(d)‖ ≤ (142 * N / log N) * ∑_{m ≤ N} ‖g(m)‖ / m` for `N ≥ 2`. -/
lemma sum_norm_gConv_le (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) {N : ℕ} (hN : 2 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖ ≤
      (142 * (N : ℝ) / Real.log (N : ℝ)) * ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set E := ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun m _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  -- Split d ∈ [1, N] into d ≤ √N and d > √N
  have hsplit : ∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖ ≤
      ∑ d ∈ Finset.Icc 1 N, (Real.sqrt (N : ℝ) * (‖gConv h d‖ / (d : ℝ)) +
        (2 / Real.log (N : ℝ)) * (‖gConv h d‖ * Real.log (d : ℝ))) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hd).1
    have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    by_cases hdsq : (d : ℝ) ≤ Real.sqrt (N : ℝ)
    · have h1 : ‖gConv h d‖ ≤ Real.sqrt (N : ℝ) * (‖gConv h d‖ / (d : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hd0, mul_comm]
        exact mul_le_mul_of_nonneg_right hdsq (norm_nonneg (gConv h d))
      have h2 : 0 ≤ (2 / Real.log (N : ℝ)) * (‖gConv h d‖ * Real.log (d : ℝ)) := by positivity
      linarith
    · push_neg at hdsq
      have hlogd : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (d : ℝ) := by
        rw [show (1 / 2 : ℝ) * Real.log (N : ℝ) = Real.log (N : ℝ) / 2 by ring, ← Real.log_sqrt hN0.le]
        exact Real.log_le_log (Real.sqrt_pos.2 hN0) hdsq.le
      have h1 : 0 ≤ Real.sqrt (N : ℝ) * (‖gConv h d‖ / (d : ℝ)) := by positivity
      have h2 : ‖gConv h d‖ ≤ (2 / Real.log (N : ℝ)) * (‖gConv h d‖ * Real.log (d : ℝ)) := by
        have heq : (2 / Real.log (N : ℝ)) * (‖gConv h d‖ * Real.log (d : ℝ)) =
            ‖gConv h d‖ * ((2 * Real.log (d : ℝ)) / Real.log (N : ℝ)) := by ring
        rw [heq]
        have hge1 : 1 ≤ (2 * Real.log (d : ℝ)) / Real.log (N : ℝ) := by
          rw [one_le_div hlogN]; linarith
        nlinarith [norm_nonneg (gConv h d)]
      linarith
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN]
    have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
      have := Real.add_one_le_exp (Real.log (Real.sqrt (N : ℝ)))
      rw [Real.exp_log (Real.sqrt_pos.2 hN0)] at this; linarith
    rw [Real.log_sqrt hN0.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt hN0.le] at hmul
    linarith
  calc ∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖
      ≤ ∑ d ∈ Finset.Icc 1 N, (Real.sqrt (N : ℝ) * (‖gConv h d‖ / (d : ℝ)) +
          (2 / Real.log (N : ℝ)) * (‖gConv h d‖ * Real.log (d : ℝ))) := hsplit
    _ = Real.sqrt (N : ℝ) * E + (2 / Real.log (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖ * Real.log (d : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * (N : ℝ) / Real.log (N : ℝ)) * E + (2 / Real.log (N : ℝ)) * (70 * (N : ℝ) * E) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hsqrt_le hE0
        · exact mul_le_mul_of_nonneg_left (sum_norm_gConv_log_le h hh1 hmul hb N) (by positivity)
    _ = (142 * (N : ℝ) / Real.log (N : ℝ)) * E := by ring

/-- Tail bound `∑_{d=n+1}^N ‖g(d)‖ / d ≤ (142 * E / log n) * (1 + log (N / n))` for `2 ≤ n ≤ N`. -/
lemma sum_norm_gConv_div_tail_le (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    ∑ d ∈ Finset.Ioc n N, ‖gConv h d‖ / (d : ℝ) ≤
      (142 * (∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)) / Real.log (n : ℝ)) *
        (1 + Real.log ((N : ℝ) / (n : ℝ))) := by
  set E := ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun m _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let A : ℕ → ℝ := fun k => ∑ d ∈ Finset.Icc 1 k, ‖gConv h d‖
  have hA_le : ∀ k, n ≤ k → k ≤ N → A k ≤ (142 * (k : ℝ) / Real.log (n : ℝ)) * E := by
    intro k hnk hkN
    have hk2 : 2 ≤ k := by omega
    have hlogk : Real.log (n : ℝ) ≤ Real.log (k : ℝ) := Real.log_le_log hn0 (by exact_mod_cast hnk)
    have hEk : ∑ m ∈ Finset.Icc 1 k, ‖gConv h m‖ / (m : ℝ) ≤ E :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkN) fun _ _ _ =>
        div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
    calc A k ≤ (142 * (k : ℝ) / Real.log (k : ℝ)) * ∑ m ∈ Finset.Icc 1 k, ‖gConv h m‖ / (m : ℝ) :=
          sum_norm_gConv_le h hh1 hmul hb hk2
      _ ≤ (142 * (k : ℝ) / Real.log (n : ℝ)) * E := by
          gcongr
  -- Discrete summation by parts on Ioc n N
  have habel : ∀ N' : ℕ, n ≤ N' → ∑ d ∈ Finset.Ioc n N', ‖gConv h d‖ / (d : ℝ) =
      A N' / (N' : ℝ) - A n / (n : ℝ) +
        ∑ d ∈ Finset.Ico n N', A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
    intro N' hN'
    induction N', hN' using Nat.le_induction with
    | base =>
      simp
    | succ k hnk ih =>
      have hIoc : Finset.Ioc n (k + 1) = insert (k + 1) (Finset.Ioc n k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico n (k + 1) = insert k (Finset.Ico n k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hA_succ : A (k + 1) = A k + ‖gConv h (k + 1)‖ := by
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [A]; rw [hIcc, Finset.sum_insert (by simp)]; ring
      rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hA_succ]
      ring
  rw [habel N hnN]
  have hAn0 : 0 ≤ A n / (n : ℝ) := div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hn0.le
  have hterm1 : A N / (N : ℝ) ≤ 142 * E / Real.log (n : ℝ) := by
    have h1 := hA_le N hnN le_rfl
    rw [div_le_iff₀ hN0]
    have : 142 * E / Real.log (n : ℝ) * (N : ℝ) = (142 * (N : ℝ) / Real.log (n : ℝ)) * E := by ring
    linarith
  have hterm2 : ∑ d ∈ Finset.Ico n N, A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) ≤
      (142 * E / Real.log (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ)) := by
    calc ∑ d ∈ Finset.Ico n N, A d * (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ))
        ≤ ∑ d ∈ Finset.Ico n N, ((142 * (d : ℝ) / Real.log (n : ℝ)) * E) *
            (1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hnd : n ≤ d := (Finset.mem_Ico.1 hd).1
          have hdN : d ≤ N := (Finset.mem_Ico.1 hd).2.le
          have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
          have hdiff0 : 0 ≤ 1 / (d : ℝ) - 1 / ((d + 1 : ℕ) : ℝ) := by
            have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
            have : 1 / ((d + 1 : ℕ) : ℝ) ≤ 1 / (d : ℝ) := one_div_le_one_div_of_le hd0 this
            linarith
          exact mul_le_mul_of_nonneg_right (hA_le d hnd hdN) hdiff0
      _ = (142 * E / Real.log (n : ℝ)) * ∑ d ∈ Finset.Ico n N, (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Ico.1 hd).1; omega : d ≠ 0)
          have hd1 : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
          rw [hcast] at hd1 ⊢
          field_simp; ring
      _ ≤ (142 * E / Real.log (n : ℝ)) * Real.log ((N : ℝ) / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          -- ∑_{d ∈ [n, N)} 1/(d+1) ≤ ∑ log((d+1)/d) = log(N/n)
          have hstep : ∀ d ∈ Finset.Ico n N,
              (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≤ Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ) := by
            intro d hd
            have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.1 hd).1; omega : 0 < d)
            have hd1 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
            have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
            have hle := Real.log_le_sub_one_of_pos (div_pos hd0 hd1)
            rw [Real.log_div hd0.ne' hd1.ne'] at hle
            have hsub : 1 - (d : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 / ((d + 1 : ℕ) : ℝ) := by
              rw [hcast]; field_simp; ring
            linarith
          have htel : ∀ N' : ℕ, n ≤ N' →
              ∑ d ∈ Finset.Ico n N', (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) =
              Real.log (N' : ℝ) - Real.log (n : ℝ) := by
            intro N' hN'
            induction N', hN' using Nat.le_induction with
            | base => simp
            | succ k hnk ih =>
              have hIco : Finset.Ico n (k + 1) = insert k (Finset.Ico n k) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.sum_insert (by simp), ih]; ring
          have htelN : ∑ d ∈ Finset.Ico n N, (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) =
              Real.log ((N : ℝ) / (n : ℝ)) := by
            rw [Real.log_div hN0.ne' hn0.ne']; exact htel N hnN
          exact (Finset.sum_le_sum hstep).trans htelN.le
  linarith

/-- Lipschitz bound on `S₀(n)/n - S₀(N)/N` for `2 ≤ n ≤ N`. -/
lemma lipschitz_S0 (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) :
    ‖(∑ m ∈ Finset.Icc 1 n, h m) / (n : ℂ) - (∑ m ∈ Finset.Icc 1 N, h m) / (N : ℂ)‖ ≤
      (426 * (∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)) / Real.log (n : ℝ)) *
        (1 + Real.log ((N : ℝ) / (n : ℝ))) := by
  set E := ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun m _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hN2 : 2 ≤ N := by omega
  have hlogN_ge : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hn0 (by exact_mod_cast hnN)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  rw [sum_h_eq_sum_gConv_floor h n, sum_h_eq_sum_gConv_floor h N, Finset.sum_div, Finset.sum_div]
  have hsplitN : Finset.Icc 1 N = Finset.Icc 1 n ∪ Finset.Ioc n N := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Ioc n N) :=
    Finset.disjoint_left.2 fun d hd1 hd2 => by
      have := (Finset.mem_Icc.1 hd1).2; have := (Finset.mem_Ioc.1 hd2).1; omega
  have hdecomp : (∑ d ∈ Finset.Icc 1 n, gConv h d * ((n / d : ℕ) : ℂ) / (n : ℂ)) -
      (∑ d ∈ Finset.Icc 1 N, gConv h d * ((N / d : ℕ) : ℂ) / (N : ℂ)) =
      (∑ d ∈ Finset.Icc 1 n, gConv h d * (((n / d : ℕ) : ℂ) / (n : ℂ) - 1 / (d : ℂ))) -
      (∑ d ∈ Finset.Icc 1 N, gConv h d * (((N / d : ℕ) : ℂ) / (N : ℂ) - 1 / (d : ℂ))) -
      (∑ d ∈ Finset.Ioc n N, gConv h d / (d : ℂ)) := by
    have h1 : ∑ d ∈ Finset.Icc 1 n, gConv h d * (((n / d : ℕ) : ℂ) / (n : ℂ) - 1 / (d : ℂ)) =
        (∑ d ∈ Finset.Icc 1 n, gConv h d * ((n / d : ℕ) : ℂ) / (n : ℂ)) -
        (∑ d ∈ Finset.Icc 1 n, gConv h d / (d : ℂ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
    have h2 : ∑ d ∈ Finset.Icc 1 N, gConv h d * (((N / d : ℕ) : ℂ) / (N : ℂ) - 1 / (d : ℂ)) =
        (∑ d ∈ Finset.Icc 1 N, gConv h d * ((N / d : ℕ) : ℂ) / (N : ℂ)) -
        (∑ d ∈ Finset.Icc 1 N, gConv h d / (d : ℂ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun d _ => by ring
    have h3 : ∑ d ∈ Finset.Icc 1 N, gConv h d / (d : ℂ) =
        (∑ d ∈ Finset.Icc 1 n, gConv h d / (d : ℂ)) + (∑ d ∈ Finset.Ioc n N, gConv h d / (d : ℂ)) := by
      rw [hsplitN, Finset.sum_union hdisj]
    rw [h1, h2, h3]; ring
  rw [hdecomp]
  -- Bound each of the three sums
  have hfrac_err : ∀ (M d : ℕ), 1 ≤ M → 1 ≤ d →
      ‖((M / d : ℕ) : ℂ) / (M : ℂ) - 1 / (d : ℂ)‖ ≤ 1 / (M : ℝ) := by
    intro M d hM1 hd1
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hcast : ((M / d : ℕ) : ℂ) / (M : ℂ) - 1 / (d : ℂ) =
        ((((M / d : ℕ) : ℝ) / (M : ℝ) - 1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have hle1 : ((M / d : ℕ) : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_mul_le_self M d
    have hge1 : (M : ℝ) < (((M / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
      have : M < (M / d + 1) * d := by
        have hmod := Nat.div_add_mod M d
        have hlt := Nat.mod_lt M (by omega : 0 < d)
        nlinarith
      exact_mod_cast this
    constructor
    · rw [le_sub_iff_add_le]
      rw [show -(1 / (M : ℝ)) + 1 / (d : ℝ) = ((M : ℝ) - (d : ℝ)) / ((M : ℝ) * (d : ℝ)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) hM0]
      nlinarith
    · have h1 : ((M / d : ℕ) : ℝ) / (M : ℝ) ≤ 1 / (d : ℝ) := by
        rw [div_le_div_iff₀ hM0 hd0]; linarith
      linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  have hb1 : ‖∑ d ∈ Finset.Icc 1 n, gConv h d * (((n / d : ℕ) : ℂ) / (n : ℂ) - 1 / (d : ℂ))‖ ≤
      142 * E / Real.log (n : ℝ) := by
    calc ‖∑ d ∈ Finset.Icc 1 n, gConv h d * (((n / d : ℕ) : ℂ) / (n : ℂ) - 1 / (d : ℂ))‖
        ≤ ∑ d ∈ Finset.Icc 1 n, ‖gConv h d‖ * (1 / (n : ℝ)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun d hd => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hfrac_err n d (by omega) (Finset.mem_Icc.1 hd).1) (norm_nonneg _)
      _ = (∑ d ∈ Finset.Icc 1 n, ‖gConv h d‖) / (n : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
      _ ≤ ((142 * (n : ℝ) / Real.log (n : ℝ)) * E) / (n : ℝ) := by
          gcongr
          calc ∑ d ∈ Finset.Icc 1 n, ‖gConv h d‖
              ≤ (142 * (n : ℝ) / Real.log (n : ℝ)) * ∑ m ∈ Finset.Icc 1 n, ‖gConv h m‖ / (m : ℝ) :=
                sum_norm_gConv_le h hh1 hmul hb hn
            _ ≤ (142 * (n : ℝ) / Real.log (n : ℝ)) * E := by
                gcongr
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hnN)
                  fun _ _ _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
      _ = 142 * E / Real.log (n : ℝ) := by field_simp
  have hb2 : ‖∑ d ∈ Finset.Icc 1 N, gConv h d * (((N / d : ℕ) : ℂ) / (N : ℂ) - 1 / (d : ℂ))‖ ≤
      142 * E / Real.log (n : ℝ) := by
    calc ‖∑ d ∈ Finset.Icc 1 N, gConv h d * (((N / d : ℕ) : ℂ) / (N : ℂ) - 1 / (d : ℂ))‖
        ≤ ∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖ * (1 / (N : ℝ)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun d hd => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hfrac_err N d (by omega) (Finset.mem_Icc.1 hd).1) (norm_nonneg _)
      _ = (∑ d ∈ Finset.Icc 1 N, ‖gConv h d‖) / (N : ℝ) := by rw [← Finset.sum_mul, mul_one_div]
      _ ≤ ((142 * (N : ℝ) / Real.log (N : ℝ)) * E) / (N : ℝ) := by
          gcongr; exact sum_norm_gConv_le h hh1 hmul hb hN2
      _ = 142 * E / Real.log (N : ℝ) := by field_simp
      _ ≤ 142 * E / Real.log (n : ℝ) := by gcongr
  have hb3 : ‖∑ d ∈ Finset.Ioc n N, gConv h d / (d : ℂ)‖ ≤
      (142 * E / Real.log (n : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ))) := by
    calc ‖∑ d ∈ Finset.Ioc n N, gConv h d / (d : ℂ)‖
        ≤ ∑ d ∈ Finset.Ioc n N, ‖gConv h d‖ / (d : ℝ) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [norm_div, Complex.norm_natCast]
      _ ≤ (142 * E / Real.log (n : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ))) :=
          sum_norm_gConv_div_tail_le h hh1 hmul hb hn hnN
  have hlogNn : 0 ≤ Real.log ((N : ℝ) / (n : ℝ)) :=
    Real.log_nonneg ((one_le_div hn0).2 (by exact_mod_cast hnN))
  have htri : ‖(∑ d ∈ Finset.Icc 1 n, gConv h d * (((n / d : ℕ) : ℂ) / (n : ℂ) - 1 / (d : ℂ))) -
      (∑ d ∈ Finset.Icc 1 N, gConv h d * (((N / d : ℕ) : ℂ) / (N : ℂ) - 1 / (d : ℂ))) -
      (∑ d ∈ Finset.Ioc n N, gConv h d / (d : ℂ))‖ ≤
      ‖∑ d ∈ Finset.Icc 1 n, gConv h d * (((n / d : ℕ) : ℂ) / (n : ℂ) - 1 / (d : ℂ))‖ +
      ‖∑ d ∈ Finset.Icc 1 N, gConv h d * (((N / d : ℕ) : ℂ) / (N : ℂ) - 1 / (d : ℂ))‖ +
      ‖∑ d ∈ Finset.Ioc n N, gConv h d / (d : ℂ)‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hE_nn : 0 ≤ 142 * E / Real.log (n : ℝ) := by positivity
  have h426 : 426 * E / Real.log (n : ℝ) = 3 * (142 * E / Real.log (n : ℝ)) := by ring
  nlinarith

/-- Elementary bound `‖(x : ℂ) ^ (I * α) - (y : ℂ) ^ (I * α)‖ ≤ |α| * |x - y| / min x y`. -/
lemma norm_cpow_I_sub_le (α : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    ‖(x : ℂ) ^ (Complex.I * α) - (y : ℂ) ^ (Complex.I * α)‖ ≤ |α| * (y - x) / x := by
  have heq : (x : ℂ) ^ (Complex.I * α) - (y : ℂ) ^ (Complex.I * α) =
      Complex.exp (Complex.I * (α * Real.log x : ℝ)) -
      Complex.exp (Complex.I * (α * Real.log y : ℝ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hy.ne'),
        ← Complex.ofReal_log hx.le, ← Complex.ofReal_log hy.le]
    congr 2 <;> push_cast <;> ring
  rw [heq]
  have h1 : ‖Complex.exp (Complex.I * (α * Real.log x : ℝ)) -
      Complex.exp (Complex.I * (α * Real.log y : ℝ))‖ ≤
      |(α * Real.log x) - (α * Real.log y)| := by
    have hfac : Complex.exp (Complex.I * (α * Real.log x : ℝ)) -
        Complex.exp (Complex.I * (α * Real.log y : ℝ)) =
        Complex.exp (Complex.I * (α * Real.log y : ℝ)) *
          (Complex.exp (Complex.I * ((α * Real.log x - α * Real.log y : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    -- ‖exp(i θ) - 1‖ ≤ |θ|
    set θ := α * Real.log x - α * Real.log y
    have hnorm : ‖Complex.exp (Complex.I * θ) - 1‖ = |2 * Real.sin (θ / 2)| := by
      have hsq : ‖Complex.exp (Complex.I * θ) - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
        rw [mul_comm Complex.I _, Complex.exp_mul_I, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im,
          Complex.one_re, Complex.sub_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
          Complex.one_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, sub_self]
        have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul (θ / 2)
          have hsc := Real.sin_sq_add_cos_sq (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          linarith
        have hsin2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        nlinarith
      have := (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    rw [hnorm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hsin
    linarith
  have hlog : |Real.log x - Real.log y| ≤ (y - x) / x := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hx hxy)), ← Real.log_div hy.ne' hx.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have heq2 : y / x - 1 = (y - x) / x := by field_simp
    linarith
  calc ‖Complex.exp (Complex.I * (α * Real.log x : ℝ)) -
        Complex.exp (Complex.I * (α * Real.log y : ℝ))‖
      ≤ |α * Real.log x - α * Real.log y| := h1
    _ = |α| * |Real.log x - Real.log y| := by rw [← mul_sub, abs_mul]
    _ ≤ |α| * ((y - x) / x) := mul_le_mul_of_nonneg_left hlog (abs_nonneg α)
    _ = |α| * (y - x) / x := by ring

/-- Elementary bound `∑_{n=1}^N log (N / n) ≤ N` using `stirF_step_lower`. -/
lemma sum_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ)) ≤ (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1 : ∑ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ)) =
      (N : ℝ) * Real.log (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ)) = Real.log (N : ℝ) - Real.log (n : ℝ) := by
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.1 hn).1; omega : n ≠ 0)
      exact Real.log_div hN0.ne' hn0
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
  rw [h1]
  have hlower : stirF N ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    have htel : ∀ M : ℕ, 1 ≤ M → stirF M = ∑ n ∈ Finset.Icc 1 M, (stirF n - stirF (n - 1)) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp; norm_num [stirF]
      | succ k hk ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ← ih, Nat.add_sub_cancel]; ring
    rw [htel N hN]
    exact Finset.sum_le_sum fun n hn => stirF_step_lower n (Finset.mem_Icc.1 hn).1
  simp only [stirF] at hlower
  linarith

/-- Discrete Abel summation comparing `∑_{n=1}^N h(n) n^{iα}` with `(S₀(N)/N) ∑_{n=1}^N n^{iα}`. -/
lemma abel_renorm (h : ℕ → ℂ) (hh1 : h 1 = 1) (hmul : ∀ m n, h (m * n) = h m * h n)
    (hb : ∀ n, ‖h n‖ ≤ 1) (α : ℝ) {N : ℕ} (hN : 16 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, h n * (n : ℂ) ^ (Complex.I * α)) -
      ((∑ n ∈ Finset.Icc 1 N, h n) / (N : ℂ)) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α))‖ ≤
      4 * Real.sqrt (N : ℝ) +
      1704 * |α| * (N : ℝ) * (∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)) / Real.log (N : ℝ) := by
  set S₀N : ℂ := ∑ n ∈ Finset.Icc 1 N, h n
  set E : ℝ := ∑ m ∈ Finset.Icc 1 N, ‖gConv h m‖ / (m : ℝ)
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun m _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hS₀N_le : ‖S₀N / (N : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hN0]
    calc ‖S₀N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖h n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => hb n
      _ = (N : ℝ) := by simp
  let a : ℕ → ℂ := fun n => h n - S₀N / (N : ℂ)
  have ha_le : ∀ n, ‖a n‖ ≤ 2 := fun n =>
    (norm_sub_le _ _).trans (by linarith [hb n, hS₀N_le])
  have hnorm_pow : ∀ n : ℕ, 1 ≤ n → ‖(n : ℂ) ^ (Complex.I * α)‖ = 1 := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le]
    have : (Real.log (n : ℝ) : ℂ) * (Complex.I * α) = ↑(Real.log (n : ℝ) * α) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hrewrite : (∑ n ∈ Finset.Icc 1 N, h n * (n : ℂ) ^ (Complex.I * α)) -
      (S₀N / (N : ℂ)) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) =
      ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (Complex.I * α) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by simp only [a]; ring
  rw [hrewrite]
  -- Split at M = Nat.sqrt N
  set M : ℕ := Nat.sqrt N
  have hM_ge2 : 2 ≤ M := by
    have : 4 ≤ M := Nat.le_sqrt.2 (by omega)
    omega
  have hM_lt : M < N := by
    have hsq : M * M ≤ N := Nat.sqrt_le N
    nlinarith
  have hM_le_sqrt : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hN0.le, sq]; exact_mod_cast Nat.sqrt_le N
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ioc M N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M N) :=
    Finset.disjoint_left.2 fun n h1 h2 => by
      have := (Finset.mem_Icc.1 h1).2; have := (Finset.mem_Ioc.1 h2).1; omega
  rw [hsplit, Finset.sum_union hdisj]
  -- First piece: n ∈ [1, M]
  have hpart1 : ‖∑ n ∈ Finset.Icc 1 M, a n * (n : ℂ) ^ (Complex.I * α)‖ ≤ 2 * Real.sqrt (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 M, a n * (n : ℂ) ^ (Complex.I * α)‖
        ≤ ∑ n ∈ Finset.Icc 1 M, ‖a n * (n : ℂ) ^ (Complex.I * α)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 M, (2 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [norm_mul, hnorm_pow n (Finset.mem_Icc.1 hn).1, mul_one]; exact ha_le n
      _ = 2 * (M : ℝ) := by simp [mul_comm]
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
  -- Second piece: Abel summation on n ∈ (M, N]
  let A : ℕ → ℂ := fun k => ∑ m ∈ Finset.Icc 1 k, a m
  have hAN : A N = 0 := by
    simp only [A, a, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul]
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    field_simp
    simp [S₀N]
  have hAM_le : ‖A M‖ ≤ 2 * Real.sqrt (N : ℝ) := by
    calc ‖A M‖ ≤ ∑ m ∈ Finset.Icc 1 M, ‖a m‖ := norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 M, (2 : ℝ) := Finset.sum_le_sum fun m _ => ha_le m
      _ = 2 * (M : ℝ) := by simp [mul_comm]
      _ ≤ 2 * Real.sqrt (N : ℝ) := by linarith
  -- Induct from M + 1 ≤ N (we know M < N, so M + 1 ≤ N!)
  have habel2 : ∀ K, M + 1 ≤ K →
      ∑ n ∈ Finset.Ioc M K, a n * (n : ℂ) ^ (Complex.I * α) =
      A K * (K : ℂ) ^ (Complex.I * α) - A M * ((M + 1 : ℕ) : ℂ) ^ (Complex.I * α) +
        ∑ n ∈ Finset.Ico (M + 1) K, A n * ((n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α)) := by
    intro K hMK
    induction K, hMK using Nat.le_induction with
    | base =>
      have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      have hA_step : A (M + 1) = A M + a (M + 1) := by
        have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [A]; rw [hIcc, Finset.sum_insert (by simp)]; ring
      rw [hIoc, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero, hA_step]
      ring
    | succ k hk ih =>
      have hIoc : Finset.Ioc M (k + 1) = insert (k + 1) (Finset.Ioc M k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (M + 1) (k + 1) = insert k (Finset.Ico (M + 1) k) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hA_step : A (k + 1) = A k + a (k + 1) := by
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        simp only [A]; rw [hIcc, Finset.sum_insert (by simp)]; ring
      rw [hIoc, Finset.sum_insert (by simp), ih, hIco, Finset.sum_insert (by simp), hA_step]
      ring
  have hpart2 : ‖∑ n ∈ Finset.Ioc M N, a n * (n : ℂ) ^ (Complex.I * α)‖ ≤
      2 * Real.sqrt (N : ℝ) + 1704 * |α| * (N : ℝ) * E / Real.log (N : ℝ) := by
    rw [habel2 N (by omega), hAN, zero_mul, zero_sub]
    have h1 : ‖-(A M * ((M + 1 : ℕ) : ℂ) ^ (Complex.I * α))‖ ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [norm_neg, norm_mul, hnorm_pow (M + 1) (by omega), mul_one]; exact hAM_le
    have h2 : ‖∑ n ∈ Finset.Ico (M + 1) N,
        A n * ((n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α))‖ ≤
        1704 * |α| * (N : ℝ) * E / Real.log (N : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico (M + 1) N,
          ‖A n * ((n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α))‖ ≤
          (852 * |α| * E / Real.log (N : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ))) := by
        intro n hn
        have hnM : M + 1 ≤ n := (Finset.mem_Ico.1 hn).1
        have hnN : n ≤ N := (Finset.mem_Ico.1 hn).2.le
        have hn2 : 2 ≤ n := by omega
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        -- log n ≥ (1/2) log N because n ≥ M + 1 > √N
        have hgt_sqrt : Real.sqrt (N : ℝ) < (n : ℝ) := by
          have h1 : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
          have h2 : N < n * n := lt_of_lt_of_le h1 (Nat.mul_le_mul hnM hnM)
          have h3 : (N : ℝ) < (n : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2
          rw [Real.sqrt_lt' hn0]; exact h3
        have hlogn_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
          rw [show (1 / 2 : ℝ) * Real.log (N : ℝ) = Real.log (N : ℝ) / 2 by ring, ← Real.log_sqrt hN0.le]
          exact Real.log_le_log (Real.sqrt_pos.2 hN0) hgt_sqrt.le
        have hlogn : 0 < Real.log (n : ℝ) := by linarith
        -- A n = n * (S₀(n)/n - S₀(N)/N)
        have hA_eq : A n = (n : ℂ) * ((∑ m ∈ Finset.Icc 1 n, h m) / (n : ℂ) - S₀N / (N : ℂ)) := by
          simp only [A, a, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
          field_simp
        have hAn_le : ‖A n‖ ≤ (n : ℝ) * ((852 * E / Real.log (N : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ)))) := by
          rw [hA_eq, norm_mul, Complex.norm_natCast]
          apply mul_le_mul_of_nonneg_left _ hn0.le
          have hlip := lipschitz_S0 h hh1 hmul hb hn2 hnN
          have hlogNn : 0 ≤ Real.log ((N : ℝ) / (n : ℝ)) :=
            Real.log_nonneg ((one_le_div hn0).2 (by exact_mod_cast hnN))
          have hdiv_le : 426 * E / Real.log (n : ℝ) ≤ 852 * E / Real.log (N : ℝ) := by
            rw [div_le_div_iff₀ hlogn hlogN]; nlinarith
          exact hlip.trans (mul_le_mul_of_nonneg_right hdiv_le (by linarith))
        have hdiff_le : ‖(n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α)‖ ≤
            |α| / (n : ℝ) := by
          have h := norm_cpow_I_sub_le α hn0 (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
            (by exact_mod_cast Nat.le_succ n)
          have hsub : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
          rw [hsub, mul_one] at h
          simpa only [Complex.ofReal_natCast] using h
        rw [norm_mul]
        calc ‖A n‖ * ‖(n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α)‖
            ≤ ((n : ℝ) * ((852 * E / Real.log (N : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ))))) *
              (|α| / (n : ℝ)) :=
              mul_le_mul hAn_le hdiff_le (norm_nonneg _) (by
                have : 0 ≤ Real.log ((N : ℝ) / (n : ℝ)) :=
                  Real.log_nonneg ((one_le_div hn0).2 (by exact_mod_cast hnN))
                positivity)
          _ = (852 * |α| * E / Real.log (N : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ))) := by
              field_simp
      calc ‖∑ n ∈ Finset.Ico (M + 1) N,
              A n * ((n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α))‖
          ≤ ∑ n ∈ Finset.Ico (M + 1) N,
              ‖A n * ((n : ℂ) ^ (Complex.I * α) - ((n + 1 : ℕ) : ℂ) ^ (Complex.I * α))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico (M + 1) N,
              (852 * |α| * E / Real.log (N : ℝ)) * (1 + Real.log ((N : ℝ) / (n : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (852 * |α| * E / Real.log (N : ℝ)) *
              ∑ n ∈ Finset.Ico (M + 1) N, (1 + Real.log ((N : ℝ) / (n : ℝ))) := (Finset.mul_sum ..).symm
        _ ≤ (852 * |α| * E / Real.log (N : ℝ)) *
              ∑ n ∈ Finset.Icc 1 N, (1 + Real.log ((N : ℝ) / (n : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n hn _ => ?_
            · intro n hn; simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢; omega
            · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hn).1
              have : 0 ≤ Real.log ((N : ℝ) / (n : ℝ)) :=
                Real.log_nonneg ((one_le_div hn0).2 (by exact_mod_cast (Finset.mem_Icc.1 hn).2))
              linarith
        _ ≤ (852 * |α| * E / Real.log (N : ℝ)) * (2 * (N : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
            linarith [sum_log_div_le N (by omega)]
        _ = 1704 * |α| * (N : ℝ) * E / Real.log (N : ℝ) := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (norm_add_le _ _).trans (by linarith [hpart1, hpart2])

/-- Euler–Maclaurin approximation for `∑_{n=1}^N n^{iα}` against `u^{1+iα} / (1 + iα)`. -/
lemma euler_maclaurin_pow (α : ℝ) {u : ℝ} (hu : 2 ≤ u) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (n : ℂ) ^ (Complex.I * α)) -
      (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α)‖ ≤
      (2 + 4 * |α|) * (Real.log u + 2) := by
  set N : ℕ := ⌊u⌋₊
  have hN2 : 2 ≤ N := (Nat.le_floor_iff (by linarith)).2 hu
  have hN_le : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_lt : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
  have hden0 : (1 : ℂ) + Complex.I * α ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hden_ge : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I * α‖ := by
    have hsq : 1 ≤ ‖(1 : ℂ) + Complex.I * α‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im,
        mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add]
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * α)]
  -- Compare each n^{iα} with ∫_n^{n+1} x^{iα} dx = ((n+1)^{1+iα} - n^{1+iα}) / (1 + iα)
  have hstep_int : ∀ n ∈ Finset.Icc 1 N,
      ‖(n : ℂ) ^ (Complex.I * α) -
        (((n + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (n : ℂ) ^ (1 + Complex.I * α)) / (1 + Complex.I * α)‖ ≤
      |α| / (n : ℝ) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α))
          ((x : ℂ) ^ (Complex.I * α)) x := by
      intro x hx
      have hx0 : 0 < x := by
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at hx
        linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 + Complex.I * α))
          ((1 + Complex.I * α) * (x : ℂ) ^ (Complex.I * α)) x := by
        have hlog : HasDerivAt (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
          (Real.hasDerivAt_log hx0.ne').ofReal_comp
        have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (1 + Complex.I * α)))
            (Complex.exp ((Real.log x : ℂ) * (1 + Complex.I * α)) * (((x⁻¹ : ℝ) : ℂ) * (1 + Complex.I * α))) x :=
          (hlog.mul_const (1 + Complex.I * α)).cexp
        have hev : (fun t : ℝ => (t : ℂ) ^ (1 + Complex.I * α)) =ᶠ[nhds x]
            (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (1 + Complex.I * α))) := by
          filter_upwards [lt_mem_nhds hx0] with t ht
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ht.ne'), ← Complex.ofReal_log ht.le]
        refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
        rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx0.le]
        have hmul_exp : Complex.exp ((Real.log x : ℂ) * (1 + Complex.I * α)) =
            (x : ℂ) * Complex.exp ((Real.log x : ℂ) * (Complex.I * α)) := by
          rw [mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx0]
        rw [hmul_exp, Complex.ofReal_inv]
        field_simp [hxC]
      refine (h1.div_const (1 + Complex.I * α)).congr_deriv ?_
      field_simp [hden0]
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (Complex.I * α)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
      have hcongr : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (Complex.I * α))
          (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (Complex.I * α))) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
        intro x hx
        have hx0 : 0 < x := by
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at hx; linarith [hx.1]
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx0.ne'), ← Complex.ofReal_log hx0.le]
      refine ContinuousOn.congr ?_ hcongr
      refine Complex.continuous_exp.comp_continuousOn ((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono ?_)).mul continuousOn_const)
      intro x hx
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n)] at hx
      exact (by linarith [hx.1] : x ≠ 0)
    have hftc : ∫ x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (Complex.I * α) =
        (((n + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (n : ℂ) ^ (1 + Complex.I * α)) / (1 + Complex.I * α) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
      simp only [sub_div, Complex.ofReal_natCast]
    rw [← hftc]
    have hconst : (n : ℂ) ^ (Complex.I * α) =
        ∫ _x in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℂ) ^ (Complex.I * α) := by
      rw [intervalIntegral.integral_const]
      have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hlen, one_smul]
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable)]
    have hle_sub : ∀ x ∈ Set.uIoc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        ‖(n : ℂ) ^ (Complex.I * α) - (x : ℂ) ^ (Complex.I * α)‖ ≤ |α| / (n : ℝ) := by
      intro x hx
      rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ n)] at hx
      have hx0 : 0 < x := lt_trans hn0 hx.1
      have h := norm_cpow_I_sub_le α hn0 hx0 hx.1.le
      have hxn : x - (n : ℝ) ≤ 1 := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        linarith [hx.2]
      calc ‖(n : ℂ) ^ (Complex.I * α) - (x : ℂ) ^ (Complex.I * α)‖
          ≤ |α| * (x - (n : ℝ)) / (n : ℝ) := by simpa only [Complex.ofReal_natCast] using h
        _ ≤ |α| * 1 / (n : ℝ) := by gcongr
        _ = |α| / (n : ℝ) := by ring
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hle_sub
    have hlen : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by
      have : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [this, abs_one]
    simpa [hlen] using hbound
  -- Telescope the integral sum: ∑_{n=1}^N ((n+1)^{1+iα} - n^{1+iα}) / (1 + iα) = ((N+1)^{1+iα} - 1) / (1 + iα)
  have htel : ∀ N' : ℕ, 1 ≤ N' → ∑ n ∈ Finset.Icc 1 N',
      (((n + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (n : ℂ) ^ (1 + Complex.I * α)) / (1 + Complex.I * α) =
      (((N' + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - 1) / (1 + Complex.I * α) := by
    intro N' hN'
    induction N', hN' using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]; ring
  have htelN := htel N (by omega)
  -- Harmonic sum ≤ log u + 1
  have hharm : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log u + 1 := by
    have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Nat.cast_one, div_one]
    have hstep : ∀ n ∈ Finset.Icc 2 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.1 hn).1
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnm0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
      have hle := Real.log_le_sub_one_of_pos (div_pos hnm0 hn0)
      rw [Real.log_div hnm0.ne' hn0.ne'] at hle
      have hsub : 1 - ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by rw [hcast]; field_simp; ring
      linarith
    have htel_log : ∀ N' : ℕ, 2 ≤ N' →
        ∑ n ∈ Finset.Icc 2 N', (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) = Real.log (N' : ℝ) := by
      intro N' hN'
      induction N', hN' using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log u := Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hN_le
    linarith [(Finset.sum_le_sum hstep).trans (htel_log N hN2).le]
  -- Bound ‖(((N+1)^{1+iα} - 1) - u^{1+iα}) / (1 + iα)‖
  have htail : ‖(((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - 1) / (1 + Complex.I * α) -
      (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α)‖ ≤ 2 + |α| := by
    have hsub_eq : (((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - 1) / (1 + Complex.I * α) -
        (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α) =
        ((((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (u : ℂ) ^ (1 + Complex.I * α)) - 1) /
          (1 + Complex.I * α) := by ring
    rw [hsub_eq, norm_div]
    -- ‖(N+1)^{1+iα} - u^{1+iα}‖ ≤ ‖∫_u^{N+1} (1 + iα) x^{iα} dx‖ ≤ ‖1 + iα‖ * ((N+1) - u) ≤ ‖1 + iα‖
    have hderiv : ∀ x ∈ Set.uIcc u ((N + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 + Complex.I * α))
          ((1 + Complex.I * α) * (x : ℂ) ^ (Complex.I * α)) x := by
      intro x hx
      have hx0 : 0 < x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)] at hx; linarith [hx.1]
      have hlog : HasDerivAt (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
        (Real.hasDerivAt_log hx0.ne').ofReal_comp
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (1 + Complex.I * α)))
          (Complex.exp ((Real.log x : ℂ) * (1 + Complex.I * α)) * (((x⁻¹ : ℝ) : ℂ) * (1 + Complex.I * α))) x :=
        (hlog.mul_const (1 + Complex.I * α)).cexp
      have hev : (fun t : ℝ => (t : ℂ) ^ (1 + Complex.I * α)) =ᶠ[nhds x]
          (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (1 + Complex.I * α))) := by
        filter_upwards [lt_mem_nhds hx0] with t ht
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 ht.ne'), ← Complex.ofReal_log ht.le]
      refine (hexp.congr_of_eventuallyEq hev).congr_deriv ?_
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
      rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx0.le]
      have hmul_exp : Complex.exp ((Real.log x : ℂ) * (1 + Complex.I * α)) =
          (x : ℂ) * Complex.exp ((Real.log x : ℂ) * (Complex.I * α)) := by
        rw [mul_add, mul_one, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx0]
      rw [hmul_exp, Complex.ofReal_inv]
      field_simp [hxC]
    have hcont : ContinuousOn (fun t : ℝ => (1 + Complex.I * α) * (t : ℂ) ^ (Complex.I * α))
        (Set.uIcc u ((N + 1 : ℕ) : ℝ)) := by
      have hcongr : Set.EqOn (fun t : ℝ => (1 + Complex.I * α) * (t : ℂ) ^ (Complex.I * α))
          (fun t : ℝ => (1 + Complex.I * α) * Complex.exp ((Real.log t : ℂ) * (Complex.I * α)))
          (Set.uIcc u ((N + 1 : ℕ) : ℝ)) := by
        intro x hx
        have hx0 : 0 < x := by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx; linarith [hx.1]
        dsimp only
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx0.ne'), ← Complex.ofReal_log hx0.le]
      refine ContinuousOn.congr ?_ hcongr
      refine continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono ?_)).mul continuousOn_const))
      intro x hx
      rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
      exact (by linarith [hx.1] : x ≠ 0)
    have hftc : ∫ x in u..((N + 1 : ℕ) : ℝ), (1 + Complex.I * α) * (x : ℂ) ^ (Complex.I * α) =
        ((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (u : ℂ) ^ (1 + Complex.I * α) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
      simp only [Complex.ofReal_natCast]
    have hdiff_le : ‖((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (u : ℂ) ^ (1 + Complex.I * α)‖ ≤
        ‖(1 : ℂ) + Complex.I * α‖ := by
      rw [← hftc]
      have hle_pt : ∀ x ∈ Set.uIoc u ((N + 1 : ℕ) : ℝ),
          ‖(1 + Complex.I * α) * (x : ℂ) ^ (Complex.I * α)‖ ≤ ‖(1 : ℂ) + Complex.I * α‖ := by
        intro x hx
        rw [Set.uIoc_of_le (by push_cast; linarith)] at hx
        have hx0 : 0 < x := by linarith [hx.1]
        have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
        have h1 : ‖(x : ℂ) ^ (Complex.I * α)‖ = 1 := by
          rw [Complex.cpow_def_of_ne_zero hxC, ← Complex.ofReal_log hx0.le]
          have : (Real.log x : ℂ) * (Complex.I * α) = ↑(Real.log x * α) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, h1, mul_one]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const hle_pt
      have hlen : |((N + 1 : ℕ) : ℝ) - u| ≤ 1 := by
        have h1 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) - u := by push_cast; linarith
        rw [abs_of_nonneg h1]; push_cast; linarith
      calc ‖∫ x in u..((N + 1 : ℕ) : ℝ), (1 + Complex.I * α) * (x : ℂ) ^ (Complex.I * α)‖
          ≤ ‖(1 : ℂ) + Complex.I * α‖ * |((N + 1 : ℕ) : ℝ) - u| := hb
        _ ≤ ‖(1 : ℂ) + Complex.I * α‖ * 1 := by gcongr
        _ = ‖(1 : ℂ) + Complex.I * α‖ := mul_one _
    have hnum_le : ‖(((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (u : ℂ) ^ (1 + Complex.I * α)) - 1‖ ≤
        ‖(1 : ℂ) + Complex.I * α‖ + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖(((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (u : ℂ) ^ (1 + Complex.I * α)) - 1‖ /
          ‖(1 : ℂ) + Complex.I * α‖
        ≤ (‖(1 : ℂ) + Complex.I * α‖ + 1) / ‖(1 : ℂ) + Complex.I * α‖ := by gcongr
      _ = 1 + 1 / ‖(1 : ℂ) + Complex.I * α‖ := by
          have : ‖(1 : ℂ) + Complex.I * α‖ ≠ 0 := by linarith
          field_simp
      _ ≤ 1 + 1 := by gcongr; exact (div_le_one (by linarith)).2 hden_ge
      _ ≤ 2 + |α| := by linarith [abs_nonneg α]
  have hmain_diff : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) -
      (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α) =
      (∑ n ∈ Finset.Icc 1 N, ((n : ℂ) ^ (Complex.I * α) -
        (((n + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (n : ℂ) ^ (1 + Complex.I * α)) / (1 + Complex.I * α))) +
      ((((N + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - 1) / (1 + Complex.I * α) -
        (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α)) := by
    rw [Finset.sum_sub_distrib, htelN]; ring
  rw [hmain_diff]
  have hsum_err : ‖∑ n ∈ Finset.Icc 1 N, ((n : ℂ) ^ (Complex.I * α) -
      (((n + 1 : ℕ) : ℂ) ^ (1 + Complex.I * α) - (n : ℂ) ^ (1 + Complex.I * α)) / (1 + Complex.I * α))‖ ≤
      |α| * (Real.log u + 1) := by
    calc _ ≤ ∑ n ∈ Finset.Icc 1 N, |α| / (n : ℝ) := (norm_sum_le ..).trans (Finset.sum_le_sum hstep_int)
      _ = |α| * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ |α| * (Real.log u + 1) := mul_le_mul_of_nonneg_left hharm (abs_nonneg α)
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have htri := (norm_add_le _ _).trans (add_le_add hsum_err htail)
  nlinarith [abs_nonneg α]

/-- Elementary Mertens + Cauchy–Schwarz algebra:
if `0 ≤ S_in ≤ L / 2`, `0 ≤ S_out`, `S_in + S_out ≤ L`, and `0 < L`, then
`S_in + (1/2) * √(L * S_out) ≤ (855 / 1000) * L`. -/
lemma mertens_cs_algebra {S_in S_out L : ℝ} (hL : 0 < L)
    (hin0 : 0 ≤ S_in) (hin : S_in ≤ L / 2) (hout0 : 0 ≤ S_out) (hsum : S_in + S_out ≤ L) :
    S_in + (1 / 2 : ℝ) * Real.sqrt (L * S_out) ≤ (855 / 1000 : ℝ) * L := by
  by_cases hcase : S_out ≤ L / 2
  · have hsq : Real.sqrt (L * S_out) ≤ (71 / 100 : ℝ) * L := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [sq_nonneg L]
    nlinarith
  · push_neg at hcase
    set x : ℝ := Real.sqrt (S_out / L)
    have hx_sq : x ^ 2 = S_out / L := Real.sq_sqrt (div_nonneg hout0 hL.le)
    have hx_ge : (707 / 1000 : ℝ) ≤ x := by
      rw [Real.le_sqrt (by norm_num) (div_nonneg hout0 hL.le)]
      have : (1 / 2 : ℝ) < S_out / L := (lt_div_iff₀ hL).2 (by linarith)
      nlinarith
    have hsqrt_eq : Real.sqrt (L * S_out) = L * x := by
      rw [show L * S_out = L ^ 2 * (S_out / L) by field_simp,
        Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
    have hquad : 1 - x ^ 2 + (1 / 2 : ℝ) * x ≤ 855 / 1000 := by
      nlinarith [sq_nonneg (x - 707 / 1000)]
    have hS_in_le : S_in ≤ L * (1 - x ^ 2) := by
      have : L * x ^ 2 = S_out := by rw [hx_sq]; field_simp
      nlinarith
    rw [hsqrt_eq]
    nlinarith

end RenormDev

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  -- Constants: pick X₁ = exp (exp 1000000) so log log X ≥ 1000000, giving huge slack for 0.855 vs 0.8575
  refine ⟨10 ^ 8, 10, Real.exp (Real.exp 1000000), by positivity, ?_⟩
  intro X P₁ Q₁ u hX hP₀ hlogQ hPQ hQX hu1 hu2 f hf1 hfm hfb t₁ ht₁ M₀ hM₀lt t ht_abs ht_diff Jset 𝒜 h𝒜 gSub
  have hlogX_ge : Real.exp 1000000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000000)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hllX_ge : (1000000 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1000000]
    exact Real.log_le_log (Real.exp_pos _) hlogX_ge
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hlogX_ge_100 : (100 : ℝ) ≤ Real.log X := by
    have : (100 : ℝ) ≤ Real.exp 1000000 := by
      have := Real.add_one_le_exp (1000000 : ℝ); linarith
    linarith
  have hX_ge_100 : (100 : ℝ) ≤ X := by
    have := Real.add_one_le_exp (Real.log X)
    rw [Real.exp_log (by linarith [Real.exp_pos (Real.exp 1000000)])] at this
    linarith
  have hX_pos : 0 < X := by linarith
  have hu_ge_50 : (50 : ℝ) ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  set N : ℕ := ⌊u⌋₊
  have hN_ge_50 : 50 ≤ N := (Nat.le_floor_iff hu_pos.le).2 hu_ge_50
  have hN_le_u : (N : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hu_lt_N1 : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
  have hN_ge_X4 : X / 4 ≤ (N : ℝ) := by linarith
  have hN_le_2X : (N : ℝ) ≤ 2 * X := by linarith
  -- Define h(n) = gSub(n) * f(n) * n^(-i t₁) and α = t₁ - t
  let h : ℕ → ℂ := fun n => gSub n * f n * (n : ℂ) ^ (-Complex.I * t₁)
  set α : ℝ := t₁ - t
  have hα_le : |α| ≤ Real.log X ^ (1 / 16 : ℝ) := by
    simpa only [α, abs_sub_comm] using ht_diff
  -- Check h 1 = 1, completely multiplicative on ℕ (wait: need h(m*n) = h m * h n for ALL m, n : ℕ!)
  -- Note: for n = 0, (0 : ℂ)^(-I * t₁) = 0 if t₁ ≠ 0, = 1 if t₁ = 0; gSub 0 = 0 if 𝒜 nonempty!
  -- To avoid n = 0 issues, define h(0) = 0? No: if t₁ = 0 and 𝒜 = ∅, gSub 0 = 1, (0:ℂ)^0 = 1, f 0 * f 1 = f 0.
  -- Actually our lemmas use h(m*n) = h m * h n ONLY for m, n ≥ 1? Check `gConv_prime_pow` and `gConv_mul_coprime`!
  -- Wait: `gConv_prime_pow` and `gConv_mul_coprime` take `hmul : ∀ m n, h (m * n) = h m * h n` for ALL m n : ℕ!
  -- So define `h0 : ℕ → ℂ := fun n => if n = 0 then 0 else gSub n * f n * (n : ℂ) ^ (-Complex.I * t₁)`!
  -- Then `h0 0 = 0`, so `h0 (0 * n) = 0 = 0 * h0 n` and `h0 (m * 0) = 0 = h0 m * 0` ALWAYS!
  let h0 : ℕ → ℂ := fun n => if n = 0 then 0 else gSub n * f n * (n : ℂ) ^ (-Complex.I * t₁)
  have hh0_1 : h0 1 = 1 := by
    simp only [h0, one_ne_zero, ite_false, hf1, Nat.cast_one, Complex.one_cpow, mul_one]
    simp only [gSub]
    rw [if_pos]
    intro j _ p hp hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (not_le.2 hp.one_lt)
  have hh0_mul : ∀ m n : ℕ, h0 (m * n) = h0 m * h0 n := by
    intro m n
    by_cases hm : m = 0
    · subst hm; simp [h0]
    by_cases hn : n = 0
    · subst hn; simp [h0]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [h0, hm, hn, hmn, ite_false]
    have hg_mul : gSub (m * n) = gSub m * gSub n := by
      simp only [gSub]
      by_cases h1 : ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ m →
          ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
             (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
      · by_cases h2 : ∀ j ∈ 𝒜, ∀ p : ℕ, p.Prime → p ∣ n →
            ¬ ((if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
               (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))
        · rw [if_pos h1, if_pos h2, mul_one, if_pos]
          intro j hj p hp hdvd
          rcases hp.dvd_mul.1 hdvd with hpm | hpn
          · exact h1 j hj p hp hpm
          · exact h2 j hj p hp hpn
        · rw [if_pos h1, if_neg h2, mul_zero, if_neg]
          intro h12; exact h2 (fun j hj p hp hpn => h12 j hj p hp (dvd_mul_of_dvd_right hpn m))
      · rw [if_neg h1, zero_mul, if_neg]
        intro h12; exact h1 (fun j hj p hp hpm => h12 j hj p hp (dvd_mul_of_dvd_left hpm n))
    have hcpow_mul : ((m * n : ℕ) : ℂ) ^ (-Complex.I * t₁) =
        (m : ℂ) ^ (-Complex.I * t₁) * (n : ℂ) ^ (-Complex.I * t₁) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg hm0.le hn0.le]
    rw [hg_mul, hfm m n, hcpow_mul]; ring
  have hh0_b : ∀ n : ℕ, ‖h0 n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [h0, hn]
    · simp only [h0, hn, ite_false, norm_mul]
      have hg1 : ‖gSub n‖ ≤ 1 := by simp only [gSub]; split_ifs <;> simp
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      have hcp1 : ‖(n : ℂ) ^ (-Complex.I * t₁)‖ = 1 := by
        rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le]
        have : (Real.log (n : ℝ) : ℂ) * (-Complex.I * t₁) = ↑(-(Real.log (n : ℝ) * t₁)) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hcp1, mul_one]
      calc ‖gSub n‖ * ‖f n‖ ≤ 1 * 1 := mul_le_mul hg1 (hfb n) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  -- Rewrite the LHS sums in terms of h0
  have hsum_t : ∑ n ∈ Finset.Icc 1 N, gSub n * f n * (n : ℂ) ^ (-Complex.I * t) =
      ∑ n ∈ Finset.Icc 1 N, h0 n * (n : ℂ) ^ (Complex.I * α) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    simp only [h0, hn0, ite_false]
    rw [mul_assoc (gSub n * f n), ← Complex.cpow_add _ _ hnC]
    congr 2; simp only [α]; push_cast; ring
  have hsum_t1 : ∑ n ∈ Finset.Icc 1 N, gSub n * f n * (n : ℂ) ^ (-Complex.I * t₁) =
      ∑ n ∈ Finset.Icc 1 N, h0 n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
    simp only [h0, hn0, ite_false]
  rw [hsum_t, hsum_t1]
  set S₀N : ℂ := ∑ n ∈ Finset.Icc 1 N, h0 n
  have hS₀N_le : ‖S₀N‖ ≤ (N : ℝ) := by
    calc ‖S₀N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖h0 n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => hh0_b n
      _ = (N : ℝ) := by simp
  -- Step 1: Bound E = ∑_{m ≤ N} ‖gConv h0 m‖ / m ≤ exp(0.857 * log log X)
  set E : ℝ := ∑ m ∈ Finset.Icc 1 N, ‖RenormDev.gConv h0 m‖ / (m : ℝ)
  have hE_le : E ≤ Real.exp ((857 / 1000 : ℝ) * Real.log (Real.log X)) := by
    have heuler := RenormDev.sum_norm_gConv_div_le h0 hh0_1 hh0_mul hh0_b N
    refine heuler.trans (Real.exp_le_exp.2 ?_)
    -- Split primes p ≤ N into:
    -- (A) p ≤ ⌊X⌋₊ and p ∈ ⋃_{j ∈ 𝒜} [P_j, Q_j] (all such p ≤ exp(√(log X)))
    -- (B) p ≤ ⌊X⌋₊ and p ∉ ⋃_{j ∈ 𝒜} [P_j, Q_j]
    -- (C) ⌊X⌋₊ < p ≤ N (≤ 2X): contribution ≤ 2 * ∑_{X < p ≤ 2X} 1/p ≤ 2 * (log 2 + 2) ≤ 6
    let P_all := (Finset.Icc 1 N).filter Nat.Prime
    let P_X := (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime
    let isBad : ℕ → Prop := fun p => ∃ j ∈ 𝒜,
      (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))
    let P_in := P_X.filter isBad
    let P_out := P_X.filter (fun p => ¬ isBad p)
    let P_hi := (Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime
    have hP_sub : P_all ⊆ P_in ∪ P_out ∪ P_hi := by
      intro p hp
      have hp1 := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1
      have hpN := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2
      have hpr := (Finset.mem_filter.1 hp).2
      by_cases hpX : p ≤ ⌊X⌋₊
      · have hpX_mem : p ∈ P_X := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp1, hpX⟩, hpr⟩
        by_cases hb : isBad p
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpX_mem, hb⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpX_mem, hb⟩))
      · push_neg at hpX
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hpX, hpN⟩, hpr⟩)
    have hsum_split : ∑ p ∈ P_all, ‖1 - h0 p‖ / (p : ℝ) ≤
        (∑ p ∈ P_in, ‖1 - h0 p‖ / (p : ℝ)) +
        (∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ)) +
        (∑ p ∈ P_hi, ‖1 - h0 p‖ / (p : ℝ)) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => ‖1 - h0 p‖ / (p : ℝ))
        hP_sub fun p _ _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
      have h2 : ∑ p ∈ P_in ∪ P_out ∪ P_hi, ‖1 - h0 p‖ / (p : ℝ) ≤
          (∑ p ∈ P_in ∪ P_out, ‖1 - h0 p‖ / (p : ℝ)) + (∑ p ∈ P_hi, ‖1 - h0 p‖ / (p : ℝ)) := by
        have hi := Finset.sum_union_inter (s₁ := P_in ∪ P_out) (s₂ := P_hi) (f := fun p : ℕ => ‖1 - h0 p‖ / (p : ℝ))
        have hnn : 0 ≤ ∑ p ∈ (P_in ∪ P_out) ∩ P_hi, ‖1 - h0 p‖ / (p : ℝ) :=
          Finset.sum_nonneg fun p _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
        linarith
      have h3 : ∑ p ∈ P_in ∪ P_out, ‖1 - h0 p‖ / (p : ℝ) ≤
          (∑ p ∈ P_in, ‖1 - h0 p‖ / (p : ℝ)) + (∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ)) := by
        have hi := Finset.sum_union_inter (s₁ := P_in) (s₂ := P_out) (f := fun p : ℕ => ‖1 - h0 p‖ / (p : ℝ))
        have hnn : 0 ≤ ∑ p ∈ P_in ∩ P_out, ‖1 - h0 p‖ / (p : ℝ) :=
          Finset.sum_nonneg fun p _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
        linarith
      linarith
    -- Bound P_in: for p ∈ P_in, gSub p = 0 so ‖1 - h0 p‖ = 1, and p ≤ exp(√(log X))
    set S_in : ℝ := ∑ p ∈ P_in, (1 : ℝ) / (p : ℝ)
    set S_out : ℝ := ∑ p ∈ P_out, (1 : ℝ) / (p : ℝ)
    have hP_in_eq : ∑ p ∈ P_in, ‖1 - h0 p‖ / (p : ℝ) = S_in := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpr : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have hbad : isBad p := (Finset.mem_filter.1 hp).2
      have hg0 : gSub p = 0 := by
        simp only [gSub]; rw [if_neg]
        intro h; rcases hbad with ⟨j, hj, h1, h2⟩; exact h j hj p hpr dvd_rfl ⟨h1, h2⟩
      simp [h0, hpr.ne_zero, hg0]
    -- Bound S_in ≤ (1/2) log log X + 400
    have hS_in_le : S_in ≤ (1 / 2 : ℝ) * Real.log (Real.log X) + 400 := by
      set B := ⌊Real.exp (Real.sqrt (Real.log X))⌋₊
      have hB3 : 3 ≤ B := by
        rw [Nat.le_floor_iff (Real.exp_pos _).le]
        have hsq : (10 : ℝ) ≤ Real.sqrt (Real.log X) := by
          rw [Real.le_sqrt (by norm_num) hlogX_pos.le]; norm_num; linarith
        have := Real.add_one_le_exp (Real.sqrt (Real.log X)); push_cast; linarith
      have hsub_B : P_in ⊆ (Finset.Icc 1 B).filter Nat.Prime := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
        rcases (Finset.mem_filter.1 hp).2 with ⟨j, hj, _, hleQ⟩
        have hjJ := h𝒜 hj
        have hQ_le : (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
            Real.exp (Real.sqrt (Real.log X)) := (Finset.mem_filter.1 hjJ).2
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpr.one_lt.le,
          (Nat.le_floor_iff (Real.exp_pos _).le).2 (hleQ.trans hQ_le)⟩, hpr⟩
      calc S_in ≤ ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun _ _ _ => by positivity
        _ ≤ Real.log (Real.log (B : ℝ)) + 400 := RenormDev.sum_inv_primes_le B hB3
        _ ≤ Real.log (Real.log (Real.exp (Real.sqrt (Real.log X)))) + 400 := by
            have hB_le : (B : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := Nat.floor_le (Real.exp_pos _).le
            have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
            have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
            gcongr
        _ = (1 / 2 : ℝ) * Real.log (Real.log X) + 400 := by
            rw [Real.log_exp, Real.log_sqrt hlogX_pos.le]; ring
    -- Bound S_in + S_out ≤ log log X + 400
    have hS_sum_le : S_in + S_out ≤ Real.log (Real.log X) + 400 := by
      have hdisj : Disjoint P_in P_out :=
        Finset.disjoint_filter.2 fun p _ h1 h2 => h2 h1
      have hunion : P_in ∪ P_out = P_X := Finset.filter_union_filter_not_eq _ _
      rw [show S_in + S_out = ∑ p ∈ P_X, (1 : ℝ) / (p : ℝ) by
        rw [← hunion, Finset.sum_union hdisj]]
      have hfl3 : 3 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hX_pos.le).2 (by
        have h1 : (3 : ℝ) ≤ Real.exp 1000000 := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
        have h2 : Real.exp 1000000 + 1 ≤ Real.exp (Real.exp 1000000) := Real.add_one_le_exp _
        norm_num; linarith)
      calc ∑ p ∈ P_X, (1 : ℝ) / (p : ℝ)
          ≤ Real.log (Real.log ((⌊X⌋₊ : ℕ) : ℝ)) + 400 := RenormDev.sum_inv_primes_le ⌊X⌋₊ hfl3
        _ ≤ Real.log (Real.log X) + 400 := by
            have hfl_le : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX_pos.le
            have hfl_pos : (0 : ℝ) < ((⌊X⌋₊ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < ⌊X⌋₊)
            have hlog_pos : 0 < Real.log ((⌊X⌋₊ : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊X⌋₊))
            gcongr
    -- Bound P_out using Cauchy–Schwarz: ∑_{p ∈ P_out} ‖1 - h0 p‖ / p ≤ √(S_out * 2 * M₀)
    have hP_out_le : ∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ) ≤
        (1 / 2 : ℝ) * Real.sqrt ((Real.log (Real.log X) + 800) * S_out) := by
      have hterm : ∀ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ) ≤
          Real.sqrt (1 / (p : ℝ)) *
          Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ)) := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
        have hnbad : ¬ isBad p := (Finset.mem_filter.1 hp).2
        have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hg1 : gSub p = 1 := by
          simp only [gSub]; rw [if_pos]
          intro j hj q hq hdvd hrange
          have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hpr).1 hdvd
          subst hqp; exact hnbad ⟨j, hj, hrange⟩
        have hh0_p : h0 p = f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ)) := by
          simp only [h0, hpr.ne_zero, ite_false, hg1, one_mul]
          congr 1
          have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
          rw [Complex.cpow_def_of_ne_zero hpC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp0.le]
          congr 1; ring
        have hz_le : ‖h0 p‖ ≤ 1 := hh0_b p
        have h1z_sq : ‖1 - h0 p‖ ^ 2 ≤ 2 * (1 - (h0 p).re) := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
            neg_mul_neg]
          have hnsq : (h0 p).re ^ 2 + (h0 p).im ^ 2 ≤ 1 := by
            calc (h0 p).re ^ 2 + (h0 p).im ^ 2 = ‖h0 p‖ ^ 2 := by
                  rw [Complex.sq_norm, Complex.normSq_apply]; ring
              _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_le 2
              _ = 1 := one_pow 2
          nlinarith
        have hre_eq : (h0 p).re = (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re :=
          congrArg Complex.re hh0_p
        have hre_nn : 0 ≤ 2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) := by
          rw [← hre_eq]; nlinarith [sq_nonneg ‖1 - h0 p‖, h1z_sq]
        have h1z_le : ‖1 - h0 p‖ ≤ Real.sqrt (2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) := by
          rw [← hre_eq, Real.le_sqrt (norm_nonneg _) (by nlinarith [sq_nonneg ‖1 - h0 p‖])]; exact h1z_sq
        calc ‖1 - h0 p‖ / (p : ℝ)
            ≤ Real.sqrt (2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ) := by
              gcongr
          _ = Real.sqrt (1 / (p : ℝ)) *
              Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ)) := by
              rw [← Real.sqrt_mul (by positivity)]
              have heq : 1 / (p : ℝ) * (2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ)) =
                  (2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ) ^ 2 := by ring
              rw [heq, Real.sqrt_div hre_nn, Real.sqrt_sq hp0.le]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq P_out
        (fun p => Real.sqrt (1 / (p : ℝ)))
        (fun p => Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ)))
      have hsq1 : ∑ p ∈ P_out, (Real.sqrt (1 / (p : ℝ))) ^ 2 = S_out :=
        Finset.sum_congr rfl fun p _ => Real.sq_sqrt (by positivity)
      have hsq2 : ∑ p ∈ P_out, (Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ))) ^ 2 ≤
          2 * M₀ := by
        have hterm_nn : ∀ p ∈ P_X, 0 ≤ (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ) := by
          intro p hp
          have hpr : p.Prime := (Finset.mem_filter.1 hp).2
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          have hnorm_le : ‖f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))‖ ≤ 1 := by
            rw [norm_mul]
            have hexp1 : ‖Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))‖ = 1 := by
              have : -Complex.I * t₁ * Real.log (p : ℝ) = ↑(-(t₁ * Real.log (p : ℝ))) * Complex.I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hexp1, mul_one]; exact hfb p
          have hre_le : (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re ≤ 1 :=
            (Complex.re_le_norm _).trans hnorm_le
          exact div_nonneg (by linarith) hp0.le
        have hsq_eq : ∑ p ∈ P_out, (Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ))) ^ 2 =
            2 * ∑ p ∈ P_out, (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hnn := hterm_nn p (Finset.mem_filter.1 hp).1
          rw [Real.sq_sqrt (by linarith [show 2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ) =
            2 * ((1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ)) by ring])]
          ring
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => hterm_nn p hp)
          (by norm_num)
      have hS_out0 : 0 ≤ S_out := Finset.sum_nonneg fun _ _ => by positivity
      have hM₀0 : 0 ≤ 2 * M₀ := by linarith [hsq2, Finset.sum_nonneg (s := P_out) fun p _ => sq_nonneg (Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ)))]
      have hsum_sq : (∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ)) ^ 2 ≤ S_out * ((1 / 4 : ℝ) * (Real.log (Real.log X) + 800)) := by
        have hle1 : ∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ) ≤
            ∑ p ∈ P_out, Real.sqrt (1 / (p : ℝ)) *
              Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ)) :=
          Finset.sum_le_sum hterm
        have hnn1 : 0 ≤ ∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
        calc (∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ)) ^ 2
            ≤ (∑ p ∈ P_out, Real.sqrt (1 / (p : ℝ)) *
                Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ))) ^ 2 :=
              pow_le_pow_left₀ hnn1 hle1 2
          _ ≤ (∑ p ∈ P_out, (Real.sqrt (1 / (p : ℝ))) ^ 2) *
              (∑ p ∈ P_out, (Real.sqrt ((2 * (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re)) / (p : ℝ))) ^ 2) := hcs
          _ ≤ S_out * (2 * M₀) := by rw [hsq1]; exact mul_le_mul_of_nonneg_left hsq2 hS_out0
          _ ≤ S_out * ((1 / 4 : ℝ) * (Real.log (Real.log X) + 800)) := by
              apply mul_le_mul_of_nonneg_left _ hS_out0; linarith
      have hfinal_sq : (∑ p ∈ P_out, ‖1 - h0 p‖ / (p : ℝ)) ^ 2 ≤
          ((1 / 2 : ℝ) * Real.sqrt ((Real.log (Real.log X) + 800) * S_out)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [Finset.sum_nonneg (s := P_out) fun p _ => div_nonneg (norm_nonneg (1 - h0 p)) (Nat.cast_nonneg p),
        Real.sqrt_nonneg ((Real.log (Real.log X) + 800) * S_out)]
    -- Bound P_hi: ∑_{⌊X⌋₊ < p ≤ N} ‖1 - h0 p‖ / p ≤ 2 * (N / X) ≤ 4
    have hP_hi_le : ∑ p ∈ P_hi, ‖1 - h0 p‖ / (p : ℝ) ≤ 4 := by
      have hterm : ∀ p ∈ P_hi, ‖1 - h0 p‖ / (p : ℝ) ≤ 2 / X := by
        intro p hp
        have hp_gt : ⌊X⌋₊ < p := (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1
        have hXp : X < (p : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one X) (by exact_mod_cast hp_gt)
        have h2 : ‖1 - h0 p‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hh0_b p])
        calc ‖1 - h0 p‖ / (p : ℝ) ≤ 2 / (p : ℝ) := by gcongr
          _ ≤ 2 / X := div_le_div_of_nonneg_left (by norm_num) hX_pos hXp.le
      calc ∑ p ∈ P_hi, ‖1 - h0 p‖ / (p : ℝ)
          ≤ ∑ _p ∈ P_hi, (2 / X) := Finset.sum_le_sum hterm
        _ = (P_hi.card : ℝ) * (2 / X) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (2 / X) := by
            gcongr
            have hsub : P_hi ⊆ Finset.Icc 1 N := fun p hp =>
              Finset.mem_Icc.2 ⟨(Finset.mem_filter.1 hp).2.one_lt.le,
                (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).2⟩
            have hc := Finset.card_le_card hsub
            simp only [Nat.card_Icc, Nat.add_sub_cancel] at hc
            exact_mod_cast hc
        _ ≤ (2 * X) * (2 / X) := by gcongr
        _ = 4 := by field_simp; ring
    -- Apply mertens_cs_algebra with L = log log X + 800
    have hS_in_nn : 0 ≤ S_in := Finset.sum_nonneg fun _ _ => by positivity
    have hS_out_nn : 0 ≤ S_out := Finset.sum_nonneg fun _ _ => by positivity
    have halg := RenormDev.mertens_cs_algebra (L := Real.log (Real.log X) + 800)
      (by linarith) hS_in_nn (by linarith) hS_out_nn (by linarith)
    -- 2 + (855/1000) * (llX + 800) + 4 ≤ (857/1000) * llX because llX ≥ 1000000
    linarith [hsum_split, hP_in_eq, hP_out_le, hP_hi_le, halg]
  -- Step 2: Combine abel_renorm + euler_maclaurin_pow + u/N adjustment
  have habel := RenormDev.abel_renorm h0 hh0_1 hh0_mul hh0_b α (by omega : 16 ≤ N)
  have hem := RenormDev.euler_maclaurin_pow α (by linarith : 2 ≤ u)
  -- Rewrite target difference into 3 pieces:
  -- (∑ h0 n * n^{iα} - (S₀N/N) * ∑ n^{iα})
  -- + (S₀N/N) * (∑ n^{iα} - u^{1+iα}/(1+iα))
  -- + (S₀N * (u/N - 1)) * (u^{iα} / (1 + iα))
  have hden0 : (1 : ℂ) + Complex.I * α ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre
  have hden_ge : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.I * α‖ := by
    have hsq : 1 ≤ ‖(1 : ℂ) + Complex.I * α‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
        Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im,
        mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_add]
      nlinarith
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I * α)]
  have hu_pow_split : (u : ℂ) ^ (1 + Complex.I * α) = (u : ℂ) * (u : ℂ) ^ (Complex.I * α) := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hu_pos.ne'), Complex.cpow_one]
  have hnorm_u_pow : ‖(u : ℂ) ^ (Complex.I * α)‖ = 1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hu_pos.ne'), ← Complex.ofReal_log hu_pos.le]
    have : (Real.log u : ℂ) * (Complex.I * α) = ↑(Real.log u * α) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hsplit3 : (∑ n ∈ Finset.Icc 1 N, h0 n * (n : ℂ) ^ (Complex.I * α)) -
      ((u : ℂ) ^ (Complex.I * α) / (1 + Complex.I * α)) * S₀N =
      ((∑ n ∈ Finset.Icc 1 N, h0 n * (n : ℂ) ^ (Complex.I * α)) -
        (S₀N / (N : ℂ)) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α))) +
      (S₀N / (N : ℂ)) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) -
        (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α)) +
      (S₀N / (N : ℂ)) * ((u : ℂ) - (N : ℂ)) * ((u : ℂ) ^ (Complex.I * α) / (1 + Complex.I * α)) := by
    have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [hu_pow_split]; field_simp [hNC, hden0]; ring
  have hαC : ((t₁ : ℂ) - (t : ℂ)) = (α : ℂ) := by simp only [α]; push_cast; rfl
  rw [hαC, hsplit3]
  have hS₀N_div : ‖S₀N / (N : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one (by exact_mod_cast (by omega : 0 < N))]
    exact hS₀N_le
  have hpiece2 : ‖(S₀N / (N : ℂ)) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) -
      (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α))‖ ≤ (2 + 4 * |α|) * (Real.log u + 2) := by
    rw [norm_mul]
    calc ‖S₀N / (N : ℂ)‖ * ‖(∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) -
          (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α)‖
        ≤ 1 * ((2 + 4 * |α|) * (Real.log u + 2)) :=
          mul_le_mul hS₀N_div hem (norm_nonneg _) zero_le_one
      _ = (2 + 4 * |α|) * (Real.log u + 2) := one_mul _
  have hpiece3 : ‖(S₀N / (N : ℂ)) * ((u : ℂ) - (N : ℂ)) *
      ((u : ℂ) ^ (Complex.I * α) / (1 + Complex.I * α))‖ ≤ 1 := by
    rw [norm_mul, norm_mul, norm_div ((u : ℂ) ^ (Complex.I * α)), hnorm_u_pow]
    have huN : ‖(u : ℂ) - (N : ℂ)‖ ≤ 1 := by
      have : (u : ℂ) - (N : ℂ) = ((u - (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hinv : 1 / ‖(1 : ℂ) + Complex.I * α‖ ≤ 1 := (div_le_one (by linarith)).2 hden_ge
    calc ‖S₀N / (N : ℂ)‖ * ‖(u : ℂ) - (N : ℂ)‖ * (1 / ‖(1 : ℂ) + Complex.I * α‖)
        ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul hS₀N_div huN (norm_nonneg _) zero_le_one) hinv (by positivity) (by norm_num)
      _ = 1 := by norm_num
  -- Now bound each term by a fraction of 10^8 * u / (log X)^(2/25)
  have hlogN_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log (N : ℝ) := by
    have h4 : Real.log 4 ≤ (1 / 2 : ℝ) * Real.log X := by
      have : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h1 : Real.log (X / 4) = Real.log X - Real.log 4 := Real.log_div hX_pos.ne' (by norm_num)
    have h2 : Real.log (X / 4) ≤ Real.log (N : ℝ) := Real.log_le_log (by positivity) hN_ge_X4
    linarith
  have hlogX_rpow_pos : 0 < Real.log X ^ (2 / 25 : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
  -- Term A: 1704 * |α| * N * E / log N ≤ 10^4 * u / (log X)^(2/25)
  have htermA : 1704 * |α| * (N : ℝ) * E / Real.log (N : ℝ) ≤ 10000 * u / Real.log X ^ (2 / 25 : ℝ) := by
    have hE_rpow : E ≤ Real.log X ^ (857 / 1000 : ℝ) := by
      calc E ≤ Real.exp ((857 / 1000 : ℝ) * Real.log (Real.log X)) := hE_le
        _ = Real.log X ^ (857 / 1000 : ℝ) := by rw [Real.rpow_def_of_pos hlogX_pos, mul_comm]
    have hprod_rpow : Real.log X ^ (1 / 16 : ℝ) * Real.log X ^ (857 / 1000 : ℝ) * Real.log X ^ (2 / 25 : ℝ) ≤
        Real.log X := by
      rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]
      have h1 : Real.log X ^ ((1 / 16 : ℝ) + 857 / 1000 + 2 / 25) ≤ Real.log X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      simpa using h1
    have hdenN_pos : 0 < Real.log (N : ℝ) := by linarith
    rw [div_le_div_iff₀ hdenN_pos hlogX_rpow_pos]
    calc 1704 * |α| * (N : ℝ) * E * Real.log X ^ (2 / 25 : ℝ)
        ≤ 1704 * Real.log X ^ (1 / 16 : ℝ) * u * Real.log X ^ (857 / 1000 : ℝ) * Real.log X ^ (2 / 25 : ℝ) := by
          gcongr
      _ = 1704 * u * (Real.log X ^ (1 / 16 : ℝ) * Real.log X ^ (857 / 1000 : ℝ) * Real.log X ^ (2 / 25 : ℝ)) := by ring
      _ ≤ 1704 * u * Real.log X := by gcongr
      _ ≤ 10000 * u * Real.log (N : ℝ) := by nlinarith
  -- Term B: 4 * √N ≤ 1000 * u / (log X)^(2/25)
  have htermB : 4 * Real.sqrt (N : ℝ) ≤ 1000 * u / Real.log X ^ (2 / 25 : ℝ) := by
    rw [le_div_iff₀ hlogX_rpow_pos]
    have hrpow_le : Real.log X ^ (2 / 25 : ℝ) ≤ Real.log X := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.log X) (by norm_num : (2 / 25 : ℝ) ≤ 1)
      simpa using this
    have hlogX_le_sqrt : Real.log X ≤ 2 * Real.sqrt X := by
      have h1 : Real.log (Real.sqrt X) ≤ Real.sqrt X := by
        have := Real.add_one_le_exp (Real.log (Real.sqrt X))
        rw [Real.exp_log (Real.sqrt_pos.2 hX_pos)] at this; linarith
      rw [Real.log_sqrt hX_pos.le] at h1; linarith
    have hsqrtN_le : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt X := by
      have h1 : (N : ℝ) ≤ 4 * X := by linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num] at h2
      exact h2
    calc 4 * Real.sqrt (N : ℝ) * Real.log X ^ (2 / 25 : ℝ)
        ≤ 4 * (2 * Real.sqrt X) * (2 * Real.sqrt X) := by
          gcongr; exact hrpow_le.trans hlogX_le_sqrt
      _ = 16 * (Real.sqrt X * Real.sqrt X) := by ring
      _ = 16 * X := by rw [Real.mul_self_sqrt hX_pos.le]
      _ ≤ 1000 * u := by linarith
  -- Term C: (2 + 4 * |α|) * (log u + 2) + 1 ≤ 1000 * u / (log X)^(2/25)
  have htermC : (2 + 4 * |α|) * (Real.log u + 2) + 1 ≤ 1000 * u / Real.log X ^ (2 / 25 : ℝ) := by
    rw [le_div_iff₀ hlogX_rpow_pos]
    have hα_le_log : |α| ≤ Real.log X := hα_le.trans (by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.log X) (by norm_num : (1 / 16 : ℝ) ≤ 1)
      simpa using this)
    have hlogu_le : Real.log u ≤ 2 * Real.log X := by
      have h1 : Real.log u ≤ Real.log (2 * X) := Real.log_le_log hu_pos hu2
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hrpow_le : Real.log X ^ (2 / 25 : ℝ) ≤ Real.log X := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ Real.log X) (by norm_num : (2 / 25 : ℝ) ≤ 1)
      simpa using this
    have hlog3_le_X : (Real.log X) ^ 3 ≤ X := by
      have h1 : Real.log (X ^ (1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) := by
        have := Real.add_one_le_exp (Real.log (X ^ (1 / 4 : ℝ)))
        rw [Real.exp_log (Real.rpow_pos_of_pos hX_pos _)] at this; linarith
      rw [Real.log_rpow hX_pos] at h1
      have hlog4 : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by linarith
      have h64 : (64 : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
        have : (64 : ℝ) ^ 4 ≤ X := by
          have : (64 : ℝ) ^ 4 ≤ Real.exp 100 := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (64 : ℝ) ^ 4 = (2 : ℝ) ^ 24 := by norm_num
              _ ≤ (2 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by norm_num)
              _ ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) h2 100
              _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
          have h100 : Real.exp 100 ≤ X := by
            rw [← Real.exp_log hX_pos]; exact Real.exp_le_exp.2 hlogX_ge_100
          linarith
        calc (64 : ℝ) = ((64 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
      calc (Real.log X) ^ 3 ≤ (4 * X ^ (1 / 4 : ℝ)) ^ 3 := pow_le_pow_left₀ hlogX_pos.le hlog4 3
        _ = 64 * (X ^ (1 / 4 : ℝ)) ^ 3 := by ring
        _ ≤ X ^ (1 / 4 : ℝ) * (X ^ (1 / 4 : ℝ)) ^ 3 := by gcongr
        _ = (X ^ (1 / 4 : ℝ)) ^ 4 := by ring
        _ = X := by rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    have hLHS : ((2 + 4 * |α|) * (Real.log u + 2) + 1) * Real.log X ^ (2 / 25 : ℝ) ≤
        20 * (Real.log X) ^ 3 := by
      have h1 : (2 + 4 * |α|) * (Real.log u + 2) + 1 ≤ 20 * (Real.log X) ^ 2 := by
        nlinarith [abs_nonneg α, Real.log_nonneg (by linarith : (1 : ℝ) ≤ u)]
      calc ((2 + 4 * |α|) * (Real.log u + 2) + 1) * Real.log X ^ (2 / 25 : ℝ)
          ≤ (20 * (Real.log X) ^ 2) * Real.log X :=
            mul_le_mul h1 hrpow_le hlogX_rpow_pos.le (by positivity)
        _ = 20 * (Real.log X) ^ 3 := by ring
    linarith
  have htri : ‖((∑ n ∈ Finset.Icc 1 N, h0 n * (n : ℂ) ^ (Complex.I * α)) -
      (S₀N / (N : ℂ)) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α))) +
      (S₀N / (N : ℂ)) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) -
        (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α)) +
      (S₀N / (N : ℂ)) * ((u : ℂ) - (N : ℂ)) * ((u : ℂ) ^ (Complex.I * α) / (1 + Complex.I * α))‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 N, h0 n * (n : ℂ) ^ (Complex.I * α)) -
        (S₀N / (N : ℂ)) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α))‖ +
      ‖(S₀N / (N : ℂ)) * ((∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α)) -
        (u : ℂ) ^ (1 + Complex.I * α) / (1 + Complex.I * α))‖ +
      ‖(S₀N / (N : ℂ)) * ((u : ℂ) - (N : ℂ)) * ((u : ℂ) ^ (Complex.I * α) / (1 + Complex.I * α))‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hfinal_div : 12000 * u / Real.log X ^ (2 / 25 : ℝ) ≤ 10 ^ 8 * u / Real.log X ^ (2 / 25 : ℝ) := by
    gcongr; norm_num
  have habel' : ‖(∑ n ∈ Finset.Icc 1 N, h0 n * (n : ℂ) ^ (Complex.I * α)) -
      (S₀N / (N : ℂ)) * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (Complex.I * α))‖ ≤
      4 * Real.sqrt (N : ℝ) + 1704 * |α| * (N : ℝ) * E / Real.log (N : ℝ) := habel
  have h12000 : 10000 * u / Real.log X ^ (2 / 25 : ℝ) + 1000 * u / Real.log X ^ (2 / 25 : ℝ) +
      1000 * u / Real.log X ^ (2 / 25 : ℝ) = 12000 * u / Real.log X ^ (2 / 25 : ℝ) := by ring
  linarith [htri, habel', hpiece2, hpiece3, htermA, htermB, htermC, h12000, hfinal_div]
