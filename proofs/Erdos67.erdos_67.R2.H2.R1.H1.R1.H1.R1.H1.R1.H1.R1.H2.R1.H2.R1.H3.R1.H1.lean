import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius Classical

namespace SieveDev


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

/-- Sum of `ω n` over `n < N` is bounded by `N * (log (log N) + 400)` for `N ≥ 3`. -/
lemma sum_omega_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ range N, (ω n : ℝ) ≤ (N : ℝ) * (log (log (N : ℝ)) + 400) := by
  have hω_eq : ∀ n ∈ range N, (ω n : ℝ) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, if p ∣ n ∧ 0 < n then (1 : ℝ) else 0 := by
    intro n hn
    have hn_lt : n < N := mem_range.mp hn
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
      change (n.primeFactors.card : ℝ) = _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hp, hpn, -⟩
        exact ⟨⟨⟨hp.pos, le_trans (Nat.le_of_dvd hn_pos hpn) (le_of_lt hn_lt)⟩, hp⟩, hpn, hn_pos⟩
      · rintro ⟨⟨-, hp⟩, hpn, -⟩
        exact ⟨hp, hpn, hn_pos.ne'⟩
  calc ∑ n ∈ range N, (ω n : ℝ)
      = ∑ n ∈ range N, ∑ p ∈ (Icc 1 N).filter Nat.Prime,
          if p ∣ n ∧ 0 < n then (1 : ℝ) else 0 := sum_congr rfl hω_eq
    _ = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ∑ n ∈ range N,
          if p ∣ n ∧ 0 < n then (1 : ℝ) else 0 := sum_comm
    _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, (N : ℝ) / (p : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
          have hsub : (range N).filter (fun n => p ∣ n ∧ 0 < n) ⊆
              (Icc 1 (N / p)).image (fun k => p * k) := by
            intro n hn
            simp only [mem_filter, mem_range, mem_image, mem_Icc] at hn ⊢
            obtain ⟨hnN, ⟨k, rfl⟩, hpos⟩ := hn
            refine ⟨k, ⟨?_, ?_⟩, rfl⟩
            · by_contra hk0; push Not at hk0; interval_cases k; simp at hpos
            · exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; omega)
          have hcard : ((range N).filter (fun n => p ∣ n ∧ 0 < n)).card ≤ N / p := by
            calc _ ≤ ((Icc 1 (N / p)).image (fun k => p * k)).card := card_le_card hsub
              _ ≤ (Icc 1 (N / p)).card := card_image_le
              _ = N / p := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (N / p) 1
          calc (((range N).filter (fun n => p ∣ n ∧ 0 < n)).card : ℝ)
              ≤ ((N / p : ℕ) : ℝ) := by exact_mod_cast hcard
            _ ≤ (N : ℝ) / (p : ℝ) := by
                rw [le_div_iff₀ (by positivity)]
                exact_mod_cast Nat.div_mul_le_self N p
    _ = (N : ℝ) * ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
    _ ≤ (N : ℝ) * (log (log (N : ℝ)) + 400) :=
          mul_le_mul_of_nonneg_left (sum_inv_primes_le N hN) (Nat.cast_nonneg N)

/-- Bound on `∑_{p ≤ Y} log p / (p - 1) ≤ 2 * log Y + 120` for `Y ≥ 1`. -/
lemma sum_prime_log_div_sub_one (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ p ∈ (Icc 1 Y).filter Nat.Prime, log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * log (Y : ℝ) + 120 := by
  have h1 : ∑ p ∈ (Icc 1 Y).filter Nat.Prime, log (p : ℝ) / ((p : ℝ) - 1) ≤
      2 * ∑ p ∈ (Icc 1 Y).filter Nat.Prime, log (p : ℝ) / (p : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have hlog_nn : 0 ≤ log (p : ℝ) := log_nonneg (by linarith)
    have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    rw [show 2 * (log (p : ℝ) / (p : ℝ)) = log (p : ℝ) * (2 / (p : ℝ)) by ring,
        show log (p : ℝ) / ((p : ℝ) - 1) = log (p : ℝ) * (1 / ((p : ℝ) - 1)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hlog_nn
    rw [div_le_div_iff₀ hsub_pos hp_pos]
    linarith
  have hm := mertens_first_nat Y hY
  rw [abs_le] at hm
  linarith [h1, hm.2]

/- ## Section 3: Finite-Degree Bonferroni (Truncated Inclusion-Exclusion) -/

/-- Exact alternating binomial partial sum:
for `r ≥ 1`, `∑_{k=0}^m (-1)^k * C(r, k) = (-1)^m * C(r - 1, m)`. -/
private lemma alt_sum_choose (r m : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ range (m + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) =
      (-1 : ℝ) ^ m * (Nat.choose (r - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hpascal : Nat.choose r (m + 1) = Nat.choose (r - 1) m + Nat.choose (r - 1) (m + 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.choose_succ_succ, add_comm]
    rw [hpascal, Nat.cast_add, pow_succ]
    ring

/-- Bonferroni upper and lower bounds for the indicator of `r = 0`:
for any `d₀ : ℕ` and `r : ℕ`,
`∑_{k=0}^{2*d₀+1} (-1)^k C(r, k) ≤ (if r = 0 then 1 else 0) ≤ ∑_{k=0}^{2*d₀} (-1)^k C(r, k)`. -/
lemma bonferroni_indicator (r d₀ : ℕ) :
    ∑ k ∈ range (2 * d₀ + 2), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) ≤
      (if r = 0 then (1 : ℝ) else 0) ∧
    (if r = 0 then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (2 * d₀ + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · constructor
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · simp
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    simp only [if_neg hr0]
    constructor
    · rw [alt_sum_choose r (2 * d₀ + 1) hr1]
      have hpow : (-1 : ℝ) ^ (2 * d₀ + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow]
      have : (0 : ℝ) ≤ (Nat.choose (r - 1) (2 * d₀ + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [alt_sum_choose r (2 * d₀) hr1]
      have hpow : (-1 : ℝ) ^ (2 * d₀) = 1 := by rw [pow_mul]; norm_num
      rw [hpow, one_mul]
      exact Nat.cast_nonneg _

/-- Elementary upper bound on the `k`-th elementary symmetric sum of `f` over a finset `S`:
`∑_{A ∈ powersetCard k S} ∏ p ∈ A, f p ≤ (∑ p ∈ S, f p)^k / k!` for `f ≥ 0`. -/
lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) ≤ (∑ x ∈ S, f x) ^ k / (Nat.factorial k : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))]
  -- Prove `k! * ∑_{A ∈ powersetCard k S} ∏ x ∈ A, f x ≤ (∑ x ∈ S, f x)^k` by induction on `k`.
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x) ≤
        (∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x) := by
      -- Double count pairs `(x, B)` with `x ∈ S \ B`, `B ∈ powersetCard k S`, forming `A = insert x B`:
      have h1 : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x) =
          ∑ A ∈ S.powersetCard (k + 1), ∑ x ∈ A, f x * ∏ y ∈ A.erase x, f y := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have hcard : A.card = k + 1 := (mem_powersetCard.mp hA).2
        have hterm : ∀ x ∈ A, f x * ∏ y ∈ A.erase x, f y = ∏ y ∈ A, f y := fun x hx =>
          mul_prod_erase A f hx
        rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
      rw [h1, sum_mul]
      have h2 : ∑ A ∈ S.powersetCard (k + 1), ∑ x ∈ A, f x * ∏ y ∈ A.erase x, f y =
          ∑ x ∈ S, f x * ∑ B ∈ (S.erase x).powersetCard k, (∏ y ∈ B, f y) := by
        -- Reindex `(A, x)` with `x ∈ A ⊆ S, |A|=k+1` to `(x, B)` with `x ∈ S, B ⊆ S.erase x, |B|=k`.
        trans ∑ p ∈ (S.powersetCard (k + 1)).sigma (fun A => A), f p.2 * ∏ y ∈ p.1.erase p.2, f y
        · rw [sum_sigma]
        trans ∑ p ∈ S.sigma (fun x => (S.erase x).powersetCard k), f p.1 * ∏ y ∈ p.2, f y
        · refine sum_nbij (fun p => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨A, x⟩ hp
            simp only [mem_sigma, mem_powersetCard] at hp ⊢
            refine ⟨hp.1.1 hp.2, ?_, ?_⟩
            · intro y hy
              rw [mem_erase] at hy ⊢
              exact ⟨hy.1, hp.1.1 hy.2⟩
            · rw [card_erase_of_mem hp.2, hp.1.2]; omega
          · intro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ heq
            simp only [mem_coe, mem_sigma, mem_powersetCard] at hp₁ hp₂
            simp only [Sigma.mk.inj_iff] at heq
            obtain ⟨rfl, hB⟩ := heq
            have hB' : A₁.erase x₁ = A₂.erase x₁ := eq_of_heq hB
            have hA : A₁ = A₂ := by
              rw [← insert_erase hp₁.2, hB', insert_erase hp₂.2]
            subst hA; rfl
          · intro ⟨x, B⟩ hp
            simp only [mem_coe, mem_sigma, mem_powersetCard] at hp
            have hxB : x ∉ B := fun hx => (mem_erase.mp (hp.2.1 hx)).1 rfl
            refine ⟨⟨insert x B, x⟩, ?_, ?_⟩
            · simp only [mem_coe, mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
              refine ⟨?_, ?_⟩
              · intro y hy
                rcases mem_insert.mp hy with rfl | hyB
                · exact hp.1
                · exact (mem_erase.mp (hp.2.1 hyB)).2
              · rw [card_insert_of_notMem hxB, hp.2.2]
            · simp [erase_insert hxB]
          · intro ⟨A, x⟩ _; rfl
        · rw [sum_sigma]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
      rw [h2]
      refine sum_le_sum fun x hx => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf x hx)
      refine sum_le_sum_of_subset_of_nonneg ?_ fun B hB _ =>
        prod_nonneg fun y hy => hf y ((mem_powersetCard.mp hB).1 hy)
      intro B hB
      simp only [mem_powersetCard] at hB ⊢
      exact ⟨Subset.trans hB.1 (erase_subset x S), hB.2⟩
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ']
    calc (∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x)) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x)) := by ring
      _ ≤ (Nat.factorial k : ℝ) * ((∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ x ∈ S, f x) * ((∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x)) * (Nat.factorial k : ℝ)) := by ring
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ k :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg hf)

/-- Product expansion `∏_{x ∈ S} (1 - f x) = ∑_{k=0}^{|S|} (-1)^k ∑_{A ∈ powersetCard k S} ∏_{x ∈ A} f x`. -/
lemma prod_one_sub_eq_sum_powersetCard {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∏ x ∈ S, (1 - f x) =
      ∑ k ∈ range (S.card + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) := by
  have h1 : ∏ x ∈ S, (1 - f x) = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (∏ x ∈ A, f x) := by
    have hsub : ∀ x, (1 - f x) = (-f x) + 1 := fun x => by ring
    simp_rw [hsub, prod_add]
    refine sum_congr rfl fun A _ => ?_
    simp only [prod_const_one, mul_one, prod_neg]
  rw [h1]
  -- Group `S.powerset` by cardinality `k ∈ range (S.card + 1)`.
  have hbi : S.powerset = (range (S.card + 1)).biUnion (fun k => S.powersetCard k) := by
    ext A
    simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro hA
      exact ⟨A.card, Nat.lt_succ_of_le (card_le_card hA), hA, rfl⟩
    · rintro ⟨_, _, hA, _⟩; exact hA
  have hdisj : Set.PairwiseDisjoint (range (S.card + 1) : Set ℕ) (fun k => S.powersetCard k) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro A hAa hAb
    exact hab ((mem_powersetCard.mp hAa).2.symm.trans (mem_powersetCard.mp hAb).2)
  rw [hbi, sum_biUnion hdisj]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [(mem_powersetCard.mp hA).2]

/-- Truncated Bonferroni error bound for counting integers `m ∈ Icc 1 M` coprime to all primes in `S`. -/
lemma coprime_count_bonferroni (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M d₀ : ℕ) :
    let Lsum : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    |(((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) -
      (M : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))| ≤
    (M : ℝ) * (∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ)) +
      ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k := by
  intro Lsum
  have hdvd_iff : ∀ m : ℕ, ∀ A ∈ S.powerset, (∏ p ∈ A, p) ∣ m ↔ ∀ p ∈ A, p ∣ m := by
    intro m A hA
    have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (mem_powerset.mp hA hp)
    induction A using Finset.induction_on with
    | empty => simp
    | insert a B ha ih =>
      rw [prod_insert ha]
      have haP : a.Prime := hAp a (mem_insert_self a B)
      have hBp : ∀ p ∈ B, p.Prime := fun p hp => hAp p (mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ B, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact (Nat.coprime_primes haP (hBp p hp)).mpr hne
      have hsubB : B ∈ S.powerset := mem_powerset.mpr
        (Subset.trans (subset_insert a B) (mem_powerset.mp hA))
      constructor
      · intro h
        intro p hp
        rcases mem_insert.mp hp with rfl | hpB
        · exact dvd_trans (dvd_mul_right p _) h
        · exact (ih hsubB hBp).mp (dvd_trans (dvd_mul_left _ a) h) p hpB
      · intro hall
        exact hcop.mul_dvd_of_dvd_of_dvd (hall a (mem_insert_self a B))
          ((ih hsubB hBp).mpr fun p hp => hall p (mem_insert_of_mem hp))
  have hdvd_count : ∀ A ∈ S.powerset,
      (((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m)).card : ℝ) = ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro A hA
    have hprod_pos : 0 < ∏ p ∈ A, p :=
      prod_pos fun p hp => (hS p (mem_powerset.mp hA hp)).pos
    have hfilt : (Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m) =
        (Icc 1 (M / ∏ p ∈ A, p)).image (fun k => (∏ p ∈ A, p) * k) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, hall⟩
        have hdvd : (∏ p ∈ A, p) ∣ m := (hdvd_iff m A hA).mpr hall
        obtain ⟨k, rfl⟩ := hdvd
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hm1
        · exact (Nat.le_div_iff_mul_le hprod_pos).mpr (by rw [mul_comm]; exact hmM)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hprod_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hprod_pos).mp hkdiv⟩, ?_⟩
        exact (hdvd_iff _ A hA).mp (dvd_mul_right _ k)
    rw [hfilt, card_image_of_injective _ (mul_right_injective₀ hprod_pos.ne'), Nat.card_Icc,
        Nat.add_sub_cancel]
  -- Exact sum over `m ∈ Icc 1 M` of `∑_{k < K} (-1)^k C(r(m), k)`:
  have hbonf_sum : ∀ K : ℕ,
      ∑ m ∈ Icc 1 M, ∑ k ∈ range K, ((-1 : ℝ) ^ k * (Nat.choose (S.filter (· ∣ m)).card k : ℝ)) =
      ∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro K
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    have hch : ∀ m ∈ Icc 1 M, (Nat.choose (S.filter (· ∣ m)).card k : ℝ) =
        ∑ A ∈ S.powersetCard k, if ∀ p ∈ A, p ∣ m then (1 : ℝ) else 0 := by
      intro m _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← card_powersetCard]
      congr 1
      ext A
      simp only [mem_powersetCard, mem_filter, subset_iff]
      constructor
      · rintro ⟨hA, hcard⟩
        exact ⟨⟨fun p hp => (hA hp).1, hcard⟩, fun p hp => (hA hp).2⟩
      · rintro ⟨⟨hA, hcard⟩, hall⟩
        exact ⟨fun p hp => ⟨hA hp, hall p hp⟩, hcard⟩
    rw [sum_congr rfl hch, sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact hdvd_count A (mem_powerset.mpr (mem_powersetCard.mp hA).1)
  -- Floor vs real difference for any `K ≤ 2 * d₀ + 2`:
  have hfloor_err : ∀ K : ℕ, K ≤ 2 * d₀ + 2 →
      |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ)) -
        (M : ℝ) * ∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| ≤
      ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k := by
    intro K hK
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range K,
              |(-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) -
                (M : ℝ) * ((-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range K, (S.card : ℝ) ^ k := by
            refine sum_le_sum fun k _ => ?_
            have hfac : (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) -
                (M : ℝ) * ((-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) =
                (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k,
                  (((M / ∏ p ∈ A, p : ℕ) : ℝ) - (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) := by
              rw [sum_sub_distrib, ← mul_sum]; ring
            rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc _ ≤ ∑ A ∈ S.powersetCard k,
                      |((M / ∏ p ∈ A, p : ℕ) : ℝ) - (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| :=
                    abs_sum_le_sum_abs _ _
              _ ≤ ∑ _A ∈ S.powersetCard k, (1 : ℝ) := by
                    refine sum_le_sum fun A hA => ?_
                    have hprod_pos : 0 < ∏ p ∈ A, p :=
                      prod_pos fun p hp => (hS p ((mem_powersetCard.mp hA).1 hp)).pos
                    have hprod_eq : (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 1 / ((∏ p ∈ A, p : ℕ) : ℝ) := by
                      rw [prod_div_distrib, prod_const_one, Nat.cast_prod]
                    rw [hprod_eq, mul_one_div, abs_le]
                    have hposR : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos
                    constructor
                    · have h1 : M < (M / ∏ p ∈ A, p + 1) * (∏ p ∈ A, p) := by
                        have := Nat.div_add_mod M (∏ p ∈ A, p)
                        have := Nat.mod_lt M hprod_pos
                        nlinarith
                      have h2 : (M : ℝ) < (((M / ∏ p ∈ A, p : ℕ) : ℝ) + 1) * ((∏ p ∈ A, p : ℕ) : ℝ) := by
                        exact_mod_cast h1
                      have h3 : (M : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) < ((M / ∏ p ∈ A, p : ℕ) : ℝ) + 1 :=
                        (div_lt_iff₀ hposR).mpr h2
                      linarith
                    · have h1 : ((M / ∏ p ∈ A, p : ℕ) : ℝ) ≤ (M : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) := by
                        rw [le_div_iff₀ hposR]
                        exact_mod_cast Nat.div_mul_le_self M (∏ p ∈ A, p)
                      linarith
              _ = ((S.powersetCard k).card : ℝ) := by simp
              _ ≤ (S.card : ℝ) ^ k := by
                    rw [card_powersetCard]
                    have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
                    exact le_trans (Nat.choose_le_pow_div k S.card) (div_le_self (by positivity) hfac1)
      _ ≤ ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k :=
            sum_le_sum_of_subset_of_nonneg (range_mono hK) fun _ _ _ => by positivity
  -- Tail error between `∏_{p ∈ S} (1 - 1/p)` and `∑_{k < K} (-1)^k ∑_{A ∈ powersetCard k S} ∏ 1/p`:
  have htail_err : ∀ K : ℕ, 2 * d₀ + 1 ≤ K →
      |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) -
        ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))| ≤
      ∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
    intro K hK
    rw [prod_one_sub_eq_sum_powersetCard]
    have hzero : ∀ k, S.card < k →
        (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 0 := by
      intro k hk
      rw [powersetCard_eq_empty.mpr hk, sum_empty, mul_zero]
    have hdiff_eq :
        (∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) -
        (∑ k ∈ range (S.card + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) =
        - ∑ k ∈ Icc K S.card, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
      by_cases hKS : K ≤ S.card + 1
      · have hsplit : range (S.card + 1) = range K ∪ Icc K S.card := by
          ext k; simp only [mem_range, mem_union, mem_Icc]; omega
        have hd : Disjoint (range K) (Icc K S.card) := by
          rw [disjoint_left]; intro k hk1 hk2
          simp only [mem_range, mem_Icc] at hk1 hk2; omega
        rw [hsplit, sum_union hd]; ring
      · push Not at hKS
        have hIcc : Icc K S.card = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
        rw [hIcc, sum_empty, neg_zero]
        have hsplit : range K = range (S.card + 1) ∪ Icc (S.card + 1) (K - 1) := by
          ext k; simp only [mem_range, mem_union, mem_Icc]; omega
        have hd : Disjoint (range (S.card + 1)) (Icc (S.card + 1) (K - 1)) := by
          rw [disjoint_left]; intro k hk1 hk2
          simp only [mem_range, mem_Icc] at hk1 hk2; omega
        rw [hsplit, sum_union hd]
        have hsum0 : ∑ k ∈ Icc (S.card + 1) (K - 1),
            (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 0 :=
          sum_eq_zero fun k hk => hzero k (by have := (mem_Icc.mp hk).1; omega)
        rw [hsum0, add_zero, sub_self]
    rw [hdiff_eq, abs_neg]
    calc _ ≤ ∑ k ∈ Icc K S.card,
              |(-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Icc K S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
            refine sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (sum_nonneg fun A _ => prod_nonneg fun p _ => by positivity)]
            exact sum_powersetCard_prod_le S (fun p => (1 : ℝ) / (p : ℝ)) (fun p _ => by positivity) k
      _ ≤ ∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
            · intro k hk; simp only [mem_Icc] at hk ⊢; omega
            · have : 0 ≤ Lsum := sum_nonneg fun p _ => by positivity
              positivity
  -- Combine Bonferroni lower bound (`K = 2*d₀+2`) and upper bound (`K = 2*d₀+1`):
  have hcount_eq : (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) =
      ∑ m ∈ Icc 1 M, if (S.filter (· ∣ m)).card = 0 then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext m
    simp only [mem_filter, card_eq_zero, filter_eq_empty_iff]
  have hlow_bonf : ∑ k ∈ range (2 * d₀ + 2), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) ≤
      (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) := by
    rw [hcount_eq, ← hbonf_sum]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S.filter (· ∣ m)).card d₀).1
  have hhigh_bonf : (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) ≤
      ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    rw [hcount_eq, ← hbonf_sum]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S.filter (· ∣ m)).card d₀).2
  have hf1 := hfloor_err (2 * d₀ + 2) le_rfl
  have hf2 := hfloor_err (2 * d₀ + 1) (by omega)
  have ht1 := htail_err (2 * d₀ + 2) (by omega)
  have ht2 := htail_err (2 * d₀ + 1) le_rfl
  rw [abs_le] at hf1 hf2 ht1 ht2 ⊢
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  constructor
  · have hm1 := mul_le_mul_of_nonneg_left ht1.1 hMnn
    linarith [hlow_bonf, hf1.1, hm1]
  · have hm2 := mul_le_mul_of_nonneg_left ht2.2 hMnn
    linarith [hhigh_bonf, hf2.2, hm2]


/-! ## New: tail of the exponential series -/

lemma tail_term (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : 2 * Real.exp 1 * L ≤ k) (hk1 : 1 ≤ k) :
    L ^ k / (Nat.factorial k : ℝ) ≤ (1 / 2) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfac : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp k := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hkpos.le k
  have hfpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have h1 : L ^ k / (Nat.factorial k : ℝ) ≤ L ^ k * Real.exp k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfpos (by positivity)]
    rw [div_le_iff₀ hfpos] at hfac
    calc L ^ k * (k : ℝ) ^ k ≤ L ^ k * (Real.exp k * Nat.factorial k) := by gcongr
      _ = L ^ k * Real.exp k * Nat.factorial k := by ring
  refine h1.trans ?_
  have hek : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hek, ← mul_pow, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hkpos]
  linarith

lemma tail_bound (L : ℝ) (hL : 0 ≤ L) (s n : ℕ) (hs : 2 * Real.exp 1 * L ≤ s) (hs1 : 1 ≤ s) :
    ∑ k ∈ Finset.Icc s n, L ^ k / (Nat.factorial k : ℝ) ≤ 2 * (1 / 2) ^ s := by
  calc ∑ k ∈ Finset.Icc s n, L ^ k / (Nat.factorial k : ℝ) ≤ ∑ k ∈ Finset.Icc s n, ((1 : ℝ) / 2) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        exact tail_term L hL k (le_trans hs (by exact_mod_cast hk.1)) (le_trans hs1 hk.1)
    _ ≤ 2 * (1 / 2) ^ s := by
        rcases le_or_gt s n with hsn | hsn
        · have e : ∑ k ∈ Finset.Icc s n, ((1 : ℝ) / 2) ^ k =
              (1 / 2) ^ s * ∑ i ∈ Finset.range (n + 1 - s), ((1 : ℝ) / 2) ^ i := by
            have hIcc : Finset.Icc s n = Finset.Ico s (n + 1) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [Finset.mul_sum, hIcc, Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => by rw [pow_add]
          rw [e, mul_comm 2]
          gcongr
          rw [geom_sum_eq (by norm_num)]
          have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1 - s) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-! ## New: Mertens product over `[P, Q]` -/

lemma prod_bound (P Q : ℝ) (hP : 10 < P) (hPQ : P ^ 2 < Q) :
    ∏ p ∈ (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)), (1 - (1 : ℝ) / p) ≤
        4 * Real.exp 80 * (Real.log P / Real.log Q) ∧
      ∑ p ∈ (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)), (1 : ℝ) / p ≤
        Real.log (Real.log Q) + 81 := by
  set S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)) with hS
  set a := ⌈P⌉₊ with ha
  set b := ⌊Q⌋₊ with hb
  have hP0 : 0 < P := by linarith
  have hQ100 : 100 < Q := by nlinarith
  have ha1 : P ≤ a := Nat.le_ceil P
  have ha2 : (a : ℝ) < P + 1 := Nat.ceil_lt_add_one hP0.le
  have hb1 : (b : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hb2 : Q - 1 < b := Nat.sub_one_lt_floor Q
  have ha10 : (10 : ℝ) < a := lt_of_lt_of_le hP ha1
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by nlinarith
    exact_mod_cast this
  have ha2' : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
  have hmert := mertens_second_Ioc_nat ha2' hab
  have hla : 2 ≤ Real.log (a : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) (by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1])
  have h160 : 160 / Real.log (a : ℝ) ≤ 80 := by rw [div_le_iff₀ (by linarith)]; linarith
  set T := (Ioc a b).filter Nat.Prime with hT
  have hTS : T ⊆ S := by
    intro p hp
    simp only [hT, hS, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, hp.2, ?_⟩
    have : (a : ℝ) < p := by exact_mod_cast hp.1.1
    linarith
  have hnn : ∀ p ∈ S, (0 : ℝ) ≤ 1 / p := fun p _ => by positivity
  have hLT : ∑ p ∈ T, (1 : ℝ) / p ≤ ∑ p ∈ S, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hTS (fun p hp _ => hnn p hp)
  rw [abs_le] at hmert
  have hlb : (b : ℝ) ≥ Real.sqrt Q := by
    have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (by linarith)
    have hs10 : 10 ≤ Real.sqrt Q := by
      rw [show (10 : ℝ) = Real.sqrt 100 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hQ100.le
    nlinarith
  have hlogb : Real.log Q / 2 ≤ Real.log (b : ℝ) := by
    have : Real.log (Real.sqrt Q) = Real.log Q / 2 := Real.log_sqrt (by linarith)
    rw [← this]; exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hlb
  have hloga : Real.log (a : ℝ) ≤ 2 * Real.log P := by
    have h1 : (a : ℝ) ≤ P ^ 2 := by nlinarith
    have : Real.log (P ^ 2) = 2 * Real.log P := by rw [Real.log_pow]; norm_num
    rw [← this]; exact Real.log_le_log (by linarith) h1
  have hlP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlbpos : 0 < Real.log (b : ℝ) := by linarith
  have hlapos : 0 < Real.log (a : ℝ) := by linarith
  constructor
  · -- product
    have hprod : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.1.two_le
        have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
        linarith
      · intro p _
        have := Real.add_one_le_exp (-(1 / (p : ℝ)))
        linarith
    rw [← Real.exp_sum] at hprod
    refine hprod.trans ?_
    have hL : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) - 80 ≤ ∑ p ∈ S, (1 : ℝ) / p := by linarith
    have h1 : Real.exp (∑ p ∈ S, -(1 / (p : ℝ))) ≤
        Real.exp (80 - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) := by
      apply Real.exp_le_exp.2
      rw [Finset.sum_neg_distrib]; linarith
    refine h1.trans ?_
    rw [Real.exp_sub, Real.exp_log (by positivity)]
    rw [div_div_eq_mul_div, mul_div_assoc]
    have h2 : Real.log (a : ℝ) / Real.log (b : ℝ) ≤ 4 * (Real.log P / Real.log Q) := by
      rw [div_le_iff₀ hlbpos]
      calc Real.log (a : ℝ) ≤ 2 * Real.log P := hloga
        _ = 4 * (Real.log P / Real.log Q) * (Real.log Q / 2) := by field_simp; ring
        _ ≤ 4 * (Real.log P / Real.log Q) * Real.log (b : ℝ) := by gcongr
    calc Real.exp 80 * (Real.log (a : ℝ) / Real.log (b : ℝ)) ≤ Real.exp 80 * (4 * (Real.log P / Real.log Q)) := by
          gcongr
      _ = 4 * Real.exp 80 * (Real.log P / Real.log Q) := by ring
  · -- sum
    have hSdiff : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ T, (1 : ℝ) / p + 1 := by
      have hsub : S ⊆ insert a T := by
        intro p hp
        simp only [hS, hT, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
        by_cases hpa : p = a
        · exact Or.inl hpa
        · right
          refine ⟨⟨?_, hp.1.2⟩, hp.2.1⟩
          have h1 : P ≤ (p : ℝ) := hp.2.2
          have h2 : a ≤ p := Nat.ceil_le.2 h1
          omega
      calc ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ insert a T, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (1 : ℝ) / a + ∑ p ∈ T, (1 : ℝ) / p := by
            by_cases haT : a ∈ T
            · rw [Finset.insert_eq_of_mem haT]
              have : (0 : ℝ) ≤ 1 / a := by positivity
              linarith
            · rw [Finset.sum_insert haT]
        _ ≤ ∑ p ∈ T, (1 : ℝ) / p + 1 := by
            have : (1 : ℝ) / a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith
    have h1 : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ Real.log (Real.log Q) := by
      rw [Real.log_div hlbpos.ne' hlapos.ne']
      have h2 : Real.log (Real.log (b : ℝ)) ≤ Real.log (Real.log Q) :=
        Real.log_le_log hlbpos (Real.log_le_log (by linarith) hb1)
      have h3 : 0 ≤ Real.log (Real.log (a : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    linarith

lemma interval_count (X P Q : ℝ) (hX : 0 ≤ X) (hP : 10 < P) (hPQ : P ^ 2 < Q) (d₀ : ℕ)
    (hd : 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ 2 * d₀ + 1) :
    (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤
      X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (2 * (1 / 2) ^ (2 * d₀ + 1)) +
        (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
  set S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)) with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hQ0 : 0 < Q := by nlinarith
  have hfeq : (Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q) =
      (Icc 1 ⌊X⌋₊).filter (fun m => ∀ p ∈ S, ¬p ∣ m) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · intro h p hp hpn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hp
      exact h ⟨p, hp.2.1, hpn, hp.2.2, le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hQ0.le)⟩
    · rintro h ⟨p, hp, hpn, h1, h2⟩
      refine h p ?_ hpn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_lt.le, Nat.le_floor h2⟩, hp, h1⟩
  rw [hfeq]
  have hb := coprime_count_bonferroni S hSp ⌊X⌋₊ d₀
  simp only at hb
  rw [abs_le] at hb
  obtain ⟨hprod, hsum⟩ := prod_bound P Q hP hPQ
  rw [← hS] at hprod hsum
  have hM : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  have hprod0 : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 := (hSp p hp).two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hL0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := Finset.sum_nonneg fun p _ => by positivity
  have hlQ : 0 ≤ Real.log (Real.log Q) := Real.log_nonneg (by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_d9; nlinarith))
  have htail := tail_bound (∑ p ∈ S, (1 : ℝ) / p) hL0 (2 * d₀ + 1) S.card (by
    have : 2 * Real.exp 1 * (∑ p ∈ S, (1 : ℝ) / p) ≤ 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) := by
      gcongr
    push_cast; linarith) (by omega)
  have htail0 : 0 ≤ ∑ k ∈ Icc (2 * d₀ + 1) S.card, (∑ p ∈ S, (1 : ℝ) / p) ^ k / (Nat.factorial k : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  have hcardS : (S.card : ℝ) ≤ Q := by
    have h1 : S.card ≤ ⌊Q⌋₊ := by
      calc S.card ≤ (Icc 1 ⌊Q⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊Q⌋₊ := by simp
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hQ0.le)
  have hpow : ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k ≤ (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
    calc ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k ≤ ∑ k ∈ range (2 * d₀ + 2), (Q + 1) ^ (2 * d₀ + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          calc (S.card : ℝ) ^ k ≤ (Q + 1) ^ k := by gcongr; linarith
            _ ≤ (Q + 1) ^ (2 * d₀ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h1 : (⌊X⌋₊ : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) :=
    mul_le_mul hM hprod hprod0 hX
  have h2 : (⌊X⌋₊ : ℝ) * ∑ k ∈ Icc (2 * d₀ + 1) S.card,
      (∑ p ∈ S, (1 : ℝ) / p) ^ k / (Nat.factorial k : ℝ) ≤ X * (2 * (1 / 2) ^ (2 * d₀ + 1)) :=
    mul_le_mul hM htail htail0 hX
  linarith [hb.2]


end SieveDev

namespace RamareU

open MeasureTheory Set Complex
open scoped FourierTransform
open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

lemma sum_inv_sq_ge (A M : ℕ) (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / (A : ℝ) := by
  by_cases hAM : A ≤ M
  · by_cases hA1 : A = 1
    · subst hA1
      have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h2 : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
        exact sum_inv_sq_ge_two (Finset.Icc 2 M) fun j hj => (Finset.mem_Icc.1 hj).1
      simp only [Nat.cast_one, one_pow, div_one]; linarith
    · have hA2 : 2 ≤ A := by omega
      have htel : ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
          1 / ((A - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
        calc ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.Icc A M, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_Icc] at hk
              have hk2 : 2 ≤ k := le_trans hA2 hk.1
              have hk1 : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
              have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
              have hsub_eq : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
                  1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
                have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
                  exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
                field_simp; linarith
              rw [hsub_eq]
              refine one_div_le_one_div_of_le (by positivity) ?_
              have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
              nlinarith
          _ = 1 / ((A - 1 : ℕ) : ℝ) - 1 / (M : ℝ) := by
              induction M, hAM using Nat.le_induction with
              | base => simp
              | succ m hm ih =>
                have hIcc : Finset.Icc A (m + 1) = insert (m + 1) (Finset.Icc A m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
      have h1 : (A : ℝ) / 2 ≤ ((A - 1 : ℕ) : ℝ) := by
        have hA2R : (2 : ℝ) ≤ A := by exact_mod_cast hA2
        have hsub : ((A - 1 : ℕ) : ℝ) = (A : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ A), Nat.cast_one]
        linarith
      have hM0 : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      calc ∑ k ∈ Finset.Icc A M, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ 1 / ((A - 1 : ℕ) : ℝ) := by linarith
        _ ≤ 1 / ((A : ℝ) / 2) := one_div_le_one_div_of_le (by positivity) h1
        _ = 2 / (A : ℝ) := by ring
  · have : Finset.Icc A M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

/-- For any `L ≥ 1` and `X ≥ 1`, `∑_{n ∈ [X, N], L ∣ n} 1 / n^2 ≤ 2 / (X * L)`. -/
lemma sum_inv_sq_multiples (X : ℝ) (hX : 1 ≤ X) (N L : ℕ) (hL : 1 ≤ L) :
    ∑ n ∈ (Finset.Icc ⌈X⌉₊ N).filter (fun n => L ∣ n), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 / (X * (L : ℝ)) := by
  have hX0 : 0 < X := by linarith
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set A := max 1 ⌈X / (L : ℝ)⌉₊
  have hsub : (Finset.Icc ⌈X⌉₊ N).filter (fun n => L ∣ n) ⊆
      (Finset.Icc A (N / L)).image (fun k => L * k) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn.2 with ⟨k, rfl⟩
    refine Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · apply max_le
      · have hnpos : 0 < L * k := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) hn.1.1
        exact Nat.pos_of_mul_pos_left hnpos
      · apply Nat.ceil_le.2
        rw [div_le_iff₀ hL0]
        have : X ≤ ((L * k : ℕ) : ℝ) := Nat.ceil_le.1 hn.1.1
        push_cast at this; linarith
    · exact (Nat.le_div_iff_mul_le hL).2 (by linarith [hn.1.2])
  calc ∑ n ∈ (Finset.Icc ⌈X⌉₊ N).filter (fun n => L ∣ n), (1 : ℝ) / (n : ℝ) ^ 2
      ≤ ∑ n ∈ (Finset.Icc A (N / L)).image (fun k => L * k), (1 : ℝ) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.Icc A (N / L), (1 : ℝ) / ((L * k : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ (by omega : L ≠ 0) hab)]
    _ = (1 / (L : ℝ) ^ 2) * ∑ k ∈ Finset.Icc A (N / L), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    _ ≤ (1 / (L : ℝ) ^ 2) * (2 / (A : ℝ)) := by
        gcongr; exact sum_inv_sq_ge A (N / L) (le_max_left _ _)
    _ ≤ 2 / (X * (L : ℝ)) := by
        have hA_ge : X / (L : ℝ) ≤ (A : ℝ) := by
          have : (⌈X / (L : ℝ)⌉₊ : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_right 1 ⌈X / (L : ℝ)⌉₊
          exact le_trans (Nat.le_ceil _) this
        have hA0 : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
        have hdiv : 2 / (A : ℝ) ≤ 2 / (X / (L : ℝ)) := by gcongr
        calc (1 / (L : ℝ) ^ 2) * (2 / (A : ℝ))
            ≤ (1 / (L : ℝ) ^ 2) * (2 / (X / (L : ℝ))) := by gcongr
          _ = 2 / (X * (L : ℝ)) := by field_simp

/-! ## Part 2: Weighted L² MVT (`mvt_l2`) -/


noncomputable def f0 : ℝ → ℂ := fun x => ((Real.exp (-|x|) : ℝ) : ℂ)

lemma f0_cont : Continuous f0 := by unfold f0; fun_prop

lemma f0_Ioi (x : ℝ) (hx : 0 < x) : f0 x = Complex.exp ((-1 : ℂ) * x) := by
  simp [f0, abs_of_pos hx, Complex.ofReal_exp]

lemma f0_Iic (x : ℝ) (hx : x ≤ 0) : f0 x = Complex.exp ((1 : ℂ) * x) := by
  simp [f0, abs_of_nonpos hx, Complex.ofReal_exp]

lemma f0_integrable : Integrable f0 := by
  have h1 : IntegrableOn f0 (Ioi 0) := by
    have := integrableOn_exp_mul_complex_Ioi (a := -1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Ioi x hx).symm) measurableSet_Ioi
  have h2 : IntegrableOn f0 (Iic 0) := by
    have := integrableOn_exp_mul_complex_Iic (a := 1) (by simp) 0
    exact this.congr_fun (fun x hx => (f0_Iic x hx).symm) measurableSet_Iic
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma one_add_ne (c : ℝ) : (1 : ℂ) + c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma one_sub_ne (c : ℝ) : (1 : ℂ) - c * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

lemma f0_fourier (ξ : ℝ) : 𝓕 f0 ξ = ((2 / (1 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • f0 v with hg
  have hg_int : Integrable g := by
    refine f0_integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
    · exact (Continuous.smul (by fun_prop : Continuous fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I)) f0_cont).aestronglyMeasurable
    · simp only [hg, smul_eq_mul, norm_mul]
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg_int, compl_Ioi]
  set c : ℝ := 2 * Real.pi * ξ with hc
  have e1 : ∫ v in Ioi (0 : ℝ), g v = ∫ v in Ioi (0 : ℝ), Complex.exp ((-1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Ioi v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  have e2 : ∫ v in Iic (0 : ℝ), g v = ∫ v in Iic (0 : ℝ), Complex.exp ((1 - c * I) * v) := by
    refine setIntegral_congr_fun measurableSet_Iic fun v hv => ?_
    simp only [hg, smul_eq_mul, f0_Iic v hv, ← Complex.exp_add]
    congr 1; rw [hc]; push_cast; ring
  rw [e1, e2, integral_exp_mul_complex_Ioi (by simp) 0, integral_exp_mul_complex_Iic (by simp) 0]
  have h1 := one_add_ne c
  have h2 := one_sub_ne c
  have h3 : (-1 : ℂ) - c * I ≠ 0 := by intro h; apply h1; linear_combination -h
  have hden : ((1 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c ^ 2 : ℝ) ≠ 0)
  have hden' : (1 : ℂ) + (c : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
  have hcc : ((2 / (1 + c ^ 2) : ℝ) : ℂ) = 2 / (1 + (c : ℂ) ^ 2) := by push_cast; ring
  rw [hcc]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  linear_combination (-2 * (c : ℂ) ^ 2) * Complex.I_sq

lemma f0_fourier_integrable : Integrable (𝓕 f0) := by
  have h : Integrable fun ξ : ℝ => ((2 * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    have := (integrable_inv_one_add_sq.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0))
    exact (this.const_mul 2).ofReal
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  rw [f0_fourier]; push_cast; ring

theorem cauchy_integral (x : ℝ) :
    ∫ t : ℝ, Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ = Real.pi * Real.exp (-|x|) := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq f0_cont f0_integrable f0_fourier_integrable) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  simp only [f0_fourier, smul_eq_mul] at hinv
  set G : ℝ → ℂ := fun t => Complex.exp (↑(t * x) * I) * ((1 + t ^ 2 : ℝ) : ℂ)⁻¹ with hG
  have hsub : (fun v : ℝ => Complex.exp (↑(-2 * Real.pi * v * -x) * I) *
      ((2 / (1 + (2 * Real.pi * v) ^ 2) : ℝ) : ℂ)) = fun v => 2 * G (2 * Real.pi * v) := by
    funext v; simp only [hG]; push_cast; ring_nf
  rw [hsub, integral_const_mul, Measure.integral_comp_mul_left G (2 * Real.pi)] at hinv
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [abs_of_pos (inv_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi))] at hinv
  have hf0 : f0 x = ((Real.exp (-|x|) : ℝ) : ℂ) := rfl
  rw [hf0, Complex.real_smul] at hinv
  have : (2 : ℂ) * (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = ((Real.pi : ℝ) : ℂ)⁻¹ := by
    push_cast; field_simp
  calc ∫ t, G t = (Real.pi : ℂ) * (2 * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ t, G t)) := by
        rw [← mul_assoc, ← mul_assoc, mul_assoc (Real.pi : ℂ), this,
          mul_inv_cancel₀ (by exact_mod_cast hpi.ne'), one_mul]
    _ = _ := by rw [hinv]

lemma cauchy_integral_scaled (T x : ℝ) (hT : 0 < T) :
    ∫ t : ℝ, Complex.exp (↑(t * x) * I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ =
      (T : ℂ) * Real.pi * Real.exp (-(T * |x|)) := by
  have hsub := Measure.integral_comp_mul_left
    (fun u : ℝ => Complex.exp (↑(u * (T * x)) * I) * ((1 + u ^ 2 : ℝ) : ℂ)⁻¹) T⁻¹
  have hsimp : (fun t : ℝ => Complex.exp (↑(T⁻¹ * t * (T * x)) * I) *
      ((1 + (T⁻¹ * t) ^ 2 : ℝ) : ℂ)⁻¹) =
      fun t : ℝ => Complex.exp (↑(t * x) * I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ := by
    funext t
    have h1 : T⁻¹ * t * (T * x) = t * x := by field_simp
    have h2 : T⁻¹ * t = t / T := by ring
    rw [h1, h2]
  rw [hsimp] at hsub
  rw [hsub, inv_inv, abs_of_pos hT, cauchy_integral (T * x), abs_mul, abs_of_pos hT,
    Complex.real_smul]
  push_cast; ring

lemma cpow_conv (m : ℕ) (hm : 0 < m) (t : ℝ) :
    (m : ℂ) ^ (-(1 + Complex.I * t)) = (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * I) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Complex.cpow_def_of_ne_zero hm0, ← Complex.ofReal_natCast, ← Complex.ofReal_log hmp.le]
  have he : (Real.log m : ℂ) * -(1 + Complex.I * t) =
      (-(Real.log m : ℝ) : ℂ) + ↑(-(t * Real.log m)) * I := by push_cast; ring
  rw [he, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hmp, Complex.ofReal_inv]

lemma log_dist_ge {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {m n : ℕ}
    (hm1 : A ≤ m) (hm2 : (m : ℝ) ≤ B) (hn1 : A ≤ n) (hn2 : (n : ℝ) ≤ B) :
    |(n : ℝ) - m| / B ≤ |Real.log n - Real.log m| := by
  wlog hmn : (m : ℝ) ≤ n generalizing m n
  · push_neg at hmn
    have := this hn1 hn2 hm1 hm2 hmn.le
    rwa [abs_sub_comm (m : ℝ) n, abs_sub_comm (Real.log m) (Real.log n)] at this
  rw [abs_of_nonneg (sub_nonneg.2 hmn)]
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog_le : Real.log m ≤ Real.log n := Real.log_le_log hm0 hmn
  rw [abs_of_nonneg (sub_nonneg.2 hlog_le)]
  have h1 : ((n : ℝ) - m) / (n : ℝ) ≤ Real.log ((n : ℝ) / m) := by
    have hinv := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / n by positivity)
    have hneg : -Real.log ((m : ℝ) / n) = Real.log ((n : ℝ) / m) := by
      rw [Real.log_div hm0.ne' hn0.ne', Real.log_div hn0.ne' hm0.ne']; ring
    have hsub : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
    linarith
  rw [Real.log_div hn0.ne' hm0.ne'] at h1
  calc ((n : ℝ) - m) / B
      ≤ ((n : ℝ) - m) / (n : ℝ) := by gcongr
    _ ≤ Real.log n - Real.log m := h1

lemma geom_exp_sum (α : ℝ) (hα : 0 < α) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-(α * k)) ≤ 1 + 1 / α := by
  have hr_nn : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-α) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hterm : ∀ k ∈ Finset.range N, Real.exp (-(α * k)) = (Real.exp (-α)) ^ k := by
    intro k _; rw [← Real.exp_nat_mul]; congr 1; ring
  rw [Finset.sum_congr rfl hterm, geom_sum_eq hr_lt.ne]
  have hden_pos : 0 < 1 - Real.exp (-α) := by linarith
  have hle : ((Real.exp (-α)) ^ N - 1) / (Real.exp (-α) - 1) ≤ 1 / (1 - Real.exp (-α)) := by
    have heq : ((Real.exp (-α)) ^ N - 1) / (Real.exp (-α) - 1) =
        (1 - (Real.exp (-α)) ^ N) / (1 - Real.exp (-α)) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [heq]
    have : 0 ≤ (Real.exp (-α)) ^ N := pow_nonneg hr_nn N
    gcongr; linarith
  refine hle.trans ?_
  have hexp : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hinv : Real.exp (-α) ≤ 1 / (1 + α) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp
  have h1sub : α / (1 + α) ≤ 1 - Real.exp (-α) := by
    have : 1 - 1 / (1 + α) = α / (1 + α) := by field_simp; ring
    linarith
  calc 1 / (1 - Real.exp (-α))
      ≤ 1 / (α / (1 + α)) := one_div_le_one_div_of_le (by positivity) h1sub
    _ = 1 + 1 / α := by field_simp; ring

lemma exp_abs_sub_sum (I : Finset ℕ) (m : ℕ) (α : ℝ) (hα : 0 < α) :
    ∑ n ∈ I, Real.exp (-(α * |(n : ℝ) - m|)) ≤ 2 * (1 + 1 / α) := by
  set I1 := I.filter (fun n => m ≤ n)
  set I2 := I.filter (fun n => n < m)
  have hdisj : Disjoint I1 I2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => not_lt.2 h1 h2
  have hunion : I = I1 ∪ I2 := by
    ext n; simp only [I1, I2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hn; rcases le_or_gt m n with h | h; exact Or.inl ⟨hn, h⟩; exact Or.inr ⟨hn, h⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  rw [hunion, Finset.sum_union hdisj]
  set N := (I.sup id) + m + 1
  have h1 : ∑ n ∈ I1, Real.exp (-(α * |(n : ℝ) - m|)) ≤ ∑ k ∈ Finset.range N, Real.exp (-(α * k)) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := I1.image (fun n : ℕ => n - m))
      (t := Finset.range N) (f := fun k : ℕ => Real.exp (-(α * (k : ℝ)))) ?_ (fun _ _ _ => (Real.exp_pos _).le))
    · rw [Finset.sum_image]
      · refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
        have hmn : m ≤ n := (Finset.mem_filter.1 hn).2
        have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
        rw [abs_of_nonneg (sub_nonneg.2 hmnR), Nat.cast_sub hmn]
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : m ≤ a := (Finset.mem_filter.1 ha).2
        have hb' : m ≤ b := (Finset.mem_filter.1 hb).2
        omega
    · intro k hk
      rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]
      have hle : n ≤ I.sup id := Finset.le_sup (f := id) (Finset.mem_filter.1 hn).1
      omega
  have h2 : ∑ n ∈ I2, Real.exp (-(α * |(n : ℝ) - m|)) ≤ ∑ k ∈ Finset.range N, Real.exp (-(α * k)) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := I2.image (fun n : ℕ => m - n))
      (t := Finset.range N) (f := fun k : ℕ => Real.exp (-(α * (k : ℝ)))) ?_ (fun _ _ _ => (Real.exp_pos _).le))
    · rw [Finset.sum_image]
      · refine le_of_eq (Finset.sum_congr rfl fun n hn => ?_)
        have hnm : n < m := (Finset.mem_filter.1 hn).2
        have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm.le
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hnmR), Nat.cast_sub hnm.le]
      · intro a ha b hb hab
        dsimp only at hab
        have ha' : a < m := (Finset.mem_filter.1 ha).2
        have hb' : b < m := (Finset.mem_filter.1 hb).2
        omega
    · intro k hk
      rcases Finset.mem_image.1 hk with ⟨n, hn, rfl⟩
      rw [Finset.mem_range]; omega
  linarith [geom_exp_sum α hα N]

/-- Weighted `L²` Mean Value Theorem for Dirichlet polynomials on `I ⊆ [A, B]`. -/
theorem mvt_l2 (J : Finset ℕ) (A B T : ℝ) (hA : 0 < A) (hB : 0 < B) (hT : 0 < T)
    (hI : ∀ m ∈ J, A ≤ (m : ℝ) ∧ (m : ℝ) ≤ B) (c : ℕ → ℂ) :
    ∫ t in (-T)..T, ‖∑ n ∈ J, c n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      16 * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
  have hIpos : ∀ m ∈ J, 0 < m := fun m hm => by
    have : (0 : ℝ) < m := lt_of_lt_of_le hA (hI m hm).1
    exact_mod_cast this
  set D : ℝ → ℂ := fun t => ∑ n ∈ J, c n * (n : ℂ) ^ (-(1 + Complex.I * t)) with hDdef
  set w : ℝ → ℝ := fun t => (1 + (t / T) ^ 2)⁻¹ with hwdef
  have hw_nn : ∀ t, 0 ≤ w t := fun t => by positivity
  have hw_ge : ∀ t ∈ Set.Ioc (-T) T, (1 : ℝ) / 2 ≤ w t := by
    intro t ht
    have ht2 : (t / T) ^ 2 ≤ 1 := by
      have : |t / T| ≤ 1 := by
        rw [abs_div, abs_of_pos hT, div_le_one hT, abs_le]; exact ⟨ht.1.le, ht.2⟩
      nlinarith [sq_abs (t / T), abs_nonneg (t / T)]
    rw [hwdef, one_div]; exact inv_anti₀ (by positivity) (by linarith)
  have hD_cont : Continuous D := by
    apply continuous_finset_sum
    intro m hm
    apply Continuous.mul continuous_const
    have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := funext (cpow_conv m (hIpos m hm))
    rw [this]; fun_prop
  set Mbd : ℝ := ∑ n ∈ J, ‖c n‖ / (n : ℝ)
  have hD_bd : ∀ t : ℝ, ‖D t‖ ≤ Mbd := fun t => by
    calc ‖D t‖ ≤ ∑ n ∈ J, ‖c n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
      _ = Mbd := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [cpow_conv n (hIpos n hn), norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
            norm_inv, Complex.norm_natCast, div_eq_mul_inv]
  have hw_cont : Continuous w :=
    Continuous.inv₀ (continuous_const.add ((continuous_id.div_const T).pow 2)) (fun t => by positivity)
  have hw_int : Integrable w := by
    simpa [hwdef, div_eq_inv_mul] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hT.ne')
  have hwD_int : Integrable (fun t => w t * ‖D t‖ ^ 2) := by
    refine (hw_int.const_mul (Mbd ^ 2)).mono'
      ((hw_cont.mul (hD_cont.norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t) (sq_nonneg _)), mul_comm (w t)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hD_bd t) 2) (hw_nn t)
  have hstep1 : ∫ t in (-T)..T, ‖D t‖ ^ 2 ≤ 2 * ∫ t : ℝ, w t * ‖D t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have h1 : ∫ t in Set.Ioc (-T) T, ‖D t‖ ^ 2 ≤ ∫ t in Set.Ioc (-T) T, 2 * (w t * ‖D t‖ ^ 2) := by
      refine setIntegral_mono_on ((hD_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hwD_int.const_mul 2).integrableOn) measurableSet_Ioc fun t ht => ?_
      have := hw_ge t ht; nlinarith [sq_nonneg ‖D t‖]
    rw [integral_const_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact setIntegral_le_integral hwD_int (Filter.Eventually.of_forall fun t =>
      mul_nonneg (hw_nn t) (sq_nonneg _))
  have hexpand : ((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ J, ∑ n ∈ J, (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
        ((T : ℂ) * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|))) := by
    have hofR : ((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ) = ∫ t : ℝ, ((w t * ‖D t‖ ^ 2 : ℝ) : ℂ) :=
      (integral_ofReal (f := fun t => w t * ‖D t‖ ^ 2)).symm
    rw [hofR]
    have hpt : ∀ t : ℝ, ((w t * ‖D t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ J, ∑ n ∈ J, (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
          (Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) := by
      intro t
      have hD_eq : D t = ∑ m ∈ J, (c m * (m : ℂ)⁻¹) * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := by
        refine Finset.sum_congr rfl fun m hm => ?_; rw [cpow_conv m (hIpos m hm)]; ring
      have hnorm : ((‖D t‖ ^ 2 : ℝ) : ℂ) = D t * starRingEnd ℂ (D t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm, hD_eq, map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_mul, map_inv₀, Complex.conj_natCast, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ (↑(-(t * Real.log n)) * Complex.I) = ↑(t * Real.log n) * Complex.I := by
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
      rw [hconj]
      have hexp_mul : Complex.exp (↑(-(t * Real.log m)) * Complex.I) * Complex.exp (↑(t * Real.log n) * Complex.I) =
          Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hwC : (w t : ℂ) = ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ := by simp [hwdef]
      rw [hwC]
      calc ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹ *
            (c m * (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) *
              (starRingEnd ℂ (c n) * (n : ℂ)⁻¹ * Complex.exp (↑(t * Real.log n) * Complex.I)))
          = (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
              ((Complex.exp (↑(-(t * Real.log m)) * Complex.I) * Complex.exp (↑(t * Real.log n) * Complex.I)) *
                ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) := by ring
        _ = _ := by rw [hexp_mul]
    simp_rw [hpt]
    have hterm_int : ∀ m ∈ J, ∀ n ∈ J,
        Integrable (fun t : ℝ => (c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
          (Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I) * ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹)) := by
      intro m _ n _
      refine Integrable.const_mul ?_ _
      have hce : Continuous (fun t : ℝ => Complex.exp (↑(t * (Real.log n - Real.log m)) * Complex.I)) := by fun_prop
      have hinv_cont : Continuous (fun t : ℝ => ((1 + (t / T) ^ 2 : ℝ) : ℂ)⁻¹) :=
        Continuous.inv₀ (Complex.continuous_ofReal.comp (continuous_const.add ((continuous_id.div_const T).pow 2)))
          (fun t => by exact_mod_cast (by positivity : (1 + (t / T) ^ 2 : ℝ) ≠ 0))
      refine hw_int.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
      · exact (hce.mul hinv_cont).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
    rw [integral_finset_sum J fun m hm => integrable_finset_sum J (hterm_int m hm)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finset_sum J (hterm_int m hm)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_const_mul, cauchy_integral_scaled T (Real.log n - Real.log m) hT]
  -- AM-GM on |c m / m| * |c n / n| ≤ (1/2) (|c m|^2 / m^2 + |c n|^2 / n^2)
  have hstep2 : ∫ t : ℝ, w t * ‖D t‖ ^ 2 ≤
      Real.pi * T * ∑ m ∈ J, (‖c m‖ ^ 2 / (m : ℝ) ^ 2) * (2 * (1 + B / T)) := by
    have hnn : 0 ≤ ∫ t : ℝ, w t * ‖D t‖ ^ 2 :=
      integral_nonneg fun t => mul_nonneg (hw_nn t) (sq_nonneg _)
    have hnorm_sum : ∫ t : ℝ, w t * ‖D t‖ ^ 2 ≤
        Real.pi * T * ∑ m ∈ J, ∑ n ∈ J,
          ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
            Real.exp (-(T / B * |(n : ℝ) - m|)) := by
      calc ∫ t : ℝ, w t * ‖D t‖ ^ 2
          = ‖((∫ t : ℝ, w t * ‖D t‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hnn]
        _ ≤ ∑ m ∈ J, ∑ n ∈ J,
              ‖(c m * (m : ℂ)⁻¹ * (starRingEnd ℂ (c n) * (n : ℂ)⁻¹)) *
                ((T : ℂ) * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|)))‖ := by
            rw [hexpand]
            exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
        _ ≤ ∑ m ∈ J, ∑ n ∈ J,
              Real.pi * T * (((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                Real.exp (-(T / B * |(n : ℝ) - m|))) := by
            refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
            obtain ⟨hm1, hm2⟩ := hI m hm
            obtain ⟨hn1, hn2⟩ := hI n hn
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
              Complex.norm_conj, norm_inv, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
              Complex.norm_real, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hT.le, Real.norm_of_nonneg Real.pi_pos.le,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            have hamgm : ‖c m‖ * (m : ℝ)⁻¹ * (‖c n‖ * (n : ℝ)⁻¹) ≤
                (‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2 := by
              have hsq : 0 ≤ (‖c m‖ / (m : ℝ) - ‖c n‖ / (n : ℝ)) ^ 2 := sq_nonneg _
              have he1 : ‖c m‖ * (m : ℝ)⁻¹ * (‖c n‖ * (n : ℝ)⁻¹) = (‖c m‖ / (m : ℝ)) * (‖c n‖ / (n : ℝ)) := by ring
              have he2 : ‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2 =
                  (‖c m‖ / (m : ℝ)) ^ 2 + (‖c n‖ / (n : ℝ)) ^ 2 := by ring
              rw [he1, he2]; nlinarith
            have hexp_le : Real.exp (-(T * |Real.log n - Real.log m|)) ≤
                Real.exp (-(T / B * |(n : ℝ) - m|)) := by
              apply Real.exp_le_exp.2
              have hld := log_dist_ge hA hB hm1 hm2 hn1 hn2
              have : T / B * |(n : ℝ) - m| = T * (|(n : ℝ) - m| / B) := by ring
              rw [this]; nlinarith
            calc ‖c m‖ * (m : ℝ)⁻¹ * (‖c n‖ * (n : ℝ)⁻¹) *
                  (T * Real.pi * Real.exp (-(T * |Real.log n - Real.log m|)))
                ≤ ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                    (T * Real.pi * Real.exp (-(T / B * |(n : ℝ) - m|))) := by gcongr
              _ = Real.pi * T * (((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                    Real.exp (-(T / B * |(n : ℝ) - m|))) := by ring
        _ = Real.pi * T * ∑ m ∈ J, ∑ n ∈ J,
              ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
                Real.exp (-(T / B * |(n : ℝ) - m|)) := by simp_rw [← Finset.mul_sum]
    refine hnorm_sum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsym : ∑ m ∈ J, ∑ n ∈ J,
        ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
          Real.exp (-(T / B * |(n : ℝ) - m|)) =
        ∑ m ∈ J, (‖c m‖ ^ 2 / (m : ℝ) ^ 2) * ∑ n ∈ J, Real.exp (-(T / B * |(n : ℝ) - m|)) := by
      have hsp : ∀ m ∈ J, ∀ n ∈ J,
          ((‖c m‖ ^ 2 / (m : ℝ) ^ 2 + ‖c n‖ ^ 2 / (n : ℝ) ^ 2) / 2) *
            Real.exp (-(T / B * |(n : ℝ) - m|)) =
          (1 / 2) * (‖c m‖ ^ 2 / (m : ℝ) ^ 2 * Real.exp (-(T / B * |(n : ℝ) - m|))) +
          (1 / 2) * (‖c n‖ ^ 2 / (n : ℝ) ^ 2 * Real.exp (-(T / B * |(m : ℝ) - n|))) := by
        intro m _ n _; rw [abs_sub_comm (m : ℝ) n]; ring
      rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hsp m hm n hn]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := J) (t := J) (f := fun m n =>
        ‖c n‖ ^ 2 / (n : ℝ) ^ 2 * Real.exp (-(T / B * |(m : ℝ) - n|)))]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hsym]
    refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := exp_abs_sub_sum J m (T / B) (by positivity)
    have h2 : 1 / (T / B) = B / T := by field_simp
    rwa [h2] at h1
  have hpi4 : Real.pi ≤ 4 := by have := Real.pi_lt_four; linarith
  have hsum_nn : 0 ≤ ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  calc ∫ t in (-T)..T, ‖D t‖ ^ 2
      ≤ 2 * (Real.pi * T * ∑ m ∈ J, (‖c m‖ ^ 2 / (m : ℝ) ^ 2) * (2 * (1 + B / T))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
    _ = 4 * Real.pi * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by
        rw [← Finset.sum_mul]; field_simp; ring
    _ ≤ 4 * 4 * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by gcongr
    _ = 16 * (T + B) * ∑ n ∈ J, ‖c n‖ ^ 2 / (n : ℝ) ^ 2 := by ring



lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 := Real.exp_bound (x := u) (n := 1) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
    Nat.factorial_one, abs_of_nonneg hu0] at h1
  rw [abs_le] at h1
  linarith [h1.2]

lemma sq_add_three_le (a b c : ℂ) : ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

lemma cpow_mul_nat (p m : ℕ) (hp : 0 < p) (hm : 0 < m) (t : ℝ) :
    ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) =
      (p : ℂ) ^ (-(1 + Complex.I * t)) * (m : ℂ) ^ (-(1 + Complex.I * t)) := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m)]


lemma om_mul_of_not_dvd (PFin : Finset ℕ) (hP : ∀ q ∈ PFin, q.Prime) {p m : ℕ}
    (hp : p ∈ PFin) (hndvd : ¬ p ∣ m) :
    (PFin.filter (fun q => q ∣ p * m)).card = (PFin.filter (fun q => q ∣ m)).card + 1 := by
  have heq : PFin.filter (fun q => q ∣ p * m) = insert p (PFin.filter (fun q => q ∣ m)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hq, hdvd⟩
      have hqp := hP q hq
      rcases hqp.dvd_mul.1 hdvd with hq_p | hq_m
      · left; exact (Nat.prime_dvd_prime_iff_eq hqp (hP p hp)).1 hq_p
      · right; exact ⟨hq, hq_m⟩
    · rintro (rfl | ⟨hq, hq_m⟩)
      · exact ⟨hp, dvd_mul_right _ m⟩
      · exact ⟨hq, dvd_mul_of_dvd_right hq_m p⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [hndvd])]

set_option maxHeartbeats 1600000 in
/-- General Ramaré decomposition on `[P, Q]` with parameter `H ≥ 2` using the strict partition
`PFin.filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v)`. -/
lemma ramare_decomp_strict {X T P Q H : ℝ} (hX : 10 ≤ X) (hT : 1 ≤ T)
    (hP : 2 ≤ P) (hPQ : P ≤ Q) (hH : 2 ≤ H) (hHX : H ≤ X)
    (S0 : Set ℕ) (hS0_inv : ∀ p m : ℕ, p.Prime → P ≤ (p : ℝ) → (p : ℝ) ≤ Q → (p * m ∈ S0 ↔ m ∈ S0))
    (f : ℕ → ℂ) (hfm : ∀ m n, f (m * n) = f m * f n) (hfb : ∀ n, ‖f n‖ ≤ 1)
    (U : Set ℝ) (hU_meas : MeasurableSet U) (hU_sub : U ⊆ Set.Icc (-T) T) :
    let PFin := (Finset.Icc ⌈P⌉₊ ⌊Q⌋₊).filter Nat.Prime
    let om := fun m => (PFin.filter (fun p => p ∣ m)).card
    let I := Finset.Icc ⌊H * Real.log P⌋₊ ⌊H * Real.log Q⌋₊
    let S_hasP : Set ℕ := {n | n ∈ S0 ∧ ∃ p ∈ PFin, p ∣ n}
    ∫ t in U, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      (3 * (I.card : ℝ) * ∑ v ∈ I, ∫ t in U,
        ‖(∑ p ∈ PFin.filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
         (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
          (S0.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) +
      3000 * (T / X + 1) * (1 / P + 1 / H) := by
  classical
  intro PFin om I S_hasP
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hH0 : 0 < H := by linarith
  have hPFin_prime : ∀ p ∈ PFin, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hPFin_range : ∀ p ∈ PFin, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q := fun p hp =>
    ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).1,
     (Nat.le_floor_iff hQ0.le).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2⟩
  have he1H : Real.exp (1 / H) ≤ 2 := by
    have h1 := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / H) ((div_le_one hH0).2 (by linarith))
    have h2 : 1 / H ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH
    linarith
  let Qstr : ℕ → ℝ → ℂ := fun v t =>
    ∑ p ∈ PFin.filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v), f p * (p : ℂ) ^ (-(1 + Complex.I * t))
  let Rp : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
      (S0.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))
  let MainSum : ℝ → ℂ := fun t => ∑ v ∈ I, Qstr v t * Rp v t
  let Uset := Finset.Icc ⌈X⌉₊ ⌊2 * X * Real.exp (1 / H)⌋₊
  let Fset := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  -- Exact Ramaré coefficient on Fset vs MainSum on Uset
  let cF : ℕ → ℂ := fun n => if n ∈ Fset then S_hasP.indicator f n else 0
  let cRam : ℕ → ℂ := fun n =>
    if n ∈ Fset then
      ∑ p ∈ PFin.filter (fun p => p ∣ n),
        f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ)
    else 0
  let cMain : ℕ → ℂ := fun n =>
    ∑ p ∈ PFin.filter (fun p => p ∣ n),
      let v := ⌊H * Real.log (p : ℝ)⌋₊
      if n / p ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊
      then f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ)
      else 0
  let Fpoly : ℝ → ℂ := fun t => ∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))
  let Esq : ℝ → ℂ := fun t => ∑ n ∈ Fset, (cF n - cRam n) * (n : ℂ) ^ (-(1 + Complex.I * t))
  let Ebdry : ℝ → ℂ := fun t => ∑ n ∈ Uset, (cRam n - cMain n) * (n : ℂ) ^ (-(1 + Complex.I * t))
  -- 1. MainSum t = ∑ n ∈ Uset, cMain n * n^{-(1+it)}
  have hMain_eq : ∀ t : ℝ, MainSum t = ∑ n ∈ Uset, cMain n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have hpart_p : ∀ p ∈ PFin, ⌊H * Real.log (p : ℝ)⌋₊ ∈ I := fun p hp => by
      have hr := hPFin_range p hp
      exact Finset.mem_Icc.2 ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hr.1) hH0.le),
        Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hr.2) hH0.le)⟩
    have hM1 : MainSum t = ∑ p ∈ PFin,
        let v := ⌊H * Real.log (p : ℝ)⌋₊
        ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
          (f p * S0.indicator f m / ((om m + 1 : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp only [MainSum, Qstr, Rp]
      have hstep : ∀ v ∈ I,
          (∑ p ∈ PFin.filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v), f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
          (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
            (S0.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))) =
          ∑ p ∈ PFin.filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v),
            ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
              (f p * S0.indicator f m / ((om m + 1 : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro v _
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
        have hp0 : 0 < p := (hPFin_prime p (Finset.mem_filter.1 hp).1).pos
        have hm0 : 0 < m := lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
        rw [cpow_mul_nat p m hp0 hm0 t]; ring
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_fiberwise_of_maps_to hpart_p]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
      simp only [(Finset.mem_filter.1 hp).2]
    rw [hM1]
    have hswap : ∀ p ∈ PFin,
        let v := ⌊H * Real.log (p : ℝ)⌋₊
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊,
          (f p * S0.indicator f m / ((om m + 1 : ℕ) : ℂ)) * ((p * m : ℕ) : ℂ) ^ (-(1 + Complex.I * t))) =
        ∑ n ∈ Uset, if p ∣ n then
          (if n / p ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊
           then f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ) else 0) *
            (n : ℂ) ^ (-(1 + Complex.I * t))
        else 0 := by
      intro p hp
      dsimp only
      set v := ⌊H * Real.log (p : ℝ)⌋₊
      have hp0 : 0 < p := (hPFin_prime p hp).pos
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
      have hp_lo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
        rw [← Real.exp_log hpR]; apply Real.exp_le_exp.2
        rw [div_le_iff₀ hH0]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPFin_prime p hp).one_lt.le
        have := Nat.floor_le (mul_nonneg hH0.le (Real.log_nonneg hp1))
        linarith
      have hp_hi : (p : ℝ) ≤ Real.exp (((v : ℝ) + 1) / H) := by
        rw [← Real.exp_log hpR]; apply Real.exp_le_exp.2
        rw [le_div_iff₀ hH0]
        have := (Nat.lt_floor_add_one (H * Real.log (p : ℝ))).le
        linarith
      set Mset := Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊
      have hmaps : ∀ m ∈ Mset, p * m ∈ Uset := by
        intro m hm
        have hm1 : X * Real.exp (-(v : ℝ) / H) ≤ (m : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
        have hm2 : (m : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H) := (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hm).2
        refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ?_, (Nat.le_floor_iff (by positivity)).2 ?_⟩
        · push_cast
          calc X = Real.exp ((v : ℝ) / H) * (X * Real.exp (-(v : ℝ) / H)) := by
                rw [show Real.exp ((v : ℝ) / H) * (X * Real.exp (-(v : ℝ) / H)) =
                  X * (Real.exp ((v : ℝ) / H) * Real.exp (-(v : ℝ) / H)) by ring, ← Real.exp_add]
                simp [neg_div]
            _ ≤ (p : ℝ) * (m : ℝ) := mul_le_mul hp_lo hm1 (by positivity) hpR.le
        · push_cast
          calc (p : ℝ) * (m : ℝ) ≤ Real.exp (((v : ℝ) + 1) / H) * (2 * X * Real.exp (-(v : ℝ) / H)) :=
                mul_le_mul hp_hi hm2 (Nat.cast_nonneg _) (Real.exp_pos _).le
            _ = 2 * X * Real.exp (1 / H) := by
                rw [show Real.exp (((v : ℝ) + 1) / H) * (2 * X * Real.exp (-(v : ℝ) / H)) =
                  2 * X * (Real.exp (((v : ℝ) + 1) / H) * Real.exp (-(v : ℝ) / H)) by ring, ← Real.exp_add]
                congr 2; ring
      symm
      rw [← Finset.sum_subset (Finset.image_subset_iff.2 hmaps)]
      · rw [Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp0.ne' hab)]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp0, if_pos hm]
      · intro n _ hnot
        split_ifs with hdvd hm
        · exfalso; apply hnot
          exact Finset.mem_image.2 ⟨n / p, hm, Nat.mul_div_cancel' hdvd⟩
        · simp
        · rfl
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cMain, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  -- 2. Fpoly t = MainSum t + Esq t + Ebdry t
  have hdecomp : ∀ t : ℝ, Fpoly t = MainSum t + Esq t + Ebdry t := by
    intro t
    have hFsub : Fset ⊆ Uset := Finset.Icc_subset_Icc_right (Nat.floor_mono (by
      have h1 : (1 : ℝ) ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
      nlinarith))
    have hF_U : Fpoly t = ∑ n ∈ Uset, cF n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      rw [← Finset.sum_subset hFsub]
      · refine Finset.sum_congr rfl fun n hn => by simp [cF, hn]
      · intro n _ hnot; simp [cF, hnot]
    have hEsq_U : Esq t = ∑ n ∈ Uset, (cF n - cRam n) * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      exact Finset.sum_subset hFsub fun n _ hnot => by simp [cF, cRam, hnot]
    rw [hF_U, hMain_eq t, hEsq_U]
    simp only [Ebdry, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  -- 3. Bound ∫_U ‖Esq t‖^2 ≤ 512 * (T/X + 1) / P
  have hEsq_bd : ∫ t in (-T)..T, ‖Esq t‖ ^ 2 ≤ 512 * (T / X + 1) * (1 / P) := by
    have hF_range : ∀ n ∈ Fset, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := fun n hn =>
      ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2⟩
    have hmvt := mvt_l2 Fset X (2 * X) T hX0 (by linarith) hT0 hF_range (fun n => cF n - cRam n)
    have hcoeff : ∀ n ∈ Fset, ‖cF n - cRam n‖ ^ 2 ≤
        if ∃ p ∈ PFin, p ^ 2 ∣ n then 4 else 0 := by
      intro n hn
      by_cases hsq : ∃ p ∈ PFin, p ^ 2 ∣ n
      · rw [if_pos hsq]
        have h1 : ‖cF n‖ ≤ 1 := by
          simp only [cF, hn, ite_true]
          by_cases h : n ∈ S_hasP
          · rw [Set.indicator_of_mem h]; exact hfb n
          · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one
        have h2 : ‖cRam n‖ ≤ 1 := by
          simp only [cRam, hn, ite_true]
          calc ‖∑ p ∈ PFin.filter (fun p => p ∣ n), f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ)‖
              ≤ ∑ p ∈ PFin.filter (fun p => p ∣ n),
                  ‖f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ PFin.filter (fun p => p ∣ n), (1 : ℝ) / ((om n : ℕ) : ℝ) := by
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hnum : ‖f p * S0.indicator f (n / p)‖ ≤ 1 := by
                    rw [norm_mul]
                    have hS1 : ‖S0.indicator f (n / p)‖ ≤ 1 := by
                      by_cases h : n / p ∈ S0
                      · rw [Set.indicator_of_mem h]; exact hfb _
                      · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one
                    exact (mul_le_mul (hfb p) hS1 (norm_nonneg _) zero_le_one).trans (by norm_num)
                  have hom_le : om n ≤ om (n / p) + 1 := by
                    have hsub : PFin.filter (fun q => q ∣ n) ⊆ insert p (PFin.filter (fun q => q ∣ n / p)) := by
                      intro q hq
                      rcases Finset.mem_filter.1 hq with ⟨hqP, hqn⟩
                      have hdvd : p ∣ n := (Finset.mem_filter.1 hp).2
                      have hqn' : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hdvd]
                      rcases (hPFin_prime q hqP).dvd_mul.1 hqn' with hqp | hqm
                      · exact Finset.mem_insert.2 (Or.inl ((Nat.prime_dvd_prime_iff_eq (hPFin_prime q hqP)
                          (hPFin_prime p (Finset.mem_filter.1 hp).1)).1 hqp))
                      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hqP, hqm⟩)
                    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                  have hom_pos : 0 < om n := Finset.card_pos.2 ⟨p, hp⟩
                  rw [norm_div, Complex.norm_natCast]
                  calc ‖f p * S0.indicator f (n / p)‖ / ((om (n / p) + 1 : ℕ) : ℝ)
                      ≤ 1 / ((om (n / p) + 1 : ℕ) : ℝ) := by gcongr
                    _ ≤ 1 / ((om n : ℕ) : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hom_pos) (by exact_mod_cast hom_le)
            _ = (om n : ℝ) * (1 / (om n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 := by
                by_cases h0 : om n = 0
                · simp [h0]
                · have : (om n : ℝ) ≠ 0 := by exact_mod_cast h0
                  rw [mul_one_div_cancel this]
        have h3 : ‖cF n - cRam n‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
        nlinarith [norm_nonneg (cF n - cRam n)]
      · rw [if_neg hsq]
        -- No p ∈ PFin has p^2 ∣ n, so cF n = cRam n!
        have heq : cF n = cRam n := by
          simp only [cF, cRam, hn, ite_true]
          by_cases hhas : ∃ p ∈ PFin, p ∣ n
          · by_cases hS0n : n ∈ S0
            · rw [Set.indicator_of_mem (show n ∈ S_hasP from ⟨hS0n, hhas⟩)]
              have hterm : ∀ p ∈ PFin.filter (fun p => p ∣ n),
                  f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ) =
                  f n / ((om n : ℕ) : ℂ) := by
                intro p hp
                have hpP : p ∈ PFin := (Finset.mem_filter.1 hp).1
                have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
                have hndvd : ¬ p ∣ n / p := by
                  intro h2; apply hsq; refine ⟨p, hpP, ?_⟩
                  rcases h2 with ⟨k, hk⟩
                  exact ⟨k, by rw [← Nat.mul_div_cancel' hpdvd, hk]; ring⟩
                have hS0m : n / p ∈ S0 :=
                  (hS0_inv p (n / p) (hPFin_prime p hpP) (hPFin_range p hpP).1 (hPFin_range p hpP).2).1
                    (by rwa [Nat.mul_div_cancel' hpdvd])
                have hom_eq : om (n / p) + 1 = om n := by
                  have := om_mul_of_not_dvd PFin hPFin_prime hpP hndvd
                  rw [Nat.mul_div_cancel' hpdvd] at this
                  exact this.symm
                rw [Set.indicator_of_mem hS0m, ← hfm p (n / p), Nat.mul_div_cancel' hpdvd, hom_eq]
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
              have hom_ne : ((om n : ℕ) : ℂ) ≠ 0 := by
                rcases hhas with ⟨p, hpP, hpdvd⟩
                have : 0 < om n := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hpP, hpdvd⟩⟩
                exact_mod_cast this.ne'
              field_simp [hom_ne]; rfl
            · rw [Set.indicator_of_notMem (fun h => hS0n h.1)]
              symm; refine Finset.sum_eq_zero fun p hp => ?_
              have hpP : p ∈ PFin := (Finset.mem_filter.1 hp).1
              have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
              have hnotm : n / p ∉ S0 := fun hm =>
                hS0n ((Nat.mul_div_cancel' hpdvd) ▸
                  (hS0_inv p (n / p) (hPFin_prime p hpP) (hPFin_range p hpP).1 (hPFin_range p hpP).2).2 hm)
              rw [Set.indicator_of_notMem hnotm, mul_zero, zero_div]
          · rw [Set.indicator_of_notMem (fun h => hhas h.2)]
            have hempty : PFin.filter (fun p => p ∣ n) = ∅ :=
              Finset.filter_eq_empty_iff.2 fun p hp hdvd => hhas ⟨p, hp, hdvd⟩
            rw [hempty, Finset.sum_empty]
        rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
    have hsum_sq : ∑ n ∈ Fset, ‖cF n - cRam n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 16 / (X * P) := by
      calc ∑ n ∈ Fset, ‖cF n - cRam n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Fset, (if ∃ p ∈ PFin, p ^ 2 ∣ n then (4 : ℝ) else 0) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_right (hcoeff n hn) (sq_nonneg _)
        _ ≤ ∑ n ∈ Fset, ∑ p ∈ PFin, if p ^ 2 ∣ n then (4 : ℝ) / (n : ℝ) ^ 2 else 0 := by
            refine Finset.sum_le_sum fun n _ => ?_
            by_cases h : ∃ p ∈ PFin, p ^ 2 ∣ n
            · rw [if_pos h]
              rcases h with ⟨p0, hp0, hd0⟩
              have h1 : (4 : ℝ) / (n : ℝ) ^ 2 = (if p0 ^ 2 ∣ n then (4 : ℝ) / (n : ℝ) ^ 2 else 0) := by rw [if_pos hd0]
              calc (4 : ℝ) / (n : ℝ) ^ 2
                  = (if p0 ^ 2 ∣ n then (4 : ℝ) / (n : ℝ) ^ 2 else 0) := h1
                _ ≤ ∑ p ∈ PFin, if p ^ 2 ∣ n then (4 : ℝ) / (n : ℝ) ^ 2 else 0 :=
                    Finset.single_le_sum (f := fun p => if p ^ 2 ∣ n then (4 : ℝ) / (n : ℝ) ^ 2 else 0)
                      (fun p _ => by split_ifs <;> positivity) hp0
            · rw [if_neg h, zero_div]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
        _ = 4 * ∑ p ∈ PFin, ∑ n ∈ Fset.filter (fun n => p ^ 2 ∣ n), (1 : ℝ) / (n : ℝ) ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        _ ≤ 4 * ∑ p ∈ PFin, 2 / (X * ((p ^ 2 : ℕ) : ℝ)) := by
            gcongr with p hp
            have hp2 : 1 ≤ p ^ 2 := by have := (hPFin_prime p hp).pos; nlinarith
            exact sum_inv_sq_multiples X (by linarith) ⌊2 * X⌋₊ (p ^ 2) hp2
        _ = (8 / X) * ∑ p ∈ PFin, (1 : ℝ) / (p : ℝ) ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by push_cast; ring
        _ ≤ (8 / X) * (2 / P) := by
            gcongr
            calc ∑ p ∈ PFin, (1 : ℝ) / (p : ℝ) ^ 2
                ≤ ∑ k ∈ Finset.Icc ⌈P⌉₊ ⌊Q⌋₊, (1 : ℝ) / (k : ℝ) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
              _ ≤ 2 / (⌈P⌉₊ : ℝ) := sum_inv_sq_ge ⌈P⌉₊ ⌊Q⌋₊ (Nat.ceil_pos.2 hP0)
              _ ≤ 2 / P := div_le_div_of_nonneg_left (by norm_num) hP0 (Nat.le_ceil P)
        _ = 16 / (X * P) := by ring
    calc ∫ t in (-T)..T, ‖Esq t‖ ^ 2
        ≤ 16 * (T + 2 * X) * ∑ n ∈ Fset, ‖cF n - cRam n‖ ^ 2 / (n : ℝ) ^ 2 := hmvt
      _ ≤ 16 * (T + 2 * X) * (16 / (X * P)) := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
      _ = 256 * (T / X + 2) * (1 / P) := by field_simp; ring
      _ ≤ 512 * (T / X + 1) * (1 / P) := by
          have : 0 ≤ T / X := by positivity
          have : 0 ≤ 1 / P := by positivity
          nlinarith
  -- 4. Bound ∫_{-T}^T ‖Ebdry t‖^2 ≤ 400 * (T/X + 1) / H
  have hEbdry_bd : ∫ t in (-T)..T, ‖Ebdry t‖ ^ 2 ≤ 400 * (T / X + 1) * (1 / H) := by
    have hU_range : ∀ n ∈ Uset, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 4 * X := fun n hn =>
      ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1,
       ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hn).2).trans (by nlinarith)⟩
    have hmvt := mvt_l2 Uset X (4 * X) T hX0 (by linarith) hT0 hU_range (fun n => cRam n - cMain n)
    -- cRam n = cMain n unless n ∈ B1 = [⌈X⌉, ⌊X e^{1/H}⌋] or n ∈ B2 = [⌈2X⌉, ⌊2X e^{1/H}⌋]
    set B1 := Finset.Icc ⌈X⌉₊ ⌊X * Real.exp (1 / H)⌋₊
    set B2 := Finset.Icc ⌈2 * X⌉₊ ⌊2 * X * Real.exp (1 / H)⌋₊
    have hbdry_coeff : ∀ n ∈ Uset, ‖cRam n - cMain n‖ ^ 2 ≤ if n ∈ B1 ∪ B2 then 1 else 0 := by
      intro n hn
      have hn_lo : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
      by_cases hB : n ∈ B1 ∪ B2
      · rw [if_pos hB]
        -- ‖cRam n - cMain n‖ ≤ ∑_{p ∈ PFin, p ∣ n} 1 / (om (n/p) + 1) ≤ 1
        have hdiff_le : ‖cRam n - cMain n‖ ≤ 1 := by
          have hterm_le : ∀ p ∈ PFin.filter (fun p => p ∣ n),
              ‖((if n ∈ Fset then f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ) else 0) -
                (if n / p ∈ Finset.Icc ⌈X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H)⌉₊
                    ⌊2 * X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H)⌋₊
                 then f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ) else 0))‖ ≤
              (1 : ℝ) / ((om n : ℕ) : ℝ) := by
            intro p hp
            have hnorm_item : ‖f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ)‖ ≤
                (1 : ℝ) / ((om n : ℕ) : ℝ) := by
              have hnum : ‖f p * S0.indicator f (n / p)‖ ≤ 1 := by
                rw [norm_mul]
                have hS1 : ‖S0.indicator f (n / p)‖ ≤ 1 := by
                  by_cases h : n / p ∈ S0
                  · rw [Set.indicator_of_mem h]; exact hfb _
                  · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one
                exact (mul_le_mul (hfb p) hS1 (norm_nonneg _) zero_le_one).trans (by norm_num)
              have hom_le : om n ≤ om (n / p) + 1 := by
                have hsub : PFin.filter (fun q => q ∣ n) ⊆ insert p (PFin.filter (fun q => q ∣ n / p)) := by
                  intro q hq
                  rcases Finset.mem_filter.1 hq with ⟨hqP, hqn⟩
                  have hdvd : p ∣ n := (Finset.mem_filter.1 hp).2
                  have hqn' : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hdvd]
                  rcases (hPFin_prime q hqP).dvd_mul.1 hqn' with hqp | hqm
                  · exact Finset.mem_insert.2 (Or.inl ((Nat.prime_dvd_prime_iff_eq (hPFin_prime q hqP)
                      (hPFin_prime p (Finset.mem_filter.1 hp).1)).1 hqp))
                  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hqP, hqm⟩)
                exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
              have hom_pos : 0 < om n := Finset.card_pos.2 ⟨p, hp⟩
              rw [norm_div, Complex.norm_natCast]
              exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
                (one_div_le_one_div_of_le (by exact_mod_cast hom_pos) (by exact_mod_cast hom_le))
            split_ifs <;> simp only [sub_self, norm_zero, zero_sub, sub_zero, norm_neg]
            all_goals first | positivity | exact hnorm_item
          have hrewrite : cRam n - cMain n = ∑ p ∈ PFin.filter (fun p => p ∣ n),
              ((if n ∈ Fset then f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ) else 0) -
               (if n / p ∈ Finset.Icc ⌈X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H)⌉₊
                   ⌊2 * X * Real.exp (-(⌊H * Real.log (p : ℝ)⌋₊ : ℝ) / H)⌋₊
                then f p * S0.indicator f (n / p) / ((om (n / p) + 1 : ℕ) : ℂ) else 0)) := by
            simp only [cRam, cMain]
            by_cases hF : n ∈ Fset
            · simp only [hF, ite_true, Finset.sum_sub_distrib]
            · simp only [hF, ite_false, zero_sub, zero_sub, Finset.sum_neg_distrib]
          rw [hrewrite]
          calc ‖∑ p ∈ PFin.filter (fun p => p ∣ n), _‖
              ≤ ∑ p ∈ PFin.filter (fun p => p ∣ n), _ := norm_sum_le _ _
            _ ≤ ∑ _p ∈ PFin.filter (fun p => p ∣ n), (1 : ℝ) / ((om n : ℕ) : ℝ) := Finset.sum_le_sum hterm_le
            _ = (om n : ℝ) * (1 / (om n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 := by
                by_cases h0 : om n = 0
                · simp [h0]
                · have : (om n : ℝ) ≠ 0 := by exact_mod_cast h0
                  rw [mul_one_div_cancel this]
        nlinarith [norm_nonneg (cRam n - cMain n)]
      · rw [if_neg hB]
        have hn_gt1 : X * Real.exp (1 / H) < (n : ℝ) := by
          by_contra hle; push_neg at hle; apply hB
          exact Finset.mem_union_left _ (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by positivity)).2 hle⟩)
        have hn_lt2 : (n : ℝ) < 2 * X := by
          by_contra hge; push_neg at hge; apply hB
          exact Finset.mem_union_right _ (Finset.mem_Icc.2 ⟨Nat.ceil_le.2 hge, (Finset.mem_Icc.1 hn).2⟩)
        have hnF : n ∈ Fset := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by linarith)).2 hn_lt2.le⟩
        have heq : cRam n = cMain n := by
          simp only [cRam, cMain, hnF, ite_true]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpP : p ∈ PFin := (Finset.mem_filter.1 hp).1
          have hpdvd : p ∣ n := (Finset.mem_filter.1 hp).2
          have hp0 : 0 < p := (hPFin_prime p hpP).pos
          have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
          set v := ⌊H * Real.log (p : ℝ)⌋₊
          have hp_lo : Real.exp ((v : ℝ) / H) ≤ (p : ℝ) := by
            rw [← Real.exp_log hpR]; apply Real.exp_le_exp.2; rw [div_le_iff₀ hH0]
            have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hPFin_prime p hpP).one_lt.le
            have := Nat.floor_le (mul_nonneg hH0.le (Real.log_nonneg hp1))
            linarith
          have hp_hi : (p : ℝ) ≤ Real.exp (((v : ℝ) + 1) / H) := by
            rw [← Real.exp_log hpR]; apply Real.exp_le_exp.2; rw [le_div_iff₀ hH0]
            have := (Nat.lt_floor_add_one (H * Real.log (p : ℝ))).le
            linarith
          have hdiv_eq : ((n / p : ℕ) : ℝ) * (p : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hpdvd
          have hm_mem : n / p ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊ := by
            refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 ?_, (Nat.le_floor_iff (by positivity)).2 ?_⟩
            · have hpe : Real.exp (-(v : ℝ) / H) * (p : ℝ) ≤ Real.exp (1 / H) := by
                calc Real.exp (-(v : ℝ) / H) * (p : ℝ)
                    ≤ Real.exp (-(v : ℝ) / H) * Real.exp (((v : ℝ) + 1) / H) := by gcongr
                  _ = Real.exp (1 / H) := by rw [← Real.exp_add]; congr 1; ring
              have : X * Real.exp (-(v : ℝ) / H) * (p : ℝ) ≤ (n : ℝ) := by
                calc X * Real.exp (-(v : ℝ) / H) * (p : ℝ) = X * (Real.exp (-(v : ℝ) / H) * (p : ℝ)) := by ring
                  _ ≤ X * Real.exp (1 / H) := by gcongr
                  _ ≤ (n : ℝ) := hn_gt1.le
              nlinarith
            · have hpe : (1 : ℝ) ≤ Real.exp (-(v : ℝ) / H) * (p : ℝ) := by
                calc (1 : ℝ) = Real.exp (-(v : ℝ) / H) * Real.exp ((v : ℝ) / H) := by rw [← Real.exp_add]; simp [neg_div]
                  _ ≤ Real.exp (-(v : ℝ) / H) * (p : ℝ) := by gcongr
              have : (n : ℝ) ≤ 2 * X * Real.exp (-(v : ℝ) / H) * (p : ℝ) := by
                calc (n : ℝ) ≤ 2 * X := hn_lt2.le
                  _ = 2 * X * 1 := (mul_one _).symm
                  _ ≤ 2 * X * (Real.exp (-(v : ℝ) / H) * (p : ℝ)) := by gcongr
                  _ = 2 * X * Real.exp (-(v : ℝ) / H) * (p : ℝ) := by ring
              nlinarith
          rw [if_pos hm_mem]
        rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
    -- Bound ∑_{n ∈ B1} 1/n^2 + ∑_{n ∈ B2} 1/n^2 ≤ 5 / (H * X)
    have hstrip : ∀ A : ℝ, X ≤ A →
        ∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 3 / (H * X) := by
      intro A hAX
      have hA0 : 0 < A := lt_of_lt_of_le hX0 hAX
      have hcard : ((Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊).card : ℝ) ≤ A * (2 / H) + 1 := by
        have h1 : (Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊).card ≤ ⌊A * Real.exp (1 / H)⌋₊ + 1 - ⌈A⌉₊ := by
          rw [Nat.card_Icc]
        have h2 : ((Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊).card : ℝ) ≤
            (⌊A * Real.exp (1 / H)⌋₊ : ℝ) + 1 - (⌈A⌉₊ : ℝ) := by
          by_cases hle : ⌈A⌉₊ ≤ ⌊A * Real.exp (1 / H)⌋₊ + 1
          · have hnat : (Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊).card + ⌈A⌉₊ ≤ ⌊A * Real.exp (1 / H)⌋₊ + 1 := by omega
            have hR : ((Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊).card : ℝ) + (⌈A⌉₊ : ℝ) ≤ (⌊A * Real.exp (1 / H)⌋₊ : ℝ) + 1 := by
              exact_mod_cast hnat
            linarith
          · push_neg at hle
            exfalso
            have h1e : (1 : ℝ) ≤ Real.exp (1 / H) := Real.one_le_exp (by positivity)
            have hfl := Nat.lt_floor_add_one (A * Real.exp (1 / H))
            have hceil_le : ⌈A⌉₊ ≤ ⌊A * Real.exp (1 / H)⌋₊ + 1 := Nat.ceil_le.2 (by push_cast; nlinarith)
            omega
        have hfl : (⌊A * Real.exp (1 / H)⌋₊ : ℝ) ≤ A * Real.exp (1 / H) := Nat.floor_le (by positivity)
        have hce : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
        have hexp := exp_sub_one_le_two_mul (by positivity : (0 : ℝ) ≤ 1 / H) ((div_le_one hH0).2 (by linarith))
        have hmul_exp : A * (Real.exp (1 / H) - 1) ≤ A * (2 * (1 / H)) := mul_le_mul_of_nonneg_left hexp hA0.le
        linarith [show A * (2 * (1 / H)) = A * (2 / H) by ring]
      calc ∑ n ∈ Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊, (1 : ℝ) / (n : ℝ) ^ 2
          ≤ ∑ _n ∈ Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊, (1 : ℝ) / A ^ 2 := by
            refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le (sq_pos_of_pos hA0) ?_
            exact pow_le_pow_left₀ hA0.le (Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1) 2
        _ = ((Finset.Icc ⌈A⌉₊ ⌊A * Real.exp (1 / H)⌋₊).card : ℝ) / A ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (A * (2 / H) + 1) / A ^ 2 := by gcongr
        _ = 2 / (H * A) + 1 / A ^ 2 := by field_simp
        _ ≤ 2 / (H * X) + 1 / (H * X) := by
            apply add_le_add
            · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
            · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        _ = 3 / (H * X) := by ring
    have hsum_bdry : ∑ n ∈ Uset, ‖cRam n - cMain n‖ ^ 2 / (n : ℝ) ^ 2 ≤ 6 / (H * X) := by
      calc ∑ n ∈ Uset, ‖cRam n - cMain n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Uset, (if n ∈ B1 ∪ B2 then (1 : ℝ) else 0) / (n : ℝ) ^ 2 :=
            Finset.sum_le_sum fun n hn => div_le_div_of_nonneg_right (hbdry_coeff n hn) (sq_nonneg _)
        _ ≤ ∑ n ∈ B1 ∪ B2, (1 : ℝ) / (n : ℝ) ^ 2 := by
            have h1 : ∑ n ∈ Uset, (if n ∈ B1 ∪ B2 then (1 : ℝ) else 0) / (n : ℝ) ^ 2 =
                ∑ n ∈ Uset.filter (fun n => n ∈ B1 ∪ B2), (1 : ℝ) / (n : ℝ) ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
            rw [h1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
              fun _ _ _ => by positivity
        _ ≤ (∑ n ∈ B1, (1 : ℝ) / (n : ℝ) ^ 2) + (∑ n ∈ B2, (1 : ℝ) / (n : ℝ) ^ 2) := by
            have h := Finset.sum_union_inter (s₁ := B1) (s₂ := B2) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
            have hi : 0 ≤ ∑ n ∈ B1 ∩ B2, (1 : ℝ) / (n : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
            linarith
        _ ≤ 3 / (H * X) + 3 / (H * X) := add_le_add (hstrip X le_rfl) (hstrip (2 * X) (by linarith))
        _ = 6 / (H * X) := by ring
    calc ∫ t in (-T)..T, ‖Ebdry t‖ ^ 2
        ≤ 16 * (T + 4 * X) * ∑ n ∈ Uset, ‖cRam n - cMain n‖ ^ 2 / (n : ℝ) ^ 2 := hmvt
      _ ≤ 16 * (T + 4 * X) * (6 / (H * X)) := mul_le_mul_of_nonneg_left hsum_bdry (by positivity)
      _ = 96 * (T / X + 4) * (1 / H) := by field_simp; ring
      _ ≤ 400 * (T / X + 1) * (1 / H) := by
          have : 0 ≤ T / X := by positivity
          have : 0 ≤ 1 / H := by positivity
          nlinarith
  -- 5. Combine via ‖F‖^2 ≤ 3 ‖MainSum‖^2 + 3 ‖Esq‖^2 + 3 ‖Ebdry‖^2 and Cauchy–Schwarz on MainSum
  have hcont_dp : ∀ (J : Finset ℕ) (a : ℕ → ℂ), (∀ m ∈ J, 0 < m) →
      Continuous (fun t : ℝ => ∑ m ∈ J, a m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
    intro J a hpos
    apply continuous_finset_sum; intro m hm
    apply Continuous.mul continuous_const
    have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := funext (cpow_conv m (hpos m hm))
    rw [this]; fun_prop
  have hF_int : IntegrableOn (fun t => ‖Fpoly t‖ ^ 2) U volume :=
    ((hcont_dp Fset _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
  have hEsq_int : IntegrableOn (fun t => ‖Esq t‖ ^ 2) (Set.Icc (-T) T) volume :=
    ((hcont_dp Fset _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc
  have hEbdry_int : IntegrableOn (fun t => ‖Ebdry t‖ ^ 2) (Set.Icc (-T) T) volume :=
    ((hcont_dp Uset _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc
  have hQR_int : ∀ v ∈ I, IntegrableOn (fun t => ‖Qstr v t * Rp v t‖ ^ 2) U volume := by
    intro v _
    have hQ := hcont_dp (PFin.filter (fun p : ℕ => ⌊H * Real.log (p : ℝ)⌋₊ = v)) f
      fun p hp => (hPFin_prime p (Finset.mem_filter.1 hp).1).pos
    have hR := hcont_dp (Finset.Icc ⌈X * Real.exp (-(v : ℝ) / H)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / H)⌋₊)
      (fun m => S0.indicator f m / ((om m + 1 : ℕ) : ℂ))
      fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
    exact ((hQ.mul hR).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
  have hpt : ∀ t : ℝ, ‖Fpoly t‖ ^ 2 ≤
      3 * (I.card : ℝ) * (∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2) + 3 * ‖Esq t‖ ^ 2 + 3 * ‖Ebdry t‖ ^ 2 := by
    intro t
    have h1 := sq_add_three_le (MainSum t) (Esq t) (Ebdry t)
    rw [← hdecomp t] at h1
    have hcs : ‖MainSum t‖ ^ 2 ≤ (I.card : ℝ) * ∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2 := by
      have htri : ‖MainSum t‖ ≤ ∑ v ∈ I, ‖Qstr v t * Rp v t‖ := norm_sum_le _ _
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) (fun v => ‖Qstr v t * Rp v t‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
      exact hsq.trans hcs2
    linarith
  have hMain_int : IntegrableOn (fun t => 3 * (I.card : ℝ) * (∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2)) U volume :=
    (integrable_finset_sum I hQR_int).const_mul _
  have hEsq_intU : IntegrableOn (fun t => 3 * ‖Esq t‖ ^ 2) U volume := (hEsq_int.mono_set hU_sub).const_mul 3
  have hEbdry_intU : IntegrableOn (fun t => 3 * ‖Ebdry t‖ ^ 2) U volume := (hEbdry_int.mono_set hU_sub).const_mul 3
  have hRHS_int : IntegrableOn (fun t => 3 * (I.card : ℝ) * (∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2) +
      3 * ‖Esq t‖ ^ 2 + 3 * ‖Ebdry t‖ ^ 2) U volume :=
    (hMain_int.add hEsq_intU).add hEbdry_intU
  have hint_le : ∫ t in U, ‖Fpoly t‖ ^ 2 ≤
      3 * (I.card : ℝ) * (∑ v ∈ I, ∫ t in U, ‖Qstr v t * Rp v t‖ ^ 2) +
      3 * (∫ t in U, ‖Esq t‖ ^ 2) + 3 * (∫ t in U, ‖Ebdry t‖ ^ 2) := by
    calc ∫ t in U, ‖Fpoly t‖ ^ 2
        ≤ ∫ t in U, (3 * (I.card : ℝ) * (∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2) +
            3 * ‖Esq t‖ ^ 2 + 3 * ‖Ebdry t‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hF_int hRHS_int hU_meas fun t _ => hpt t
      _ = (∫ t in U, 3 * (I.card : ℝ) * (∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2)) +
          (∫ t in U, 3 * ‖Esq t‖ ^ 2) + (∫ t in U, 3 * ‖Ebdry t‖ ^ 2) := by
          have h12 : Integrable (fun t => 3 * (I.card : ℝ) * (∑ v ∈ I, ‖Qstr v t * Rp v t‖ ^ 2) + 3 * ‖Esq t‖ ^ 2) (volume.restrict U) :=
            hMain_int.add hEsq_intU
          rw [MeasureTheory.integral_add h12 hEbdry_intU, MeasureTheory.integral_add hMain_int hEsq_intU]
      _ = 3 * (I.card : ℝ) * (∑ v ∈ I, ∫ t in U, ‖Qstr v t * Rp v t‖ ^ 2) +
          3 * (∫ t in U, ‖Esq t‖ ^ 2) + 3 * (∫ t in U, ‖Ebdry t‖ ^ 2) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_finset_sum I hQR_int]
  have hEsq_U_le : ∫ t in U, ‖Esq t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖Esq t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_mono_set hEsq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hU_sub)
  have hEbdry_U_le : ∫ t in U, ‖Ebdry t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖Ebdry t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact MeasureTheory.setIntegral_mono_set hEbdry_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hU_sub)
  have hTX_pos : 0 ≤ T / X + 1 := by positivity
  have hP_pos : 0 ≤ 1 / P := by positivity
  have hH_pos : 0 ≤ 1 / H := by positivity
  dsimp only [Fpoly, Qstr, Rp, Fset] at hint_le
  have hE1 : ∫ t in U, ‖Esq t‖ ^ 2 ≤ 512 * (T / X + 1) * (1 / P) := hEsq_U_le.trans hEsq_bd
  have hE2 : ∫ t in U, ‖Ebdry t‖ ^ 2 ≤ 400 * (T / X + 1) * (1 / H) := hEbdry_U_le.trans hEbdry_bd
  have hEsum : 3 * (512 * (T / X + 1) * (1 / P)) + 3 * (400 * (T / X + 1) * (1 / H)) ≤
      3000 * (T / X + 1) * (1 / P + 1 / H) := by
    have h1 : 0 ≤ (T / X + 1) * (1 / P) := mul_nonneg hTX_pos hP_pos
    have h2 : 0 ≤ (T / X + 1) * (1 / H) := mul_nonneg hTX_pos hH_pos
    nlinarith
  exact hint_le.trans (by linarith)

set_option maxHeartbeats 2400000 in
theorem main_proof : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  refine ⟨10 ^ 40, Real.exp (Real.exp 1000000), by positivity, ?_⟩
  intro X T hX hT1 hTX PU QU HU IU om Scond hScond_inv f hf1 hfm hfb U hU_meas hU_sub
  have hlogX_ge : Real.exp 1000000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hllX_ge : (1000000 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1000000]; exact Real.log_le_log (Real.exp_pos _) hlogX_ge
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hT0 : 0 < T := by linarith
  have hX_ge : (1000 : ℝ) ≤ X := by
    have h1 := Real.add_one_le_exp (1000000 : ℝ)
    have h2 := Real.add_one_le_exp (Real.log X)
    rw [Real.exp_log hX_pos] at h2; linarith
  -- Key growth bound: 100 * log log X ≤ (log X)^(1/10000)
  have hllX_le_rpow : 100 * Real.log (Real.log X) ≤ Real.log X ^ (1 / 10000 : ℝ) := by
    set u : ℝ := Real.log X ^ (1 / 20000 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hlogX_pos _
    have hu_sq : u * u = Real.log X ^ (1 / 10000 : ℝ) := by
      simp only [u, ← Real.rpow_add hlogX_pos]; norm_num
    have hu_ge : Real.exp 50 ≤ u := by
      calc Real.exp 50 = (Real.exp 1000000) ^ (1 / 20000 : ℝ) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
        _ ≤ Real.log X ^ (1 / 20000 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hlogX_ge (by norm_num)
    have hu_big : (2000000 : ℝ) ≤ u := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h50 : (2000000 : ℝ) ≤ Real.exp 50 := by
        calc (2000000 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
          _ ≤ (Real.exp 1) ^ 50 := pow_le_pow_left₀ (by norm_num) h2e 50
          _ = Real.exp 50 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog_u : Real.log u ≤ u := by
      have := Real.add_one_le_exp (Real.log u); rw [Real.exp_log hu_pos] at this; linarith
    have hlog_u_eq : Real.log u = (1 / 20000 : ℝ) * Real.log (Real.log X) := by
      simp only [u, Real.log_rpow hlogX_pos]
    have hll_le : Real.log (Real.log X) ≤ 20000 * u := by linarith
    rw [← hu_sq]; nlinarith
  have hHU_ge2 : 2 ≤ HU := by
    have h1 : Real.log X ^ (1 / 10000 : ℝ) ≤ HU :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num)
    linarith
  have hHU_pos : 0 < HU := by linarith
  have hHU_le_X : HU ≤ X := by
    have h1 : HU ≤ Real.log X := by
      have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
      have := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (201 / 10000 : ℝ) ≤ 1)
      simpa [HU] using this
    have h2 := Real.add_one_le_exp (Real.log X); rw [Real.exp_log hX_pos] at h2; linarith
  have hPU_ge11 : 11 ≤ PU := by
    have h1 : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X ^ (9799 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num)
    have h2 := Real.add_one_le_exp (Real.log X ^ (9799 / 10000 : ℝ))
    linarith
  have hPU_pos : 0 < PU := by linarith
  -- Subinterval Q' = exp(log X / (10 * log log X)) ≤ QU
  set Q' : ℝ := Real.exp (Real.log X / (10 * Real.log (Real.log X)))
  have hQ'_le_QU : Q' ≤ QU := by
    apply Real.exp_le_exp.2
    exact div_le_div_of_nonneg_left hlogX_pos.le (by linarith) (by linarith)
  have hPU_sq_lt_Q' : PU ^ 2 < Q' := by
    simp only [PU, Q', ← Real.exp_nat_mul, Nat.cast_ofNat]
    apply Real.exp_lt_exp.2
    rw [lt_div_iff₀ (by linarith)]
    have hprod : Real.log X ^ (9799 / 10000 : ℝ) * Real.log X ^ (201 / 10000 : ℝ) = Real.log X := by
      rw [← Real.rpow_add hlogX_pos]; norm_num
    have h20 : 20 * Real.log (Real.log X) < Real.log X ^ (201 / 10000 : ℝ) := by
      have h1 : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X ^ (201 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num)
      linarith
    have h9799_pos : 0 < Real.log X ^ (9799 / 10000 : ℝ) := Real.rpow_pos_of_pos hlogX_pos _
    nlinarith
  have hPU_le_QU : PU ≤ QU := by
    have h1 : PU ≤ PU ^ 2 := by nlinarith
    linarith
  -- Split Scond into S_hasP and S_noP
  set PFin := (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter Nat.Prime
  set S_hasP : Set ℕ := {n | n ∈ Scond ∧ ∃ p ∈ PFin, p ∣ n}
  set S_noP : Set ℕ := {n | n ∈ Scond ∧ ¬ ∃ p ∈ PFin, p ∣ n}
  set Fset := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  have hF_split : ∀ t : ℝ,
      (∑ n ∈ Fset, Scond.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))) =
      (∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))) +
      (∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))) := by
    intro t
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hS : n ∈ Scond
    · by_cases hP : ∃ p ∈ PFin, p ∣ n
      · rw [Set.indicator_of_mem hS, Set.indicator_of_mem (show n ∈ S_hasP from ⟨hS, hP⟩),
          Set.indicator_of_notMem (fun h => h.2 hP), zero_mul, add_zero]
      · rw [Set.indicator_of_mem hS, Set.indicator_of_notMem (fun h => hP h.2),
          Set.indicator_of_mem (show n ∈ S_noP from ⟨hS, hP⟩), zero_mul, zero_add]
    · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem (fun h => hS h.1),
        Set.indicator_of_notMem (fun h => hS h.1), zero_mul, add_zero]
  have hcont_dp : ∀ (J : Finset ℕ) (a : ℕ → ℂ), (∀ m ∈ J, 0 < m) →
      Continuous (fun t : ℝ => ∑ m ∈ J, a m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
    intro J a hpos
    apply continuous_finset_sum; intro m hm
    apply Continuous.mul continuous_const
    have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
        fun t => (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := funext (cpow_conv m (hpos m hm))
    rw [this]; fun_prop
  have hF_int_split : ∫ t in U, ‖∑ n ∈ Fset, Scond.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      2 * (∫ t in U, ‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) +
      2 * (∫ t in U, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
    have hposF : ∀ m ∈ Fset, 0 < m := fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX_pos) (Finset.mem_Icc.1 hm).1
    have hi0 : IntegrableOn (fun t : ℝ => ‖∑ n ∈ Fset, Scond.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) U volume :=
      ((((hcont_dp Fset _ hposF).norm.pow 2).continuousOn : ContinuousOn _ (Set.Icc (-T) T)).integrableOn_Icc).mono_set hU_sub
    have hi1 : IntegrableOn (fun t : ℝ => ‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) U volume :=
      ((((hcont_dp Fset _ hposF).norm.pow 2).continuousOn : ContinuousOn _ (Set.Icc (-T) T)).integrableOn_Icc).mono_set hU_sub
    have hi2 : IntegrableOn (fun t : ℝ => ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) U volume :=
      ((((hcont_dp Fset _ hposF).norm.pow 2).continuousOn : ContinuousOn _ (Set.Icc (-T) T)).integrableOn_Icc).mono_set hU_sub
    calc ∫ t in U, ‖∑ n ∈ Fset, Scond.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
        ≤ ∫ t in U, (2 * ‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 +
            2 * ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
          refine MeasureTheory.setIntegral_mono_on hi0 ((hi1.const_mul 2).add (hi2.const_mul 2)) hU_meas fun t _ => ?_
          rw [hF_split t]
          have h1 := norm_add_le (∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)))
            (∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)))
          nlinarith [sq_nonneg (‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ -
            ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖), norm_nonneg (∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)) + ∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)))]
      _ = 2 * (∫ t in U, ‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) +
          2 * (∫ t in U, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
          rw [MeasureTheory.integral_add (hi1.const_mul 2) (hi2.const_mul 2),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  -- Part A: Bound ∫_U ‖S_noP‖^2 via mvt_l2 + SieveDev.interval_count on [PU, Q']
  have hnoP_bd : ∫ t in U, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      10 ^ 39 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have hF_range : ∀ n ∈ Fset, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := fun n hn =>
      ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1, (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2⟩
    have hmvt := mvt_l2 Fset X (2 * X) T hX_pos (by linarith) hT0 hF_range (S_noP.indicator f)
    have hU_le : ∫ t in U, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
        ∫ t in (-T)..T, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      exact MeasureTheory.setIntegral_mono_set
        (((hcont_dp Fset _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hX_pos) (Finset.mem_Icc.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hU_sub)
    -- Count of n ∈ [1, ⌊2*X⌋] with no prime divisor in [PU, Q']
    set d₀ : ℕ := ⌈3 * Real.log (Real.log X) + 300⌉₊
    have hd₀_cond : 2 * Real.exp 1 * (Real.log (Real.log Q') + 81) ≤ 2 * (d₀ : ℝ) + 1 := by
      have hlogQ' : Real.log Q' ≤ Real.log X := by
        simp only [Q', Real.log_exp]
        exact div_le_self hlogX_pos.le (by linarith)
      have hllQ' : Real.log (Real.log Q') ≤ Real.log (Real.log X) := by
        refine Real.log_le_log ?_ hlogQ'
        simp only [Q', Real.log_exp]; positivity
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hd₀_ge : 3 * Real.log (Real.log X) + 300 ≤ (d₀ : ℝ) := Nat.le_ceil _
      have hll_pos : 0 ≤ Real.log (Real.log Q') + 81 := by
        have h1 : (1 : ℝ) ≤ Real.log Q' := by
          simp only [Q', Real.log_exp]
          rw [one_le_div (by positivity)]
          have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
          have h2 : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X := by
            simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
          linarith
        linarith [Real.log_nonneg h1]
      nlinarith
    have hsieve := SieveDev.interval_count (2 * X) PU Q' (by linarith) (by linarith : 10 < PU) hPU_sq_lt_Q' d₀ hd₀_cond
    -- Bound the 3 terms of hsieve by 10^36 * X / (log X)^(1/50)
    have hterm1 : Real.log PU / Real.log Q' ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      simp only [PU, Q', Real.log_exp]
      rw [div_div_eq_mul_div, div_le_div_iff₀ hlogX_pos (Real.rpow_pos_of_pos hlogX_pos _), one_mul]
      have hprod : Real.log X ^ (9799 / 10000 : ℝ) * Real.log X ^ (1 / 10000 : ℝ) * Real.log X ^ (1 / 50 : ℝ) = Real.log X := by
        rw [← Real.rpow_add hlogX_pos, ← Real.rpow_add hlogX_pos]; norm_num
      calc Real.log X ^ (9799 / 10000 : ℝ) * (10 * Real.log (Real.log X)) * Real.log X ^ (1 / 50 : ℝ)
          ≤ Real.log X ^ (9799 / 10000 : ℝ) * Real.log X ^ (1 / 10000 : ℝ) * Real.log X ^ (1 / 50 : ℝ) := by
            gcongr; linarith
        _ = Real.log X := hprod
    have hterm2 : (1 / 2 : ℝ) ^ (2 * d₀ + 1) ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      have hd₀_ge : 6 * Real.log (Real.log X) ≤ (2 * d₀ + 1 : ℕ) := by
        have h1 : 3 * Real.log (Real.log X) + 300 ≤ (d₀ : ℝ) := Nat.le_ceil _
        push_cast; linarith
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : (1 / 2 : ℝ) ^ (2 * d₀ + 1) = Real.exp (-((2 * d₀ + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div],
          ← Real.exp_nat_mul]
        congr 1; ring
      rw [h1, show 1 / Real.log X ^ (1 / 50 : ℝ) = Real.exp (-(1 / 50 : ℝ) * Real.log (Real.log X)) by
        rw [Real.rpow_def_of_pos hlogX_pos, one_div, ← Real.exp_neg]; congr 1; ring]
      apply Real.exp_le_exp.2
      nlinarith
    have hterm3 : ((2 * d₀ + 2 : ℕ) : ℝ) * (Q' + 1) ^ (2 * d₀ + 1) ≤ X / Real.log X ^ (1 / 50 : ℝ) := by
      have hd₀_le : ((2 * d₀ + 1 : ℕ) : ℝ) ≤ 7 * Real.log (Real.log X) := by
        have h1 : (d₀ : ℝ) ≤ (3 * Real.log (Real.log X) + 300) + 1 :=
          (Nat.ceil_lt_add_one (by linarith [hllX_ge])).le
        push_cast; linarith [h1, hllX_ge]
      have hQ'1 : Q' + 1 ≤ Real.exp (Real.log X / (9 * Real.log (Real.log X))) := by
        have hQ'ge : 1 ≤ Q' := Real.one_le_exp (by positivity)
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hstep : Real.log X / (10 * Real.log (Real.log X)) + 1 ≤ Real.log X / (9 * Real.log (Real.log X)) := by
          have : 90 * Real.log (Real.log X) ≤ Real.log X := by
            have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
            have h1 : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X := by
              simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
            linarith
          have hdiff : Real.log X / (9 * Real.log (Real.log X)) - Real.log X / (10 * Real.log (Real.log X)) =
              Real.log X / (90 * Real.log (Real.log X)) := by field_simp; ring
          have h1 : 1 ≤ Real.log X / (90 * Real.log (Real.log X)) := (one_le_div (by positivity)).2 this
          linarith
        calc Q' + 1 ≤ 2 * Q' := by linarith
          _ ≤ Real.exp 1 * Q' := by gcongr
          _ = Real.exp (Real.log X / (10 * Real.log (Real.log X)) + 1) := by
              simp only [Q', ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (Real.log X / (9 * Real.log (Real.log X))) := Real.exp_le_exp.2 hstep
      have hpow_le : (Q' + 1) ^ (2 * d₀ + 1) ≤ Real.exp ((7 / 9 : ℝ) * Real.log X) := by
        calc (Q' + 1) ^ (2 * d₀ + 1) ≤ (Real.exp (Real.log X / (9 * Real.log (Real.log X)))) ^ (2 * d₀ + 1) :=
              pow_le_pow_left₀ (by positivity) hQ'1 _
          _ = Real.exp (((2 * d₀ + 1 : ℕ) : ℝ) * (Real.log X / (9 * Real.log (Real.log X)))) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp ((7 / 9 : ℝ) * Real.log X) := by
              apply Real.exp_le_exp.2
              have h1 := mul_le_mul_of_nonneg_right hd₀_le (by positivity : 0 ≤ Real.log X / (9 * Real.log (Real.log X)))
              have heq : 7 * Real.log (Real.log X) * (Real.log X / (9 * Real.log (Real.log X))) = (7 / 9 : ℝ) * Real.log X := by
                field_simp
              linarith
      have hfac_le : ((2 * d₀ + 2 : ℕ) : ℝ) * Real.log X ^ (1 / 50 : ℝ) ≤ Real.exp ((2 / 9 : ℝ) * Real.log X) := by
        have h1 : ((2 * d₀ + 2 : ℕ) : ℝ) ≤ Real.log X := by
          have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
          have : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X := by
            simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 10000 : ℝ) ≤ 1)
          push_cast at hd₀_le ⊢; linarith
        have h2 : Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X := by
          have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
          simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 50 : ℝ) ≤ 1)
        have h3 : (Real.log X) ^ 2 ≤ Real.exp ((2 / 9 : ℝ) * Real.log X) := by
          have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (2 / 9 : ℝ) * Real.log X) 4
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          have : (1000 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
          nlinarith [sq_nonneg (Real.log X)]
        calc ((2 * d₀ + 2 : ℕ) : ℝ) * Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X * Real.log X := by gcongr
          _ = (Real.log X) ^ 2 := (sq _).symm
          _ ≤ Real.exp ((2 / 9 : ℝ) * Real.log X) := h3
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _)]
      calc ((2 * d₀ + 2 : ℕ) : ℝ) * (Q' + 1) ^ (2 * d₀ + 1) * Real.log X ^ (1 / 50 : ℝ)
          = (((2 * d₀ + 2 : ℕ) : ℝ) * Real.log X ^ (1 / 50 : ℝ)) * (Q' + 1) ^ (2 * d₀ + 1) := by ring
        _ ≤ Real.exp ((2 / 9 : ℝ) * Real.log X) * Real.exp ((7 / 9 : ℝ) * Real.log X) := by gcongr
        _ = Real.exp (Real.log X) := by rw [← Real.exp_add]; congr 1; ring
        _ = X := Real.exp_log hX_pos
    have hexp80 : Real.exp 80 ≤ (10 : ℝ) ^ 35 := by
      have h1 : Real.exp 1 ≤ (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
      calc Real.exp 80 = (Real.exp 1) ^ 80 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (2.72 : ℝ) ^ 80 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 80
        _ ≤ (10 : ℝ) ^ 35 := by norm_num
    --Wait: 3^80 = 1.478 * 10^38 > 10^35! Use 10^39 (and C = 10^42)!
    have hcount_sub : (Fset.filter (fun n => n ∈ S_noP)).card ≤
        ((Finset.Icc 1 ⌊2 * X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ PU ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q')).card := by
      refine Finset.card_le_card fun n hn => ?_
      rcases Finset.mem_filter.1 hn with ⟨hnF, hnNo⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨lt_of_lt_of_le (Nat.ceil_pos.2 hX_pos) (Finset.mem_Icc.1 hnF).1,
        (Finset.mem_Icc.1 hnF).2⟩, ?_⟩
      rintro ⟨p, hp, hdvd, h1, h2⟩
      apply hnNo.2
      exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 h1,
        (Nat.le_floor_iff (by linarith)).2 (h2.trans hQ'_le_QU)⟩, hp⟩, hdvd⟩
    have hsum_noP : ∑ n ∈ Fset, ‖S_noP.indicator f n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        (10 : ℝ) ^ 37 * (1 / (X * Real.log X ^ (1 / 50 : ℝ))) := by
      have h1 : ∑ n ∈ Fset, ‖S_noP.indicator f n‖ ^ 2 / (n : ℝ) ^ 2 ≤
          ((Fset.filter (fun n => n ∈ S_noP)).card : ℝ) / X ^ 2 := by
        calc ∑ n ∈ Fset, ‖S_noP.indicator f n‖ ^ 2 / (n : ℝ) ^ 2
            = ∑ n ∈ Fset.filter (fun n => n ∈ S_noP), ‖f n‖ ^ 2 / (n : ℝ) ^ 2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases h : n ∈ S_noP
              · rw [if_pos h, Set.indicator_of_mem h]
              · rw [if_neg h, Set.indicator_of_notMem h, norm_zero, zero_pow two_ne_zero, zero_div]
          _ ≤ ∑ _n ∈ Fset.filter (fun n => n ∈ S_noP), (1 : ℝ) / X ^ 2 := by
              refine Finset.sum_le_sum fun n hn => ?_
              have hnX : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
              have hfn : ‖f n‖ ^ 2 ≤ 1 := by nlinarith [hfb n, norm_nonneg (f n)]
              exact (div_le_div_of_nonneg_right hfn (sq_nonneg _)).trans
                (one_div_le_one_div_of_le (sq_pos_of_pos hX_pos) (pow_le_pow_left₀ hX_pos.le hnX 2))
          _ = ((Fset.filter (fun n => n ∈ S_noP)).card : ℝ) / X ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      -- Note: 3^80 ≤ 2 * 10^38, so 2 * X * (4 * exp 80 + 2) + X ≤ 16 * 10^38 * X? Wait: exp 80 ≈ 5.54 * 10^34!
      -- Use exp 1 ≤ 2.72 (< 272/100), (2.72)^80 ≈ 5.8 * 10^34 < 10^35!!
      -- Even simpler: Real.exp_one_lt_d9 gives exp 1 < 2.7182818286 ≤ 272 / 100!
      have hexp80' : Real.exp 80 ≤ (10 : ℝ) ^ 35 := by
        have h1 : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 80 = (Real.exp 1) ^ 80 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (272 / 100 : ℝ) ^ 80 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 80
          _ ≤ (10 : ℝ) ^ 35 := by norm_num
      have hcard_le : ((Fset.filter (fun n => n ∈ S_noP)).card : ℝ) ≤
          (10 ^ 37) * (X / Real.log X ^ (1 / 50 : ℝ)) := by
        have hle := (Nat.cast_le.2 hcount_sub).trans hsieve
        have h1 : 2 * X * (4 * Real.exp 80 * (Real.log PU / Real.log Q')) ≤
            8 * (10 : ℝ) ^ 35 * (X / Real.log X ^ (1 / 50 : ℝ)) := by
          have hprod : 4 * Real.exp 80 * (Real.log PU / Real.log Q') ≤
              4 * (10 : ℝ) ^ 35 * (1 / Real.log X ^ (1 / 50 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp80 (by norm_num)) hterm1
              (div_nonneg (Real.log_nonneg (by linarith)) (by simp only [Q', Real.log_exp]; positivity)) (by positivity)
          have := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * X)
          linarith [show 2 * X * (4 * (10 : ℝ) ^ 35 * (1 / Real.log X ^ (1 / 50 : ℝ))) =
            8 * (10 : ℝ) ^ 35 * (X / Real.log X ^ (1 / 50 : ℝ)) by ring]
        have h2 : 2 * X * (2 * (1 / 2 : ℝ) ^ (2 * d₀ + 1)) ≤ 4 * (X / Real.log X ^ (1 / 50 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm2 (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ 2 * X)
          linarith [show 2 * X * (2 * (1 / Real.log X ^ (1 / 50 : ℝ))) = 4 * (X / Real.log X ^ (1 / 50 : ℝ)) by ring]
        have hpos_div : 0 ≤ X / Real.log X ^ (1 / 50 : ℝ) := by positivity
        have hterm3' : (2 * (d₀ : ℝ) + 2) * (Q' + 1) ^ (2 * d₀ + 1) ≤ X / Real.log X ^ (1 / 50 : ℝ) := by
          push_cast at hterm3; exact hterm3
        linarith [hle, h1, h2, hterm3', hpos_div]
      calc ∑ n ∈ Fset, ‖S_noP.indicator f n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ((10 : ℝ) ^ 37 * (X / Real.log X ^ (1 / 50 : ℝ))) / X ^ 2 := h1.trans (by gcongr)
        _ = (10 : ℝ) ^ 37 * (1 / (X * Real.log X ^ (1 / 50 : ℝ))) := by field_simp
    calc ∫ t in U, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
        ≤ 16 * (T + 2 * X) * ∑ n ∈ Fset, ‖S_noP.indicator f n‖ ^ 2 / (n : ℝ) ^ 2 := hU_le.trans hmvt
      _ ≤ 16 * (T + 2 * X) * ((10 : ℝ) ^ 37 * (1 / (X * Real.log X ^ (1 / 50 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsum_noP (by positivity)
      _ = (16 * (10 : ℝ) ^ 37) * (T / X + 2) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by field_simp
      _ ≤ 10 ^ 39 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
          have : 0 ≤ T / X := by positivity
          have : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
          nlinarith
  -- Part B: Apply ramare_decomp_strict to S_hasP and compare Qstr with Q_v
  have hram := ramare_decomp_strict (by linarith : 10 ≤ X) hT1 (by linarith : 2 ≤ PU) hPU_le_QU
    hHU_ge2 hHU_le_X Scond hScond_inv f hfm hfb U hU_meas hU_sub
  -- Bound |IU| ≤ 2 * HU * log X
  have hIU_card : (IU.card : ℝ) ≤ 2 * HU * Real.log X := by
    have h1 : IU.card ≤ ⌊HU * Real.log QU⌋₊ + 1 := by simp only [IU, Nat.card_Icc]; omega
    have hlogQU : Real.log QU ≤ Real.log X := by
      simp only [QU, Real.log_exp]; exact div_le_self hlogX_pos.le (by linarith)
    have hfl := Nat.floor_le (by simp only [QU, Real.log_exp]; positivity : 0 ≤ HU * Real.log QU)
    have : 1 ≤ HU * Real.log X := by nlinarith [Real.add_one_le_exp (1000000 : ℝ)]
    exact (Nat.cast_le.2 h1).trans (by push_cast; nlinarith)
  -- For each v ∈ IU, compare Qstr v with Q_v (differ by at most 1 prime p = exp((v+1)/HU))
  have hv_comp : ∀ v ∈ IU,
      ∫ t in U, ‖(∑ p ∈ PFin.filter (fun p : ℕ => ⌊HU * Real.log (p : ℝ)⌋₊ = v),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2 ≤
      2 * (∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) +
      128 * (T / X + 1) / PU := by
    intro v hv
    set Pv_closed := (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
      ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime
    set Pv_strict := PFin.filter (fun p : ℕ => ⌊HU * Real.log (p : ℝ)⌋₊ = v)
    set Mv := Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊
    set Rp : ℝ → ℂ := fun t =>
      ∑ m ∈ Mv, (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))
    have hsub : Pv_strict ⊆ Pv_closed := by
      intro p hp
      have hpP := (Finset.mem_filter.1 hp).1
      have hv_eq := (Finset.mem_filter.1 hp).2
      have hpr := (Finset.mem_filter.1 hpP).2
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp_range : PU ≤ (p : ℝ) ∧ (p : ℝ) ≤ QU :=
        ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1).1,
         (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hpP).1).2⟩
      have hp_lo : Real.exp ((v : ℝ) / HU) ≤ (p : ℝ) := by
        rw [← Real.exp_log hpR]; apply Real.exp_le_exp.2; rw [div_le_iff₀ hHU_pos, ← hv_eq]
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
        have hfl := Nat.floor_le (mul_nonneg hHU_pos.le (Real.log_nonneg hp1))
        linarith
      have hp_hi : (p : ℝ) ≤ Real.exp (((v + 1 : ℕ) : ℝ) / HU) := by
        rw [← Real.exp_log hpR]; apply Real.exp_le_exp.2; rw [le_div_iff₀ hHU_pos, ← hv_eq]
        have hlt := (Nat.lt_floor_add_one (HU * Real.log (p : ℝ))).le
        push_cast; linarith
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (max_le hp_range.1 hp_lo),
        (Nat.le_floor_iff (by positivity)).2 (le_min hp_range.2 hp_hi)⟩, hpr⟩
    have hsdiff_le : ∀ t : ℝ, ‖∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
        Real.exp (-(((v + 1 : ℕ) : ℝ) / HU)) := by
      intro t
      have hmem_eq : ∀ p ∈ Pv_closed \ Pv_strict, (p : ℝ) = Real.exp (((v + 1 : ℕ) : ℝ) / HU) := by
        intro p hp
        rcases Finset.mem_sdiff.1 hp with ⟨hpC, hpN⟩
        have hpr := (Finset.mem_filter.1 hpC).2
        have hIcc := Finset.mem_Icc.1 (Finset.mem_filter.1 hpC).1
        have hp_max := Nat.ceil_le.1 hIcc.1
        have hp_min := (Nat.le_floor_iff (by positivity)).1 hIcc.2
        have hpP : p ∈ PFin := Finset.mem_filter.2 ⟨Finset.mem_Icc.2
          ⟨Nat.ceil_le.2 (le_trans (le_max_left _ _) hp_max),
           (Nat.le_floor_iff (by linarith)).2 (le_trans hp_min (min_le_left _ _))⟩, hpr⟩
        have hne : ⌊HU * Real.log (p : ℝ)⌋₊ ≠ v := fun h => hpN (Finset.mem_filter.2 ⟨hpP, h⟩)
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        have hlo : (v : ℝ) ≤ HU * Real.log (p : ℝ) := by
          have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hp_max)
          rw [Real.log_exp] at this; have h := (div_le_iff₀ hHU_pos).1 this; linarith
        have hhi : HU * Real.log (p : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by
          have := Real.log_le_log hpR (le_trans hp_min (min_le_right _ _))
          rw [Real.log_exp] at this; have h := (le_div_iff₀ hHU_pos).1 this; linarith
        have hfl_ge : v ≤ ⌊HU * Real.log (p : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).2 hlo
        have hfl_ge1 : v + 1 ≤ ⌊HU * Real.log (p : ℝ)⌋₊ := by omega
        have hge1 : ((v + 1 : ℕ) : ℝ) ≤ HU * Real.log (p : ℝ) :=
          (Nat.cast_le.2 hfl_ge1).trans (Nat.floor_le (by positivity))
        have heq_log : Real.log (p : ℝ) = ((v + 1 : ℕ) : ℝ) / HU := by
          have : HU * Real.log (p : ℝ) = ((v + 1 : ℕ) : ℝ) := le_antisymm hhi hge1
          field_simp [hHU_pos.ne']; linarith
        rw [← Real.exp_log hpR, heq_log]
      have hcard_le1 : (Pv_closed \ Pv_strict).card ≤ 1 := Finset.card_le_one.2 fun a ha b hb =>
        by exact_mod_cast (hmem_eq a ha).trans (hmem_eq b hb).symm
      calc ‖∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖
          ≤ ∑ p ∈ Pv_closed \ Pv_strict, ‖f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ Pv_closed \ Pv_strict, Real.exp (-(((v + 1 : ℕ) : ℝ) / HU)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpr := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hp).1).2
              rw [cpow_conv p hpr.pos, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                norm_inv, Complex.norm_natCast, hmem_eq p hp, ← Real.exp_neg]
              nlinarith [hfb p, Real.exp_pos (-(((v + 1 : ℕ) : ℝ) / HU))]
        _ = ((Pv_closed \ Pv_strict).card : ℝ) * Real.exp (-(((v + 1 : ℕ) : ℝ) / HU)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * Real.exp (-(((v + 1 : ℕ) : ℝ) / HU)) := by gcongr; exact_mod_cast hcard_le1
        _ = Real.exp (-(((v + 1 : ℕ) : ℝ) / HU)) := one_mul _
    -- MVT for Rp on [Z, 2Z] where Z = X * exp(-v / HU)
    set Z : ℝ := X * Real.exp (-(v : ℝ) / HU)
    have hZ_pos : 0 < Z := by positivity
    have hR_mvt : ∫ t in U, ‖Rp t‖ ^ 2 ≤ 64 * (T / X + 1) * Real.exp ((v : ℝ) / HU) := by
      have hU_le : ∫ t in U, ‖Rp t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖Rp t‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact MeasureTheory.setIntegral_mono_set
          (((hcont_dp Mv _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hZ_pos) (Finset.mem_Icc.1 hm).1).norm.pow 2).continuousOn.integrableOn_Icc)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hU_sub)
      have hmvt := mvt_l2 Mv Z (2 * Z) T hZ_pos (by linarith) hT0
        (fun m hm => ⟨Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1, by
          rw [show 2 * Z = 2 * X * Real.exp (-(v : ℝ) / HU) by simp only [Z]; ring]
          exact (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hm).2⟩)
        (fun m => Scond.indicator f m / ((om m + 1 : ℕ) : ℂ))
      have hsum_R : ∑ m ∈ Mv, ‖Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)‖ ^ 2 / (m : ℝ) ^ 2 ≤ 2 / Z := by
        calc _ ≤ ∑ m ∈ Mv, (1 : ℝ) / (m : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun m _ => ?_
              have h1 : ‖Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)‖ ≤ 1 := by
                rw [norm_div, Complex.norm_natCast]
                have hn : ‖Scond.indicator f m‖ ≤ 1 := by
                  by_cases h : m ∈ Scond
                  · rw [Set.indicator_of_mem h]; exact hfb m
                  · rw [Set.indicator_of_notMem h, norm_zero]; exact zero_le_one
                exact (div_le_one (by positivity)).2 (hn.trans (by exact_mod_cast Nat.succ_pos (om m)))
              have hsq : ‖Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ))]
              exact div_le_div_of_nonneg_right hsq (sq_nonneg _)
          _ ≤ 2 / (⌈Z⌉₊ : ℝ) := by
                have hMv_eq : Mv = Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊ := by
                  simp only [Mv, Z]; congr 2; ring
                rw [hMv_eq]; exact sum_inv_sq_ge ⌈Z⌉₊ ⌊2 * Z⌋₊ (Nat.ceil_pos.2 hZ_pos)
          _ ≤ 2 / Z := div_le_div_of_nonneg_left (by norm_num) hZ_pos (Nat.le_ceil Z)
      calc ∫ t in U, ‖Rp t‖ ^ 2
          ≤ 16 * (T + 2 * Z) * (2 / Z) := (hU_le.trans hmvt).trans (mul_le_mul_of_nonneg_left hsum_R (by positivity))
        _ = 32 * (T / Z + 2) := by field_simp; ring
        _ = 32 * (T / X * Real.exp ((v : ℝ) / HU) + 2) := by
            simp only [Z]; rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 3; ring
        _ ≤ 64 * (T / X + 1) * Real.exp ((v : ℝ) / HU) := by
            have h1 : (1 : ℝ) ≤ Real.exp ((v : ℝ) / HU) := Real.one_le_exp (by positivity)
            have : 0 ≤ T / X := by positivity
            nlinarith
    have hQstr_int : IntegrableOn (fun t : ℝ => ‖(∑ p ∈ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) U volume :=
      (((((hcont_dp Pv_strict _ fun p hp => (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.pos).mul
        (hcont_dp Mv _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hZ_pos) (Finset.mem_Icc.1 hm).1)).norm.pow 2).continuousOn : ContinuousOn _ (Set.Icc (-T) T)).integrableOn_Icc).mono_set hU_sub
    have hQcl_int : IntegrableOn (fun t : ℝ => ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) U volume :=
      (((((hcont_dp Pv_closed _ fun p hp => (Finset.mem_filter.1 hp).2.pos).mul
        (hcont_dp Mv _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hZ_pos) (Finset.mem_Icc.1 hm).1)).norm.pow 2).continuousOn : ContinuousOn _ (Set.Icc (-T) T)).integrableOn_Icc).mono_set hU_sub
    have hR_int : IntegrableOn (fun t : ℝ => ‖Rp t‖ ^ 2) U volume :=
      ((((hcont_dp Mv _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 hZ_pos) (Finset.mem_Icc.1 hm).1).norm.pow 2).continuousOn : ContinuousOn _ (Set.Icc (-T) T)).integrableOn_Icc).mono_set hU_sub
    have hpt : ∀ t ∈ U, ‖(∑ p ∈ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2 ≤
        2 * ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2 +
        2 * Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * ‖Rp t‖ ^ 2 := by
      intro t _
      have hsplit : ∑ p ∈ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t)) =
          (∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) -
          (∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) :=
        eq_sub_of_add_eq' (Finset.sum_sdiff hsub (f := fun p => f p * (p : ℂ) ^ (-(1 + Complex.I * t))))
      rw [hsplit, sub_mul]
      have h1 := norm_sub_le ((∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t)
        ((∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t)
      have h2 : ‖(∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2 ≤
          Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * ‖Rp t‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsdiff_le t) 2
        rw [← Real.exp_nat_mul] at hsq
        exact mul_le_mul_of_nonneg_right (by convert hsq using 2; ring) (sq_nonneg _)
      nlinarith [sq_nonneg (‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ -
        ‖(∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖),
        norm_nonneg ((∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t -
        (∑ p ∈ Pv_closed \ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t)]
    have hexp_PU : Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * Real.exp ((v : ℝ) / HU) ≤ 1 / PU := by
      rw [← Real.exp_add, show 1 / PU = Real.exp (-Real.log PU) by rw [Real.exp_neg, Real.exp_log hPU_pos, one_div]]
      apply Real.exp_le_exp.2
      have hv_ge : HU * Real.log PU - 1 < (v : ℝ) := by
        have h1 := Nat.lt_floor_add_one (HU * Real.log PU)
        have h2 : (⌊HU * Real.log PU⌋₊ : ℝ) ≤ (v : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hv).1
        linarith
      have hdiv : Real.log PU ≤ ((v + 1 : ℕ) : ℝ) / HU := by
        rw [le_div_iff₀ hHU_pos]; push_cast; linarith
      have hge0 : (0 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / HU := by positivity
      have : -2 * (((v + 1 : ℕ) : ℝ) / HU) + (v : ℝ) / HU ≤ -(((v + 1 : ℕ) : ℝ) / HU) := by
        have : (v : ℝ) / HU ≤ ((v + 1 : ℕ) : ℝ) / HU := by gcongr; push_cast; linarith
        linarith
      linarith
    have hint1 : IntegrableOn (fun t : ℝ => 2 * ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) U volume :=
      hQcl_int.const_mul 2
    have hint2 : IntegrableOn (fun t : ℝ => 2 * Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * ‖Rp t‖ ^ 2) U volume :=
      hR_int.const_mul _
    have hint12 : IntegrableOn (fun t : ℝ =>
        2 * ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2 +
        2 * Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * ‖Rp t‖ ^ 2) U volume :=
      hint1.add hint2
    calc ∫ t in U, ‖(∑ p ∈ Pv_strict, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2
        ≤ ∫ t in U, (2 * ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2 +
            2 * Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * ‖Rp t‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hQstr_int hint12 hU_meas hpt
      _ = 2 * (∫ t in U, ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) +
          2 * Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * (∫ t in U, ‖Rp t‖ ^ 2) := by
          rw [MeasureTheory.integral_add hint1 hint2,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ 2 * (∫ t in U, ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) +
          2 * Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * (64 * (T / X + 1) * Real.exp ((v : ℝ) / HU)) := by
          gcongr
      _ = 2 * (∫ t in U, ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) +
          128 * (T / X + 1) * (Real.exp (-2 * (((v + 1 : ℕ) : ℝ) / HU)) * Real.exp ((v : ℝ) / HU)) := by ring
      _ ≤ 2 * (∫ t in U, ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) +
          128 * (T / X + 1) * (1 / PU) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp_PU (by positivity))
      _ = 2 * (∫ t in U, ‖(∑ p ∈ Pv_closed, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) * Rp t‖ ^ 2) +
          128 * (T / X + 1) / PU := by ring
  -- Bound all error terms against (T/X + 1) * (1 / (log X)^(1/50))
  have hPU_beats : (Real.log X) ^ 5 ≤ PU := by
    have h1 : (Real.log X) ^ (1 / 2 : ℝ) ≤ Real.log X ^ (9799 / 10000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num)
    have h2 : 5 * Real.log (Real.log X) ≤ Real.log X ^ (9799 / 10000 : ℝ) := by
      have : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X ^ (9799 / 10000 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num)
      linarith
    calc (Real.log X) ^ 5 = Real.exp (5 * Real.log (Real.log X)) := by
          rw [show (Real.log X) ^ 5 = Real.exp (Real.log ((Real.log X) ^ 5)) from (Real.exp_log (pow_pos hlogX_pos 5)).symm,
            Real.log_pow]; push_cast; ring_nf
      _ ≤ PU := Real.exp_le_exp.2 h2
  have h1PU_le : 4 * (HU * Real.log X) ^ 2 / PU ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
    have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
    have hHU_le : HU ≤ Real.log X := by
      simpa [HU] using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (201 / 10000 : ℝ) ≤ 1)
    have hrpow_le : Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X := by
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 50 : ℝ) ≤ 1)
    rw [div_le_div_iff₀ hPU_pos (Real.rpow_pos_of_pos hlogX_pos _), one_mul]
    have h4 : 4 * (HU * Real.log X) ^ 2 * Real.log X ^ (1 / 50 : ℝ) ≤ 4 * (Real.log X) ^ 5 := by
      calc 4 * (HU * Real.log X) ^ 2 * Real.log X ^ (1 / 50 : ℝ)
          ≤ 4 * (Real.log X * Real.log X) ^ 2 * Real.log X := by gcongr
        _ = 4 * (Real.log X) ^ 5 := by ring
    -- Actually PU ≥ (log X)^5 * 4 since 6 * log log X ≤ (log X)^(9799/10000) and log X ≥ 4!
    have h6 : 4 * (Real.log X) ^ 5 ≤ PU := by
      have hlog4 : Real.log 4 ≤ Real.log (Real.log X) := Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1000000 : ℝ)])
      have h2 : 6 * Real.log (Real.log X) ≤ Real.log X ^ (9799 / 10000 : ℝ) := by
        have : Real.log X ^ (1 / 10000 : ℝ) ≤ Real.log X ^ (9799 / 10000 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num)
        linarith
      calc 4 * (Real.log X) ^ 5 = Real.exp (Real.log 4 + 5 * Real.log (Real.log X)) := by
            rw [Real.exp_add, Real.exp_log (by norm_num),
              show 5 * Real.log (Real.log X) = Real.log ((Real.log X) ^ 5) by rw [Real.log_pow]; push_cast; ring,
              Real.exp_log (pow_pos hlogX_pos 5)]
        _ ≤ PU := Real.exp_le_exp.2 (by linarith)
    linarith
  have h1HU_le : 1 / HU ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1000000 : ℝ)]) (by norm_num))
  have h1PU_small : 1 / PU ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
    have : Real.log X ^ (1 / 50 : ℝ) ≤ PU := by
      have h1 : Real.log X ^ (1 / 50 : ℝ) ≤ (Real.log X) ^ 5 := by
        have hge1 : (1 : ℝ) ≤ Real.log X := by linarith [Real.add_one_le_exp (1000000 : ℝ)]
        simpa using Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num : (1 / 50 : ℝ) ≤ 5)
      linarith
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) this
  -- Assemble everything!
  have hsum_v : 3 * (IU.card : ℝ) * ∑ v ∈ IU,
      ∫ t in U, ‖(∑ p ∈ PFin.filter (fun p : ℕ => ⌊HU * Real.log (p : ℝ)⌋₊ = v),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2 ≤
      12 * (HU * Real.log X * ∑ v ∈ IU,
        ∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) +
      384 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have h1 := Finset.sum_le_sum hv_comp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : 3 * (IU.card : ℝ) * ((IU.card : ℝ) * (128 * (T / X + 1) / PU)) ≤
        384 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
      have hsq : (IU.card : ℝ) ^ 2 ≤ 4 * (HU * Real.log X) ^ 2 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hIU_card 2
        linarith [show (2 * HU * Real.log X) ^ 2 = 4 * (HU * Real.log X) ^ 2 by ring]
      calc 3 * (IU.card : ℝ) * ((IU.card : ℝ) * (128 * (T / X + 1) / PU))
          = 384 * (T / X + 1) * ((IU.card : ℝ) ^ 2 / PU) := by ring
        _ ≤ 384 * (T / X + 1) * (4 * (HU * Real.log X) ^ 2 / PU) := by gcongr
        _ ≤ 384 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr
    have hsum_nn : 0 ≤ ∑ v ∈ IU, ∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have h3 : 3 * (IU.card : ℝ) * (2 * ∑ v ∈ IU, ∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) ≤
        12 * (HU * Real.log X * ∑ v ∈ IU, ∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) := by
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * (IU.card : ℝ))
    linarith
  have hmain_nn : 0 ≤ HU * Real.log X * ∑ v ∈ IU, ∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => MeasureTheory.integral_nonneg fun _ => sq_nonneg _)
  have herr_nn : 0 ≤ (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by positivity
  have hTX0 : 0 ≤ T / X + 1 := by positivity
  have h1PH_mul : (T / X + 1) * (1 / PU + 1 / HU) ≤ 2 * ((T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := by
    have hsum : 1 / PU + 1 / HU ≤ 2 * (1 / Real.log X ^ (1 / 50 : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left hsum hTX0
    linarith
  dsimp only at hram
  have hram' : ∫ t in U, ‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      12 * (HU * Real.log X * ∑ v ∈ IU,
        ∫ t in U, ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
        (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) +
      6384 * ((T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := by
    have h1 : 3000 * (T / X + 1) * (1 / PU + 1 / HU) ≤ 6000 * ((T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := by
      linarith
    have h2 : 384 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) = 384 * ((T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := by ring
    have hom_eq : ∀ m : ℕ, ((Finset.filter Nat.Prime (Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊)).filter (fun p => p ∣ m)).card = om m := by
      intro m; congr 1; ext p; simp only [Finset.mem_filter, and_assoc]
    have hram_clean : ∫ t in U, ‖∑ n ∈ Fset, S_hasP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
        (3 * (IU.card : ℝ) * ∑ v ∈ IU,
          ∫ t in U, ‖(∑ p ∈ PFin.filter (fun p : ℕ => ⌊HU * Real.log (p : ℝ)⌋₊ = v), f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
            (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
              (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) +
        3000 * (T / X + 1) * (1 / PU + 1 / HU) := by
      simp only [← hom_eq]
      exact hram
    linarith [hram_clean, hsum_v, h1, h2]
  have hnoP_bd' : ∫ t in U, ‖∑ n ∈ Fset, S_noP.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      10 ^ 39 * ((T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := by
    linarith [hnoP_bd, show 10 ^ 39 * (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) = 10 ^ 39 * ((T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) by ring]
  linarith [hF_int_split, hram', hnoP_bd', hmain_nn, herr_nn]

end RamareU

theorem OMA.solution : OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  RamareU.main_proof
