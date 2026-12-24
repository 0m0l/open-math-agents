import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical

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
lemma alt_sum_choose (r m : ℕ) (hr : 1 ≤ r) :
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


end SieveDev


namespace ArithH4

open Finset Real
open scoped ArithmeticFunction.omega Classical

/-! ## Helper 1: Injectivity and Möbius on products of distinct primes -/

lemma prod_primes_inj {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {s₁ s₂ : Finset ℕ} (hs₁ : s₁ ⊆ P) (hs₂ : s₂ ⊆ P)
    (heq : ∏ p ∈ s₁, p = ∏ p ∈ s₂, p) : s₁ = s₂ := by
  ext q
  constructor
  · intro hq
    have hqP : q.Prime := hP q (hs₁ hq)
    have hdvd : q ∣ ∏ p ∈ s₂, p := heq ▸ Finset.dvd_prod_of_mem _ hq
    obtain ⟨p, hp, hqp⟩ := (hqP.prime.dvd_finset_prod_iff _).1 hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hqP (hP p (hs₂ hp))).1 hqp]
  · intro hq
    have hqP : q.Prime := hP q (hs₂ hq)
    have hdvd : q ∣ ∏ p ∈ s₁, p := heq.symm ▸ Finset.dvd_prod_of_mem _ hq
    obtain ⟨p, hp, hqp⟩ := (hqP.prime.dvd_finset_prod_iff _).1 hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hqP (hP p (hs₁ hp))).1 hqp]

lemma moebius_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {s : Finset ℕ} (hs : s ⊆ P) :
    ArithmeticFunction.moebius (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have haP : a.Prime := hP a (hs (Finset.mem_insert_self a t))
    have ht : t ⊆ P := fun x hx => hs (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes haP (hP p (ht hp))).2 (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime haP, ih ht, Finset.card_insert_of_notMem ha, pow_succ']

/-! ## Helper 2: Euler product upper bound for `P`-smooth numbers -/

lemma sum_smooth_rpow_le {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hS_pos : ∀ a ∈ S, 0 < a)
    (hS_sm : ∀ a ∈ S, ∀ q : ℕ, q.Prime → q ∣ a → q ∈ P)
    (σ : ℝ) (hσ : ∀ p ∈ P, (p : ℝ) ^ (σ - 1) < 1) :
    ∑ a ∈ S, (a : ℝ) ^ (σ - 1) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
  -- Map each a ∈ S to its exponent vector e : P → Fin (N + 1) where N = S.sup id
  set N : ℕ := S.sup id
  let φ : ℕ → (P → Fin (N + 1)) := fun a p =>
    ⟨min (a.factorization p.1) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hfac_le : ∀ a ∈ S, ∀ p ∈ P, a.factorization p ≤ N := by
    intro a ha p hp
    have h1 : a.factorization p ≤ a := by
      have hne : a ≠ 0 := (hS_pos a ha).ne'
      have h2 : p ^ a.factorization p ≤ a := Nat.le_of_dvd (hS_pos a ha) (Nat.ordProj_dvd a p)
      have h3 : a.factorization p < p ^ a.factorization p := Nat.lt_pow_self (hP p hp).one_lt
      omega
    exact le_trans h1 (Finset.le_sup (f := id) ha)
  have ha_eq : ∀ a ∈ S, a = ∏ p : P, p.1 ^ (φ a p).1 := by
    intro a ha
    have h1 : ∀ p : P, (φ a p).1 = a.factorization p.1 := fun p => min_eq_left (hfac_le a ha p.1 p.2)
    simp_rw [h1]
    rw [Finset.prod_coe_sort P (fun p => p ^ a.factorization p)]
    calc a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := (Nat.factorization_prod_pow_eq_self (hS_pos a ha).ne').symm
      _ = ∏ p ∈ P, p ^ a.factorization p := by
          refine Finset.prod_subset (fun p hp => hS_sm a ha p (Nat.prime_of_mem_primeFactors hp)
            (Nat.dvd_of_mem_primeFactors hp)) fun p _ hpnot => ?_
          have h0 : a.factorization p = 0 := by
            by_contra hne
            have hmem : p ∈ a.factorization.support := Finsupp.mem_support_iff.2 hne
            rw [Nat.support_factorization] at hmem
            exact hpnot hmem
          rw [h0, pow_zero]
  have hinj : Set.InjOn φ S := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [ha_eq a₁ ha₁, ha_eq a₂ ha₂, heq]
  have hterm : ∀ a ∈ S, (a : ℝ) ^ (σ - 1) = ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (φ a p).1 := by
    intro a ha
    conv_lhs => rw [ha_eq a ha]
    push_cast
    rw [← Real.finset_prod_rpow Finset.univ (fun p : P => ((p.1 : ℝ) ^ (φ a p).1)) (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_comm]
  calc ∑ a ∈ S, (a : ℝ) ^ (σ - 1)
      = ∑ a ∈ S, ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (φ a p).1 := Finset.sum_congr rfl hterm
    _ = ∑ e ∈ S.image φ, ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (e p).1 :=
        (Finset.sum_image (f := fun e : P → Fin (N + 1) => ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (e p).1)
          (g := φ) (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ e : (P → Fin (N + 1)), ∏ p : P, ((p.1 : ℝ) ^ (σ - 1)) ^ (e p).1 :=
        Finset.sum_le_univ_sum_of_nonneg fun e => Finset.prod_nonneg fun p _ => by positivity
    _ = ∏ p : P, ∑ k : Fin (N + 1), ((p.1 : ℝ) ^ (σ - 1)) ^ k.1 :=
        (Fintype.prod_sum (fun (p : P) (k : Fin (N + 1)) => ((p.1 : ℝ) ^ (σ - 1)) ^ k.1)).symm
    _ = ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), ((p : ℝ) ^ (σ - 1)) ^ k := by
        rw [Finset.prod_coe_sort P (fun p => ∑ k : Fin (N + 1), ((p : ℝ) ^ (σ - 1)) ^ k.1)]
        refine Finset.prod_congr rfl fun p _ => Fin.sum_univ_eq_sum_range (fun k => ((p : ℝ) ^ (σ - 1)) ^ k) (N + 1)
    _ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (σ - 1))⁻¹ := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
        set r : ℝ := (p : ℝ) ^ (σ - 1)
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r < 1 := hσ p hp
        rw [geom_sum_eq hr1.ne]
        have h1 : (r ^ (N + 1) - 1) / (r - 1) = (1 - r ^ (N + 1)) / (1 - r) := by
          have : r - 1 ≠ 0 := by linarith
          have : 1 - r ≠ 0 := by linarith
          field_simp; ring
        rw [h1, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 (N + 1)]) (by linarith)

/-! ## Helper 3: Combinatorial `C(r, L)^2 ≤ 9^L * ∑_{j ∈ Icc L (2*L)} C(r, j)` -/

lemma choose_sq_le_nine_pow_mul_sum (r L : ℕ) :
    (Nat.choose r L : ℝ) ^ 2 ≤ (9 : ℝ) ^ L * ∑ j ∈ Finset.Icc L (2 * L), (Nat.choose r j : ℝ) := by
  -- Combinatorial proof on `S = Finset.range r`: map `(s₁, s₂) ∈ powersetCard L × powersetCard L` to `s₁ ∪ s₂`.
  set S := Finset.range r
  set P := S.powersetCard L
  have hP_card : P.card = Nat.choose r L := by simp [P, S]
  have hfib_le : ∀ u : Finset ℕ, ((P ×ˢ P).filter (fun x => x.1 ∪ x.2 = u)).card ≤ 3 ^ u.card := by
    intro u
    let g : Finset ℕ × Finset ℕ → (u → Fin 3) := fun x a =>
      if a.1 ∈ x.1 then (if a.1 ∈ x.2 then 0 else 1) else 2
    have hinj : Set.InjOn g ((P ×ˢ P).filter (fun x => x.1 ∪ x.2 = u)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hu1 : x₁.1 ∪ x₁.2 = u := (Finset.mem_filter.1 hx₁).2
      have hu2 : x₂.1 ∪ x₂.2 = u := (Finset.mem_filter.1 hx₂).2
      ext a
      · constructor
        · intro ha
          have hau : a ∈ u := hu1 ▸ Finset.mem_union_left _ ha
          have h := congrFun heq ⟨a, hau⟩
          simp only [g, if_pos ha] at h
          by_contra hnot; simp only [if_neg hnot] at h
          split_ifs at h <;> cases h
        · intro ha
          have hau : a ∈ u := hu2 ▸ Finset.mem_union_left _ ha
          have h := congrFun heq ⟨a, hau⟩
          simp only [g, if_pos ha] at h
          by_contra hnot; simp only [if_neg hnot] at h
          split_ifs at h <;> cases h
      · constructor
        · intro ha
          have hau : a ∈ u := hu1 ▸ Finset.mem_union_right _ ha
          have h := congrFun heq ⟨a, hau⟩
          simp only [g, if_pos ha] at h
          by_contra hnot; simp only [if_neg hnot] at h
          by_cases h1 : a ∈ x₁.1 <;> by_cases h2 : a ∈ x₂.1 <;> simp [h1, h2] at h
          · exact absurd (hu2 ▸ hau) (by simp [h2, hnot])
        · intro ha
          have hau : a ∈ u := hu2 ▸ Finset.mem_union_right _ ha
          have h := congrFun heq ⟨a, hau⟩
          simp only [g, if_pos ha] at h
          by_contra hnot; simp only [if_neg hnot] at h
          by_cases h1 : a ∈ x₁.1 <;> by_cases h2 : a ∈ x₂.1 <;> simp [h1, h2] at h
          · exact absurd (hu1 ▸ hau) (by simp [h1, hnot])
    calc ((P ×ˢ P).filter (fun x => x.1 ∪ x.2 = u)).card
        = (((P ×ˢ P).filter (fun x => x.1 ∪ x.2 = u)).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (u → Fin 3)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 3 ^ u.card := by simp
  set U := (Finset.Icc L (2 * L)).biUnion (fun j => S.powersetCard j)
  have hmaps : ∀ x ∈ P ×ˢ P, x.1 ∪ x.2 ∈ U := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    obtain ⟨hs1, hc1⟩ := Finset.mem_powersetCard.1 h1
    obtain ⟨hs2, hc2⟩ := Finset.mem_powersetCard.1 h2
    refine Finset.mem_biUnion.2 ⟨(x.1 ∪ x.2).card, Finset.mem_Icc.2 ⟨?_, ?_⟩,
      Finset.mem_powersetCard.2 ⟨Finset.union_subset hs1 hs2, rfl⟩⟩
    · rw [← hc1]; exact Finset.card_le_card Finset.subset_union_left
    · have := Finset.card_union_le x.1 x.2; omega
  have hcard_nat : P.card ^ 2 ≤ 9 ^ L * ∑ j ∈ Finset.Icc L (2 * L), Nat.choose r j := by
    calc P.card ^ 2 = (P ×ˢ P).card := by rw [Finset.card_product, sq]
      _ = ∑ u ∈ U, ((P ×ˢ P).filter (fun x => x.1 ∪ x.2 = u)).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ u ∈ U, 9 ^ L := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨j, hj, hu_mem⟩ := Finset.mem_biUnion.1 hu
          have huc : u.card ≤ 2 * L := (Finset.mem_powersetCard.1 hu_mem).2 ▸ (Finset.mem_Icc.1 hj).2
          calc ((P ×ˢ P).filter (fun x => x.1 ∪ x.2 = u)).card
              ≤ 3 ^ u.card := hfib_le u
            _ ≤ 3 ^ (2 * L) := Nat.pow_le_pow_right (by norm_num) huc
            _ = 9 ^ L := by rw [pow_mul]; norm_num
      _ = U.card * 9 ^ L := by simp
      _ ≤ (∑ j ∈ Finset.Icc L (2 * L), (S.powersetCard j).card) * 9 ^ L :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = 9 ^ L * ∑ j ∈ Finset.Icc L (2 * L), Nat.choose r j := by
          rw [mul_comm]; congr 1; refine Finset.sum_congr rfl fun j _ => by simp [S]
  rw [hP_card] at hcard_nat
  exact_mod_cast hcard_nat

/-! ## Helper 4: Harmonic sum bound `∑_{a=1}^N 1/a ≤ log N + 1` -/

lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk0' : (0 : ℝ) < k := by exact_mod_cast hk1
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk0' (by positivity : (0 : ℝ) < (k + 1 : ℕ)))
        rw [Real.log_div hk0'.ne' (by positivity)] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hk1]

/-! ## Helper 5: Elementary `(1 - u)⁻¹ ≤ exp (3 * u)` for `0 ≤ u ≤ 2/3` -/

lemma inv_one_sub_le_exp_three (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 2 / 3) :
    (1 - u)⁻¹ ≤ Real.exp (3 * u) := by
  have h1 : 1 ≤ (1 - u) * (1 + 3 * u) := by nlinarith
  have h2 : 1 + 3 * u ≤ Real.exp (3 * u) := by linarith [Real.add_one_le_exp (3 * u)]
  have hpos : 0 < 1 - u := by linarith
  rw [inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

/-! ## Main Theorem: `H4` -/

set_option maxHeartbeats 1600000 in
theorem main_proof :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  -- Choose X₁ = exp(exp(1000)) so log X ≥ exp(1000), log(log X) ≥ 1000, etc.
  refine ⟨Real.exp 1700, Real.exp (Real.exp 1000), Real.exp_pos _, fun X hX => ?_⟩
  intro z A L PrimesZ smoothPart Asmooth Dset EL
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hlX_ge : Real.exp 1000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hX
  have hllX_ge : (1000 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1000]; exact Real.log_le_log (Real.exp_pos 1000) hlX_ge
  have hllX0 : 0 < Real.log (Real.log X) := by linarith
  have hlX_ge1000 : (1000 : ℝ) ≤ Real.log X := le_trans (by linarith [Real.add_one_le_exp (1000 : ℝ)]) hlX_ge
  have hlX0 : 0 < Real.log X := by linarith
  have hP_prime : ∀ p ∈ PrimesZ, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hz_ge3 : (3 : ℝ) ≤ z := by
    have : (2 : ℝ) ≤ Real.sqrt (Real.log X) := by
      rw [Real.le_sqrt (by norm_num) hlX0.le]; linarith
    calc (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      _ ≤ z := Real.exp_le_exp.2 this
  have hfz_ge3 : 3 ≤ ⌊z⌋₊ := (Nat.le_floor_iff (Real.exp_pos _).le).2 hz_ge3
  -- Mertens bound on PrimesZ: ∑_{p ∈ PrimesZ} 1/p ≤ (1/2) * log(log X) + 400 ≤ (9/10) * log(log X)
  have hMertens : ∑ p ∈ PrimesZ, (1 : ℝ) / (p : ℝ) ≤ (1 / 2 : ℝ) * Real.log (Real.log X) + 400 := by
    have h1 := SieveDev.sum_inv_primes_le ⌊z⌋₊ hfz_ge3
    have hlog_le : Real.log (Real.log (⌊z⌋₊ : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (Real.log X) := by
      have hfpos : (0 : ℝ) < ⌊z⌋₊ := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
      have hflz : Real.log (⌊z⌋₊ : ℝ) ≤ Real.sqrt (Real.log X) := by
        calc Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z := Real.log_le_log hfpos (Nat.floor_le (Real.exp_pos _).le)
          _ = Real.sqrt (Real.log X) := Real.log_exp _
      have hlog3 : 0 < Real.log (⌊z⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊z⌋₊))
      calc Real.log (Real.log (⌊z⌋₊ : ℝ)) ≤ Real.log (Real.sqrt (Real.log X)) := Real.log_le_log hlog3 hflz
        _ = (1 / 2 : ℝ) * Real.log (Real.log X) := by rw [Real.log_sqrt hlX0.le]; ring
    linarith
  have hMertens2 : ∑ p ∈ PrimesZ, (1 : ℝ) / (p : ℝ) ≤ (9 / 10 : ℝ) * Real.log (Real.log X) := by linarith
  -- L bounds: 59 * log(log X) ≤ L ≤ 60 * log(log X), L ≥ 59000, L is even
  have hL_hi : (L : ℝ) ≤ 60 * Real.log (Real.log X) := by
    simp only [L, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.floor_le hllX0.le]
  have hL_lo : 59 * Real.log (Real.log X) ≤ (L : ℝ) := by
    simp only [L, Nat.cast_mul, Nat.cast_ofNat]
    have := Nat.lt_floor_add_one (Real.log (Real.log X))
    linarith
  have hL_ge : 59000 ≤ L := by
    have : (59000 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hL_even : Even L := ⟨30 * ⌊Real.log (Real.log X)⌋₊, by simp only [L]; ring⟩
  -- Key growth lemma: log X ^ (1/4) ≥ 10000
  have hlX14_ge : (10000 : ℝ) ≤ Real.log X ^ (1 / 4 : ℝ) := by
    have h1 : (10000 : ℝ) ^ 4 ≤ Real.exp 1000 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 1000 ≤ (Real.exp 1) ^ 1000 := pow_le_pow_left₀ (by norm_num) he2 1000
      rw [← Real.exp_nat_mul] at h2; norm_num at h2
      have h3 : (10000 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 60 := by norm_num
      have h4 : (2 : ℝ) ^ 60 ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact le_trans h3 (le_trans h4 h2)
    calc (10000 : ℝ) = ((10000 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ Real.log X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (le_trans h1 hlX_ge) (by norm_num)
  -- Growth bound: 100 * log(log X) ≤ (log X)^(1/4)
  have hllX_le_lX14 : 100 * Real.log (Real.log X) ≤ Real.log X ^ (1 / 4 : ℝ) := by
    have h1 : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ Real.exp ((1 / 8 : ℝ) * Real.log (Real.log X)) := by
      linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Real.log (Real.log X))]
    rw [mul_comm (1 / 8 : ℝ), ← Real.rpow_def_of_pos hlX0] at h1
    have h2 : (800 : ℝ) ≤ Real.log X ^ (1 / 8 : ℝ) := by
      have h3 : (800 : ℝ) ^ 8 ≤ Real.log X := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ 1000 ≤ (Real.exp 1) ^ 1000 := pow_le_pow_left₀ (by norm_num) he2 1000
        rw [← Real.exp_nat_mul] at hpow; norm_num at hpow
        have h800 : (800 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 80 := by norm_num
        have h80 : (2 : ℝ) ^ 80 ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        exact le_trans h800 (le_trans h80 (le_trans hpow hlX_ge))
      calc (800 : ℝ) = ((800 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Real.log X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) h3 (by norm_num)
    have hmul : Real.log X ^ (1 / 8 : ℝ) * Real.log X ^ (1 / 8 : ℝ) = Real.log X ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hlX0]; norm_num
    nlinarith [Real.rpow_nonneg hlX0.le (1 / 8 : ℝ)]
  -- Growth bound: 2 * (log X)^(3/4) ≤ (1/100) * log X
  have hlX34_le : 2 * Real.log X ^ (3 / 4 : ℝ) ≤ (1 / 100 : ℝ) * Real.log X := by
    have hmul : Real.log X ^ (3 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ) = Real.log X := by
      rw [← Real.rpow_add hlX0]; norm_num
    nlinarith [Real.rpow_nonneg hlX0.le (3 / 4 : ℝ)]
  -- =========================================================================
  -- Part (1): Rankin bound for smoothPart > A
  -- =========================================================================
  have hPart1 : (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => A < (smoothPart n : ℝ))).card : ℝ) / X ≤
      Real.exp 1700 / Real.log X ^ (1 / 50 : ℝ) := by
    set Sbad := (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => A < (smoothPart n : ℝ))
    set Sa := Sbad.image smoothPart
    have hSa_pos : ∀ a ∈ Sa, 0 < a := by
      intro a ha; obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.prod_pos fun p hp => pow_pos (hP_prime p hp).pos _
    have hSa_sm : ∀ a ∈ Sa, ∀ q : ℕ, q.Prime → q ∣ a → q ∈ PrimesZ := by
      intro a ha q hq hqa
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finset_prod_iff _).1 hqa
      rwa [(Nat.prime_dvd_prime_iff_eq hq (hP_prime p hp)).1 (hq.dvd_of_dvd_pow hqp)]
    have hSa_gtA : ∀ a ∈ Sa, A < (a : ℝ) := by
      intro a ha; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 ha; exact (Finset.mem_filter.1 hn).2
    have hsp_dvd : ∀ n : ℕ, smoothPart n ∣ n := by
      intro n
      have : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
        intro S
        induction S using Finset.cons_induction with
        | empty => intro _; simp
        | cons q s hqs ih =>
          intro hS
          rw [Finset.prod_cons]
          have hcop : (q ^ n.factorization q).Coprime (∏ p ∈ s, p ^ n.factorization p) :=
            Nat.Coprime.prod_right fun p hp =>
              ((Nat.coprime_primes (hS q (Finset.mem_cons_self q s))
                (hS p (Finset.mem_cons_of_mem hp))).2 (fun h => hqs (h ▸ hp))).pow _ _
          exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n q)
            (ih fun p hp => hS p (Finset.mem_cons_of_mem hp))
      exact this PrimesZ hP_prime
    set σ : ℝ := 1 / (4 * Real.sqrt (Real.log X))
    have hσ0 : 0 < σ := by positivity
    -- Fiber size for each a ∈ Sa: ≤ 2 * X / a
    have hfib : ∀ a ∈ Sa, ((Sbad.filter (fun n => smoothPart n = a)).card : ℝ) ≤ 2 * X / (a : ℝ) := by
      intro a ha
      have ha_pos : 0 < a := hSa_pos a ha
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha_pos
      have hsub : (Sbad.filter (fun n => smoothPart n = a)).image (fun n => n / a) ⊆ Finset.Icc 1 ⌊2 * X / (a : ℝ)⌋₊ := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        obtain ⟨hnS, hsp⟩ := Finset.mem_filter.1 hn
        have hnI := (Finset.mem_filter.1 hnS).1
        have hn_pos : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hnI).1
        have hdvd : a ∣ n := hsp ▸ hsp_dvd n
        refine Finset.mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) ha_pos, ?_⟩
        rw [Nat.le_floor_iff (by positivity), le_div_iff₀ ha0, ← Nat.cast_mul, Nat.div_mul_cancel hdvd]
        exact (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hnI).2
      have hinj : Set.InjOn (fun n => n / a) (Sbad.filter (fun n => smoothPart n = a)) := by
        intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have hd1 : a ∣ n₁ := (Finset.mem_filter.1 hn₁).2 ▸ hsp_dvd n₁
        have hd2 : a ∣ n₂ := (Finset.mem_filter.1 hn₂).2 ▸ hsp_dvd n₂
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      have hcard_le : (Sbad.filter (fun n => smoothPart n = a)).card ≤ ⌊2 * X / (a : ℝ)⌋₊ := by
        calc (Sbad.filter (fun n => smoothPart n = a)).card
            = ((Sbad.filter (fun n => smoothPart n = a)).image (fun n => n / a)).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.Icc 1 ⌊2 * X / (a : ℝ)⌋₊).card := Finset.card_le_card hsub
          _ = ⌊2 * X / (a : ℝ)⌋₊ := by simp
      exact le_trans (by exact_mod_cast hcard_le) (Nat.floor_le (by positivity))
    -- Rankin inequality: Sbad.card / X ≤ 2 * A^(-σ) * ∑_{a ∈ Sa} a^(σ - 1)
    have hrank : (Sbad.card : ℝ) / X ≤ 2 * A ^ (-σ) * ∑ a ∈ Sa, (a : ℝ) ^ (σ - 1) := by
      have h1 : (Sbad.card : ℝ) = ∑ a ∈ Sa, ((Sbad.filter (fun n => smoothPart n = a)).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun n hn => Finset.mem_image_of_mem smoothPart hn)
      have h2 : (Sbad.card : ℝ) ≤ ∑ a ∈ Sa, 2 * X * A ^ (-σ) * (a : ℝ) ^ (σ - 1) := by
        rw [h1]
        refine Finset.sum_le_sum fun a ha => ?_
        have ha0 : (0 : ℝ) < a := by exact_mod_cast hSa_pos a ha
        have hA_lt : A < (a : ℝ) := hSa_gtA a ha
        have hpow_ge : 1 ≤ A ^ (-σ) * (a : ℝ) ^ σ := by
          rw [Real.rpow_neg (Real.exp_pos _).le, ← div_eq_inv_mul, one_le_div (Real.rpow_pos_of_pos (Real.exp_pos _) _)]
          exact Real.rpow_le_rpow (Real.exp_pos _).le hA_lt.le hσ0.le
        have hsplit : (a : ℝ) ^ (σ - 1) = (a : ℝ) ^ σ / (a : ℝ) := by
          rw [Real.rpow_sub ha0, Real.rpow_one]
        calc ((Sbad.filter (fun n => smoothPart n = a)).card : ℝ)
            ≤ 2 * X / (a : ℝ) := hfib a ha
          _ = (2 * X / (a : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (2 * X / (a : ℝ)) * (A ^ (-σ) * (a : ℝ) ^ σ) := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
          _ = 2 * X * A ^ (-σ) * (a : ℝ) ^ (σ - 1) := by rw [hsplit]; ring
      rw [← Finset.mul_sum] at h2
      rw [div_le_iff₀ hX0]; linarith
    -- Bound p^(σ - 1) ≤ (4/3)/p ≤ 2/3 for p ∈ PrimesZ
    have hp_sig : ∀ p ∈ PrimesZ, (p : ℝ) ^ (σ - 1) ≤ (4 / 3 : ℝ) / (p : ℝ) := by
      intro p hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP_prime p hp).pos
      have hp_le_z : (p : ℝ) ≤ z := le_trans (by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 hp).1).2)
        (Nat.floor_le (Real.exp_pos _).le)
      have hp_pow : (p : ℝ) ^ σ ≤ 4 / 3 := by
        have h1 : (p : ℝ) ^ σ ≤ z ^ σ := Real.rpow_le_rpow hp0.le hp_le_z hσ0.le
        have h2 : z ^ σ = Real.exp (1 / 4) := by
          simp only [z, σ, ← Real.exp_mul]
          congr 1; field_simp
        have h3 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
          have := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 3) (by norm_num)
          rw [abs_le] at this
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        linarith
      rw [Real.rpow_sub hp0, Real.rpow_one]
      exact div_le_div_of_nonneg_right hp_pow hp0.le
    have hprod_le : ∏ p ∈ PrimesZ, (1 - (p : ℝ) ^ (σ - 1))⁻¹ ≤ Real.exp 1600 * Real.log X ^ 4 := by
      calc ∏ p ∈ PrimesZ, (1 - (p : ℝ) ^ (σ - 1))⁻¹
          ≤ ∏ p ∈ PrimesZ, Real.exp (3 * (p : ℝ) ^ (σ - 1)) := by
            refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
            · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
              have hle : (p : ℝ) ^ (σ - 1) ≤ 2 / 3 := (hp_sig p hp).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
              exact inv_nonneg.2 (by linarith)
            · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
              have hle : (p : ℝ) ^ (σ - 1) ≤ 2 / 3 := (hp_sig p hp).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
              exact inv_one_sub_le_exp_three _ (by positivity) hle
        _ = Real.exp (∑ p ∈ PrimesZ, 3 * (p : ℝ) ^ (σ - 1)) := (Real.exp_sum PrimesZ _).symm
        _ ≤ Real.exp (4 * ∑ p ∈ PrimesZ, (1 : ℝ) / (p : ℝ)) := by
            apply Real.exp_le_exp.2
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun p hp => ?_
            have h1 := hp_sig p hp
            have h2 : 3 * ((4 / 3 : ℝ) / (p : ℝ)) = 4 * (1 / (p : ℝ)) := by ring
            linarith
        _ ≤ Real.exp (4 * (Real.log (Real.log X) + 400)) := Real.exp_le_exp.2 (by linarith)
        _ = Real.exp 1600 * Real.exp (4 * Real.log (Real.log X)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = Real.exp 1600 * Real.log X ^ 4 := by
            congr 1; rw [mul_comm (4 : ℝ), ← Real.rpow_def_of_pos hlX0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hAsig : A ^ (-σ) = Real.exp (-(1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) := by
      simp only [A, σ, ← Real.exp_mul]
      congr 1
      have hsq : Real.log X ^ (3 / 4 : ℝ) = Real.log X ^ (1 / 4 : ℝ) * Real.sqrt (Real.log X) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlX0]; norm_num
      rw [hsq]; field_simp
    have hexp_kill : 2 * A ^ (-σ) * Real.log X ^ 4 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      rw [hAsig, le_div_iff₀ (by positivity)]
      have hlog5 : Real.log X ^ 4 * Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X ^ 5 := by
        have : Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
        nlinarith [pow_nonneg hlX0.le 4]
      have hlog5_exp : 2 * Real.log X ^ 5 ≤ Real.exp ((1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) := by
        have h1 : Real.log X ^ 5 = Real.exp (5 * Real.log (Real.log X)) := by
          rw [mul_comm (5 : ℝ), ← Real.rpow_def_of_pos hlX0, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc 2 * Real.log X ^ 5 = 2 * Real.exp (5 * Real.log (Real.log X)) := by rw [h1]
          _ ≤ Real.exp 1 * Real.exp (5 * Real.log (Real.log X)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = Real.exp (1 + 5 * Real.log (Real.log X)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp ((1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) := Real.exp_le_exp.2 (by linarith [hllX_le_lX14, hlX14_ge])
      calc 2 * Real.exp (-(1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) * Real.log X ^ 4 * Real.log X ^ (1 / 50 : ℝ)
          = Real.exp (-(1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) * (2 * (Real.log X ^ 4 * Real.log X ^ (1 / 50 : ℝ))) := by ring
        _ ≤ Real.exp (-(1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) * (2 * Real.log X ^ 5) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ ≤ Real.exp (-(1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) * Real.exp ((1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog5_exp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hsum_le := sum_smooth_rpow_le hP_prime hSa_pos hSa_sm σ fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
      have hle : (p : ℝ) ^ (σ - 1) ≤ 2 / 3 := (hp_sig p hp).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      linarith
    calc (Sbad.card : ℝ) / X
        ≤ 2 * A ^ (-σ) * ∑ a ∈ Sa, (a : ℝ) ^ (σ - 1) := hrank
      _ ≤ 2 * A ^ (-σ) * (Real.exp 1600 * Real.log X ^ 4) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hprod_le) (by positivity)
      _ = Real.exp 1600 * (2 * A ^ (-σ) * Real.log X ^ 4) := by ring
      _ ≤ Real.exp 1600 * (1 / Real.log X ^ (1 / 50 : ℝ)) := mul_le_mul_of_nonneg_left hexp_kill (Real.exp_pos _).le
      _ ≤ Real.exp 1700 / Real.log X ^ (1 / 50 : ℝ) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (by positivity)
  -- =========================================================================
  -- Part (2): Bonferroni L² sieve bound for EL
  -- =========================================================================
  have hD_card_le : (Dset.card : ℝ) ≤ (L + 1 : ℝ) * z ^ L := by
    have hP_card : (PrimesZ.card : ℝ) ≤ z := by
      have h1 : PrimesZ.card ≤ ⌊z⌋₊ := (Finset.card_filter_le _ _).trans (by simp)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.exp_pos _).le)
    have h1 : Dset.card ≤ ∑ k ∈ Finset.Icc 0 L, (PrimesZ.powersetCard k).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => Finset.card_image_le)
    have h2 : ∀ k ∈ Finset.Icc 0 L, ((PrimesZ.powersetCard k).card : ℝ) ≤ z ^ L := by
      intro k hk
      rw [Finset.card_powersetCard]
      have hkL : k ≤ L := (Finset.mem_Icc.1 hk).2
      have hch : (Nat.choose PrimesZ.card k : ℝ) ≤ (PrimesZ.card : ℝ) ^ k := by
        exact_mod_cast Nat.choose_le_pow PrimesZ.card k
      calc (Nat.choose PrimesZ.card k : ℝ) ≤ (PrimesZ.card : ℝ) ^ k := hch
        _ ≤ z ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card k
        _ ≤ z ^ L := pow_le_pow_right₀ (by linarith) hkL
    calc (Dset.card : ℝ) ≤ ∑ k ∈ Finset.Icc 0 L, ((PrimesZ.powersetCard k).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ _k ∈ Finset.Icc 0 L, z ^ L := Finset.sum_le_sum h2
      _ = (L + 1 : ℝ) * z ^ L := by simp [Nat.card_Icc]
  have hzL_le_A : z ^ L ≤ A := by
    have h1 : z ^ L = Real.exp ((L : ℝ) * Real.sqrt (Real.log X)) := by
      simp only [z, ← Real.exp_nat_mul]
    rw [h1]
    apply Real.exp_le_exp.2
    have hmul : Real.log X ^ (1 / 4 : ℝ) * Real.sqrt (Real.log X) = Real.log X ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlX0]; norm_num
    nlinarith [Real.sqrt_nonneg (Real.log X), hL_hi, hllX_le_lX14]
  have hz2L_le_X01 : z ^ (2 * L) ≤ X ^ (1 / 100 : ℝ) := by
    calc z ^ (2 * L) = (z ^ L) ^ 2 := by rw [mul_comm 2 L, pow_mul]
      _ ≤ A ^ 2 := pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le L) hzL_le_A 2
      _ = Real.exp (2 * Real.log X ^ (3 / 4 : ℝ)) := by simp only [A, sq, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) := Real.exp_le_exp.2 hlX34_le
      _ = X ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hX0, mul_comm]
  have hEL_norm_le : ∀ b : ℕ, 1 ≤ b →
      ‖EL b‖ ≤ (Nat.choose (PrimesZ.filter (fun p => p ∣ b)).card L : ℝ) := by
    intro b hb
    set Pb := PrimesZ.filter (fun p => p ∣ b)
    set r := Pb.card
    -- Express ∑_{d ∈ Dset, d ∣ b} μ(d) = ∑_{k=0}^L (-1)^k C(r, k)
    have hsum_eq : ∑ d ∈ Dset.filter (fun d => d ∣ b), (ArithmeticFunction.moebius d : ℂ) =
        ((∑ k ∈ Finset.range (L + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) : ℝ) : ℂ) := by
      set U := (Finset.Icc 0 L).biUnion (fun k => Pb.powersetCard k)
      have hbij : Dset.filter (fun d => d ∣ b) = U.image (fun s => ∏ p ∈ s, p) := by
        ext d
        simp only [Finset.mem_filter, Dset, U, Finset.mem_image, Finset.mem_biUnion, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨k, hk, s, ⟨hsP, hsc⟩, rfl⟩, hdvd⟩
          refine ⟨s, ⟨k, hk, fun p hp => Finset.mem_filter.2 ⟨hsP hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩, hsc⟩, rfl⟩
        · rintro ⟨s, ⟨k, hk, hsPb, hsc⟩, rfl⟩
          refine ⟨⟨k, hk, s, ⟨fun p hp => (Finset.mem_filter.1 (hsPb hp)).1, hsc⟩, rfl⟩, ?_⟩
          exact Finset.prod_primes_dvd b (fun p hp => (hP_prime p (Finset.mem_filter.1 (hsPb hp)).1).prime)
            (fun p hp => (Finset.mem_filter.1 (hsPb hp)).2)
      have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) U := by
        intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.1 hs₁
        obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.1 hs₂
        exact prod_primes_inj hP_prime (fun p hp => (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 h1).1 hp)).1)
          (fun p hp => (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 h2).1 hp)).1) heq
      rw [hbij, Finset.sum_image hinj]
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 L : Set ℕ) (fun k => Pb.powersetCard k) := by
        intro a _ c _ hac
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro s hsa hsc
        exact hac ((Finset.mem_powersetCard.1 hsa).2.symm.trans (Finset.mem_powersetCard.1 hsc).2)
      rw [Finset.sum_biUnion hdisj]
      have hIcc_eq : Finset.Icc 0 L = Finset.range (L + 1) := by ext k; simp [Finset.mem_Icc, Finset.mem_range]
      rw [hIcc_eq]; push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      have hterm : ∀ s ∈ Pb.powersetCard k, (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℂ) = (-1 : ℂ) ^ k := by
        intro s hs
        rw [moebius_prod_primes hP_prime (fun p hp => (Finset.mem_filter.1 ((Finset.mem_powersetCard.1 hs).1 hp)).1),
          (Finset.mem_powersetCard.1 hs).2]
        push_cast; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rcases eq_or_ne r 0 with hr0 | hr0
    · have hrough : ∀ p ∈ PrimesZ, ¬ p ∣ b := by
        intro p hp hpb
        have : p ∈ Pb := Finset.mem_filter.2 ⟨hp, hpb⟩
        have : 0 < r := Finset.card_pos.2 ⟨p, this⟩
        omega
      simp only [EL, hsum_eq, if_pos hrough, hr0]
      have h1 : ∑ k ∈ Finset.range (L + 1), ((-1 : ℝ) ^ k * (Nat.choose 0 k : ℝ)) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
        · simp
      rw [h1]; simp
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have hnot_rough : ¬ ∀ p ∈ PrimesZ, ¬ p ∣ b := by
        intro h
        obtain ⟨p, hp⟩ := Finset.card_pos.1 hr1
        exact h p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      simp only [EL, hsum_eq, if_neg hnot_rough, sub_zero]
      rw [SieveDev.alt_sum_choose r L hr1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Nat.choose_le_choose L (Nat.sub_le r 1)
  have hPart2 : ∀ M : ℝ, X / A ≤ M → M ≤ X →
      (1 / M) * ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖EL b‖ ^ 2 ≤ Real.exp 1700 / Real.log X ^ (10 : ℕ) := by
    intro M hM_lo hM_hi
    have hM0 : 0 < M := lt_of_lt_of_le (div_pos hX0 (Real.exp_pos _)) hM_lo
    -- Step 1: ∑_{b} ‖EL b‖^2 ≤ 9^L * ∑_{j ∈ Icc L (2*L)} ∑_{b} C(r(b), j)
    have hsum1 : ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖EL b‖ ^ 2 ≤
        (9 : ℝ) ^ L * ∑ j ∈ Finset.Icc L (2 * L),
          ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (Nat.choose (PrimesZ.filter (fun p => p ∣ b)).card j : ℝ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      have hb1 : 1 ≤ b := le_trans (Nat.ceil_pos.2 hM0) (Finset.mem_Icc.1 hb).1
      exact (pow_le_pow_left₀ (norm_nonneg _) (hEL_norm_le b hb1) 2).trans
        (choose_sq_le_nine_pow_mul_sum _ L)
    -- Step 2: For each j ∈ Icc L (2*L), ∑_{b ∈ ⌈M⌉..⌊2M⌋} C(r(b), j) ≤ 2 * M * ((9/10) * log(log X))^j / j! + z^(2*L)
    have hsum_j : ∀ j ∈ Finset.Icc L (2 * L),
        ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (Nat.choose (PrimesZ.filter (fun p => p ∣ b)).card j : ℝ) ≤
          2 * M * ((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ) + z ^ (2 * L) := by
      intro j hj
      have hcount : ∀ b : ℕ, (Nat.choose (PrimesZ.filter (fun p => p ∣ b)).card j : ℝ) =
          ∑ s ∈ PrimesZ.powersetCard j, if (∏ p ∈ s, p) ∣ b then (1 : ℝ) else 0 := by
        intro b
        rw [← Finset.card_powersetCard, Finset.sum_boole]
        congr 2
        ext s
        simp only [Finset.mem_powersetCard, Finset.mem_filter]
        constructor
        · rintro ⟨hsPb, hsc⟩
          refine ⟨⟨fun p hp => (Finset.mem_filter.1 (hsPb hp)).1, hsc⟩, ?_⟩
          exact Finset.prod_primes_dvd b (fun p hp => (hP_prime p (Finset.mem_filter.1 (hsPb hp)).1).prime)
            (fun p hp => (Finset.mem_filter.1 (hsPb hp)).2)
        · rintro ⟨⟨hsSub, hsc⟩, hdvd⟩
          exact ⟨fun p hp => Finset.mem_filter.2 ⟨hsSub hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩, hsc⟩
      simp_rw [hcount]
      rw [Finset.sum_comm]
      have hmult : ∀ s ∈ PrimesZ.powersetCard j,
          (∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, if (∏ p ∈ s, p) ∣ b then (1 : ℝ) else 0) ≤
            2 * M * (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) + 1 := by
        intro s hs
        set d := ∏ p ∈ s, p
        have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hP_prime p ((Finset.mem_powersetCard.1 hs).1 hp)).pos
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd_pos
        rw [Finset.sum_boole]
        have hcard_le : ((Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊).filter (fun b => d ∣ b)).card ≤ ⌊2 * M⌋₊ / d := by
          have hsub : ((Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊).filter (fun b => d ∣ b)).image (fun b => b / d) ⊆
              Finset.Icc 1 (⌊2 * M⌋₊ / d) := by
            intro q hq
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
            obtain ⟨hbI, hdb⟩ := Finset.mem_filter.1 hb
            have hb_pos : 0 < b := lt_of_lt_of_le (Nat.ceil_pos.2 hM0) (Finset.mem_Icc.1 hbI).1
            exact Finset.mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd hb_pos hdb) hd_pos,
              Nat.div_le_div_right (Finset.mem_Icc.1 hbI).2⟩
          have hinj : Set.InjOn (fun b => b / d) ((Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊).filter (fun b => d ∣ b)) := by
            intro b₁ hb₁ b₂ hb₂ heq
            dsimp only at heq
            rw [← Nat.mul_div_cancel' (Finset.mem_filter.1 hb₁).2, ← Nat.mul_div_cancel' (Finset.mem_filter.1 hb₂).2, heq]
          calc ((Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊).filter (fun b => d ∣ b)).card
              = (((Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊).filter (fun b => d ∣ b)).image (fun b => b / d)).card :=
                (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Icc 1 (⌊2 * M⌋₊ / d)).card := Finset.card_le_card hsub
            _ = ⌊2 * M⌋₊ / d := by simp
        have hdiv : ((⌊2 * M⌋₊ / d : ℕ) : ℝ) ≤ 2 * M / (d : ℝ) := by
          rw [le_div_iff₀ hd0]
          have h1 : (⌊2 * M⌋₊ / d) * d ≤ ⌊2 * M⌋₊ := Nat.div_mul_le_self _ _
          exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
        have hprod_inv : (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) = 1 / (d : ℝ) := by
          simp only [d, one_div, Finset.prod_inv_distrib, Nat.cast_prod]
        rw [hprod_inv, mul_one_div]
        linarith [(by exact_mod_cast hcard_le : (((Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊).filter (fun b => d ∣ b)).card : ℝ) ≤ (⌊2 * M⌋₊ / d : ℕ))]
      calc ∑ s ∈ PrimesZ.powersetCard j, ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (if (∏ p ∈ s, p) ∣ b then (1 : ℝ) else 0)
          ≤ ∑ s ∈ PrimesZ.powersetCard j, (2 * M * (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) + 1) :=
            Finset.sum_le_sum hmult
        _ = 2 * M * (∑ s ∈ PrimesZ.powersetCard j, ∏ p ∈ s, (1 : ℝ) / (p : ℝ)) +
            ((PrimesZ.powersetCard j).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ 2 * M * ((∑ p ∈ PrimesZ, (1 : ℝ) / (p : ℝ)) ^ j / (Nat.factorial j : ℝ)) + z ^ (2 * L) := by
            have h1 := SieveDev.sum_powersetCard_prod_le PrimesZ (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) j
            have h2 : ((PrimesZ.powersetCard j).card : ℝ) ≤ z ^ (2 * L) := by
              rw [Finset.card_powersetCard]
              have hP_card : (PrimesZ.card : ℝ) ≤ z := le_trans (by exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp)))
                (Nat.floor_le (Real.exp_pos _).le)
              calc (Nat.choose PrimesZ.card j : ℝ) ≤ (PrimesZ.card : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow _ _
                _ ≤ z ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hP_card j
                _ ≤ z ^ (2 * L) := pow_le_pow_right₀ (by linarith) (Finset.mem_Icc.1 hj).2
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * M)]
        _ ≤ 2 * M * (((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ)) + z ^ (2 * L) := by
            have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMertens2 j
            linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ Nat.factorial j)) (by positivity : (0 : ℝ) ≤ 2 * M)]
        _ = 2 * M * ((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ) + z ^ (2 * L) := by ring
    -- Step 3: For each j ∈ Icc L (2*L), 9^L * ((9/10) * log(log X))^j / j! ≤ (1/2)^j ≤ (1/2)^L
    have hterm_j : ∀ j ∈ Finset.Icc L (2 * L),
        (9 : ℝ) ^ L * (((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ)) ≤ (1 / 2 : ℝ) ^ L := by
      intro j hj
      have hjL : L ≤ j := (Finset.mem_Icc.1 hj).1
      have h9j : (9 : ℝ) ^ L ≤ (9 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hjL
      have hLeff : 2 * Real.exp 1 * ((81 / 10 : ℝ) * Real.log (Real.log X)) ≤ (j : ℝ) := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : 2 * Real.exp 1 * ((81 / 10 : ℝ) * Real.log (Real.log X)) ≤ 50 * Real.log (Real.log X) := by nlinarith
        have h2 : (L : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjL
        linarith [hL_lo]
      have htail := SieveDev.tail_term ((81 / 10 : ℝ) * Real.log (Real.log X)) (by positivity) j hLeff (by omega)
      calc (9 : ℝ) ^ L * (((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ))
          ≤ (9 : ℝ) ^ j * (((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ)) :=
            mul_le_mul_of_nonneg_right h9j (by positivity)
        _ = ((81 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ) := by
            rw [← mul_div_assoc, ← mul_pow]; congr 2; ring
        _ ≤ (1 / 2 : ℝ) ^ j := htail
        _ ≤ (1 / 2 : ℝ) ^ L := pow_le_pow_of_le_one (by norm_num) (by norm_num) hjL
    -- Bound (L + 1) * (1/2)^L ≤ 1 / (log X)^10 and 9^L * (L + 1) * z^(2*L) / M ≤ 1 / (log X)^10
    have hhalf_L : (L + 1 : ℝ) * (1 / 2 : ℝ) ^ L ≤ 1 / Real.log X ^ (10 : ℕ) := by
      -- (1/2)^L = exp(-L * log 2) ≤ exp(-30 * log(log X)) = (log X)^(-30)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h; linarith
      have h1 : (1 / 2 : ℝ) ^ L ≤ Real.exp (-(25 : ℝ) * Real.log (Real.log X)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
        apply Real.exp_le_exp.2
        nlinarith [hL_lo, hlog2]
      have hL1 : (L + 1 : ℝ) ≤ Real.log X ^ (15 : ℕ) := by
        have h1' : (L + 1 : ℝ) ≤ Real.log X := by
          have : Real.log (Real.log X) ≤ Real.log X ^ (1 / 4 : ℝ) := by linarith [hllX_le_lX14]
          have : Real.log X ^ (1 / 4 : ℝ) ≤ Real.log X := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
          -- Wait: 60 * log(log X) + 1 ≤ 60 * (log X)^(1/4) + 1 ≤ (log X)^(1/4) * (log X)^(1/4) ≤ log X
          have h61 : (61 : ℝ) ≤ Real.log X ^ (1 / 4 : ℝ) := by linarith [hlX14_ge]
          have hsq : Real.log X ^ (1 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ) ≤ Real.log X := by
            rw [← Real.rpow_add hlX0]; norm_num
            exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
          nlinarith [hL_hi, hllX_le_lX14]
        calc (L + 1 : ℝ) ≤ Real.log X := h1'
          _ = Real.log X ^ (1 : ℕ) := (pow_one _).symm
          _ ≤ Real.log X ^ (15 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
      have hexp25 : Real.exp (-(25 : ℝ) * Real.log (Real.log X)) = 1 / Real.log X ^ (25 : ℕ) := by
        rw [neg_mul, Real.exp_neg, ← one_div, mul_comm (25 : ℝ), ← Real.rpow_def_of_pos hlX0,
          show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hexp25] at h1
      calc (L + 1 : ℝ) * (1 / 2 : ℝ) ^ L
          ≤ Real.log X ^ (15 : ℕ) * (1 / Real.log X ^ (25 : ℕ)) := mul_le_mul hL1 h1 (by positivity) (by positivity)
        _ = 1 / Real.log X ^ (10 : ℕ) := by field_simp
    have hrem_M : (9 : ℝ) ^ L * ((L + 1 : ℝ) * (z ^ (2 * L) / M)) ≤ 1 / Real.log X ^ (10 : ℕ) := by
      -- 9^L ≤ z^L ≤ A, L + 1 ≤ A, z^(2*L) ≤ A^2, M ≥ X / A => LHS ≤ A^5 / X ≤ X^(-9/10) ≤ (log X)^(-10)
      have h9L : (9 : ℝ) ^ L ≤ A := by
        have h9z : (9 : ℝ) ≤ z := by
          have : (3 : ℝ) ≤ Real.sqrt (Real.log X) := by rw [Real.le_sqrt (by norm_num) hlX0.le]; linarith
          calc (9 : ℝ) ≤ Real.exp 3 := by
                have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by
                  have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
                  norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
                have h3 := pow_le_pow_left₀ (by norm_num) he25 3
                rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith
            _ ≤ z := Real.exp_le_exp.2 this
        exact (pow_le_pow_left₀ (by norm_num) h9z L).trans hzL_le_A
      have hL1_leA : (L + 1 : ℝ) ≤ A := by
        calc (L + 1 : ℝ) ≤ Real.log X ^ (3 / 4 : ℝ) := by
              have h1 : Real.log X ^ (1 / 4 : ℝ) ≤ Real.log X ^ (3 / 4 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              linarith [hL_hi, hllX_le_lX14]
          _ ≤ A := by linarith [Real.add_one_le_exp (Real.log X ^ (3 / 4 : ℝ))]
      have hA5 : A ^ 5 ≤ X ^ (1 / 2 : ℝ) := by
        have h1 : A ^ 5 = Real.exp (5 * Real.log X ^ (3 / 4 : ℝ)) := by
          simp only [A, ← Real.exp_nat_mul]; push_cast; ring_nf
        rw [h1, Real.rpow_def_of_pos hX0]
        apply Real.exp_le_exp.2; linarith [hlX34_le]
      have hX12 : Real.log X ^ (10 : ℕ) ≤ X ^ (1 / 2 : ℝ) := by
        have h1 : Real.log X ^ (10 : ℕ) = Real.exp (10 * Real.log (Real.log X)) := by
          rw [mul_comm (10 : ℝ), ← Real.rpow_def_of_pos hlX0, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h1, Real.rpow_def_of_pos hX0]
        apply Real.exp_le_exp.2
        have : Real.log (Real.log X) ≤ Real.log X := Real.log_le_self hlX0.le
        have : 10 * Real.log (Real.log X) ≤ Real.log X ^ (1 / 4 : ℝ) := by linarith [hllX_le_lX14]
        have : Real.log X ^ (1 / 4 : ℝ) ≤ Real.log X ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith [hlX34_le]
      have hnum : (9 : ℝ) ^ L * ((L + 1 : ℝ) * z ^ (2 * L)) ≤ A ^ 4 := by
        have hz2 : z ^ (2 * L) ≤ A ^ 2 := by
          rw [mul_comm 2 L, pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le L) hzL_le_A 2
        calc (9 : ℝ) ^ L * ((L + 1 : ℝ) * z ^ (2 * L))
            ≤ A * (A * A ^ 2) := mul_le_mul h9L (mul_le_mul hL1_leA hz2 (by positivity) (by positivity)) (by positivity) (by positivity)
          _ = A ^ 4 := by ring
      calc (9 : ℝ) ^ L * ((L + 1 : ℝ) * (z ^ (2 * L) / M))
          = (9 : ℝ) ^ L * ((L + 1 : ℝ) * z ^ (2 * L)) / M := by ring
        _ ≤ A ^ 4 / (X / A) := div_le_div₀ (by positivity) hnum (by positivity) hM_lo
        _ = A ^ 5 / X := by field_simp
        _ ≤ X ^ (1 / 2 : ℝ) / X := div_le_div_of_nonneg_right hA5 hX0.le
        _ = 1 / X ^ (1 / 2 : ℝ) := by
            rw [div_eq_div_iff hX0.ne' (Real.rpow_pos_of_pos hX0 _).ne', one_mul, ← Real.rpow_add hX0]; norm_num
        _ ≤ 1 / Real.log X ^ (10 : ℕ) := one_div_le_one_div_of_le (by positivity) hX12
    -- Combine hsum1, hsum_j, hterm_j, hhalf_L, hrem_M
    have hcard_Icc : ((Finset.Icc L (2 * L)).card : ℝ) = (L + 1 : ℝ) := by
      rw [Nat.card_Icc]; have : 2 * L + 1 - L = L + 1 := by omega
      rw [this]; push_cast; ring
    have hmain : (1 / M) * ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖EL b‖ ^ 2 ≤
        2 * ((L + 1 : ℝ) * (1 / 2 : ℝ) ^ L) + (9 : ℝ) ^ L * ((L + 1 : ℝ) * (z ^ (2 * L) / M)) := by
      calc (1 / M) * ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖EL b‖ ^ 2
          ≤ (1 / M) * ((9 : ℝ) ^ L * ∑ j ∈ Finset.Icc L (2 * L),
              (2 * M * ((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ) + z ^ (2 * L))) :=
            mul_le_mul_of_nonneg_left (hsum1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum_j) (by positivity))) (by positivity)
        _ = 2 * (∑ j ∈ Finset.Icc L (2 * L), (9 : ℝ) ^ L * (((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ))) +
            (9 : ℝ) ^ L * (((Finset.Icc L (2 * L)).card : ℝ) * (z ^ (2 * L) / M)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, mul_add, Finset.mul_sum]
            have hsimp : ∀ j ∈ Finset.Icc L (2 * L),
                (1 / M) * ((9 : ℝ) ^ L * (2 * M * ((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ))) =
                2 * ((9 : ℝ) ^ L * (((9 / 10 : ℝ) * Real.log (Real.log X)) ^ j / (Nat.factorial j : ℝ))) := by
              intro j _; field_simp
            rw [Finset.mul_sum, Finset.sum_congr rfl hsimp, ← Finset.mul_sum]; ring
        _ ≤ 2 * (∑ _j ∈ Finset.Icc L (2 * L), (1 / 2 : ℝ) ^ L) +
            (9 : ℝ) ^ L * ((L + 1 : ℝ) * (z ^ (2 * L) / M)) := by
            rw [hcard_Icc]; linarith [Finset.sum_le_sum hterm_j]
        _ = 2 * ((L + 1 : ℝ) * (1 / 2 : ℝ) ^ L) + (9 : ℝ) ^ L * ((L + 1 : ℝ) * (z ^ (2 * L) / M)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_Icc]
    have h3_le : (3 : ℝ) ≤ Real.exp 1700 := by linarith [Real.add_one_le_exp (1700 : ℝ)]
    calc (1 / M) * ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖EL b‖ ^ 2
        ≤ 2 * (1 / Real.log X ^ (10 : ℕ)) + 1 / Real.log X ^ (10 : ℕ) := by linarith [hmain, hhalf_L, hrem_M]
      _ = 3 / Real.log X ^ (10 : ℕ) := by ring
      _ ≤ Real.exp 1700 / Real.log X ^ (10 : ℕ) := div_le_div_of_nonneg_right h3_le (by positivity)
  -- =========================================================================
  -- Part (3): Euler-product cancellation
  -- =========================================================================
  have hAsmooth_pos : ∀ a ∈ Asmooth, 0 < a := fun a ha =>
    lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
  have hAsmooth_sm : ∀ a ∈ Asmooth, ∀ q : ℕ, q.Prime → q ∣ a → q ∈ PrimesZ := fun a ha =>
    (Finset.mem_filter.1 ha).2
  have hSumA_euler : ∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ) ≤ ∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have h1 := sum_smooth_rpow_le hP_prime hAsmooth_pos hAsmooth_sm 0 fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
      rw [zero_sub, Real.rpow_neg_one, ← one_div]; rw [div_lt_one (by linarith)]; linarith
    convert h1 using 1
    · refine Finset.sum_congr rfl fun a ha => by
        rw [zero_sub, Real.rpow_neg_one, one_div]
    · refine Finset.prod_congr rfl fun p hp => by
        rw [zero_sub, Real.rpow_neg_one, one_div]
  have hSumA_harm : ∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ) ≤ Real.log X := by
    have hA_ge1 : (1 : ℝ) ≤ A := Real.one_le_exp (by positivity)
    have hfA1 : 1 ≤ ⌊A⌋₊ := (Nat.le_floor_iff (Real.exp_pos _).le).2 (by rw [Nat.cast_one]; exact hA_ge1)
    calc ∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 ⌊A⌋₊, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ Real.log (⌊A⌋₊ : ℝ) + 1 := harmonic_le_log_add_one ⌊A⌋₊ hfA1
      _ ≤ Real.log A + 1 := by
          have hf0 : (0 : ℝ) < ⌊A⌋₊ := by exact_mod_cast hfA1
          linarith [Real.log_le_log hf0 (Nat.floor_le (Real.exp_pos _).le)]
      _ = Real.log X ^ (3 / 4 : ℝ) + 1 := by simp only [A, Real.log_exp]
      _ ≤ Real.log X := by linarith [hlX34_le, hlX_ge1000]
  have hDset_diff : |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) -
      ∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))| ≤ 1 / Real.log X := by
    -- Express ∑_{d ∈ Dset} μ(d)/d = ∑_{k=0}^L (-1)^k ∑_{s ∈ powersetCard k PrimesZ} ∏_{p ∈ s} 1/p
    have hD_eq : ∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
        ∑ k ∈ Finset.range (min (L + 1) (PrimesZ.card + 1)),
          (-1 : ℝ) ^ k * ∑ s ∈ PrimesZ.powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
      set U := (Finset.Icc 0 L).biUnion (fun k => PrimesZ.powersetCard k)
      have hD_im : Dset = U.image (fun s => ∏ p ∈ s, p) := by
        ext d; simp only [Dset, U, Finset.mem_image, Finset.mem_biUnion]; tauto
      have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) U := by
        intro s₁ hs₁ s₂ hs₂ heq
        obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.1 hs₁
        obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.1 hs₂
        exact prod_primes_inj hP_prime (Finset.mem_powersetCard.1 h1).1 (Finset.mem_powersetCard.1 h2).1 heq
      rw [hD_im, Finset.sum_image hinj]
      have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 L : Set ℕ) (fun k => PrimesZ.powersetCard k) := by
        intro a _ c _ hac; change Disjoint _ _; rw [Finset.disjoint_left]
        intro s hsa hsc; exact hac ((Finset.mem_powersetCard.1 hsa).2.symm.trans (Finset.mem_powersetCard.1 hsc).2)
      rw [Finset.sum_biUnion hdisj]
      have hIcc_eq : Finset.Icc 0 L = Finset.range (L + 1) := by ext k; simp [Finset.mem_Icc, Finset.mem_range]
      rw [hIcc_eq]
      have hterm : ∀ k, ∑ s ∈ PrimesZ.powersetCard k, (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) =
          (-1 : ℝ) ^ k * ∑ s ∈ PrimesZ.powersetCard k, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
        intro k; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
        rw [moebius_prod_primes hP_prime (Finset.mem_powersetCard.1 hs).1, (Finset.mem_powersetCard.1 hs).2]
        simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_prod, div_eq_mul_inv, one_mul, Finset.prod_inv_distrib]
      simp_rw [hterm]
      rcases le_or_gt (L + 1) (PrimesZ.card + 1) with hle | hgt
      · rw [min_eq_left hle]
      · rw [min_eq_right hgt.le]
        symm
        refine Finset.sum_subset (Finset.range_mono hgt.le) fun k hk hknot => ?_
        rw [Finset.mem_range] at hk hknot
        rw [Finset.powersetCard_eq_empty.2 (by omega), Finset.sum_empty, mul_zero]
    rw [hD_eq, SieveDev.prod_one_sub_eq_sum_powersetCard PrimesZ (fun p => (1 : ℝ) / (p : ℝ))]
    rcases le_or_gt (PrimesZ.card + 1) (L + 1) with hle | hgt
    · rw [min_eq_right hle, sub_self, abs_zero]; positivity
    · rw [min_eq_left hgt.le]
      have hdiff : ∑ k ∈ Finset.range (L + 1), (-1 : ℝ) ^ k * ∑ s ∈ PrimesZ.powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) -
          ∑ k ∈ Finset.range (PrimesZ.card + 1), (-1 : ℝ) ^ k * ∑ s ∈ PrimesZ.powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ)) =
          -(∑ k ∈ Finset.Icc (L + 1) PrimesZ.card, (-1 : ℝ) ^ k * ∑ s ∈ PrimesZ.powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ))) := by
        have hun : Finset.range (PrimesZ.card + 1) = Finset.range (L + 1) ∪ Finset.Icc (L + 1) PrimesZ.card := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range (L + 1)) (Finset.Icc (L + 1) PrimesZ.card) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
        rw [hun, Finset.sum_union hdisj]; ring
      rw [hdiff, abs_neg]
      have h1 : |∑ k ∈ Finset.Icc (L + 1) PrimesZ.card, (-1 : ℝ) ^ k * ∑ s ∈ PrimesZ.powersetCard k, (∏ p ∈ s, (1 : ℝ) / (p : ℝ))| ≤
          ∑ k ∈ Finset.Icc (L + 1) PrimesZ.card, ((9 / 10 : ℝ) * Real.log (Real.log X)) ^ k / (Nat.factorial k : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)]
        exact (SieveDev.sum_powersetCard_prod_le PrimesZ (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) k).trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMertens2 k) (by positivity))
      have htail := SieveDev.tail_bound ((9 / 10 : ℝ) * Real.log (Real.log X)) (by positivity) (L + 1) PrimesZ.card
        (by
          have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have : 2 * Real.exp 1 * ((9 / 10 : ℝ) * Real.log (Real.log X)) ≤ 6 * Real.log (Real.log X) := by nlinarith
          push_cast; linarith [hL_lo])
        (by omega)
      have h2_le : 2 * (1 / 2 : ℝ) ^ (L + 1) ≤ 1 / Real.log X := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h; linarith
        have : 2 * (1 / 2 : ℝ) ^ (L + 1) = (1 / 2 : ℝ) ^ L := by rw [pow_succ]; ring
        rw [this, one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          ← Real.exp_neg, one_div, ← Real.exp_log hlX0, ← Real.exp_neg]
        apply Real.exp_le_exp.2; nlinarith [hL_lo, hlog2]
      exact h1.trans (htail.trans h2_le)
  have hPart3 : (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) * |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ Real.exp 1700 := by
    have hprod_pos : 0 < ∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_pos fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
        rw [sub_pos, div_lt_one (by linarith)]; linarith
    have habs_D : |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤
        (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))) + 1 / Real.log X := by
      have h1 := abs_sub_abs_le_abs_sub (∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))
        (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ)))
      rw [abs_of_pos hprod_pos] at h1; linarith
    have hmul_cancel : (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prime p hp).two_le
      have hne : 1 - (1 : ℝ) / (p : ℝ) ≠ 0 := by
        have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      exact inv_mul_cancel₀ hne
    have h2 : (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) * |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ 2 := by
      calc _ ≤ (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) * ((∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))) + 1 / Real.log X) :=
            mul_le_mul_of_nonneg_left habs_D (Finset.sum_nonneg fun _ _ => by positivity)
        _ = (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) * (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))) +
            (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) * (1 / Real.log X) := by ring
        _ ≤ (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ PrimesZ, (1 - (1 : ℝ) / (p : ℝ))) +
            Real.log X * (1 / Real.log X) :=
            add_le_add (mul_le_mul_of_nonneg_right hSumA_euler hprod_pos.le)
              (mul_le_mul_of_nonneg_right hSumA_harm (by positivity))
        _ = 1 + 1 := by rw [hmul_cancel, mul_one_div_cancel hlX0.ne']
        _ = 2 := by norm_num
    linarith [Real.add_one_le_exp (1700 : ℝ)]
  -- =========================================================================
  -- Parts (4)-(7): Harmonic sums, cardinalities, and a * d ≤ X^(1/100)
  -- =========================================================================
  have hPart4 : ∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ) ≤ Real.exp 1700 * Real.log X := by
    have : (1 : ℝ) ≤ Real.exp 1700 := Real.one_le_exp (by norm_num)
    nlinarith [hSumA_harm]
  have hPart5 : ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ) ≤ Real.exp 1700 * Real.log X := by
    -- ∑_{d ∈ Dset} 1/d ≤ ∏_{p ∈ PrimesZ} (1 + 1/p) ≤ exp(∑_{p ∈ PrimesZ} 1/p) ≤ exp(log(log X) + 400) ≤ exp(1700) * log X
    set U := (Finset.Icc 0 L).biUnion (fun k => PrimesZ.powersetCard k)
    have hD_im : Dset = U.image (fun s => ∏ p ∈ s, p) := by
      ext d; simp only [Dset, U, Finset.mem_image, Finset.mem_biUnion]; tauto
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) U := by
      intro s₁ hs₁ s₂ hs₂ heq
      obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.1 hs₁
      obtain ⟨_, _, h2⟩ := Finset.mem_biUnion.1 hs₂
      exact prod_primes_inj hP_prime (Finset.mem_powersetCard.1 h1).1 (Finset.mem_powersetCard.1 h2).1 heq
    have hU_sub : U ⊆ PrimesZ.powerset := by
      intro s hs; obtain ⟨_, _, h1⟩ := Finset.mem_biUnion.1 hs
      exact Finset.mem_powerset.2 (Finset.mem_powersetCard.1 h1).1
    calc ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)
        = ∑ s ∈ U, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := by
          rw [hD_im, Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun s _ => by simp [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
      _ ≤ ∑ s ∈ PrimesZ.powerset, ∏ p ∈ s, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p ∈ PrimesZ, ((1 : ℝ) / (p : ℝ) + 1) := by
          rw [Finset.prod_add]; refine Finset.sum_congr rfl fun s _ => by simp
      _ ≤ ∏ p ∈ PrimesZ, Real.exp ((1 : ℝ) / (p : ℝ)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ PrimesZ, (1 : ℝ) / (p : ℝ)) := (Real.exp_sum PrimesZ _).symm
      _ ≤ Real.exp (Real.log (Real.log X) + 400) := Real.exp_le_exp.2 (by linarith [hMertens])
      _ = Real.exp 400 * Real.log X := by rw [Real.exp_add, Real.exp_log hlX0]; ring
      _ ≤ Real.exp 1700 * Real.log X := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) hlX0.le
  have hPart6 : (Asmooth.card : ℝ) * (Dset.card : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
    have hAc : (Asmooth.card : ℝ) ≤ A := by
      have h1 : Asmooth.card ≤ ⌊A⌋₊ := (Finset.card_filter_le _ _).trans (by simp)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (Real.exp_pos _).le)
    have hL1_leA : (L + 1 : ℝ) ≤ A := by
      calc (L + 1 : ℝ) ≤ Real.log X ^ (3 / 4 : ℝ) := by
            have h1 : Real.log X ^ (1 / 4 : ℝ) ≤ Real.log X ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            linarith [hL_hi, hllX_le_lX14]
        _ ≤ A := by linarith [Real.add_one_le_exp (Real.log X ^ (3 / 4 : ℝ))]
    have hA3_le : A ^ 3 ≤ X ^ (1 / 100 : ℝ) := by
      have h1 : A ^ 3 = Real.exp (3 * Real.log X ^ (3 / 4 : ℝ)) := by
        simp only [A, ← Real.exp_nat_mul]; push_cast; ring_nf
      rw [h1, Real.rpow_def_of_pos hX0]
      apply Real.exp_le_exp.2
      have hmul : Real.log X ^ (3 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ) = Real.log X := by
        rw [← Real.rpow_add hlX0]; norm_num
      nlinarith [Real.rpow_nonneg hlX0.le (3 / 4 : ℝ), hlX14_ge]
    calc (Asmooth.card : ℝ) * (Dset.card : ℝ)
        ≤ A * ((L + 1 : ℝ) * z ^ L) := mul_le_mul hAc hD_card_le (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ ≤ A * (A * A) := mul_le_mul_of_nonneg_left (mul_le_mul hL1_leA hzL_le_A (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = A ^ 3 := by ring
      _ ≤ X ^ (1 / 100 : ℝ) := hA3_le
  have hPart7 : ∀ a ∈ Asmooth, ∀ d ∈ Dset, (a : ℝ) * (d : ℝ) ≤ X ^ (1 / 100 : ℝ) := by
    intro a ha d hd
    have ha_le : (a : ℝ) ≤ A :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2) (Nat.floor_le (Real.exp_pos _).le)
    have hd_le : (d : ℝ) ≤ z ^ L := by
      simp only [Dset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hd
      obtain ⟨k, hk, s, ⟨hs, hsc⟩, rfl⟩ := hd
      have hkL : k ≤ L := (Finset.mem_Icc.1 hk).2
      calc ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := by push_cast; rfl
        _ ≤ ∏ _p ∈ s, z := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp =>
            le_trans (by exact_mod_cast (Finset.mem_Icc.1 (Finset.mem_filter.1 (hs hp)).1).2)
              (Nat.floor_le (Real.exp_pos _).le)
        _ = z ^ k := by rw [Finset.prod_const, hsc]
        _ ≤ z ^ L := pow_le_pow_right₀ (by linarith) hkL
    calc (a : ℝ) * (d : ℝ) ≤ A * z ^ L := mul_le_mul ha_le hd_le (Nat.cast_nonneg d) (Real.exp_pos _).le
      _ ≤ A * A := mul_le_mul_of_nonneg_left hzL_le_A (Real.exp_pos _).le
      _ = Real.exp (2 * Real.log X ^ (3 / 4 : ℝ)) := by simp only [A, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log X) := Real.exp_le_exp.2 hlX34_le
      _ = X ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hX0, mul_comm]
  exact ⟨hPart1, hPart2, hPart3, hPart4, hPart5, hPart6, hPart7⟩

end ArithH4

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 :=
  ArithH4.main_proof

