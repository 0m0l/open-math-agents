import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

open Finset Real
open scoped Classical BigOperators ArithmeticFunction.vonMangoldt

private noncomputable def stirF (n : ℕ) : ℝ := (n : ℝ) * log (n : ℝ) - (n : ℝ)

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


/-! ### Part 2: Finite Euler Product and Convexity Bound -/

private lemma cpow_neg_mul_nat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℂ) :
    ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private lemma cpow_neg_pow_nat {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (s : ℂ) :
    ((p ^ k : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, cpow_neg_mul_nat (Nat.one_le_pow k p hp) hp, ih]

private lemma summable_mult_cpow_neg {h : ℕ → ℂ} (hbnd : ∀ n, ‖h n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun a : ℕ => if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0) := by
  have hp_sum : Summable (fun a : ℕ => (a : ℝ) ^ (-s.re)) := by
    simpa [Real.rpow_neg (Nat.cast_nonneg _)] using Real.summable_nat_rpow_inv.mpr hs
  refine Summable.of_norm_bounded (g := fun a : ℕ => (a : ℝ) ^ (-s.re)) hp_sum fun a => ?_
  by_cases ha : 1 ≤ a
  · rw [if_pos ha, norm_mul, Complex.norm_natCast_cpow_of_pos ha, Complex.neg_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg a) _) (hbnd a)
  · rw [if_neg ha, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg a) _

private lemma summable_prod_mul {f g : ℕ → ℂ} (hf : Summable (fun n => ‖f n‖))
    (hg : Summable (fun n => ‖g n‖)) : Summable (fun p : ℕ × ℕ => f p.1 * g p.2) := by
  have h1 : Summable (fun p : ℕ × ℕ => ‖f p.1‖ * ‖g p.2‖) :=
    Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  exact Summable.of_norm_bounded h1 fun p => by rw [norm_mul]

private lemma finite_euler_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {h : ℕ → ℂ} (hh1 : h 1 = 1) (hhmul : ∀ m n, h (m * n) = h m * h n) (hbnd : ∀ n, ‖h n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    ∏ p ∈ P, (1 - h p * (p : ℂ) ^ (-s))⁻¹ =
      ∑' a : ℕ, if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P) then h a * (a : ℂ) ^ (-s) else 0 := by
  classical
  have hbase_sum := summable_mult_cpow_neg hbnd hs
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    symm
    rw [tsum_eq_single 1]
    · simp [hh1]
    · intro a ha
      rw [if_neg]
      rintro ⟨ha1, hnodvd⟩
      have hgt : 1 < a := lt_of_le_of_ne ha1 (Ne.symm ha)
      obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      exact Finset.notMem_empty p (hnodvd p hp hdvd)
  | insert q S hqS ih =>
    have hq : q.Prime := hP q (Finset.mem_insert_self q S)
    have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hqS, ih hS]
    -- Expand (1 - w)⁻¹ = ∑' k, w^k
    set w : ℂ := h q * (q : ℂ) ^ (-s)
    have hw_norm : ‖w‖ < 1 := by
      simp only [w, norm_mul, Complex.norm_natCast_cpow_of_pos hq.pos, Complex.neg_re]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hqpow : (q : ℝ) ^ (-s.re) < 1 := by
        rw [Real.rpow_neg (by linarith), inv_lt_one_iff₀]
        right
        exact Real.one_lt_rpow (by linarith) (by linarith)
      exact (mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg q) _) (hbnd q)).trans_lt hqpow
    have hgeom : (1 - w)⁻¹ = ∑' k : ℕ, w ^ k := (tsum_geometric_of_norm_lt_one hw_norm).symm
    have hsum_w : Summable (fun k : ℕ => w ^ k) := summable_geometric_of_norm_lt_one hw_norm
    let fS : ℕ → ℂ := fun a =>
      if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ S) then h a * (a : ℂ) ^ (-s) else 0
    have hsum_fS : Summable fS := by
      refine Summable.of_norm_bounded (g := fun a => ‖if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0‖) hbase_sum.norm fun a => ?_
      dsimp only [fS]
      by_cases h1 : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ S)
      · rw [if_pos h1, if_pos h1.1]
      · rw [if_neg h1, norm_zero]; exact norm_nonneg _
    have hsum_prod : Summable (fun p : ℕ × ℕ => w ^ p.1 * fS p.2) :=
      summable_prod_mul hsum_w.norm hsum_fS.norm
    rw [hgeom]
    change (∑' k : ℕ, w ^ k) * (∑' a : ℕ, fS a) = _
    rw [hsum_w.tsum_mul_tsum hsum_fS hsum_prod]
    -- Bijection between {(k, a) | a is S-smooth} and {n | n is (insert q S)-smooth}: (k, a) ↦ q^k * a
    let fIns : ℕ → ℂ := fun n =>
      if 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∈ insert q S) then h n * (n : ℂ) ^ (-s) else 0
    have hsum_fIns : Summable fIns := by
      refine Summable.of_norm_bounded (g := fun a => ‖if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0‖) hbase_sum.norm fun a => ?_
      dsimp only [fIns]
      by_cases h1 : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ insert q S)
      · rw [if_pos h1, if_pos h1.1]
      · rw [if_neg h1, norm_zero]; exact norm_nonneg _
    -- Use `tsum_eq_tsum_of_ne_zero_bij` on `fun p => q ^ p.1.1 * p.1.2`
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => q ^ p.1.1 * p.1.2) ?_ ?_ ?_
    · -- Injective on support
      intro ⟨⟨k₁, a₁⟩, h1⟩ ⟨⟨k₂, a₂⟩, h2⟩ heq
      dsimp only at heq
      simp only [Function.mem_support, ne_eq] at h1 h2
      have ha1 : 1 ≤ a₁ ∧ (∀ p : ℕ, p.Prime → p ∣ a₁ → p ∈ S) := by
        by_contra hnot; apply h1; simp only [fS, if_neg hnot, mul_zero]
      have ha2 : 1 ≤ a₂ ∧ (∀ p : ℕ, p.Prime → p ∣ a₂ → p ∈ S) := by
        by_contra hnot; apply h2; simp only [fS, if_neg hnot, mul_zero]
      have hqnd1 : ¬ q ∣ a₁ := fun hd => hqS (ha1.2 q hq hd)
      have hqnd2 : ¬ q ∣ a₂ := fun hd => hqS (ha2.2 q hq hd)
      have hk_eq : k₁ = k₂ := by
        have hfac := congr_arg (fun n => n.factorization q) heq
        rw [Nat.factorization_mul (pow_pos hq.pos k₁).ne' (by omega),
            Nat.factorization_mul (pow_pos hq.pos k₂).ne' (by omega)] at hfac
        simp only [Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hqnd1, Nat.factorization_eq_zero_of_not_dvd hqnd2,
          add_zero] at hfac
        exact hfac
      subst hk_eq
      have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos k₁) heq
      exact Subtype.ext (Prod.ext rfl ha_eq)
    · -- Surjective onto support of fIns
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hn_ok : 1 ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ∈ insert q S) := by
        by_contra hnot; exact hn (if_neg hnot)
      let k := n.factorization q
      let a := n / q ^ k
      have hdvd : q ^ k ∣ n := Nat.ordProj_dvd n q
      have hmul_eq : q ^ k * a = n := Nat.mul_div_cancel' hdvd
      have ha1 : 1 ≤ a := by
        by_contra ha0; push Not at ha0; interval_cases a; simp at hmul_eq; omega
      have hqnda : ¬ q ∣ a := by
        intro hqd
        have hpow : q ^ (k + 1) ∣ n := by
          rw [← hmul_eq, pow_succ]
          exact mul_dvd_mul_left (q ^ k) hqd
        have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hpow
        omega
      have haS : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ S := by
        intro p hp hpd
        have hpn : p ∣ n := hmul_eq ▸ dvd_mul_of_dvd_right hpd (q ^ k)
        rcases Finset.mem_insert.mp (hn_ok.2 p hp hpn) with rfl | hpS
        · exact absurd hpd hqnda
        · exact hpS
      have hmem : (k, a) ∈ Function.support (fun p : ℕ × ℕ => w ^ p.1 * fS p.2) := by
        simp only [Function.mem_support, ne_eq]
        intro hzero
        apply hn
        have hpow_h : ∀ j : ℕ, h (q ^ j) = (h q) ^ j := by
          intro j; induction j with
          | zero => simp [hh1]
          | succ j ihj => rw [pow_succ, pow_succ, hhmul, ihj]
        have ha_ok : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ S) := ⟨ha1, haS⟩
        have hval : fIns n = w ^ k * fS a := by
          simp only [fIns, if_pos hn_ok, fS, if_pos ha_ok, w]
          rw [← hmul_eq, hhmul, cpow_neg_mul_nat (pow_pos hq.pos k) ha1,
              hpow_h k, cpow_neg_pow_nat hq.pos k, mul_pow]
          ring
        change fIns n = 0
        rw [hval]; exact hzero
      exact ⟨⟨(k, a), hmem⟩, hmul_eq⟩
    · -- Pointwise value match on support
      rintro ⟨⟨k, a⟩, hka⟩
      dsimp only
      simp only [Function.mem_support, ne_eq] at hka
      have ha : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ S) := by
        by_contra hnot; apply hka; simp only [fS, if_neg hnot, mul_zero]
      have hpow_h : ∀ j : ℕ, h (q ^ j) = (h q) ^ j := by
        intro j; induction j with
        | zero => simp [hh1]
        | succ j ihj => rw [pow_succ, pow_succ, hhmul, ihj]
      have hqa_ok : 1 ≤ q ^ k * a ∧ (∀ p : ℕ, p.Prime → p ∣ q ^ k * a → p ∈ insert q S) := by
        refine ⟨Nat.mul_pos (pow_pos hq.pos k) ha.1, fun p hp hpd => ?_⟩
        rcases hp.dvd_mul.mp hpd with hpq | hpa
        · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpq)
          rw [this]; exact Finset.mem_insert_self q S
        · exact Finset.mem_insert_of_mem (ha.2 p hp hpa)
      simp only [fIns, if_pos hqa_ok, fS, if_pos ha, w]
      rw [hhmul, cpow_neg_mul_nat (pow_pos hq.pos k) ha.1,
          hpow_h k, cpow_neg_pow_nat hq.pos k, mul_pow]
      ring

private lemma euler_prod_Scond_factor
    (P_out : Finset ℕ) (Jset : Finset ℕ) (I : ℕ → Finset ℕ)
    (hPout : ∀ p ∈ P_out, p.Prime)
    (hI : ∀ j ∈ Jset, ∀ p ∈ I j, p.Prime)
    (hdisj_out : ∀ j ∈ Jset, Disjoint P_out (I j))
    (hdisj_I : ∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂))
    {h : ℕ → ℂ} (hh1 : h 1 = 1) (hhmul : ∀ m n, h (m * n) = h m * h n) (hbnd : ∀ n, ‖h n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    (∏ p ∈ P_out, (1 - h p * (p : ℂ) ^ (-s))⁻¹) *
      (∏ j ∈ Jset, ((∏ p ∈ I j, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1)) =
      ∑' a : ℕ, if 1 ≤ a ∧
          (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_out ∪ Jset.biUnion I) ∧
          (∀ j ∈ Jset, ∃ p ∈ I j, p ∣ a)
        then h a * (a : ℂ) ^ (-s) else 0 := by
  classical
  have hbase_sum := summable_mult_cpow_neg hbnd hs
  -- Prove by induction on Jset
  induction Jset using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, mul_one, Finset.biUnion_empty, Finset.union_empty,
      Finset.notMem_empty, false_implies, implies_true, and_true]
    exact finite_euler_prod P_out hPout hh1 hhmul hbnd hs
  | insert j₀ J hj₀J ih =>
    have hI_j₀ : ∀ p ∈ I j₀, p.Prime := hI j₀ (Finset.mem_insert_self j₀ J)
    have hI_J : ∀ j ∈ J, ∀ p ∈ I j, p.Prime := fun j hj => hI j (Finset.mem_insert_of_mem hj)
    have hdisj_out_J : ∀ j ∈ J, Disjoint P_out (I j) := fun j hj => hdisj_out j (Finset.mem_insert_of_mem hj)
    have hdisj_I_J : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) :=
      fun j₁ h1 j₂ h2 hne => hdisj_I j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne
    have hdisj_j₀ : Disjoint (P_out ∪ J.biUnion I) (I j₀) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hdisj_out j₀ (Finset.mem_insert_self j₀ J), ?_⟩
      rw [Finset.disjoint_biUnion_left]
      intro j hj
      exact hdisj_I j (Finset.mem_insert_of_mem hj) j₀ (Finset.mem_insert_self j₀ J)
        (fun heq => hj₀J (heq ▸ hj))
    rw [Finset.prod_insert hj₀J, ← mul_assoc, mul_comm (∏ p ∈ P_out, _), mul_assoc,
        ih hI_J hdisj_out_J hdisj_I_J]
    -- Express (∏ p ∈ I j₀, (1 - g p)⁻¹) - 1 as tsum over b > 1 with prime factors in I j₀
    let fB : ℕ → ℂ := fun b =>
      if 1 < b ∧ (∀ p : ℕ, p.Prime → p ∣ b → p ∈ I j₀) then h b * (b : ℂ) ^ (-s) else 0
    have hfB_eq : (∏ p ∈ I j₀, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1 = ∑' b : ℕ, fB b := by
      rw [finite_euler_prod (I j₀) hI_j₀ hh1 hhmul hbnd hs]
      let fB0 : ℕ → ℂ := fun b =>
        if 1 ≤ b ∧ (∀ p : ℕ, p.Prime → p ∣ b → p ∈ I j₀) then h b * (b : ℂ) ^ (-s) else 0
      have hsum0 : Summable fB0 := by
        refine Summable.of_norm_bounded (g := fun a => ‖if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0‖) hbase_sum.norm fun a => ?_
        dsimp only [fB0]
        by_cases h1 : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ I j₀)
        · rw [if_pos h1, if_pos h1.1]
        · rw [if_neg h1, norm_zero]; exact norm_nonneg _
      have hsumB : Summable fB := by
        refine Summable.of_norm_bounded (g := fun a => ‖if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0‖) hbase_sum.norm fun a => ?_
        dsimp only [fB]
        by_cases h1 : 1 < a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ I j₀)
        · rw [if_pos h1, if_pos (Nat.le_of_lt h1.1)]
        · rw [if_neg h1, norm_zero]; exact norm_nonneg _
      have hsub : ∀ b : ℕ, fB0 b = (if b = 1 then (1 : ℂ) else 0) + fB b := by
        intro b
        by_cases hb1 : b = 1
        · subst hb1; simp [fB0, fB, hh1]
        · rw [if_neg hb1, zero_add]
          by_cases hle : 1 ≤ b
          · have hlt : 1 < b := lt_of_le_of_ne hle (Ne.symm hb1)
            simp [fB0, fB, hle, hlt]
          · have hlt : ¬ 1 < b := by omega
            simp [fB0, fB, hle, hlt]
      have htsum_eq : ∑' b : ℕ, fB0 b = 1 + ∑' b : ℕ, fB b := by
        calc ∑' b : ℕ, fB0 b
            = ∑' b : ℕ, ((if b = 1 then (1 : ℂ) else 0) + fB b) := tsum_congr hsub
          _ = (∑' b : ℕ, if b = 1 then (1 : ℂ) else 0) + ∑' b : ℕ, fB b :=
              (summable_of_ne_finset_zero (s := {1}) (fun b hb => by simp [Finset.mem_singleton.not.mp hb])).tsum_add hsumB
          _ = 1 + ∑' b : ℕ, fB b := by rw [tsum_ite_eq]
      rw [htsum_eq]; ring
    rw [hfB_eq]
    let fA : ℕ → ℂ := fun a =>
      if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_out ∪ J.biUnion I) ∧ (∀ j ∈ J, ∃ p ∈ I j, p ∣ a)
      then h a * (a : ℂ) ^ (-s) else 0
    have hsumA : Summable fA := by
      refine Summable.of_norm_bounded (g := fun a => ‖if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0‖) hbase_sum.norm fun a => ?_
      dsimp only [fA]
      by_cases h1 : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_out ∪ J.biUnion I) ∧ (∀ j ∈ J, ∃ p ∈ I j, p ∣ a)
      · rw [if_pos h1, if_pos h1.1]
      · rw [if_neg h1, norm_zero]; exact norm_nonneg _
    have hsumB : Summable fB := by
      refine Summable.of_norm_bounded (g := fun a => ‖if 1 ≤ a then h a * (a : ℂ) ^ (-s) else 0‖) hbase_sum.norm fun a => ?_
      dsimp only [fB]
      by_cases h1 : 1 < a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ I j₀)
      · rw [if_pos h1, if_pos (Nat.le_of_lt h1.1)]
      · rw [if_neg h1, norm_zero]; exact norm_nonneg _
    have hsumBA : Summable (fun p : ℕ × ℕ => fB p.1 * fA p.2) :=
      summable_prod_mul hsumB.norm hsumA.norm
    change (∑' b : ℕ, fB b) * (∑' a : ℕ, fA a) = _
    rw [hsumB.tsum_mul_tsum hsumA hsumBA]
    let fC : ℕ → ℂ := fun c =>
      if 1 ≤ c ∧ (∀ p : ℕ, p.Prime → p ∣ c → p ∈ P_out ∪ (insert j₀ J).biUnion I) ∧
          (∀ j ∈ insert j₀ J, ∃ p ∈ I j, p ∣ c)
      then h c * (c : ℂ) ^ (-s) else 0
    -- Bijection (b, a) ↦ b * a between supp(fB) × supp(fA) and supp(fC)
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun p => p.1.1 * p.1.2) ?_ ?_ ?_
    · -- Injective on support
      intro ⟨⟨b₁, a₁⟩, h1⟩ ⟨⟨b₂, a₂⟩, h2⟩ heq
      dsimp only at heq
      simp only [Function.mem_support, ne_eq] at h1 h2
      have hb1 : 1 < b₁ ∧ (∀ p : ℕ, p.Prime → p ∣ b₁ → p ∈ I j₀) := by
        by_contra hnot; apply h1; simp only [fB, if_neg hnot, zero_mul]
      have ha1 : 1 ≤ a₁ ∧ (∀ p : ℕ, p.Prime → p ∣ a₁ → p ∈ P_out ∪ J.biUnion I) ∧ (∀ j ∈ J, ∃ p ∈ I j, p ∣ a₁) := by
        by_contra hnot; apply h1; simp only [fA, if_neg hnot, mul_zero]
      have hb2 : 1 < b₂ ∧ (∀ p : ℕ, p.Prime → p ∣ b₂ → p ∈ I j₀) := by
        by_contra hnot; apply h2; simp only [fB, if_neg hnot, zero_mul]
      have ha2 : 1 ≤ a₂ ∧ (∀ p : ℕ, p.Prime → p ∣ a₂ → p ∈ P_out ∪ J.biUnion I) ∧ (∀ j ∈ J, ∃ p ∈ I j, p ∣ a₂) := by
        by_contra hnot; apply h2; simp only [fA, if_neg hnot, mul_zero]
      have hcop1 : Nat.Coprime b₁ a₁ := by
        refine Nat.coprime_of_dvd fun p hp hpb hpa => ?_
        exact Finset.disjoint_left.mp hdisj_j₀ (ha1.2.1 p hp hpa) (hb1.2 p hp hpb)
      have hcop2 : Nat.Coprime b₂ a₂ := by
        refine Nat.coprime_of_dvd fun p hp hpb hpa => ?_
        exact Finset.disjoint_left.mp hdisj_j₀ (ha2.2.1 p hp hpa) (hb2.2 p hp hpb)
      have hcop_b1a2 : Nat.Coprime b₁ a₂ := by
        refine Nat.coprime_of_dvd fun p hp hpb hpa => ?_
        exact Finset.disjoint_left.mp hdisj_j₀ (ha2.2.1 p hp hpa) (hb1.2 p hp hpb)
      have hcop_b2a1 : Nat.Coprime b₂ a₁ := by
        refine Nat.coprime_of_dvd fun p hp hpb hpa => ?_
        exact Finset.disjoint_left.mp hdisj_j₀ (ha1.2.1 p hp hpa) (hb2.2 p hp hpb)
      have hb1_dvd : b₁ ∣ b₂ := hcop_b1a2.dvd_of_dvd_mul_right ⟨a₁, heq.symm⟩
      have hb2_dvd : b₂ ∣ b₁ := hcop_b2a1.dvd_of_dvd_mul_right ⟨a₂, heq⟩
      have hb_eq : b₁ = b₂ := Nat.dvd_antisymm hb1_dvd hb2_dvd
      subst hb_eq
      have ha_eq : a₁ = a₂ := Nat.eq_of_mul_eq_mul_left (by omega) heq
      exact Subtype.ext (Prod.ext rfl ha_eq)
    · -- Surjective onto support of fC
      intro c hc
      simp only [Function.mem_support, ne_eq] at hc
      have hc_ok : 1 ≤ c ∧ (∀ p : ℕ, p.Prime → p ∣ c → p ∈ P_out ∪ (insert j₀ J).biUnion I) ∧
          (∀ j ∈ insert j₀ J, ∃ p ∈ I j, p ∣ c) := by
        by_contra hnot; exact hc (if_neg hnot)
      let b : ℕ := ∏ p ∈ c.primeFactors.filter (fun p => p ∈ I j₀), p ^ (c.factorization p)
      let a : ℕ := ∏ p ∈ c.primeFactors.filter (fun p => p ∉ I j₀), p ^ (c.factorization p)
      have hba : b * a = c := by
        simp only [b, a]
        rw [Finset.prod_filter_mul_prod_filter_not]
        exact Nat.prod_factorization_pow_eq_self (by omega)
      have hb_pos : 0 < b := Finset.prod_pos fun p hp =>
        pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _
      have ha_pos : 0 < a := Finset.prod_pos fun p hp =>
        pow_pos (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos _
      have hb_gt1 : 1 < b := by
        obtain ⟨p₀, hp₀I, hp₀c⟩ := hc_ok.2.2 j₀ (Finset.mem_insert_self j₀ J)
        have hp₀_prime : p₀.Prime := hI_j₀ p₀ hp₀I
        have hp₀_mem : p₀ ∈ c.primeFactors.filter (fun p => p ∈ I j₀) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀c, by omega⟩, hp₀I⟩
        have hfac_pos : 1 ≤ c.factorization p₀ :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp₀_mem).1 |> fun h =>
            Nat.support_factorization c ▸ Nat.mem_primeFactors.mpr h))
        have hdvd_b : p₀ ^ c.factorization p₀ ∣ b := Finset.dvd_prod_of_mem _ hp₀_mem
        have hle : p₀ ^ c.factorization p₀ ≤ b := Nat.le_of_dvd hb_pos hdvd_b
        have h1 : 1 < p₀ ^ c.factorization p₀ := one_lt_pow₀ hp₀_prime.one_lt (by omega)
        omega
      have hb_primes : ∀ p : ℕ, p.Prime → p ∣ b → p ∈ I j₀ := by
        intro p hp hpb
        obtain ⟨q, hq, hpq⟩ := hp.prime.dvd_finset_prod_iff _ |>.mp hpb
        have hqp : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
        have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
        rw [heq]; exact (Finset.mem_filter.mp hq).2
      have ha_primes : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_out ∪ J.biUnion I := by
        intro p hp hpa
        obtain ⟨q, hq, hpq⟩ := hp.prime.dvd_finset_prod_iff _ |>.mp hpa
        have hqp : q.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
        have heq := (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
        have hp_notI : p ∉ I j₀ := heq ▸ (Finset.mem_filter.mp hq).2
        have hpc : p ∣ c := hba ▸ dvd_mul_of_dvd_right hpa b
        have hmem := hc_ok.2.1 p hp hpc
        rw [Finset.biUnion_insert, Finset.mem_union, Finset.mem_union] at hmem
        rcases hmem with hp_out | hp_j₀ | hp_J
        · exact Finset.mem_union_left _ hp_out
        · exact absurd hp_j₀ hp_notI
        · exact Finset.mem_union_right _ hp_J
      have ha_J : ∀ j ∈ J, ∃ p ∈ I j, p ∣ a := by
        intro j hj
        obtain ⟨p, hpI, hpc⟩ := hc_ok.2.2 j (Finset.mem_insert_of_mem hj)
        have hpp : p.Prime := hI_J j hj p hpI
        have hp_notj₀ : p ∉ I j₀ := fun h =>
          Finset.disjoint_left.mp (hdisj_I j (Finset.mem_insert_of_mem hj) j₀
            (Finset.mem_insert_self j₀ J) (fun heq => hj₀J (heq ▸ hj))) hpI h
        have hpa : p ∣ a := by
          rcases hpp.dvd_mul.mp (hba.symm ▸ hpc) with hpb | hpa
          · exact absurd (hb_primes p hpp hpb) hp_notj₀
          · exact hpa
        exact ⟨p, hpI, hpa⟩
      have hmem : (b, a) ∈ Function.support (fun p : ℕ × ℕ => fB p.1 * fA p.2) := by
        simp only [Function.mem_support, ne_eq]
        intro hzero
        apply hc
        have hb_ok : 1 < b ∧ (∀ p : ℕ, p.Prime → p ∣ b → p ∈ I j₀) := ⟨hb_gt1, hb_primes⟩
        have ha_ok : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_out ∪ J.biUnion I) ∧ (∀ j ∈ J, ∃ p ∈ I j, p ∣ a) :=
          ⟨ha_pos, ha_primes, ha_J⟩
        have hval : fC c = fB b * fA a := by
          simp only [fC, if_pos hc_ok, fB, if_pos hb_ok, fA, if_pos ha_ok]
          rw [← hba, hhmul, cpow_neg_mul_nat (by omega) ha_pos]; ring
        change fC c = 0
        rw [hval]; exact hzero
      exact ⟨⟨(b, a), hmem⟩, hba⟩
    · -- Pointwise value match on support
      rintro ⟨⟨b, a⟩, hba⟩
      dsimp only
      simp only [Function.mem_support, ne_eq] at hba
      have hb : 1 < b ∧ (∀ p : ℕ, p.Prime → p ∣ b → p ∈ I j₀) := by
        by_contra hnot; apply hba; simp only [fB, if_neg hnot, zero_mul]
      have ha : 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ P_out ∪ J.biUnion I) ∧ (∀ j ∈ J, ∃ p ∈ I j, p ∣ a) := by
        by_contra hnot; apply hba; simp only [fA, if_neg hnot, mul_zero]
      have hc_ok : 1 ≤ b * a ∧ (∀ p : ℕ, p.Prime → p ∣ b * a → p ∈ P_out ∪ (insert j₀ J).biUnion I) ∧
          (∀ j ∈ insert j₀ J, ∃ p ∈ I j, p ∣ b * a) := by
        refine ⟨Nat.mul_pos (by omega) ha.1, ?_, ?_⟩
        · intro p hp hpba
          rw [Finset.biUnion_insert, Finset.mem_union, Finset.mem_union]
          rcases hp.dvd_mul.mp hpba with hpb | hpa
          · exact Or.inr (Or.inl (hb.2 p hp hpb))
          · rcases Finset.mem_union.mp (ha.2.1 p hp hpa) with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjJ
          · obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
            exact ⟨p, hb.2 p hp hpb, dvd_mul_of_dvd_left hpb a⟩
          · obtain ⟨p, hpI, hpa⟩ := ha.2.2 j hjJ
            exact ⟨p, hpI, dvd_mul_of_dvd_right hpa b⟩
      simp only [fC, if_pos hc_ok, fB, if_pos hb, fA, if_pos ha]
      rw [hhmul, cpow_neg_mul_nat (by omega) ha.1]; ring

private lemma norm_inv_one_sub_le_exp_large {z : ℂ} (hz : ‖z‖ ≤ 1 / 10) :
    ‖(1 - z)⁻¹‖ ≤ Real.exp (z.re + 2 * ‖z‖ ^ 2) := by
  have h1z_pos : 0 < ‖1 - z‖ := by
    have h1 : 1 - ‖z‖ ≤ ‖1 - z‖ := by
      have := norm_sub_norm_le (1 : ℂ) z; simpa using this
    linarith
  rw [norm_inv, inv_le_iff_one_le_mul₀ h1z_pos]
  -- Enough to prove 1 ≤ ‖1 - z‖ ^ 2 * exp (2 * z.re + 4 * ‖z‖ ^ 2)
  have hsq : 1 ≤ ‖1 - z‖ ^ 2 * Real.exp (2 * z.re + 4 * ‖z‖ ^ 2) := by
    rw [show Real.exp (2 * z.re + 4 * ‖z‖ ^ 2) = (Real.exp (-(2 * z.re + 4 * ‖z‖ ^ 2)))⁻¹ by
      rw [Real.exp_neg, inv_inv], ← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    set t : ℝ := -(2 * z.re + 4 * ‖z‖ ^ 2)
    have hx : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have ht_abs : |t| ≤ 1 := by
      simp only [t, abs_neg]
      calc |2 * z.re + 4 * ‖z‖ ^ 2| ≤ |2 * z.re| + |4 * ‖z‖ ^ 2| := abs_add_le _ _
        _ = 2 * |z.re| + 4 * ‖z‖ ^ 2 := by rw [abs_mul, abs_mul]; simp [abs_of_nonneg (sq_nonneg ‖z‖)]
        _ ≤ 2 * (1 / 10) + 4 * (1 / 10) ^ 2 := by nlinarith [norm_nonneg z]
        _ ≤ 1 := by norm_num
    have hbound := Real.exp_bound ht_abs (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hbound
    have h3 : (3 : ℕ).factorial = 6 := by decide
    rw [h3] at hbound
    have hexp_le : Real.exp t ≤ 1 + t + t ^ 2 / 2 + |t| ^ 3 := by
      have h1 := (abs_le.mp hbound).2
      have h2 : |t| ^ 3 * (((3 : ℕ).succ : ℝ) / ((6 : ℝ) * 3)) ≤ |t| ^ 3 := by
        have : (((3 : ℕ).succ : ℝ) / ((6 : ℝ) * 3)) ≤ 1 := by norm_num
        nlinarith [pow_nonneg (abs_nonneg t) 3]
      linarith
    have hnorm1z : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp; ring
    have habs_t : |t| ≤ (12 / 5 : ℝ) * ‖z‖ := by
      simp only [t, abs_neg]
      calc |2 * z.re + 4 * ‖z‖ ^ 2| ≤ 2 * |z.re| + 4 * ‖z‖ ^ 2 := by
              have := abs_add_le (2 * z.re) (4 * ‖z‖ ^ 2)
              rw [abs_mul, abs_mul] at this
              simpa [abs_of_nonneg (sq_nonneg ‖z‖)] using this
        _ ≤ 2 * ‖z‖ + 4 * (1 / 10) * ‖z‖ := by nlinarith [norm_nonneg z]
        _ = (12 / 5 : ℝ) * ‖z‖ := by ring
    have ht2 : t ^ 2 ≤ (144 / 25 : ℝ) * ‖z‖ ^ 2 := by
      have : |t| ^ 2 ≤ ((12 / 5 : ℝ) * ‖z‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) habs_t 2
      rw [sq_abs] at this; linarith
    have ht3 : |t| ^ 3 ≤ (1728 / 1250 : ℝ) * ‖z‖ ^ 2 := by
      have h1 : |t| ^ 3 ≤ ((12 / 5 : ℝ) * ‖z‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg t) habs_t 3
      have h2 : ‖z‖ ^ 3 ≤ (1 / 10 : ℝ) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖, norm_nonneg z]
      nlinarith
    rw [hnorm1z]
    simp only [t] at hexp_le
    nlinarith [sq_nonneg ‖z‖]
  have hsq2 : 1 ^ 2 ≤ (‖1 - z‖ * Real.exp (z.re + 2 * ‖z‖ ^ 2)) ^ 2 := by
    have : (‖1 - z‖ * Real.exp (z.re + 2 * ‖z‖ ^ 2)) ^ 2 =
        ‖1 - z‖ ^ 2 * Real.exp (2 * z.re + 4 * ‖z‖ ^ 2) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
    linarith
  nlinarith [mul_nonneg h1z_pos.le (Real.exp_pos (z.re + 2 * ‖z‖ ^ 2)).le]

private lemma exp_convex_hull_bound {D S : ℝ} (hD0 : 0 ≤ D) (hD2S : D ≤ 2 * S) :
    Real.exp (-D) + Real.exp (-S) ≤ (1 + Real.exp (-S)) * Real.exp (-D / 2) := by
  have hu1 : 0 ≤ 1 - Real.exp (-D / 2) := by
    have : Real.exp (-D / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hu2 : 0 ≤ 1 - Real.exp (D / 2 - S) := by
    have : Real.exp (D / 2 - S) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hprod : 0 ≤ (1 - Real.exp (-D / 2)) * (1 - Real.exp (D / 2 - S)) := mul_nonneg hu1 hu2
  have hmul_exp : Real.exp (-D / 2) * Real.exp (D / 2 - S) = Real.exp (-S) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-D / 2) + Real.exp (D / 2 - S) ≤ 1 + Real.exp (-S) := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-D / 2)).le
  have h3 : Real.exp (-D / 2) * Real.exp (-D / 2) = Real.exp (-D) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (D / 2 - S) * Real.exp (-D / 2) = Real.exp (-S) := by
    rw [← Real.exp_add]; congr 1; ring
  linarith

private lemma sum_inv_sq_le_two (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
  -- Compare with telescoping ∑_{k=2}^M 1/(k*(k-1)) ≤ 1
  by_cases hne : S.Nonempty
  · set M := S.max' hne
    have hsub : S ⊆ Finset.Icc 2 M := fun p hp =>
      Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ p ∈ Finset.Icc 2 M, (1 : ℝ) / (p : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ p ∈ Finset.Icc 2 M, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_Icc] at hp
          have hp1 : 0 < (p - 1 : ℕ) := by omega
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hp1
          have hsub_eq : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ) =
              1 / (((p - 1 : ℕ) : ℝ) * (p : ℝ)) := by
            have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
            rw [hcast]; field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]; ring
          rw [hsub_eq]
          apply one_div_le_one_div_of_le (by positivity)
          have hle : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
          nlinarith
      _ ≤ 1 := by
          have htel : ∀ N : ℕ, 1 ≤ N →
              ∑ p ∈ Finset.Icc 2 N, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / (p : ℝ)) = 1 - 1 / (N : ℝ) := by
            intro N hN
            induction N with
            | zero => omega
            | succ m ih =>
              by_cases hm : m = 0
              · subst hm; simp
              · have hm1 : 1 ≤ m := by omega
                have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih hm1]
                simp
          have hM1 : 1 ≤ M := by
            obtain ⟨p, hp⟩ := hne
            have := hS p hp; have := Finset.le_max' S p hp; omega
          rw [htel M hM1]
          have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
          linarith
      _ ≤ 2 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma sum_rpow_neg_9_5_le (J : Finset ℕ) (hJ : ∀ j ∈ J, 2 ≤ j) :
    ∑ j ∈ J, (j : ℝ) ^ (-(9 / 5 : ℝ)) ≤ 3 := by
  by_cases hne : J.Nonempty
  · set M := J.max' hne
    have hsub : J ⊆ Finset.Icc 2 M := fun j hj =>
      Finset.mem_Icc.mpr ⟨hJ j hj, Finset.le_max' J j hj⟩
    have hstep : ∀ k : ℕ, 2 ≤ k → (k : ℝ) ^ (-(9 / 5 : ℝ)) ≤
        (5 / 4 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) - (k : ℝ) ^ (-(4 / 5 : ℝ))) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hint : IntervalIntegrable (fun x : ℝ => x ^ (-(9 / 5 : ℝ))) MeasureTheory.volume
          ((k - 1 : ℕ) : ℝ) (k : ℝ) := by
        refine (ContinuousOn.intervalIntegrable ?_)
        intro x hx
        rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le k 1)] at hx
        exact (Real.continuousAt_rpow_const x (-(9 / 5 : ℝ)) (Or.inl (by linarith [hx.1]))).continuousWithinAt
      have h1 : (k : ℝ) ^ (-(9 / 5 : ℝ)) ≤
          ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(9 / 5 : ℝ)) := by
        have hconst : (k : ℝ) ^ (-(9 / 5 : ℝ)) =
            ∫ _ in ((k - 1 : ℕ) : ℝ)..(k : ℝ), (k : ℝ) ^ (-(9 / 5 : ℝ)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hk_cast]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.sub_le k 1)
          intervalIntegrable_const hint fun x hx => ?_
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1, hk1]) hx.2 (by norm_num)
      have h2 : ∫ x in ((k - 1 : ℕ) : ℝ)..(k : ℝ), x ^ (-(9 / 5 : ℝ)) =
          (5 / 4 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) - (k : ℝ) ^ (-(4 / 5 : ℝ))) := by
        rw [integral_rpow (Or.inr ⟨by norm_num, fun h0 => by
          rw [Set.uIcc_of_le (by exact_mod_cast Nat.sub_le k 1)] at h0; linarith [h0.1, hk1]⟩)]
        norm_num; ring
      linarith
    have htel : ∀ N : ℕ, 1 ≤ N →
        ∑ k ∈ Finset.Icc 2 N, (((k - 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) - (k : ℝ) ^ (-(4 / 5 : ℝ))) =
          1 - (N : ℝ) ^ (-(4 / 5 : ℝ)) := by
      intro N hN
      induction N with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := by omega
          have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih hm1]
          simp
    have hM1 : 1 ≤ M := by
      obtain ⟨j, hj⟩ := hne; have := hJ j hj; have := Finset.le_max' J j hj; omega
    calc ∑ j ∈ J, (j : ℝ) ^ (-(9 / 5 : ℝ))
        ≤ ∑ j ∈ Finset.Icc 2 M, (j : ℝ) ^ (-(9 / 5 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ ∑ k ∈ Finset.Icc 2 M,
            (5 / 4 : ℝ) * (((k - 1 : ℕ) : ℝ) ^ (-(4 / 5 : ℝ)) - (k : ℝ) ^ (-(4 / 5 : ℝ))) :=
          Finset.sum_le_sum fun k hk => hstep k (Finset.mem_Icc.mp hk).1
      _ = (5 / 4 : ℝ) * (1 - (M : ℝ) ^ (-(4 / 5 : ℝ))) := by rw [← Finset.mul_sum, htel M hM1]
      _ ≤ 3 := by
          have : 0 ≤ (M : ℝ) ^ (-(4 / 5 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp


/-! ### Part 3: Proof of `OMA.solution` (`Y`-smooth Euler-product bound `H1`) -/

private lemma abs_re_mul_exp_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (t r : ℝ) :
    |(z * Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))).re| ≤ 1 := by
  calc |(z * Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))).re|
      ≤ ‖z * Complex.exp (-Complex.I * (t : ℂ) * (r : ℂ))‖ := Complex.abs_re_le_norm _
    _ = ‖z‖ * Real.exp (-Complex.I * (t : ℂ) * (r : ℂ)).re := by rw [norm_mul, Complex.norm_exp]
    _ ≤ 1 := by
        have hre0 : (-Complex.I * (t : ℂ) * (r : ℂ)).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        rw [hre0, Real.exp_zero, mul_one]; exact hz

private lemma mertens_upper_Icc (Y : ℝ) (hY : Real.exp 100 ≤ Y) :
    ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log Y) + 250 := by
  set N := ⌊Y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by
    have : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    push_cast; linarith)
  have hmert := (abs_le.mp (mertens_second_Ioc_nat le_rfl hN2)).2
  have hPset_eq : (Finset.Icc 1 N).filter Nat.Prime = insert 2 ((Finset.Ioc 2 N).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · exact Or.inr ⟨⟨by have := hp.two_le; omega, h2⟩, hp⟩
    · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨by norm_num, hN2⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hsum_Pset : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      1 / 2 + ∑ p ∈ (Finset.Ioc 2 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [hPset_eq, Finset.sum_insert (by simp)]; norm_num
  have hlogN : Real.log (N : ℝ) ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (Nat.floor_le (by linarith [Real.exp_pos 100]))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_div : Real.log (Real.log (N : ℝ) / Real.log 2) ≤ Real.log (Real.log Y) + 1 := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    rw [Real.log_div hlogN_pos.ne' (by linarith)]
    have h1 : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log Y) := Real.log_le_log hlogN_pos hlogN
    have h2 : -1 ≤ Real.log (Real.log 2) := by
      have h3 : Real.exp (-1) ≤ Real.log 2 := by
        have : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
        linarith
      have := Real.log_le_log (Real.exp_pos (-1)) h3
      rwa [Real.log_exp] at this
    linarith
  have h160 : 160 / Real.log 2 ≤ 240 := by
    rw [div_le_iff₀ (by linarith)]; linarith [Real.log_two_gt_d9]
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast2] at hmert
  linarith

private lemma prod_euler_inv_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℂ) (s : ℂ) (hgp_norm : ∀ p : ℕ, p.Prime → ‖h p * (p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ)) :
    ‖∏ p ∈ P, (1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      256 * Real.exp (∑ p ∈ P, (h p * (p : ℂ) ^ (-s)).re +
        2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
  rw [norm_prod]
  let P_small := P.filter (fun p => p < 11)
  let P_big := P.filter (fun p => ¬ p < 11)
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 11)]
  have hsmall_le : ∏ p ∈ P_small, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      256 * Real.exp (∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re) := by
    have hcard : P_small.card ≤ 4 := by
      have hsub : P_small ⊆ {2, 3, 5, 7} := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have hpp : p.Prime := hP p h1.1
        have hlt : p < 11 := h1.2
        have h2 : 2 ≤ p := hpp.two_le
        interval_cases p <;> first | (simp; done) | (exfalso; exact absurd hpp (by decide))
      exact (Finset.card_le_card hsub).trans (by decide)
    have hfac : ∀ p ∈ P_small, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
        4 * Real.exp ((h p * (p : ℂ) ^ (-s)).re) := by
      intro p hp
      have hpp : p.Prime := hP p (Finset.mem_filter.mp hp).1
      have hn : ‖h p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 :=
        (hgp_norm p hpp).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hpp.two_le))
      have hinv_le : ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤ 2 := by
        rw [norm_inv]
        have hlow : 1 / 2 ≤ ‖1 - h p * (p : ℂ) ^ (-s)‖ := by
          have := norm_sub_norm_le (1 : ℂ) (h p * (p : ℂ) ^ (-s))
          rw [norm_one] at this; linarith
        calc ‖1 - h p * (p : ℂ) ^ (-s)‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
          _ = 2 := by norm_num
      have hexp_ge : 1 / 2 ≤ Real.exp ((h p * (p : ℂ) ^ (-s)).re) := by
        have hre_ge : -(1 / 2 : ℝ) ≤ (h p * (p : ℂ) ^ (-s)).re := by
          have := (abs_le.mp (Complex.abs_re_le_norm (h p * (p : ℂ) ^ (-s)) |>.trans hn)).1
          linarith
        have h1 : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp ((h p * (p : ℂ) ^ (-s)).re) :=
          Real.exp_le_exp.mpr hre_ge
        have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        linarith
      linarith
    calc ∏ p ∈ P_small, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖
        ≤ ∏ p ∈ P_small, (4 * Real.exp ((h p * (p : ℂ) ^ (-s)).re)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
      _ = (4 : ℝ) ^ P_small.card * Real.exp (∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
      _ ≤ (4 : ℝ) ^ (4 : ℕ) * Real.exp (∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact pow_le_pow_right₀ (by norm_num) hcard
      _ = 256 * Real.exp (∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re) := by norm_num
  have hbig_le : ∏ p ∈ P_big, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      Real.exp (∑ p ∈ P_big, (h p * (p : ℂ) ^ (-s)).re + 2 * ∑ p ∈ P_big, (1 : ℝ) / (p : ℝ) ^ 2) := by
    have hfac : ∀ p ∈ P_big, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
        Real.exp ((h p * (p : ℂ) ^ (-s)).re + 2 * (1 / (p : ℝ) ^ 2)) := by
      intro p hp
      have hpp : p.Prime := hP p (Finset.mem_filter.mp hp).1
      have hp11 : 11 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
      have hn10 : ‖h p * (p : ℂ) ^ (-s)‖ ≤ 1 / 10 :=
        (hgp_norm p hpp).trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 10 ≤ p)))
      have h1 := norm_inv_one_sub_le_exp_large hn10
      have hsq : ‖h p * (p : ℂ) ^ (-s)‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hgp_norm p hpp) 2
        rwa [one_div_pow] at this
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    calc ∏ p ∈ P_big, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖
        ≤ ∏ p ∈ P_big, Real.exp ((h p * (p : ℂ) ^ (-s)).re + 2 * (1 / (p : ℝ) ^ 2)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
      _ = Real.exp (∑ p ∈ P_big, ((h p * (p : ℂ) ^ (-s)).re + 2 * (1 / (p : ℝ) ^ 2))) := by
          rw [← Real.exp_sum]
      _ = Real.exp (∑ p ∈ P_big, (h p * (p : ℂ) ^ (-s)).re + 2 * ∑ p ∈ P_big, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_re : (∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re) +
      (∑ p ∈ P_big, (h p * (p : ℂ) ^ (-s)).re) = ∑ p ∈ P, (h p * (p : ℂ) ^ (-s)).re :=
    Finset.sum_filter_add_sum_filter_not P (fun p => p < 11) _
  have hsum_sq : ∑ p ∈ P_big, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  calc (∏ p ∈ P_small, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖) * (∏ p ∈ P_big, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖)
      ≤ (256 * Real.exp (∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re)) *
        Real.exp (∑ p ∈ P_big, (h p * (p : ℂ) ^ (-s)).re + 2 * ∑ p ∈ P_big, (1 : ℝ) / (p : ℝ) ^ 2) :=
        mul_le_mul hsmall_le hbig_le (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = 256 * Real.exp ((∑ p ∈ P_small, (h p * (p : ℂ) ^ (-s)).re) +
          (∑ p ∈ P_big, (h p * (p : ℂ) ^ (-s)).re) + 2 * ∑ p ∈ P_big, (1 : ℝ) / (p : ℝ) ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 256 * Real.exp (∑ p ∈ P, (h p * (p : ℂ) ^ (-s)).re +
          2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) := by
        rw [hsum_re]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

private lemma block_Ej_bound (Ij : Finset ℕ) (hIj : ∀ p ∈ Ij, p.Prime ∧ (11 : ℝ) ≤ (p : ℝ))
    (h : ℕ → ℂ) (hhbnd : ∀ n, ‖h n‖ ≤ 1) (σ τ : ℝ) (s : ℂ)
    (hgp_re : ∀ p : ℕ, p.Prime →
      (h p * (p : ℂ) ^ (-s)).re =
        (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ))
    (hgp_norm : ∀ p : ℕ, p.Prime → ‖h p * (p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ)) :
    let Sj : ℝ := ∑ p ∈ Ij, (p : ℝ) ^ (-σ)
    let Dj : ℝ := ∑ p ∈ Ij,
      (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ)
    ‖(∏ p ∈ Ij, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1‖ ≤
      Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) *
        (1 + Real.exp (-Sj)) * Real.exp (Sj - Dj / 2) := by
  intro Sj Dj
  have hEj_norm : ‖∏ p ∈ Ij, (1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) * Real.exp (Sj - Dj) := by
    rw [norm_prod]
    have hfac : ∀ p ∈ Ij, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
        Real.exp ((h p * (p : ℂ) ^ (-s)).re + 2 * (1 / (p : ℝ) ^ 2)) := by
      intro p hp
      have ⟨hpp, hp11⟩ := hIj p hp
      have hn10 : ‖h p * (p : ℂ) ^ (-s)‖ ≤ 1 / 10 :=
        (hgp_norm p hpp).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have hsq : ‖h p * (p : ℂ) ^ (-s)‖ ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hgp_norm p hpp) 2
        rwa [one_div_pow] at this
      exact (norm_inv_one_sub_le_exp_large hn10).trans (Real.exp_le_exp.mpr (by linarith))
    have hsum_re : ∑ p ∈ Ij, (h p * (p : ℂ) ^ (-s)).re = Sj - Dj := by
      simp only [Sj, Dj, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hgp_re p (hIj p hp).1]; ring
    calc ∏ p ∈ Ij, ‖(1 - h p * (p : ℂ) ^ (-s))⁻¹‖
        ≤ ∏ p ∈ Ij, Real.exp ((h p * (p : ℂ) ^ (-s)).re + 2 * (1 / (p : ℝ) ^ 2)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
      _ = Real.exp (∑ p ∈ Ij, ((h p * (p : ℂ) ^ (-s)).re + 2 * (1 / (p : ℝ) ^ 2))) := by rw [← Real.exp_sum]
      _ = Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) * Real.exp (Sj - Dj) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_re, ← Real.exp_add]; congr 1; ring
  have hDj0 : 0 ≤ Dj := Finset.sum_nonneg fun p _ =>
    mul_nonneg (by linarith [(abs_le.mp (abs_re_mul_exp_le_one (hhbnd p) τ (Real.log (p : ℝ)))).2])
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hDj2S : Dj ≤ 2 * Sj := by
    simp only [Dj, Sj, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hre : -1 ≤ (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re :=
      (abs_le.mp (abs_re_mul_exp_le_one (hhbnd p) τ (Real.log (p : ℝ)))).1
    have hrp : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg p) (-σ)
    nlinarith only [hre, hrp]
  have hsq_nn : 0 ≤ 2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => by positivity)
  have hexp_sq_ge1 : 1 ≤ Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) := Real.one_le_exp hsq_nn
  have hconv := exp_convex_hull_bound hDj0 hDj2S
  calc ‖(∏ p ∈ Ij, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1‖
      ≤ ‖∏ p ∈ Ij, (1 - h p * (p : ℂ) ^ (-s))⁻¹‖ + 1 := by
        simpa [norm_one] using norm_sub_le (∏ p ∈ Ij, (1 - h p * (p : ℂ) ^ (-s))⁻¹) 1
    _ ≤ Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) * Real.exp (Sj - Dj) +
          Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) * 1 := by linarith
    _ = Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) * Real.exp Sj *
          (Real.exp (-Dj) + Real.exp (-Sj)) := by
        have h1 : Real.exp Sj * Real.exp (-Dj) = Real.exp (Sj - Dj) := by
          rw [← Real.exp_add, sub_eq_add_neg]
        have h2 : Real.exp Sj * Real.exp (-Sj) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
    _ ≤ Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) * Real.exp Sj *
          ((1 + Real.exp (-Sj)) * Real.exp (-Dj / 2)) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = Real.exp (2 * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ^ 2) *
          (1 + Real.exp (-Sj)) * Real.exp (Sj - Dj / 2) := by
        have h3 : Real.exp Sj * Real.exp (-Dj / 2) = Real.exp (Sj - Dj / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [← h3]; ring

private lemma block_one_add_exp_neg_Sj_le
    {j : ℕ} (hj2 : 2 ≤ j) {P₁ Q₁ Y Pj Qj : ℝ}
    (hP₁ : Real.exp 100 ≤ P₁) (hP₁Q₁ : P₁ ≤ Q₁)
    (hPj_ge : Real.exp 100 ≤ Pj) (hPj_le_Qj : Pj ≤ Qj) (hQjY : Qj ≤ Y)
    (hlogP_eq : Real.log Pj = (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    (hlogQ_eq : Real.log Qj = (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    {Ij : Finset ℕ}
    (hIj_sub : ∀ p : ℕ, p.Prime → Pj ≤ (p : ℝ) → (p : ℝ) ≤ Qj → (p : ℝ) ≤ Y → p ∈ Ij)
    {Sj : ℝ} (hSj_ge_sum : (9 / 10 : ℝ) * ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) ≤ Sj) :
    1 + Real.exp (-Sj) ≤ Real.exp (Real.exp 4 * (j : ℝ) ^ (-(9 / 5 : ℝ))) := by
  have hQj_ge : Real.exp 100 ≤ Qj := hPj_ge.trans hPj_le_Qj
  have hlogP₁_ge : 100 ≤ Real.log P₁ := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hP₁
  have hlogQ₁_ge : 100 ≤ Real.log Q₁ := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) (hP₁.trans hP₁Q₁)
  set a := ⌊Pj⌋₊
  set b := ⌊Qj⌋₊
  have ha2 : 2 ≤ a := Nat.le_floor (by
    have : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    push_cast; linarith)
  have hab : a ≤ b := Nat.floor_mono hPj_le_Qj
  have hsub_I : (Finset.Ioc a b).filter Nat.Prime ⊆ Ij := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hlo : Pj ≤ (p : ℝ) := by
      have h1 : Pj < (a : ℝ) + 1 := Nat.lt_floor_add_one Pj
      have h2 : (a : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      linarith
    have hhi : (p : ℝ) ≤ Qj := (Nat.le_floor_iff (by linarith [Real.exp_pos 100])).mp hp.1.2
    exact hIj_sub p hp.2 hlo hhi (hhi.trans hQjY)
  have hmert := (abs_le.mp (mertens_second_Ioc_nat ha2 hab)).1
  have hsum_inv_ge : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) - 160 / Real.log (a : ℝ) ≤
      ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) := by
    have h1 : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ Ij, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun _ _ _ => by positivity
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hlog_a_le : Real.log (a : ℝ) ≤ Real.log Pj :=
    Real.log_le_log ha_pos (Nat.floor_le (by linarith [Real.exp_pos 100]))
  have hlog_a_ge : 50 ≤ Real.log (a : ℝ) := by
    have h1 : Pj / 2 ≤ (a : ℝ) := by
      have h2 : Pj < (a : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (100 : ℝ) ≤ Pj := by linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith
    have h2 : Real.log (Pj / 2) ≤ Real.log (a : ℝ) := Real.log_le_log (by linarith [Real.exp_pos 100]) h1
    rw [Real.log_div (by linarith [Real.exp_pos 100]) (by norm_num)] at h2
    have h3 : 100 ≤ Real.log Pj := by
      rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hPj_ge
    have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog_b_ge : (1 / 2 : ℝ) * Real.log Qj ≤ Real.log (b : ℝ) := by
    have h1 : Qj / 2 ≤ (b : ℝ) := by
      have h2 : Qj < (b : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (100 : ℝ) ≤ Qj := by linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith
    have h2 : Real.log (Qj / 2) ≤ Real.log (b : ℝ) := Real.log_le_log (by linarith [Real.exp_pos 100]) h1
    rw [Real.log_div (by linarith [Real.exp_pos 100]) (by norm_num)] at h2
    have h3 : 100 ≤ Real.log Qj := by
      rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hQj_ge
    have h4 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hratio : (1 / 2 : ℝ) * (j : ℝ) ^ 2 ≤ Real.log (b : ℝ) / Real.log (a : ℝ) := by
    have hratio_exact : (j : ℝ) ^ 2 ≤ Real.log Qj / Real.log Pj := by
      rw [hlogQ_eq, hlogP_eq, le_div_iff₀ (by positivity)]
      have hq : Real.log Q₁ ^ j = Real.log Q₁ ^ (j - 1) * Real.log Q₁ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
      have hpow : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * j) := by
        rw [← pow_add]; congr 1; omega
      rw [hq, hpow]
      have hlogPQ : Real.log P₁ ≤ Real.log Q₁ := Real.log_le_log (by linarith [Real.exp_pos 100]) hP₁Q₁
      nlinarith [show 0 < (j : ℝ) ^ 2 * (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) by positivity]
    calc (1 / 2 : ℝ) * (j : ℝ) ^ 2
        ≤ (1 / 2 : ℝ) * (Real.log Qj / Real.log Pj) :=
          mul_le_mul_of_nonneg_left hratio_exact (by norm_num)
      _ = ((1 / 2 : ℝ) * Real.log Qj) / Real.log Pj := by ring
      _ ≤ Real.log (b : ℝ) / Real.log (a : ℝ) :=
          div_le_div₀ (by positivity) hlog_b_ge (by linarith) hlog_a_le
  have hlog_ratio : 2 * Real.log (j : ℝ) - 1 ≤ Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
    have h1 := Real.log_le_log (by positivity : 0 < (1 / 2 : ℝ) * (j : ℝ) ^ 2) hratio
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, one_div, Real.log_inv] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast at h1; linarith
  have h160 : 160 / Real.log (a : ℝ) ≤ 160 / 50 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlog_a_ge
  have hSj_ge : (9 / 5 : ℝ) * Real.log (j : ℝ) - 4 ≤ Sj := by linarith
  have hexp_Sj : Real.exp (-Sj) ≤ Real.exp 4 * (j : ℝ) ^ (-(9 / 5 : ℝ)) := by
    calc Real.exp (-Sj)
        ≤ Real.exp (4 - (9 / 5 : ℝ) * Real.log (j : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 4 * Real.exp (-(9 / 5 : ℝ) * Real.log (j : ℝ)) := by
          rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ = Real.exp 4 * (j : ℝ) ^ (-(9 / 5 : ℝ)) := by
          congr 1; rw [Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < j))]; congr 1; ring
  exact (Real.add_one_le_exp (Real.exp (-Sj))).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hexp_Sj)

private lemma hD_diff_bound
    (X Y σ τ : ℝ) (h : ℕ → ℂ)
    (hhbnd : ∀ n : ℕ, ‖h n‖ ≤ 1)
    (hsq_ge : 100 ≤ Real.sqrt (Real.log X))
    (hlogY : Real.log Y = Real.sqrt (Real.log X))
    (hY_ge : Real.exp 100 ≤ Y)
    (hσ1 : 1 < σ)
    (hσ_hi : σ ≤ 1 + 1 / (10 * Real.sqrt (Real.log X))) :
    let Pset := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
    (∑ p ∈ Pset, (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) -
      (∑ p ∈ Pset, (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ)) ≤ 16 := by
  intro Pset
  have hterm_le : ∀ p ∈ Pset,
      (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) *
        (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) ≤
        2 * ((1 / (10 * Real.sqrt (Real.log X))) * (Real.log (p : ℝ) / (p : ℝ))) := by
    intro p hp
    have hpp := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hre_ge : -1 ≤ (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re :=
      (abs_le.mp (abs_re_mul_exp_le_one (hhbnd p) τ (Real.log (p : ℝ)))).1
    have h1p_diff : 1 / (p : ℝ) - (p : ℝ) ^ (-σ) ≤
        (1 / (10 * Real.sqrt (Real.log X))) * (Real.log (p : ℝ) / (p : ℝ)) := by
      have hmul_eq : (p : ℝ) ^ (-σ) = (1 / (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
        calc (p : ℝ) ^ (-σ) = Real.exp (Real.log (p : ℝ) * (-σ)) := Real.rpow_def_of_pos hp_pos (-σ)
          _ = Real.exp (-Real.log (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = (1 / (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
              rw [Real.exp_neg, Real.exp_log hp_pos, one_div]
      have hexp_ge : 1 - (σ - 1) * Real.log (p : ℝ) ≤ Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
        linarith [Real.add_one_le_exp (-((σ - 1) * Real.log (p : ℝ)))]
      have h1 : σ - 1 ≤ 1 / (10 * Real.sqrt (Real.log X)) := by linarith
      have h2 : (σ - 1) * Real.log (p : ℝ) ≤ (1 / (10 * Real.sqrt (Real.log X))) * Real.log (p : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
      rw [hmul_eq]
      have h3 : (1 / (p : ℝ)) * ((σ - 1) * Real.log (p : ℝ)) ≤
          (1 / (10 * Real.sqrt (Real.log X))) * (Real.log (p : ℝ) / (p : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
        linarith [show (1 / (p : ℝ)) * ((1 / (10 * Real.sqrt (Real.log X))) * Real.log (p : ℝ)) =
          (1 / (10 * Real.sqrt (Real.log X))) * (Real.log (p : ℝ) / (p : ℝ)) by ring]
      nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    have h1p_nn : 0 ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-σ) := by
      have : (p : ℝ) ^ (-σ) ≤ 1 / (p : ℝ) := by
        rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_lt.le) (by linarith)
      linarith
    nlinarith
  have hsub_eq :
      (∑ p ∈ Pset, (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) / (p : ℝ)) -
      ∑ p ∈ Pset, (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ) =
      ∑ p ∈ Pset, (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) *
        (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hsub_eq]
  have hsum_logp_le : ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.sqrt (Real.log X) := by
    set N := ⌊Y⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by
      have : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      push_cast; linarith)
    have hm1 := (abs_le.mp (mertens_first_vonMangoldt N hN1)).2
    have hle_lam : ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) ≤ ∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ) := by
      calc ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ)
          = ∑ p ∈ Pset, Λ p / (p : ℝ) := Finset.sum_congr rfl fun p hp => by
              rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
        _ ≤ ∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
    have hlogN : Real.log (N : ℝ) ≤ Real.sqrt (Real.log X) := by
      rw [← hlogY]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (Nat.floor_le (by linarith [Real.exp_pos 100]))
    linarith
  calc ∑ p ∈ Pset, (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) *
          (1 / (p : ℝ) - (p : ℝ) ^ (-σ))
      ≤ ∑ p ∈ Pset, 2 * ((1 / (10 * Real.sqrt (Real.log X))) * (Real.log (p : ℝ) / (p : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = (1 / (5 * Real.sqrt (Real.log X))) * ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (1 / (5 * Real.sqrt (Real.log X))) * (2 * Real.sqrt (Real.log X)) :=
        mul_le_mul_of_nonneg_left hsum_logp_le (by positivity)
    _ ≤ 16 := by
        have hsq_pos : 0 < Real.sqrt (Real.log X) := by linarith
        rw [show (1 / (5 * Real.sqrt (Real.log X))) * (2 * Real.sqrt (Real.log X)) = 2 / 5 by
          field_simp [hsq_pos.ne']]
        norm_num

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  -- Constants: P₀ = exp 100 (so log P₁ ≥ 100, P₁ ≥ 11, 160 / log P_j ≤ 2), X₁ = exp 10000 (so sqrt(log X) ≥ 100)
  refine ⟨512 * Real.exp (300 + 3 * Real.exp 4), Real.exp 100, Real.exp 10000, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.exp (300 + 3 * Real.exp 4) := Real.one_le_exp (by positivity)
    linarith
  intro X P₁ Q₁ hX hP₁ hlogQ hP₁Q₁ hQ₁ Y Scond h hh1 hhmul hhbnd σ τ hσ_lo hσ_hi hτ D_le
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos 10000) hX
  have hlogX_pos : 0 < Real.log X := by linarith
  have hsq_ge : 100 ≤ Real.sqrt (Real.log X) := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]; exact Real.sqrt_le_sqrt hlogX_ge
  have hlogY : Real.log Y = Real.sqrt (Real.log X) := Real.log_exp _
  have hY_ge : Real.exp 100 ≤ Y := Real.exp_le_exp.mpr hsq_ge
  have hlogP₁_ge : 100 ≤ Real.log P₁ := by
    rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hP₁
  have hlogQ₁_ge : 100 ≤ Real.log Q₁ :=
    hlogP₁_ge.trans (Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 100) hP₁) hP₁Q₁)
  have hP₁_ge11 : 11 ≤ P₁ := by
    have : (100 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    linarith
  have hσ1 : 1 < σ := by linarith [show 0 < 1 / (2 * Real.log X) by positivity]
  set s : ℂ := (σ : ℂ) + Complex.I * (τ : ℂ)
  have hs_re : 1 < s.re := by simp [s, hσ1]
  -- Define Pset, Jset, P_j, Q_j, I_j, P_out
  let Pset : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
  let Pj : ℕ → ℝ := fun j =>
    if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
  let Qj : ℕ → ℝ := fun j =>
    if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
  let Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j => Qj j ≤ Y)
  have hJset_iff : ∀ j : ℕ, j ∈ Jset ↔ 1 ≤ j ∧ Qj j ≤ Y := by
    intro j
    simp only [Jset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hQ⟩; exact ⟨h1, hQ⟩
    · rintro ⟨h1, hQ⟩
      refine ⟨⟨h1, ?_⟩, hQ⟩
      rw [Nat.le_floor_iff (by linarith)]
      by_cases hj1 : j = 1
      · subst hj1; norm_num; linarith
      · have hj2 : 2 ≤ j := by omega
        have hQ_log : (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j ≤ Real.sqrt (Real.log X) := by
          have := Real.log_le_log (Real.exp_pos _) (by simpa [Qj, hj1] using hQ)
          rwa [Real.log_exp, hlogY] at this
        have h1_le_logQ : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ (by linarith)
        have hj_le_pow : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
          simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ (j : ℝ) by exact_mod_cast (by omega : 1 ≤ j)) (show 1 ≤ 4 * j + 2 by omega)
        nlinarith
  let I : ℕ → Finset ℕ := fun j => Pset.filter (fun p => Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j)
  let P_out : Finset ℕ := Pset \ Jset.biUnion I
  -- Pairwise disjointness of I j: Qj j < Pj (j + 1)
  have hQj_lt_Pj_succ : ∀ j : ℕ, 1 ≤ j → Qj j < Pj (j + 1) := by
    intro j hj
    have hj1_ne : j + 1 ≠ 1 := by omega
    by_cases hj1 : j = 1
    · subst hj1
      simp only [Qj, Pj, if_pos rfl, if_neg (show (1 + 1 : ℕ) ≠ 1 by omega)]
      rw [show Q₁ = Real.exp (Real.log Q₁) from (Real.exp_log (by linarith)).symm]
      apply Real.exp_lt_exp.mpr
      norm_num
      nlinarith
    · have hj2 : 2 ≤ j := by omega
      simp only [Qj, Pj, if_neg hj1, if_neg hj1_ne, Nat.add_sub_cancel]
      apply Real.exp_lt_exp.mpr
      have hpow_lt : (j : ℝ) ^ (4 * j + 2) < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) := by
        have h1 : (j : ℝ) ^ (4 * j + 2) ≤ ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) :=
          pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
        have h2 : ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) :=
          pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < j + 1)) (by omega)
        linarith
      have hq_pos : 0 < Real.log Q₁ ^ j := pow_pos (by linarith) j
      have h1 : (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j <
          ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log Q₁ ^ j :=
        mul_lt_mul_of_pos_right hpow_lt hq_pos
      nlinarith [show 0 < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log Q₁ ^ j by positivity]
  have hPj_le_Qj : ∀ j : ℕ, 1 ≤ j → Pj j ≤ Qj j := by
    intro j hj
    by_cases hj1 : j = 1
    · subst hj1; simpa [Pj, Qj] using hP₁Q₁
    · simp only [Pj, Qj, if_neg hj1]
      apply Real.exp_le_exp.mpr
      have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hpow : (j : ℝ) ^ (4 * j) ≤ (j : ℝ) ^ (4 * j + 2) :=
        pow_le_pow_right₀ hj_ge1 (by omega)
      have hlogPQ : Real.log P₁ ≤ Real.log Q₁ :=
        Real.log_le_log (by linarith) hP₁Q₁
      have hq_eq : Real.log Q₁ ^ j = Real.log Q₁ ^ (j - 1) * Real.log Q₁ := by
        rw [← pow_succ, Nat.sub_add_cancel hj]
      rw [hq_eq, ← mul_assoc]
      have h1 : (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ (j - 1) :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg (by linarith) _)
      exact mul_le_mul h1 hlogPQ (by linarith) (by positivity)
  have hQj_lt_Pj : ∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ < j₂ → Qj j₁ < Pj j₂ := by
    intro j₁ j₂ hj₁ hlt
    induction hlt with
    | refl => exact hQj_lt_Pj_succ j₁ hj₁
    | @step m hm ih =>
      have hm1 : 1 ≤ m := le_trans hj₁ (le_of_lt hm)
      exact ih.trans ((hPj_le_Qj m hm1).trans_lt (hQj_lt_Pj_succ m hm1))
  have hdisj_I : ∀ j₁ ∈ Jset, ∀ j₂ ∈ Jset, j₁ ≠ j₂ → Disjoint (I j₁) (I j₂) := by
    intro j₁ h1 j₂ h2 hne
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp1' := (Finset.mem_filter.mp hp1).2
    have hp2' := (Finset.mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hQj_lt_Pj j₁ j₂ (hJset_iff j₁ |>.mp h1).1 hlt]
    · linarith [hQj_lt_Pj j₂ j₁ (hJset_iff j₂ |>.mp h2).1 hgt]
  have hdisj_out : ∀ j ∈ Jset, Disjoint P_out (I j) := by
    intro j hj
    rw [Finset.disjoint_left]
    intro p hpout hpI
    have hnot := (Finset.mem_sdiff.mp hpout).2
    exact hnot (Finset.mem_biUnion.mpr ⟨j, hj, hpI⟩)
  have hunion : P_out ∪ Jset.biUnion I = Pset := by
    have hsub : Jset.biUnion I ⊆ Pset := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpI⟩
      exact (Finset.mem_filter.mp hpI).1
    exact Finset.sdiff_union_of_subset hsub
  -- Match the tsum in H1 with euler_prod_Scond_factor
  have htsum_eq :
      (∑' a : ℕ, if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Y) ∧ a ∈ Scond
          then h a * (a : ℂ) ^ (-s) else 0) =
      (∏ p ∈ P_out, (1 - h p * (p : ℂ) ^ (-s))⁻¹) *
        (∏ j ∈ Jset, ((∏ p ∈ I j, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1)) := by
    rw [euler_prod_Scond_factor P_out Jset I
      (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
      (fun j _ p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
      hdisj_out hdisj_I hh1 hhmul hhbnd hs_re]
    rw [hunion]
    refine tsum_congr fun a => ?_
    have hiff : (1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Y) ∧ a ∈ Scond) ↔
        (1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → p ∈ Pset) ∧ (∀ j ∈ Jset, ∃ p ∈ I j, p ∣ a)) := by
      have hY0 : 0 ≤ Y := by linarith [Real.exp_pos 100]
      constructor
      · rintro ⟨ha1, hsm, haS⟩
        refine ⟨ha1, fun p hp hpa => ?_, fun j hj => ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_floor (hsm p hp hpa)⟩, hp⟩
        · have ⟨hj1, hQjY⟩ := (hJset_iff j).mp hj
          obtain ⟨p, hp, hpa, hlo, hhi⟩ := haS j hj1 hQjY
          have hpP : p ∈ Pset :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_floor (hhi.trans hQjY)⟩, hp⟩
          exact ⟨p, Finset.mem_filter.mpr ⟨hpP, hlo, hhi⟩, hpa⟩
      · rintro ⟨ha1, hsm, haJ⟩
        refine ⟨ha1, fun p hp hpa => ?_, fun j hj1 hQjY => ?_⟩
        · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsm p hp hpa)).1).2
          exact (Nat.le_floor_iff hY0).mp this
        · obtain ⟨p, hpI, hpa⟩ := haJ j ((hJset_iff j).mpr ⟨hj1, hQjY⟩)
          have hpP := (Finset.mem_filter.mp hpI).1
          have hbounds := (Finset.mem_filter.mp hpI).2
          exact ⟨p, (Finset.mem_filter.mp hpP).2, hpa, hbounds.1, hbounds.2⟩
    simp only [hiff]
  rw [htsum_eq, norm_mul, norm_prod]
  -- Helper: real part of h p * p^(-s)
  have hgp_re : ∀ p : ℕ, p.Prime →
      (h p * (p : ℂ) ^ (-s)).re =
        (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re * (p : ℝ) ^ (-σ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hcp : (p : ℂ) ^ (-s) = Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ)) *
        (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
          ← Complex.ofReal_natCast p, ← Complex.ofReal_log hp_pos.le,
          Real.rpow_def_of_pos hp_pos, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [s]; push_cast; ring
    rw [hcp, ← mul_assoc]
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  -- Helper: p^(-σ) ≤ 1/p and ‖h p * p^(-s)‖ ≤ 1/p
  have hgp_norm : ∀ p : ℕ, p.Prime → ‖h p * (p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    have hps : (p : ℝ) ^ (-s.re) ≤ 1 / (p : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_lt.le) (by linarith)
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hp_pos.le _) (hhbnd p)).trans hps
  -- Norm bound on G = ∏ p ∈ P_out, (1 - g p)⁻¹
  have hG_bound : ‖∏ p ∈ P_out, (1 - h p * (p : ℂ) ^ (-s))⁻¹‖ ≤
      256 * Real.exp (∑ p ∈ P_out, (h p * (p : ℂ) ^ (-s)).re +
        2 * ∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2) :=
    prod_euler_inv_bound P_out (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) h s hgp_norm
  -- Norm bound on each (E_j - 1) for j ∈ Jset
  let Sj : ℕ → ℝ := fun j => ∑ p ∈ I j, (p : ℝ) ^ (-σ)
  let Dj : ℕ → ℝ := fun j => ∑ p ∈ I j,
    (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ)
  have hEj_bound : ∀ j ∈ Jset,
      ‖(∏ p ∈ I j, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1‖ ≤
        Real.exp (2 * ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
          (1 + Real.exp (-Sj j)) * Real.exp (Sj j - Dj j / 2) := by
    intro j hj
    have hj1 := (hJset_iff j).mp hj |>.1
    refine block_Ej_bound (I j) (fun p hp => ?_) h hhbnd σ τ s hgp_re hgp_norm
    refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2, ?_⟩
    have hp_ge_Pj : Pj j ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2.1
    have hPj_ge_P₁ : P₁ ≤ Pj j := by
      by_cases h1 : j = 1
      · subst h1; simp [Pj]
      · have : Qj 1 < Pj j := hQj_lt_Pj 1 j le_rfl (by omega)
        simp only [Qj, if_pos rfl] at this; linarith
    linarith
  -- Lower bound p^(-σ) ≥ (9/10) / p for all p ∈ Pset
  have hp_rpow_ge : ∀ p ∈ Pset, (9 / 10 : ℝ) * (1 / (p : ℝ)) ≤ (p : ℝ) ^ (-σ) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hp_leY : (p : ℝ) ≤ Y := (Nat.le_floor_iff (by linarith [Real.exp_pos 100])).mp
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hlogp : Real.log (p : ℝ) ≤ Real.sqrt (Real.log X) := by
      rw [← hlogY]; exact Real.log_le_log hp_pos hp_leY
    have hdiff : (σ - 1) * Real.log (p : ℝ) ≤ 1 / 10 := by
      have h1 : σ - 1 ≤ 1 / (10 * Real.sqrt (Real.log X)) := by linarith
      have hsq_pos : 0 < Real.sqrt (Real.log X) := by linarith
      calc (σ - 1) * Real.log (p : ℝ)
          ≤ (1 / (10 * Real.sqrt (Real.log X))) * Real.sqrt (Real.log X) :=
            mul_le_mul h1 hlogp (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (by positivity)
        _ = 1 / 10 := by field_simp [hsq_pos.ne']
    have hmul_eq : (p : ℝ) ^ (-σ) = (1 / (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
      calc (p : ℝ) ^ (-σ) = Real.exp (Real.log (p : ℝ) * (-σ)) := Real.rpow_def_of_pos hp_pos (-σ)
        _ = Real.exp (-Real.log (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (1 / (p : ℝ)) * Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
            rw [Real.exp_neg, Real.exp_log hp_pos, one_div]
    have hexp_ge : 9 / 10 ≤ Real.exp (-((σ - 1) * Real.log (p : ℝ))) := by
      linarith [Real.add_one_le_exp (-((σ - 1) * Real.log (p : ℝ)))]
    rw [hmul_eq]; nlinarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
  -- Bound ∏_{j ∈ Jset} (1 + exp(-Sj j)) ≤ 2 * exp (3 * exp 4)
  have hprod_1exp : ∏ j ∈ Jset, (1 + Real.exp (-Sj j)) ≤ 2 * Real.exp (3 * Real.exp 4) := by
    let J2 := Jset.filter (fun j => 2 ≤ j)
    let J1 := Jset.filter (fun j => ¬ 2 ≤ j)
    rw [← Finset.prod_filter_mul_prod_filter_not Jset (fun j => 2 ≤ j)]
    have hJ1_le : ∏ j ∈ J1, (1 + Real.exp (-Sj j)) ≤ 2 := by
      have hsub : J1 ⊆ {1} := by
        intro j hj
        have h1 := (hJset_iff j).mp (Finset.mem_filter.mp hj).1 |>.1
        have h2 : ¬ 2 ≤ j := (Finset.mem_filter.mp hj).2
        simp [show j = 1 by omega]
      have hcard : J1.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
      calc ∏ j ∈ J1, (1 + Real.exp (-Sj j))
          ≤ ∏ _j ∈ J1, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
            have hSj0 : 0 ≤ Sj j := Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
            have : Real.exp (-Sj j) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            linarith
        _ = (2 : ℝ) ^ J1.card := Finset.prod_const _
        _ ≤ (2 : ℝ) ^ (1 : ℕ) := pow_le_pow_right₀ (by norm_num) hcard
        _ = 2 := by norm_num
    have hJ2_fac : ∀ j ∈ J2, 1 + Real.exp (-Sj j) ≤ Real.exp (Real.exp 4 * (j : ℝ) ^ (-(9 / 5 : ℝ))) := by
      intro j hj
      have hjJ : j ∈ Jset := (Finset.mem_filter.mp hj).1
      have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
      have hj1 : j ≠ 1 := by omega
      have hQjY : Qj j ≤ Y := (hJset_iff j).mp hjJ |>.2
      have hPj_ge : Real.exp 100 ≤ Pj j := by
        have : Qj 1 < Pj j := hQj_lt_Pj 1 j le_rfl (by omega)
        simp only [Qj, if_pos rfl] at this; linarith
      refine block_one_add_exp_neg_Sj_le (Ij := I j) hj2 hP₁ hP₁Q₁ hPj_ge (hPj_le_Qj j (by omega)) hQjY
        (by simp only [Pj, if_neg hj1, Real.log_exp])
        (by simp only [Qj, if_neg hj1, Real.log_exp])
        (fun p hpp hlo hhi hleY => Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.pos, Nat.le_floor hleY⟩, hpp⟩, hlo, hhi⟩) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => hp_rpow_ge p (Finset.mem_filter.mp hp).1
    have hJ2_le : ∏ j ∈ J2, (1 + Real.exp (-Sj j)) ≤ Real.exp (3 * Real.exp 4) := by
      calc ∏ j ∈ J2, (1 + Real.exp (-Sj j))
          ≤ ∏ j ∈ J2, Real.exp (Real.exp 4 * (j : ℝ) ^ (-(9 / 5 : ℝ))) :=
            Finset.prod_le_prod (fun _ _ => by positivity) hJ2_fac
        _ = Real.exp (Real.exp 4 * ∑ j ∈ J2, (j : ℝ) ^ (-(9 / 5 : ℝ))) := by
            rw [← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ Real.exp (Real.exp 4 * 3) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (sum_rpow_neg_9_5_le J2 fun j hj => (Finset.mem_filter.mp hj).2) (Real.exp_pos 4).le)
        _ = Real.exp (3 * Real.exp 4) := by ring_nf
    calc (∏ j ∈ J2, (1 + Real.exp (-Sj j))) * (∏ j ∈ J1, (1 + Real.exp (-Sj j)))
        ≤ Real.exp (3 * Real.exp 4) * 2 :=
          mul_le_mul hJ2_le hJ1_le (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
      _ = 2 * Real.exp (3 * Real.exp 4) := mul_comm _ _
  -- Combine G and ∏_{j ∈ Jset} (E_j - 1)
  have hprod_Ej : ∏ j ∈ Jset, ‖(∏ p ∈ I j, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1‖ ≤
      Real.exp (2 * ∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
        (2 * Real.exp (3 * Real.exp 4)) *
        Real.exp (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) := by
    calc ∏ j ∈ Jset, ‖(∏ p ∈ I j, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1‖
        ≤ ∏ j ∈ Jset, (Real.exp (2 * ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
            (1 + Real.exp (-Sj j)) * Real.exp (Sj j - Dj j / 2)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) hEj_bound
      _ = (∏ j ∈ Jset, Real.exp (2 * ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2)) *
          (∏ j ∈ Jset, (1 + Real.exp (-Sj j))) *
          (∏ j ∈ Jset, Real.exp (Sj j - Dj j / 2)) := by
          simp_rw [Finset.prod_mul_distrib]
      _ = Real.exp (2 * ∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
          (∏ j ∈ Jset, (1 + Real.exp (-Sj j))) *
          Real.exp (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) := by
          rw [← Real.exp_sum, ← Finset.mul_sum, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
      _ ≤ Real.exp (2 * ∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
          (2 * Real.exp (3 * Real.exp 4)) *
          Real.exp (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hprod_1exp (Real.exp_pos _).le
  -- Bound ∑ p ∈ P_out, (g p).re ≤ S_out - D_out / 2
  let S_out : ℝ := ∑ p ∈ P_out, (p : ℝ) ^ (-σ)
  let D_out : ℝ := ∑ p ∈ P_out,
    (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ)
  have hG_re_le : ∑ p ∈ P_out, (h p * (p : ℂ) ^ (-s)).re ≤ S_out - D_out / 2 := by
    have heq : ∑ p ∈ P_out, (h p * (p : ℂ) ^ (-s)).re = S_out - D_out := by
      simp only [S_out, D_out, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hgp_re p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2]; ring
    have hD_nn : 0 ≤ D_out := Finset.sum_nonneg fun p _ =>
      mul_nonneg (by linarith [(abs_le.mp (abs_re_mul_exp_le_one (hhbnd p) τ (Real.log (p : ℝ)))).2])
        (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    linarith
  -- Sum over P_out and Jset.biUnion I equals sum over Pset
  have hsum_split : ∀ F : ℕ → ℝ,
      (∑ p ∈ P_out, F p) + ∑ j ∈ Jset, ∑ p ∈ I j, F p = ∑ p ∈ Pset, F p := by
    intro F
    have hdisj_bi : Disjoint P_out (Jset.biUnion I) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_biUnion.mp hp2 with ⟨j, hj, hpI⟩
      exact Finset.disjoint_left.mp (hdisj_out j hj) hp1 hpI
    rw [← Finset.sum_biUnion (fun j₁ h1 j₂ h2 hne => hdisj_I j₁ h1 j₂ h2 hne),
        ← Finset.sum_union hdisj_bi, hunion]
  -- Bound ∑ p ∈ Pset, 1 / p^2 ≤ 2
  have hsq_tot : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 :=
    sum_inv_sq_le_two Pset fun p hp => (Finset.mem_filter.mp hp).2.two_le
  -- Mertens upper bound: ∑ p ∈ Pset, p^(-σ) ≤ ∑ p ∈ Pset, 1/p ≤ log (log Y) + 250
  have hS_tot_le : ∑ p ∈ Pset, (p : ℝ) ^ (-σ) ≤ Real.log (Real.log Y) + 250 := by
    have h1 : ∑ p ∈ Pset, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hpp := (Finset.mem_filter.mp hp).2
      rw [one_div, ← Real.rpow_neg_one (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpp.one_lt.le) (by linarith)
    exact h1.trans (mertens_upper_Icc Y hY_ge)
  -- Compare D_tot(σ) vs D_le(1): D_le - D_tot ≤ 16
  have hD_diff : D_le - ∑ p ∈ Pset,
      (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ) ≤ 16 :=
    hD_diff_bound X Y σ τ h hhbnd hsq_ge hlogY hY_ge hσ1 hσ_hi
  -- Wait: bound is 16, so D_le - D_tot ≤ 16 (and 16/2 = 8, absorbed into exp 300!)
  -- Final product assembly
  have hS_split := hsum_split (fun p => (p : ℝ) ^ (-σ))
  have hD_split := hsum_split (fun p =>
    (1 - (h p * Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ))).re) * (p : ℝ) ^ (-σ))
  have hsq_split := hsum_split (fun p => (1 : ℝ) / (p : ℝ) ^ 2)
  have hfinal_exp :
      (S_out - D_out / 2) + (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) +
        2 * (∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2) +
        2 * (∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) ≤
      Real.log (Real.log Y) - D_le / 2 + 300 := by
    -- D_tot ≥ D_le - 16, S_tot ≤ log(log Y) + 250, 2 * sq_tot ≤ 4
    linarith
  have hexp_logY : Real.exp (Real.log (Real.log Y)) = Real.log Y :=
    Real.exp_log (by linarith [hlogY, hsq_ge])
  rw [← norm_prod (s := P_out), norm_prod (s := Jset)]
  calc ‖∏ p ∈ P_out, (1 - h p * (p : ℂ) ^ (-s))⁻¹‖ *
        ∏ j ∈ Jset, ‖(∏ p ∈ I j, (1 - h p * (p : ℂ) ^ (-s))⁻¹) - 1‖
      ≤ (256 * Real.exp (S_out - D_out / 2 + 2 * ∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2)) *
        (Real.exp (2 * ∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
          (2 * Real.exp (3 * Real.exp 4)) *
          Real.exp (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2)) := by
        apply mul_le_mul _ hprod_Ej (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
        exact hG_bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    _ = 512 * Real.exp (3 * Real.exp 4) *
        Real.exp ((S_out - D_out / 2) + (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) +
          2 * (∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2) +
          2 * (∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2)) := by
        have h1 : Real.exp (S_out - D_out / 2 + 2 * ∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2) *
            Real.exp (2 * ∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2) *
            Real.exp (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) =
            Real.exp ((S_out - D_out / 2) + (∑ j ∈ Jset, Sj j - (∑ j ∈ Jset, Dj j) / 2) +
              2 * (∑ p ∈ P_out, (1 : ℝ) / (p : ℝ) ^ 2) +
              2 * (∑ j ∈ Jset, ∑ p ∈ I j, (1 : ℝ) / (p : ℝ) ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [← h1]; ring
    _ ≤ 512 * Real.exp (3 * Real.exp 4) *
        Real.exp (Real.log (Real.log Y) - D_le / 2 + 300) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfinal_exp) (by positivity)
    _ = 512 * Real.exp (300 + 3 * Real.exp 4) * Real.log Y * Real.exp (-D_le / 2) := by
        have h1 : Real.exp (Real.log (Real.log Y) - D_le / 2 + 300) =
            Real.exp (Real.log (Real.log Y)) * Real.exp (-D_le / 2) * Real.exp 300 := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        rw [h1, hexp_logY, Real.exp_add]; ring
