import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos67.erdos_67.variants.complex.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3`

Proves `H3` (the residual large region `T₃` bound for MR Proposition 1 with `f = 1`) completely
elementarily (no Vinogradov–Korobov, no zero-free region of `ζ`, no Halász–Montgomery):
1. Scale-`J` large-values measure bound (`measure_T3_le`): using the largest active scale `J`
   and the `2ℓ`-th moment of `Q_{J,v}(t)` via `mvt_dirpoly_general`, we show
   `∫ t in Ioc (-T) T ∩ T₃, 1 ≤ X^{1/3}`.
2. Smooth–rough decomposition at `Z = Q_J ≤ exp(√(log X))`:
   - Large smooth part `m > X^{1/40}` is killed by Rankin's trick + `mvt_dirpoly`.
   - Small smooth part `m ≤ X^{1/40}` is sieved by Brun's pure sieve truncated at `ω(d) ≤ 2r`
     (`r = ⌊(log X)^{1/8}⌋`), with the sieve error killed by `mvt_dirpoly`.
3. Three-range frequency split of `((log X)^{1/15}, T] ∩ T₃`:
   - Range 1 (`(log X)^{1/15} < t ≤ (log X)^3`): Brun density + Abel summation + 1st-order
     Euler–Maclaurin gives `≪ (log X)^{-1/15}`.
   - Range 2a (`(log X)^3 < t ≤ X^{3/4}`): 1st-order Euler–Maclaurin on each sieved progression
     `k ∈ [Y, 2Y]` (`Y ≥ X^{0.95}`) + `measure_T3_le` gives `≪ (log X)^{-1}`.
   - Range 2b (`X^{3/4} < t ≤ T`): Weyl differencing + Kusmin–Landau on `k ∈ [Y, 2Y]`
     gives `|Main(t)|² ≪ (log X)³ X^{-3/8}`, which times `measure_T3_le ≤ X^{1/3}` is
     `≪ (log X)³ X^{-1/24}`.
-/

namespace SieveHelpers
open Finset Real
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical
/-- Auxiliary function `F(k) = k log k - k` for elementary Stirling bounds. -/
noncomputable def stirF (k : ℕ) : ℝ :=
  (k : ℝ) * log (k : ℝ) - (k : ℝ)

lemma stirF_step_lower (k : ℕ) (hk : 1 ≤ k) :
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

lemma stirF_step_upper (k : ℕ) (hk : 1 ≤ k) :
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

lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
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
lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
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
lemma mertens_first_vonMangoldt (N : ℕ) (hN : 1 ≤ N) :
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
lemma sum_vonMangoldt_not_prime_div_le (N : ℕ) :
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

end SieveHelpers

namespace VDCHelpers
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
noncomputable def eUnit (u : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
lemma norm_eUnit (u : ℝ) : ‖eUnit u‖ = 1 := by
  unfold eUnit
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]
lemma eUnit_add (u v : ℝ) : eUnit (u + v) = eUnit u * eUnit v := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eUnit_sub (u v : ℝ) : eUnit (u - v) = eUnit u * star (eUnit v) := by
  unfold eUnit
  have hstar : star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat, mul_comm, mul_left_comm]
  rw [hstar, ← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eUnit_int_mul (m : ℤ) : eUnit (m : ℝ) = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m
lemma eUnit_neg (u : ℝ) : eUnit (-u) = star (eUnit u) := by
  have h := eUnit_sub 0 u
  simp only [zero_sub] at h
  have h0 : eUnit 0 = 1 := by unfold eUnit; simp
  rw [h0, one_mul] at h
  exact h
lemma sin_pi_ge_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have hpi : 0 ≤ Real.pi * u := by positivity
  have hpi2 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hpi hpi2
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi_ne]
  linarith
lemma sin_pi_ge_two_min {u θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * u) := by
  by_cases hhalf : u ≤ 1 / 2
  · have h1 : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * u) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact (sin_pi_ge_two_mul hθ0.le hθ1).trans h1
  · push Not at hhalf
    have h1u : 1 - u ≤ 1 / 2 := by linarith
    have h1u_ge : θ ≤ 1 - u := by linarith
    have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
      have : Real.pi * u = Real.pi - Real.pi * (1 - u) := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    have h1 : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * (1 - u)) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact (sin_pi_ge_two_mul hθ0.le hθ1).trans h1
lemma eUnit_sub_one_ne_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : eUnit u - 1 ≠ 0 := by
  intro h
  have h1 : eUnit u = 1 := sub_eq_zero.mp h
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold eUnit at h1
  rw [hexp, Complex.exp_mul_I] at h1
  have hre : Real.cos (2 * Real.pi * u) = 1 := by
    have h1' : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [Complex.exp_mul_I] using h1
    have hre1 := congrArg Complex.re h1'
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre1
    exact hre1
  have hsin_half : Real.sin (Real.pi * u) = 0 := by
    have hcos := Real.cos_two_mul (Real.pi * u)
    have h2 : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [h2, hcos] at hre
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hpos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith
lemma inv_eUnit_sub_one_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (eUnit u - 1)⁻¹ = -(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  refine inv_eq_of_mul_eq_one_right ?_
  have heu : eUnit u = (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
    unfold eUnit
    have h : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I]
    simp
  rw [heu]
  have h2u : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
  rw [h2u, Real.cos_two_mul, Real.sin_two_mul]
  set c : ℝ := Real.cos (Real.pi * u)
  set s : ℝ := Real.sin (Real.pi * u)
  have hsq : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
  have hsqC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have h1 : (((2 * c ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I - 1) =
      2 * (s : ℂ) * (-(s : ℂ) + (c : ℂ) * Complex.I) := by
    push_cast; linear_combination 2 * hsqC
  have h2 : (-(1 / 2 : ℂ) - Complex.I * ((c / (2 * s) : ℝ) : ℂ)) =
      (-(s : ℂ) - (c : ℂ) * Complex.I) / (2 * (s : ℂ)) := by
    push_cast; field_simp [hsne]
  have hcancel : 2 * (s : ℂ) * (-(s : ℂ) + (c : ℂ) * Complex.I) *
      ((-(s : ℂ) - (c : ℂ) * Complex.I) / (2 * (s : ℂ))) =
      (-(s : ℂ) + (c : ℂ) * Complex.I) * (-(s : ℂ) - (c : ℂ) * Complex.I) := by
    field_simp [hsne]
  rw [h1, h2, hcancel]
  linear_combination -(c : ℂ) ^ 2 * Complex.I_sq + hsqC
lemma norm_inv_eUnit_sub_one_le {u θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    ‖(eUnit u - 1)⁻¹‖ ≤ 1 / (4 * θ) := by
  have hu0 : 0 < u := lt_of_lt_of_le hθ0 hu1
  have hu1' : u < 1 := lt_of_le_of_lt hu2 (by linarith)
  have hsin_ge : 2 * θ ≤ Real.sin (Real.pi * u) := sin_pi_ge_two_min hθ0 hθ1 hu1 hu2
  have hsin_pos : 0 < Real.sin (Real.pi * u) := lt_of_lt_of_le (by linarith) hsin_ge
  rw [inv_eUnit_sub_one_eq hu0 hu1']
  have hnorm_sq :
      ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.sin (Real.pi * u))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, sub_self, Complex.sub_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, Complex.mul_im, one_mul, zero_add]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
    field_simp [hsin_pos.ne']
    nlinarith [hsq]
  have hnorm :
      ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ =
      1 / (2 * Real.sin (Real.pi * u)) := by
    have hnn1 : 0 ≤ ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ 1 / (2 * Real.sin (Real.pi * u)) := by positivity
    nlinarith [hnorm_sq]
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma cot_anti_on_Ioo {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    Real.cos (Real.pi * v) / Real.sin (Real.pi * v) ≤
      Real.cos (Real.pi * u) / Real.sin (Real.pi * u) := by
  have hsu : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsv : 0 < Real.sin (Real.pi * v) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsv hsu]
  have hsub : Real.sin (Real.pi * v - Real.pi * u) =
      Real.sin (Real.pi * v) * Real.cos (Real.pi * u) -
      Real.cos (Real.pi * v) * Real.sin (Real.pi * u) := Real.sin_sub _ _
  have hnn : 0 ≤ Real.sin (Real.pi * v - Real.pi * u) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  linarith
lemma kusmin_landau_seq {N : ℕ} {f : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : ∀ n, 1 ≤ n → n + 2 ≤ N → f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (hbd : ∀ n, 1 ≤ n → n + 1 ≤ N → θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ) :
    ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤ 2 / θ := by
  by_cases hN : N ≤ 1
  · have hle : ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤ 1 := by
      calc ‖∑ n ∈ Icc 1 N, eUnit (f n)‖
          ≤ ∑ n ∈ Icc 1 N, ‖eUnit (f n)‖ := norm_sum_le _ _
        _ = (Icc 1 N).card := by simp [norm_eUnit]
        _ ≤ 1 := by
            have : (Icc 1 N).card ≤ 1 := by simp; omega
            exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 2 / θ := by
      rw [le_div_iff₀ hθ0]; linarith
    linarith
  push Not at hN
  let u : ℕ → ℝ := fun n => f (n + 1) - f n
  let c : ℕ → ℂ := fun n => (eUnit (u n) - 1)⁻¹
  have hterm : ∀ n ∈ Icc 1 (N - 1),
      eUnit (f n) = c n * (eUnit (f (n + 1)) - eUnit (f n)) := by
    intro n hn
    rw [mem_Icc] at hn
    have hbu := hbd n hn.1 (by omega)
    have hne := eUnit_sub_one_ne_zero (lt_of_lt_of_le hθ0 hbu.1) (lt_of_le_of_lt hbu.2 (by linarith))
    have hdiff : eUnit (f (n + 1)) - eUnit (f n) = eUnit (f n) * (eUnit (u n) - 1) := by
      have hf : f (n + 1) = f n + u n := by dsimp [u]; ring
      rw [hf, eUnit_add]; ring
    rw [hdiff]
    dsimp [c]
    rw [mul_comm (eUnit (u n) - 1)⁻¹, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hsum_split : ∑ n ∈ Icc 1 N, eUnit (f n) =
      (∑ n ∈ Icc 1 (N - 1), eUnit (f n)) + eUnit (f N) := by
    have hN1 : 1 ≤ N := by omega
    have hIcc : Icc 1 N = insert N (Icc 1 (N - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp; omega), add_comm]
  have habel : ∑ n ∈ Icc 1 (N - 1), c n * (eUnit (f (n + 1)) - eUnit (f n)) =
      c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
        ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1)) := by
    have hN2 : 2 ≤ N := hN
    clear hterm hsum_split hmono hbd hN
    induction N, hN2 using Nat.le_induction with
    | base =>
      simp; ring
    | succ m hm ih =>
      have h1 : Icc 1 m = insert m (Icc 1 (m - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (m - 1) = insert (m - 1) (Icc 1 (m - 2)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      simp only [Nat.add_sub_cancel]
      rw [h1, sum_insert (by simp; omega), ih]
      have hsub : m + 1 - 2 = m - 1 := by omega
      rw [hsub, h2, sum_insert (by simp; omega)]
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]
      ring
  have hsum_eq : ∑ n ∈ Icc 1 (N - 1), eUnit (f n) =
      c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
        ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1)) := by
    rw [sum_congr rfl hterm, habel]
  let cotF : ℕ → ℝ := fun n => Real.cos (Real.pi * u n) / (2 * Real.sin (Real.pi * u n))
  have hdiff_norm : ∀ n ∈ Icc 1 (N - 2),
      ‖(c n - c (n + 1)) * eUnit (f (n + 1))‖ = cotF n - cotF (n + 1) := by
    intro n hn
    rw [mem_Icc] at hn
    have h1 := hbd n hn.1 (by omega)
    have h2 := hbd (n + 1) (by omega) (by omega)
    have hm := hmono n hn.1 (by omega)
    have hc1 := inv_eUnit_sub_one_eq (lt_of_lt_of_le hθ0 h1.1) (lt_of_le_of_lt h1.2 (by linarith))
    have hc2 := inv_eUnit_sub_one_eq (lt_of_lt_of_le hθ0 h2.1) (lt_of_le_of_lt h2.2 (by linarith))
    rw [norm_mul, norm_eUnit, mul_one]
    dsimp [c]
    rw [hc1, hc2]
    have hsubc :
        (-(1 / 2 : ℂ) - Complex.I * (cotF n : ℂ)) -
        (-(1 / 2 : ℂ) - Complex.I * (cotF (n + 1) : ℂ)) =
        Complex.I * (((cotF (n + 1) - cotF n : ℝ) : ℂ)) := by
      push_cast; ring
    dsimp [cotF] at hsubc ⊢
    rw [hsubc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcot : cotF (n + 1) ≤ cotF n := by
      dsimp [cotF]
      have hle := cot_anti_on_Ioo (lt_of_lt_of_le hθ0 h1.1) hm (lt_of_le_of_lt h2.2 (by linarith))
      have he1 : Real.cos (Real.pi * u (n + 1)) / (2 * Real.sin (Real.pi * u (n + 1))) =
          (Real.cos (Real.pi * u (n + 1)) / Real.sin (Real.pi * u (n + 1))) / 2 := by ring
      have he2 : Real.cos (Real.pi * u n) / (2 * Real.sin (Real.pi * u n)) =
          (Real.cos (Real.pi * u n) / Real.sin (Real.pi * u n)) / 2 := by ring
      rw [he1, he2]; linarith
    rw [abs_of_nonpos (by linarith)]
    ring
  have htele : ∑ n ∈ Icc 1 (N - 2), (cotF n - cotF (n + 1)) = cotF 1 - cotF (N - 1) := by
    by_cases hN2 : N = 2
    · subst hN2; simp
    · have hN3 : 3 ≤ N := by omega
      clear hterm hsum_split habel hsum_eq hdiff_norm hmono hbd hN hN2
      induction N, hN3 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have h1 : Icc 1 (m + 1 - 2) = insert (m - 1) (Icc 1 (m - 2)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [h1, sum_insert (by simp; omega), ih]
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m + 1 - 1 = m := by omega
        rw [hm1, hm2]
        ring
  have hcot_bd : ∀ n, 1 ≤ n → n + 1 ≤ N → |cotF n| ≤ 1 / (4 * θ) := by
    intro n hn1 hn2
    have hbu := hbd n hn1 hn2
    have hsin_ge := sin_pi_ge_two_min hθ0 hθ1 hbu.1 hbu.2
    have hsin_pos : 0 < Real.sin (Real.pi * u n) := lt_of_lt_of_le (by linarith) hsin_ge
    dsimp [cotF]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin (Real.pi * u n))]
    calc |Real.cos (Real.pi * u n)| / (2 * Real.sin (Real.pi * u n))
        ≤ 1 / (2 * Real.sin (Real.pi * u n)) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ ≤ 1 / (4 * θ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc_bd : ∀ n, 1 ≤ n → n + 1 ≤ N → ‖c n‖ ≤ 1 / (4 * θ) := by
    intro n hn1 hn2
    have hbu := hbd n hn1 hn2
    exact norm_inv_eUnit_sub_one_le hθ0 hθ1 hbu.1 hbu.2
  have htri : ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤
      ‖c (N - 1)‖ + ‖c 1‖ + (cotF 1 - cotF (N - 1)) + 1 := by
    rw [hsum_split, hsum_eq]
    calc ‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
            (∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))) + eUnit (f N)‖
        ≤ ‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
            ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))‖ + ‖eUnit (f N)‖ :=
          norm_add_le _ _
      _ ≤ (‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1)‖ +
            ‖∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))‖) + 1 := by
          rw [norm_eUnit]; gcongr; exact norm_add_le _ _
      _ ≤ (‖c (N - 1) * eUnit (f N)‖ + ‖c 1 * eUnit (f 1)‖) +
            (∑ n ∈ Icc 1 (N - 2), ‖(c n - c (n + 1)) * eUnit (f (n + 1))‖) + 1 := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖c (N - 1)‖ + ‖c 1‖ + (cotF 1 - cotF (N - 1)) + 1 := by
          rw [norm_mul, norm_eUnit, mul_one, norm_mul, norm_eUnit, mul_one,
            sum_congr rfl hdiff_norm, htele]
  have h1 := hc_bd (N - 1) (by omega) (by omega)
  have h2 := hc_bd 1 (by omega) (by omega)
  have h3 := abs_le.mp (hcot_bd 1 (by omega) (by omega))
  have h4 := abs_le.mp (hcot_bd (N - 1) (by omega) (by omega))
  have hone : (1 : ℝ) ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsum4 : 1 / (4 * θ) + 1 / (4 * θ) + (1 / (4 * θ) + 1 / (4 * θ)) + 1 / (2 * θ) ≤ 2 / θ := by
    have hθne : θ ≠ 0 := hθ0.ne'
    have heq : 1 / (4 * θ) + 1 / (4 * θ) + (1 / (4 * θ) + 1 / (4 * θ)) + 1 / (2 * θ) = 3 / (2 * θ) := by
      field_simp [hθne]; ring
    rw [heq]
    have : 3 / (2 * θ) ≤ 4 / (2 * θ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have heq2 : 4 / (2 * θ) = 2 / θ := by field_simp [hθne]; ring
    linarith
  linarith
lemma iteratedDeriv_two_eq {f : ℝ → ℝ} (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp [iteratedDeriv_succ]
lemma contDiffAt_iteratedDeriv {k m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) x := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiffAt ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (iteratedDeriv k f) x :=
      ih (hf.of_le (by norm_cast; omega))
    have h2 : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := iteratedDeriv_succ
    rw [h2]
    exact h1.derivWithin (by norm_cast)
lemma deriv_strictMono_of_deriv2_pos {f : ℝ → ℝ} {a b lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a b, lam ≤ iteratedDeriv 2 f x) :
    ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      lam * (y - x) ≤ deriv f y - deriv f x := by
  intro x y hx hy hxy
  by_cases heq : x = y
  · subst heq; simp
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hdiff_d : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hcont1 : ContinuousOn (deriv f) (Set.Icc x y) :=
    fun z hz => (hdiff_d z (hsub hz)).continuousAt.continuousWithinAt
  have hd1 : DifferentiableOn ℝ (deriv f) (Set.Ioo x y) :=
    fun z hz => (hdiff_d z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (deriv f) hlt hcont1 hd1
  have hc_mem : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
  have hge := h2 c hc_mem
  rw [iteratedDeriv_two_eq] at hge
  rw [hderiv_c, le_div_iff₀ (sub_pos.mpr hlt)] at hge
  exact hge
lemma deriv_sub_le_of_deriv2_le {f : ℝ → ℝ} {a b U : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a b, iteratedDeriv 2 f x ≤ U) :
    ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      deriv f y - deriv f x ≤ U * (y - x) := by
  intro x y hx hy hxy
  by_cases heq : x = y
  · subst heq; simp
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hdiff_d : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hcont1 : ContinuousOn (deriv f) (Set.Icc x y) :=
    fun z hz => (hdiff_d z (hsub hz)).continuousAt.continuousWithinAt
  have hd1 : DifferentiableOn ℝ (deriv f) (Set.Ioo x y) :=
    fun z hz => (hdiff_d z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (deriv f) hlt hcont1 hd1
  have hc_mem : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
  have hle := h2 c hc_mem
  rw [iteratedDeriv_two_eq] at hle
  rw [hderiv_c, div_le_iff₀ (sub_pos.mpr hlt)] at hle
  exact hle
lemma vdc_second_deriv {N : ℕ} (hN : 1 ≤ N) {a lam α : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hα : 1 ≤ α)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ α * lam) :
    ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
      45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
  let b : ℝ := a + (N : ℝ) + 1
  have hab : a < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hinc := deriv_strictMono_of_deriv2_pos hlam0 hf (fun x hx => (h2 x hx).1)
  have hlip := deriv_sub_le_of_deriv2_le hf (fun x hx => (h2 x hx).2)
  have hmono_f' : ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → deriv f x ≤ deriv f y := by
    intro x y hx hy hxy
    have := hinc x y hx hy hxy
    have : 0 ≤ lam * (y - x) := mul_nonneg hlam0.le (sub_nonneg.mpr hxy)
    linarith
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun x hx => ((hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt (by norm_num)).differentiableWithinAt
  have hmvt_diff : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      deriv f (a + (n : ℝ)) ≤ f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ∧
      f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ≤ deriv f (a + (n : ℝ) + 1) := by
    intro n hn1 hn2
    have hx : a + (n : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn2]⟩
    have hy : a + (n : ℝ) + 1 ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn2]⟩
    have hlt : a + (n : ℝ) < a + (n : ℝ) + 1 := by linarith
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt
      (hcont_f.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (hdiff_f.mono (Set.Ioo_subset_Ioo hx.1 hy.2))
    have hc_mem : c ∈ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2 (Set.Ioo_subset_Icc_self hc)
    have hslope : (f (a + (n : ℝ) + 1) - f (a + (n : ℝ))) / ((a + (n : ℝ) + 1) - (a + (n : ℝ))) =
        f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) := by ring
    rw [hslope] at hce
    rw [← hce]
    exact ⟨hmono_f' _ _ hx hc_mem hc.1.le, hmono_f' _ _ hc_mem hy hc.2.le⟩
  have hdiff_mono : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ N →
      f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ≤ f (a + ((n + 1 : ℕ) : ℝ) + 1) - f (a + ((n + 1 : ℕ) : ℝ)) := by
    intro n hn1 hn2
    have h1 := (hmvt_diff n hn1 (by omega)).2
    have h2' := (hmvt_diff (n + 1) (by omega) hn2).1
    have hcast : a + ((n + 1 : ℕ) : ℝ) = a + (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2' ⊢
    linarith
  let θ : ℝ := min (1 / 4) (Real.sqrt lam)
  have hθ0 : 0 < θ := lt_min (by norm_num) (Real.sqrt_pos.mpr hlam0)
  have hθ1 : θ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hθ_le_sqrt : θ ≤ Real.sqrt lam := min_le_right _ _
  have hinv_θ : 1 / θ ≤ 4 + 1 / Real.sqrt lam := by
    dsimp [θ]
    by_cases h : Real.sqrt lam ≤ 1 / 4
    · rw [min_eq_right h]; linarith
    · push Not at h
      rw [min_eq_left h.le]
      have : 0 ≤ 1 / Real.sqrt lam := by positivity
      linarith
  let mmin : ℤ := ⌊deriv f a⌋
  let mmax : ℤ := ⌊deriv f b⌋
  have hmem_m : ∀ n ∈ Icc 1 N, ⌊deriv f (a + (n : ℝ))⌋ ∈ Icc mmin mmax := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    have hx : a + (n : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn.2]⟩
    exact ⟨Int.floor_mono (hmono_f' _ _ ⟨le_rfl, hab.le⟩ hx hx.1),
           Int.floor_mono (hmono_f' _ _ hx ⟨hab.le, le_rfl⟩ hx.2)⟩
  have hpartition : ∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ))) =
      ∑ m ∈ Icc mmin mmax,
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
          eUnit (f (a + (n : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem_m]
  have hfiber_bd : ∀ m ∈ Icc mmin mmax,
      ‖∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
          eUnit (f (a + (n : ℝ)))‖ ≤ 15 / Real.sqrt lam := by
    intro m _
    let Sm := (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m)
    let Am := Sm.filter (fun n : ℕ => deriv f (a + (n : ℝ)) < (m : ℝ) + θ)
    let Cm := Sm.filter (fun n : ℕ => (m : ℝ) + θ ≤ deriv f (a + (n : ℝ)) ∧
        (m : ℝ) + 1 - θ < deriv f (a + (n : ℝ) + 1))
    let Bm := Sm.filter (fun n : ℕ => (m : ℝ) + θ ≤ deriv f (a + (n : ℝ)) ∧
        deriv f (a + (n : ℝ) + 1) ≤ (m : ℝ) + 1 - θ)
    have hsplit : ∑ n ∈ Sm, eUnit (f (a + (n : ℝ))) =
        (∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) +
        (∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))) +
        (∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))) := by
      have h1 : Sm = Am ∪ (Bm ∪ Cm) := by
        ext n
        simp only [Am, Bm, Cm, mem_union, mem_filter]
        constructor
        · intro hn
          by_cases hlt : deriv f (a + (n : ℝ)) < (m : ℝ) + θ
          · exact Or.inl ⟨hn, hlt⟩
          · push Not at hlt
            by_cases hle : deriv f (a + (n : ℝ) + 1) ≤ (m : ℝ) + 1 - θ
            · exact Or.inr (Or.inl ⟨hn, hlt, hle⟩)
            · push Not at hle
              exact Or.inr (Or.inr ⟨hn, hlt, hle⟩)
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
      have hd1 : Disjoint Am (Bm ∪ Cm) := by
        rw [disjoint_left]
        intro n hA hBC
        simp only [Am, Bm, Cm, mem_union, mem_filter] at hA hBC
        rcases hBC with ⟨_, hge, _⟩ | ⟨_, hge, _⟩ <;> linarith
      have hd2 : Disjoint Bm Cm := by
        rw [disjoint_left]
        intro n hB hC
        simp only [Bm, Cm, mem_filter] at hB hC
        linarith
      rw [h1, sum_union hd1, sum_union hd2, add_assoc]
    have hAm_card : (Am.card : ℝ) ≤ θ / lam + 1 := by
      by_cases hne : Am.Nonempty
      · let n1 := Am.min' hne
        let n2 := Am.max' hne
        have hn1 : n1 ∈ Am := Finset.min'_mem Am hne
        have hn2 : n2 ∈ Am := Finset.max'_mem Am hne
        have hn1S : n1 ∈ Sm := (mem_filter.mp hn1).1
        have hn2S : n2 ∈ Sm := (mem_filter.mp hn2).1
        have hn1_le : n1 ≤ n2 := Finset.min'_le Am n2 hn2
        have hn1_Icc : n1 ∈ Icc 1 N := (mem_filter.mp hn1S).1
        have hn2_Icc : n2 ∈ Icc 1 N := (mem_filter.mp hn2S).1
        have hx1 : a + (n1 : ℝ) ∈ Set.Icc a b :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn1_Icc).2]⟩
        have hx2 : a + (n2 : ℝ) ∈ Set.Icc a b :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn2_Icc).2]⟩
        have hgap := hinc _ _ hx1 hx2 (by linarith [show (n1 : ℝ) ≤ n2 by exact_mod_cast hn1_le])
        have hge_m : (m : ℝ) ≤ deriv f (a + (n1 : ℝ)) := by
          have := (mem_filter.mp hn1S).2
          rw [← this]; exact Int.floor_le _
        have hlt_m : deriv f (a + (n2 : ℝ)) < (m : ℝ) + θ := (mem_filter.mp hn2).2
        have hdiff_le : (n2 : ℝ) - (n1 : ℝ) ≤ θ / lam := by
          rw [le_div_iff₀ hlam0]
          have : a + (n2 : ℝ) - (a + (n1 : ℝ)) = (n2 : ℝ) - (n1 : ℝ) := by ring
          rw [this] at hgap
          linarith
        have hsub_Icc : Am ⊆ Icc n1 n2 := fun k hk =>
          mem_Icc.mpr ⟨Finset.min'_le Am k hk, Finset.le_max' Am k hk⟩
        have hcard_le : Am.card ≤ n2 - n1 + 1 := by
          calc Am.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
            _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
            _ = n2 - n1 + 1 := by omega
        have hcard_R : (Am.card : ℝ) ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
          have hcast : ((n2 - n1 + 1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hn1_le, Nat.cast_one]
          exact_mod_cast hcard_le |> fun h => (Nat.cast_le.mpr h).trans_eq hcast
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hCm_card : (Cm.card : ℝ) ≤ θ / lam + 2 := by
      by_cases hne : Cm.Nonempty
      · let n1 := Cm.min' hne
        let n2 := Cm.max' hne
        by_cases hle1 : n2 ≤ n1 + 1
        · have hsub_Icc : Cm ⊆ Icc n1 n2 := fun k hk =>
            mem_Icc.mpr ⟨Finset.min'_le Cm k hk, Finset.le_max' Cm k hk⟩
          have hcard_le : Cm.card ≤ 2 := by
            calc Cm.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
              _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
              _ ≤ 2 := by omega
          have : (Cm.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
          have : 0 ≤ θ / lam := by positivity
          linarith
        · push Not at hle1
          have hn1 : n1 ∈ Cm := Finset.min'_mem Cm hne
          have hn2 : n2 ∈ Cm := Finset.max'_mem Cm hne
          have hn1S : n1 ∈ Sm := (mem_filter.mp hn1).1
          have hn2S : n2 ∈ Sm := (mem_filter.mp hn2).1
          have hn1_Icc : n1 ∈ Icc 1 N := (mem_filter.mp hn1S).1
          have hn2_Icc : n2 ∈ Icc 1 N := (mem_filter.mp hn2S).1
          have hx1 : a + (n1 : ℝ) + 1 ∈ Set.Icc a b :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn1_Icc).2]⟩
          have hx2 : a + (n2 : ℝ) ∈ Set.Icc a b :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn2_Icc).2]⟩
          have hgap := hinc _ _ hx1 hx2 (by
            have : (n1 : ℝ) + 1 ≤ (n2 : ℝ) := by exact_mod_cast (by omega : n1 + 1 ≤ n2)
            linarith)
          have hgt : (m : ℝ) + 1 - θ < deriv f (a + (n1 : ℝ) + 1) := (mem_filter.mp hn1).2.2
          have hlt : deriv f (a + (n2 : ℝ)) < (m : ℝ) + 1 := by
            have := (mem_filter.mp hn2S).2
            have hfl := Int.lt_floor_add_one (deriv f (a + (n2 : ℝ)))
            rw [this] at hfl
            exact_mod_cast hfl
          have hdiff_le : (n2 : ℝ) - (n1 : ℝ) - 1 ≤ θ / lam := by
            rw [le_div_iff₀ hlam0]
            have : a + (n2 : ℝ) - (a + (n1 : ℝ) + 1) = (n2 : ℝ) - (n1 : ℝ) - 1 := by ring
            rw [this] at hgap
            linarith
          have hsub_Icc : Cm ⊆ Icc n1 n2 := fun k hk =>
            mem_Icc.mpr ⟨Finset.min'_le Cm k hk, Finset.le_max' Cm k hk⟩
          have hcard_le : Cm.card ≤ n2 - n1 + 1 := by
            calc Cm.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
              _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
              _ = n2 - n1 + 1 := by omega
          have hcard_R : (Cm.card : ℝ) ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
            have hcast : ((n2 - n1 + 1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_sub (by omega : n1 ≤ n2), Nat.cast_one]
            exact_mod_cast hcard_le |> fun h => (Nat.cast_le.mpr h).trans_eq hcast
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hBm_bd : ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ ≤ 2 / θ := by
      by_cases hne : Bm.Nonempty
      · let n1 := Bm.min' hne
        let n2 := Bm.max' hne
        have hn1 : n1 ∈ Bm := Finset.min'_mem Bm hne
        have hn2 : n2 ∈ Bm := Finset.max'_mem Bm hne
        have hn1_le : n1 ≤ n2 := Finset.min'_le Bm n2 hn2
        have hBm_eq : Bm = Icc n1 n2 := by
          ext k
          constructor
          · intro hk
            exact mem_Icc.mpr ⟨Finset.min'_le Bm k hk, Finset.le_max' Bm k hk⟩
          · intro hk
            rw [mem_Icc] at hk
            have hn1S := (mem_filter.mp hn1).1
            have hn2S := (mem_filter.mp hn2).1
            have hn1_Icc := mem_Icc.mp (mem_filter.mp hn1S).1
            have hn2_Icc := mem_Icc.mp (mem_filter.mp hn2S).1
            have hk_Icc : k ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
            have hx1 : a + (n1 : ℝ) ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast hn1_Icc.2]⟩
            have hxk : a + (k : ℝ) ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [b]; linarith [show (k : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hk_Icc).2]⟩
            have hxk1 : a + (k : ℝ) + 1 ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [b]; linarith [show (k : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hk_Icc).2]⟩
            have hx2 : a + (n2 : ℝ) + 1 ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast hn2_Icc.2]⟩
            have hlo : (m : ℝ) + θ ≤ deriv f (a + (k : ℝ)) :=
              (mem_filter.mp hn1).2.1.trans (hmono_f' _ _ hx1 hxk (by linarith [show (n1 : ℝ) ≤ k by exact_mod_cast hk.1]))
            have hhi : deriv f (a + (k : ℝ) + 1) ≤ (m : ℝ) + 1 - θ :=
              (hmono_f' _ _ hxk1 hx2 (by linarith [show (k : ℝ) ≤ n2 by exact_mod_cast hk.2])).trans (mem_filter.mp hn2).2.2
            have hfk_le : deriv f (a + (k : ℝ)) ≤ deriv f (a + (k : ℝ) + 1) :=
              hmono_f' _ _ hxk hxk1 (by linarith)
            have hfl : ⌊deriv f (a + (k : ℝ))⌋ = m := by
              rw [Int.floor_eq_iff]
              exact ⟨by linarith, by linarith⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk_Icc, hfl⟩, hlo, hhi⟩
        let M : ℕ := n2 - n1 + 1
        let g : ℕ → ℝ := fun j => f (a + ((n1 + j - 1 : ℕ) : ℝ)) - (m : ℝ) * (j : ℝ)
        have hshift : ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ = ‖∑ j ∈ Icc 1 M, eUnit (g j)‖ := by
          rw [hBm_eq]
          have hbij : ∑ n ∈ Icc n1 n2, eUnit (f (a + (n : ℝ))) =
              ∑ j ∈ Icc 1 M, eUnit (g j) := by
            refine Finset.sum_bij (fun n _ => n - n1 + 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [mem_Icc] at hn ⊢; omega
            · intro a1 ha1 a2 ha2 heq; rw [mem_Icc] at ha1 ha2; omega
            · intro j hj; rw [mem_Icc] at hj
              refine ⟨n1 + j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              rw [mem_Icc] at hn
              have hidx : n1 + (n - n1) = n := by omega
              dsimp [g]
              rw [hidx, eUnit_sub]
              have hint : eUnit ((m : ℝ) * ((n - n1 + 1 : ℕ) : ℝ)) = 1 := by
                have : (m : ℝ) * ((n - n1 + 1 : ℕ) : ℝ) = ((m * ((n - n1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
                  push_cast; ring
                rw [this]
                exact eUnit_int_mul _
              rw [hint, star_one, mul_one]
          rw [hbij]
        rw [hshift]
        refine kusmin_landau_seq hθ0 hθ1 ?_ ?_
        · intro j hj1 hj2
          have hn_le : n1 + j - 1 + 1 ≤ N := by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn2).1).1).2
            omega
          have hdm := hdiff_mono (n1 + j - 1) (by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn1).1).1).1
            omega) hn_le
          dsimp [g]
          have hc1 : ((n1 + j : ℕ) : ℝ) = ((n1 + j - 1 : ℕ) : ℝ) + 1 := by
            have : n1 + j = (n1 + j - 1) + 1 := by omega
            rw [this]; push_cast; ring
          have hc2 : ((n1 + (j + 1) : ℕ) : ℝ) = ((n1 + j - 1 + 1 : ℕ) : ℝ) + 1 := by
            have : n1 + (j + 1) = (n1 + j - 1 + 1) + 1 := by omega
            rw [this]; push_cast; ring
          have hc3 : ((n1 + j - 1 + 1 : ℕ) : ℝ) = ((n1 + j : ℕ) : ℝ) := by
            congr 1; omega
          have hsub1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          have hsub2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
          rw [hc2, hc3, hsub1, hsub2]
          rw [hc3] at hdm
          have hc1' : a + ((n1 + j : ℕ) : ℝ) = a + ((n1 + j - 1 : ℕ) : ℝ) + 1 := by linarith
          have ha1 : a + (((n1 + j : ℕ) : ℝ) + 1) = a + ((n1 + j : ℕ) : ℝ) + 1 := by ring
          rw [ha1]
          rw [← hc1'] at hdm
          linarith
        · intro j hj1 hj2
          have hk_mem : n1 + j - 1 ∈ Bm := by
            rw [hBm_eq, mem_Icc]; omega
          have hk_Icc := mem_Icc.mp (mem_filter.mp (mem_filter.mp hk_mem).1).1
          have hmvt := hmvt_diff (n1 + j - 1) hk_Icc.1 hk_Icc.2
          have hlo := (mem_filter.mp hk_mem).2.1
          have hhi := (mem_filter.mp hk_mem).2.2
          dsimp [g]
          have hc : ((n1 + j : ℕ) : ℝ) = ((n1 + j - 1 : ℕ) : ℝ) + 1 := by
            have : n1 + j = (n1 + j - 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hc]
          have hjc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hjc]
          have harg : a + (((n1 + j - 1 : ℕ) : ℝ) + 1) = a + ((n1 + j - 1 : ℕ) : ℝ) + 1 := by ring
          rw [harg]
          constructor <;> linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hAm_norm : ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖ ≤ θ / lam + 1 := by
      calc ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖
          ≤ ∑ n ∈ Am, ‖eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
        _ = (Am.card : ℝ) := by simp [norm_eUnit]
        _ ≤ θ / lam + 1 := hAm_card
    have hCm_norm : ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ ≤ θ / lam + 2 := by
      calc ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖
          ≤ ∑ n ∈ Cm, ‖eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
        _ = (Cm.card : ℝ) := by simp [norm_eUnit]
        _ ≤ θ / lam + 2 := hCm_card
    have hsqrt_le : Real.sqrt lam ≤ 1 := by
      calc Real.sqrt lam ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlam1
        _ = 1 := Real.sqrt_one
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    have h1_le : (1 : ℝ) ≤ 1 / Real.sqrt lam := by
      rw [le_div_iff₀ hsqrt_pos]; linarith
    have hθ_div : θ / lam ≤ 1 / Real.sqrt lam := by
      calc θ / lam ≤ Real.sqrt lam / lam := div_le_div_of_nonneg_right hθ_le_sqrt hlam0.le
        _ = 1 / Real.sqrt lam := by
            rw [div_eq_div_iff hlam0.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hlam0.le]
    rw [hsplit]
    calc ‖(∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) + (∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))) +
            (∑ n ∈ Cm, eUnit (f (a + (n : ℝ))))‖
        ≤ ‖(∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) + (∑ n ∈ Bm, eUnit (f (a + (n : ℝ))))‖ +
            ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ := norm_add_le _ _
      _ ≤ ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖ + ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ +
            ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (θ / lam + 1) + (2 / θ) + (θ / lam + 2) := by linarith
      _ ≤ (1 / Real.sqrt lam + 1) + (2 * (4 + 1 / Real.sqrt lam)) + (1 / Real.sqrt lam + 2) := by
          have : 2 / θ = 2 * (1 / θ) := by ring
          linarith
      _ = 4 / Real.sqrt lam + 11 := by ring
      _ ≤ 15 / Real.sqrt lam := by
          have h11 : (11 : ℝ) ≤ 11 / Real.sqrt lam := by
            have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 11)
            linarith [show 11 * (1 / Real.sqrt lam) = 11 / Real.sqrt lam by ring]
          have hsum15 : 4 / Real.sqrt lam + 11 / Real.sqrt lam = 15 / Real.sqrt lam := by ring
          linarith
  have hm_card : ((Icc mmin mmax).card : ℝ) ≤ α * lam * ((N : ℝ) + 1) + 2 := by
    have hle_m : mmin ≤ mmax := Int.floor_mono (hmono_f' _ _ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)
    have hcard_eq : ((Icc mmin mmax).card : ℝ) = (mmax : ℝ) - (mmin : ℝ) + 1 := by
      have h1 : (Icc mmin mmax).card = (mmax + 1 - mmin).toNat := Int.card_Icc mmin mmax
      rw [h1]
      have hnn : 0 ≤ mmax + 1 - mmin := by omega
      have h2 : (((mmax + 1 - mmin).toNat : ℕ) : ℝ) = ((mmax + 1 - mmin : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [h2]; push_cast; ring
    rw [hcard_eq]
    have h1 : (mmax : ℝ) ≤ deriv f b := Int.floor_le _
    have h2' : deriv f a - 1 < (mmin : ℝ) := by linarith [Int.lt_floor_add_one (deriv f a)]
    have h3 : deriv f b - deriv f a ≤ α * lam * (b - a) := hlip a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    have hba : b - a = (N : ℝ) + 1 := by dsimp [b]; ring
    rw [hba] at h3
    linarith
  rw [hpartition]
  have hsqrt_eq : lam ^ (1 / 2 : ℝ) = Real.sqrt lam := (Real.sqrt_eq_rpow lam).symm
  have hsqrt_inv : lam ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam := by
    rw [Real.rpow_neg hlam0.le, hsqrt_eq, one_div]
  rw [hsqrt_eq, hsqrt_inv]
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hlam_div : lam / Real.sqrt lam = Real.sqrt lam := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlam0.le]
  have hsqrt_le : Real.sqrt lam ≤ 1 / Real.sqrt lam := by
    have : Real.sqrt lam ≤ 1 := (Real.sqrt_le_sqrt hlam1).trans_eq Real.sqrt_one
    rw [le_div_iff₀ hsqrt_pos]; nlinarith
  calc ‖∑ m ∈ Icc mmin mmax,
          ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
            eUnit (f (a + (n : ℝ)))‖
      ≤ ∑ m ∈ Icc mmin mmax,
          ‖∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
            eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc mmin mmax, (15 / Real.sqrt lam) := sum_le_sum hfiber_bd
    _ = ((Icc mmin mmax).card : ℝ) * (15 / Real.sqrt lam) := by simp
    _ ≤ (α * lam * ((N : ℝ) + 1) + 2) * (15 / Real.sqrt lam) := by
        exact mul_le_mul_of_nonneg_right hm_card (by positivity)
    _ = 15 * α * (N : ℝ) * (lam / Real.sqrt lam) + 15 * α * (lam / Real.sqrt lam) +
          30 * (1 / Real.sqrt lam) := by ring
    _ = 15 * α * (N : ℝ) * Real.sqrt lam + 15 * α * Real.sqrt lam + 30 * (1 / Real.sqrt lam) := by
        rw [hlam_div]
    _ ≤ 45 * α * ((N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
        have h1 : 15 * α * Real.sqrt lam ≤ 15 * α * (1 / Real.sqrt lam) := by
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have h2 : 30 * (1 / Real.sqrt lam) ≤ 30 * α * (1 / Real.sqrt lam) := by
          have : (30 : ℝ) ≤ 30 * α := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h3 : 0 ≤ 30 * α * (N : ℝ) * Real.sqrt lam := by positivity
        linarith
lemma abel_sum_decreasing_weight {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw_nn : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ w n)
    (hw_anti : ∀ n, 1 ≤ n → n + 1 ≤ N → w (n + 1) ≤ w n)
    (hpart : ∀ m, 1 ≤ m → m ≤ N → ‖∑ n ∈ Icc 1 m, c n‖ ≤ B) :
    ‖∑ n ∈ Icc 1 N, c n * (w n : ℂ)‖ ≤ w 1 * B := by
  let S : ℕ → ℂ := fun m => ∑ n ∈ Icc 1 m, c n
  have habel : ∑ n ∈ Icc 1 N, c n * (w n : ℂ) =
      S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ) := by
    clear hw_nn hw_anti hpart
    induction N, hN using Nat.le_induction with
    | base => simp [S]
    | succ M hM ih =>
      have h1 : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp), ih, h2, sum_insert (by simp; omega)]
      have hSM : S (M + 1) = S M + c (M + 1) := by
        dsimp [S]; rw [h1, sum_insert (by simp), add_comm]
      rw [hSM]
      push_cast
      ring
  rw [habel]
  have htele : w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1)) = w 1 := by
    clear hw_nn hw_anti hpart habel
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have h2 : Icc 1 (M + 1 - 1) = insert M (Icc 1 (M - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp; omega)]
      linarith
  calc ‖S N * (w N : ℂ) + ∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖
      ≤ ‖S N * (w N : ℂ)‖ + ‖∑ m ∈ Icc 1 (N - 1), S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ‖S N‖ * w N + ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn N hN le_rfl)]
        gcongr; exact norm_sum_le _ _
    _ ≤ B * w N + ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
        have h1 : ‖S N‖ * w N ≤ B * w N :=
          mul_le_mul_of_nonneg_right (hpart N hN le_rfl) (hw_nn N hN le_rfl)
        have h2 : ∑ m ∈ Icc 1 (N - 1), ‖S m * ((w m - w (m + 1) : ℝ) : ℂ)‖ ≤
            ∑ m ∈ Icc 1 (N - 1), B * (w m - w (m + 1)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_Icc] at hm
          have hdiff : 0 ≤ w m - w (m + 1) := sub_nonneg.mpr (hw_anti m hm.1 (by omega))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hpart m hm.1 (by omega)) hdiff
        linarith
    _ = B * (w N + ∑ m ∈ Icc 1 (N - 1), (w m - w (m + 1))) := by
        rw [← mul_sum]; ring
    _ = w 1 * B := by rw [htele, mul_comm]
end VDCHelpers

open Finset MeasureTheory Set Complex
open scoped Classical Topology
open OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

namespace Erdos67F1H3

/- ## Section 0: Scale Definitions and Measurability -/

private noncomputable def Pscale (P₁ Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)

private noncomputable def Qscale (Q₁ : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)

private def activeScale (X Q₁ : ℝ) (j : ℕ) : Prop :=
  1 ≤ j ∧ Qscale Q₁ j ≤ Real.exp (Real.sqrt (Real.log X))

private def typicalSet (X P₁ Q₁ : ℝ) : Set ℕ :=
  {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, activeScale X Q₁ j →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pscale P₁ Q₁ j ≤ p ∧ (p : ℝ) ≤ Qscale Q₁ j}

private noncomputable def Hscale (P₁ Q₁ : ℝ) (j : ℕ) : ℕ :=
  max 1 ⌈(j : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))⌉₊

private noncomputable def primeBlock (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) (t : ℝ) : ℂ :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∑ p ∈ (Finset.Icc ⌈Pscale P₁ Q₁ j⌉₊ ⌊Qscale Q₁ j⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H)),
    f p * (p : ℂ) ^ (-(1 + Complex.I * t))

private def smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) (t : ℝ) : Prop :=
  let H : ℝ := (Hscale P₁ Q₁ j : ℝ)
  ∀ v : ℕ, ‖primeBlock P₁ Q₁ f j v t‖ ≤
    Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / H)

private def T3 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) : Set ℝ :=
  {t | ∀ j : ℕ, activeScale X Q₁ j → ¬ smallScale P₁ Q₁ f j t}

private lemma primeBlock_cont (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j v : ℕ) :
    Continuous (primeBlock P₁ Q₁ f j v) := by
  apply dirpoly_cont
  intro p hp
  exact (Finset.mem_filter.mp hp).2.1.pos

private lemma measurableSet_smallScale (P₁ Q₁ : ℝ) (f : ℕ → ℂ) (j : ℕ) :
    MeasurableSet {t : ℝ | smallScale P₁ Q₁ f j t} := by
  have heq : {t : ℝ | smallScale P₁ Q₁ f j t} =
      ⋂ v : ℕ, {t : ℝ | ‖primeBlock P₁ Q₁ f j v t‖ ≤
        Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (j : ℝ))) * (v : ℝ) / (Hscale P₁ Q₁ j : ℝ))} := by
    ext t; simp [smallScale]
  rw [heq]
  exact MeasurableSet.iInter fun v =>
    (isClosed_le (primeBlock_cont P₁ Q₁ f j v).norm continuous_const).measurableSet

private lemma measurableSet_T3 (X P₁ Q₁ : ℝ) (f : ℕ → ℂ) :
    MeasurableSet (T3 X P₁ Q₁ f) := by
  have heq : T3 X P₁ Q₁ f =
      ⋂ j : ℕ, ⋂ (_ : activeScale X Q₁ j), ({t : ℝ | smallScale P₁ Q₁ f j t})ᶜ := by
    ext t; simp [T3]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_smallScale P₁ Q₁ f j).compl

/- ## Section 1: Generalized MVT and Scale-`J` Measure Bound on `T₃` -/

private lemma log_dist_lowerN (X N : ℝ) (hX : 1 ≤ X) (_hXN : X ≤ N) (m n : ℕ)
    (hm1 : X ≤ m) (hm2 : (m : ℝ) ≤ N) (hn1 : X ≤ n) (hn2 : (n : ℝ) ≤ N) :
    |(m : ℝ) - n| / N ≤ |Real.log ((m : ℝ) / n)| := by
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [Real.log_div hm0.ne' hn0.ne']
  rcases le_total (n : ℝ) m with hnm | hmn
  · rw [abs_of_nonneg (sub_nonneg.mpr hnm),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 hnm))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hn0 hm0)
    rw [Real.log_div hn0.ne' hm0.ne'] at hlog
    have hstep : 1 - (n : ℝ) / m ≤ Real.log m - Real.log n := by linarith
    have hstep2 : ((m : ℝ) - n) / N ≤ 1 - (n : ℝ) / m := by
      rw [one_sub_div hm0.ne']
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) hm0 hm2
    exact hstep2.trans hstep
  · rw [abs_of_nonpos (sub_nonpos.mpr hmn),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hm0 hmn))]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
    rw [Real.log_div hm0.ne' hn0.ne'] at hlog
    have hstep : 1 - (m : ℝ) / n ≤ Real.log n - Real.log m := by linarith
    have hstep2 : -((m : ℝ) - n) / N ≤ 1 - (m : ℝ) / n := by
      rw [one_sub_div hn0.ne', neg_sub]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) hn0 hn2
    simpa [neg_div] using hstep2.trans hstep

set_option maxHeartbeats 800000 in
/-- General weighted `ℓ²` Mean Value Theorem on `[X, N]`. -/
lemma mvt_dirpoly_general (X N A : ℝ) (hX : 1 ≤ X) (hXN : X ≤ N) (hA : 0 < A) (a : ℕ → ℂ) :
    ∫ t in (-A)..A,
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊N⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      80 * (A + N) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊N⌋₊, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  set I := Finset.Icc ⌈X⌉₊ ⌊N⌋₊ with hI
  set F : ℝ → ℂ := fun t => ∑ n ∈ I, a n * (n : ℂ) ^ (-(1 + Complex.I * t))
  have hmem_bounds : ∀ n ∈ I, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ N ∧ 0 < n := by
    intro n hn
    have h1 : X ≤ (n : ℝ) := le_trans (Nat.le_ceil X) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have h2 : (n : ℝ) ≤ N :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le hN0.le)
    have h3 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    exact ⟨h1, h2, h3⟩
  have hF_cont : Continuous F := dirpoly_cont I a (fun n hn => (hmem_bounds n hn).2.2)
  have hF_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖F t‖ ^ 2 ≤ B := by
    refine ⟨(∑ n ∈ I, ‖a n‖) ^ 2, sq_nonneg _, fun t => ?_⟩
    have h1 : ‖F t‖ ≤ ∑ n ∈ I, ‖a n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (hmem_bounds n hn).2.2
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (hmem_bounds n hn).2.2]
      have hre : (-(1 + Complex.I * (t : ℂ))).re = -1 := by simp
      rw [hre, Real.rpow_neg_one]
      have hinv : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_trans hX (hmem_bounds n hn).1)
      nlinarith [norm_nonneg (a n)]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨B, _, hFB⟩ := hF_bd
  have hwt_int : Integrable (fun t : ℝ => Real.exp (-|t| / A) * ‖F t‖ ^ 2) := by
    refine ((exp_abs_div_integrable A hA).mul_const B).mono'
      (Continuous.mul (by fun_prop) (hF_cont.norm.pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hFB t) (Real.exp_pos _).le
  have hstep1 : ∫ t in (-A)..A, ‖F t‖ ^ 2 ≤
      Real.exp 1 * ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hmono : ∫ t in Ioc (-A) A, ‖F t‖ ^ 2 ≤
        ∫ t in Ioc (-A) A, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) := by
      refine setIntegral_mono_on (hF_cont.norm.pow 2).integrableOn_Ioc
        ((hwt_int.const_mul (Real.exp 1)).integrableOn) measurableSet_Ioc fun t ht => ?_
      have habs : |t| ≤ A := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h1 : -1 ≤ -|t| / A := by rw [le_div_iff₀ hA]; linarith
      have hexp : 1 ≤ Real.exp 1 * Real.exp (-|t| / A) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
      nlinarith [sq_nonneg ‖F t‖]
    have hset : ∫ t in Ioc (-A) A, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) ≤
        ∫ t : ℝ, Real.exp 1 * (Real.exp (-|t| / A) * ‖F t‖ ^ 2) :=
      setIntegral_le_integral (hwt_int.const_mul _)
        (Filter.Eventually.of_forall fun t => by positivity)
    exact hmono.trans (hset.trans_eq (integral_const_mul _ _))
  have hexpand : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 =
      ∑ m ∈ I, ∑ n ∈ I,
        ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) := by
    have hpt : ∀ t : ℝ, ((Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))) *
            (((Real.exp (-|t| / A) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (t * Real.log ((n : ℝ) / m) : ℝ))) := by
      intro t
      have hnorm : ((‖F t‖ ^ 2 : ℝ) : ℂ) = F t * starRingEnd ℂ (F t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [Complex.ofReal_mul, hnorm]
      simp only [F, map_sum]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (hmem_bounds m hm).2.2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (hmem_bounds n hn).2.2
      have hm_pow : (m : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
          (m : ℂ)⁻¹ * Complex.exp (-Complex.I * (t * Real.log (m : ℝ) : ℝ)) := by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm0.ne')]
        have hlog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hm0.le]
        rw [hlog, mul_neg, mul_add, mul_one, Complex.exp_neg, Complex.exp_add,
          ← Complex.ofReal_exp, Real.exp_log hm0, Complex.ofReal_natCast, mul_inv,
          ← Complex.exp_neg]
        congr 1; push_cast; ring
      have hn_pow : starRingEnd ℂ ((n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) =
          (n : ℂ)⁻¹ * Complex.exp (Complex.I * (t * Real.log (n : ℝ) : ℝ)) := by
        have hpow : (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
            (n : ℂ)⁻¹ * Complex.exp (-Complex.I * (t * Real.log (n : ℝ) : ℝ)) := by
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne')]
          have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, Complex.ofReal_log hn0.le]
          rw [hlog, mul_neg, mul_add, mul_one, Complex.exp_neg, Complex.exp_add,
            ← Complex.ofReal_exp, Real.exp_log hn0, Complex.ofReal_natCast, mul_inv,
            ← Complex.exp_neg]
          congr 1; push_cast; ring
        rw [hpow, map_mul, map_inv₀, map_natCast, ← Complex.exp_conj]
        congr 2; rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [map_mul, hm_pow, hn_pow]
      have hexp_comb : Complex.exp (-Complex.I * (t * Real.log (m : ℝ) : ℝ)) *
          Complex.exp (Complex.I * (t * Real.log (n : ℝ) : ℝ)) =
          Complex.exp (Complex.I * (t * Real.log ((n : ℝ) / m) : ℝ)) := by
        rw [← Complex.exp_add, Real.log_div hn0.ne' hm0.ne']
        congr 1; push_cast; ring
      calc ((Real.exp (-|t| / A) : ℝ) : ℂ) *
            (a m * ((m : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(t * Real.log ↑m))) *
              (starRingEnd ℂ (a n) * ((n : ℂ)⁻¹ * Complex.exp (Complex.I * ↑(t * Real.log ↑n)))))
          = (a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ))) *
              (((Real.exp (-|t| / A) : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * ↑(t * Real.log ↑m)) *
                  Complex.exp (Complex.I * ↑(t * Real.log ↑n)))) := by
            rw [div_eq_mul_inv (a := a m * starRingEnd ℂ (a n)), mul_inv_rev]; ring
        _ = (a m * starRingEnd ℂ (a n) / ((m : ℂ) * (n : ℂ))) *
              (((Real.exp (-|t| / A) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ↑(t * Real.log (↑n / ↑m)))) := by
            rw [hexp_comb]
    have hker_int : ∀ ξ : ℝ, Integrable (fun t : ℝ =>
        ((Real.exp (-|t| / A) : ℝ) : ℂ) * Complex.exp (Complex.I * (t * ξ : ℝ))) := by
      intro ξ
      refine (exp_abs_div_integrable A hA).mono'
        (Continuous.mul (by fun_prop) (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hC : ((∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ I, ∑ n ∈ I,
          ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))) *
            ((2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) : ℝ) : ℂ) := by
      change Complex.ofRealCLM (∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2) = _
      rw [← Complex.ofRealCLM.integral_comp_comm hwt_int]
      change ∫ t : ℝ, ((Real.exp (-|t| / A) * ‖F t‖ ^ 2 : ℝ) : ℂ) = _
      simp_rw [hpt]
      rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ =>
        (hker_int _).const_mul _))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [integral_finsetSum _ (fun n _ => (hker_int _).const_mul _)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul, exp_kernel_integral A _ hA]
    have := congrArg Complex.re hC
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] using this
  set K : ℕ → ℕ → ℝ := fun m n =>
    (1 : ℝ) / (1 + (A / N * |(n : ℝ) - m|) ^ 2)
  have hK_symm : ∀ m n, K m n = K n m := fun m n => by simp only [K, abs_sub_comm]
  set w : ℕ → ℝ := fun n => ‖a n‖ ^ 2 / (n : ℝ) ^ 2
  have hterm : ∀ m ∈ I, ∀ n ∈ I,
      ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
        (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) ≤
      A * ((w m + w n) * K m n) := by
    intro m hm n hn
    have ⟨hm1, hm2, _⟩ := hmem_bounds m hm
    have ⟨hn1, hn2, _⟩ := hmem_bounds n hn
    have hre : ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re ≤ (w m + w n) / 2 := by
      calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re
          ≤ ‖(a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))‖ := Complex.re_le_norm _
        _ = (‖a m‖ / m) * (‖a n‖ / n) := by
            rw [norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast,
              Complex.norm_natCast]; ring
        _ ≤ ((‖a m‖ / m) ^ 2 + (‖a n‖ / n) ^ 2) / 2 := by
            nlinarith [sq_nonneg (‖a m‖ / m - ‖a n‖ / n)]
        _ = (w m + w n) / 2 := by simp only [w, div_pow]
    have hlog : |(n : ℝ) - m| / N ≤ |Real.log ((n : ℝ) / m)| :=
      log_dist_lowerN X N hX hXN n m hn1 hn2 hm1 hm2
    have hden : (A / N * |(n : ℝ) - m|) ^ 2 ≤ (A * Real.log ((n : ℝ) / m)) ^ 2 := by
      have h1 : A / N * |(n : ℝ) - m| ≤ A * |Real.log ((n : ℝ) / m)| := by
        have := mul_le_mul_of_nonneg_left hlog hA.le
        linarith [show A / N * |(n : ℝ) - m| = A * (|(n : ℝ) - m| / N) by ring]
      have h2 : 0 ≤ A / N * |(n : ℝ) - m| := by positivity
      rw [show (A * Real.log ((n : ℝ) / m)) ^ 2 = (A * |Real.log ((n : ℝ) / m)|) ^ 2 by
        rw [mul_pow, mul_pow, sq_abs]]
      nlinarith
    have hfrac : 2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2) ≤ 2 * A * K m n := by
      rw [show 2 * A * K m n = 2 * A / (1 + (A / N * |(n : ℝ) - m|) ^ 2) by
        simp [K]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    calc ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
          (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ((w m + w n) / 2) * (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2)) :=
          mul_le_mul_of_nonneg_right hre (by positivity)
      _ ≤ ((w m + w n) / 2) * (2 * A * K m n) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = A * ((w m + w n) * K m n) := by ring
  have hinner : ∀ m ∈ I, ∑ n ∈ I, K m n ≤ 3 + Real.pi * N / A := by
    intro m hm
    set c := A / N with hc
    have hc0 : 0 < c := by positivity
    set M := ⌊N⌋₊ with hM
    have hsplit : ∑ n ∈ I, K m n ≤
        1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
      have hsub : I ⊆ {m} ∪ (Finset.Icc 1 M).image (fun k => m + k) ∪
          (Finset.Icc 1 (min M m)).image (fun k => m - k) := by
        intro n hn
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · right; refine ⟨m - n, ⟨by omega, le_min ?_ (by omega)⟩, by omega⟩
          have := (Finset.mem_Icc.mp hm).2; omega
        · left; left; rfl
        · left; right; refine ⟨n - m, ⟨by omega, ?_⟩, by omega⟩
          have := (Finset.mem_Icc.mp hn).2; omega
      calc ∑ n ∈ I, K m n
          ≤ ∑ n ∈ ({m} ∪ (Finset.Icc 1 M).image (fun k => m + k) ∪
              (Finset.Icc 1 (min M m)).image (fun k => m - k)), K m n :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by simp [K]; positivity)
        _ ≤ K m m +
            ∑ n ∈ (Finset.Icc 1 M).image (fun k => m + k), K m n +
            ∑ n ∈ (Finset.Icc 1 (min M m)).image (fun k => m - k), K m n := by
            have hu : ∀ s₁ s₂ : Finset ℕ,
                ∑ n ∈ s₁ ∪ s₂, K m n ≤ ∑ n ∈ s₁, K m n + ∑ n ∈ s₂, K m n := by
              intro s₁ s₂
              have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun n => K m n)
              have hnn : 0 ≤ ∑ n ∈ s₁ ∩ s₂, K m n :=
                Finset.sum_nonneg (fun _ _ => by simp [K]; positivity)
              linarith
            have h1 := hu ({m} ∪ (Finset.Icc 1 M).image (fun k => m + k))
              ((Finset.Icc 1 (min M m)).image (fun k => m - k))
            have h2 := hu {m} ((Finset.Icc 1 M).image (fun k => m + k))
            simp only [Finset.sum_singleton] at h2
            linarith
        _ ≤ 1 + ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) +
            ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
            have h0 : K m m = 1 := by simp [K]
            have hplus : ∑ n ∈ (Finset.Icc 1 M).image (fun k => m + k), K m n ≤
                ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              refine (Finset.sum_image_le_of_nonneg (fun _ _ => by simp [K]; positivity)).trans
                (le_of_eq ?_)
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [K, hc, Nat.cast_add, add_sub_cancel_left,
                abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
            have hminus : ∑ n ∈ (Finset.Icc 1 (min M m)).image (fun k => m - k), K m n ≤
                ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by
              refine (Finset.sum_image_le_of_nonneg (fun _ _ => by simp [K]; positivity)).trans ?_
              have hmin_eq : ∑ k ∈ Finset.Icc 1 (min M m), K m (m - k) =
                  ∑ k ∈ Finset.Icc 1 (min M m), (1 : ℝ) / (1 + (c * k) ^ 2) := by
                refine Finset.sum_congr rfl fun k hk => ?_
                have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 (min_le_right _ _)
                simp only [K, hc, Nat.cast_sub hkm, show (m : ℝ) - k - m = -(k : ℝ) by ring,
                  abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
              rw [hmin_eq]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (min_le_left _ _)) (fun _ _ _ => by positivity)
            linarith
        _ = 1 + 2 * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (1 + (c * k) ^ 2) := by ring
    have htail := sum_inv_one_add_sq_le c hc0 M
    have hc_eq : Real.pi / (2 * c) = Real.pi * N / (2 * A) := by
      rw [hc]; field_simp
    have hc_eq2 : 2 * (Real.pi * N / (2 * A)) = Real.pi * N / A := by ring
    linarith
  have hsum_bd : ∫ t : ℝ, Real.exp (-|t| / A) * ‖F t‖ ^ 2 ≤
      2 * A * (3 + Real.pi * N / A) * ∑ m ∈ I, w m := by
    rw [hexpand]
    calc ∑ m ∈ I, ∑ n ∈ I,
            ((a m * starRingEnd ℂ (a n)) / ((m : ℂ) * (n : ℂ))).re *
              (2 * A / (1 + (A * Real.log ((n : ℝ) / m)) ^ 2))
        ≤ ∑ m ∈ I, ∑ n ∈ I, A * ((w m + w n) * K m n) :=
          Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => hterm m hm n hn
      _ = A * (∑ m ∈ I, ∑ n ∈ I, w m * K m n + ∑ m ∈ I, ∑ n ∈ I, w n * K m n) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
      _ = 2 * A * ∑ m ∈ I, w m * ∑ n ∈ I, K m n := by
          have hswap : ∑ m ∈ I, ∑ n ∈ I, w n * K m n = ∑ m ∈ I, ∑ n ∈ I, w m * K m n := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
            rw [hK_symm]
          rw [hswap]; simp_rw [← Finset.mul_sum]; ring
      _ ≤ 2 * A * ∑ m ∈ I, w m * (3 + Real.pi * N / A) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m hm =>
              mul_le_mul_of_nonneg_left (hinner m hm) (by simp [w]; positivity))
            (by positivity)
      _ = 2 * A * (3 + Real.pi * N / A) * ∑ m ∈ I, w m := by
          rw [← Finset.sum_mul]; ring
  have hcoef : Real.exp 1 * (2 * A * (3 + Real.pi * N / A)) ≤ 80 * (A + N) := by
    have heq : 2 * A * (3 + Real.pi * N / A) = 6 * A + 2 * Real.pi * N := by field_simp; ring
    rw [heq]
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have h1 : 6 * A + 2 * Real.pi * N ≤ 7 * (A + N) := by nlinarith
    have h2 : 0 ≤ 6 * A + 2 * Real.pi * N := by nlinarith [Real.pi_pos]
    nlinarith [Real.exp_pos 1]
  have hS0 : 0 ≤ ∑ m ∈ I, w m := Finset.sum_nonneg (fun _ _ => by simp [w]; positivity)
  calc ∫ t in (-A)..A, ‖F t‖ ^ 2
      ≤ Real.exp 1 * (2 * A * (3 + Real.pi * N / A) * ∑ m ∈ I, w m) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos 1).le)
    _ = (Real.exp 1 * (2 * A * (3 + Real.pi * N / A))) * ∑ m ∈ I, w m := by ring
    _ ≤ 80 * (A + N) * ∑ m ∈ I, w m := mul_le_mul_of_nonneg_right hcoef hS0

/-- Any integer `n` has at most `ℓ!` representations as a product of `ℓ` primes from `B`. -/
private lemma card_prime_tuples_le_factorial (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime)
    (ℓ : ℕ) (n : ℕ) :
    ((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card ≤
      ℓ.factorial := by
  induction ℓ generalizing n with
  | zero =>
    calc ((Finset.univ : Finset (Fin 0 → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card
        ≤ (Finset.univ : Finset (Fin 0 → B)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = Nat.factorial 0 := rfl
  | succ k ih =>
    set S := (Finset.univ : Finset (Fin (k + 1) → B)).filter (fun x => ∏ i, (x i : ℕ) = n)
    rcases S.eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
    · rw [hEmpty, Finset.card_empty]; exact Nat.zero_le _
    · set p₀ : ℕ := (x₀ 0 : ℕ)
      have hp₀_prime : p₀.Prime := hB p₀ (x₀ 0).2
      have hprod_x₀ : ∏ i : Fin (k + 1), (x₀ i : ℕ) = n := (Finset.mem_filter.mp hx₀).2
      have hp₀_dvd_n : p₀ ∣ n := by
        rw [← hprod_x₀]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin (k + 1)))
      have hcover : S ⊆ Finset.univ.biUnion (fun j : Fin (k + 1) =>
          S.filter (fun x => (x j : ℕ) = p₀)) := by
        intro x hx
        have hprod_x : ∏ i : Fin (k + 1), (x i : ℕ) = n := (Finset.mem_filter.mp hx).2
        have hp₀_dvd_prod : p₀ ∣ ∏ i : Fin (k + 1), (x i : ℕ) := by rwa [hprod_x]
        obtain ⟨j, _, hp₀_dvd_xj⟩ := (hp₀_prime.prime.dvd_finsetProd_iff _).mp hp₀_dvd_prod
        have hxj_prime : (x j : ℕ).Prime := hB (x j : ℕ) (x j).2
        have heq : (x j : ℕ) = p₀ := (hxj_prime.dvd_iff_eq hp₀_prime.ne_one).mp hp₀_dvd_xj
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hx, heq⟩⟩
      have hfiber : ∀ j : Fin (k + 1),
          (S.filter (fun x => (x j : ℕ) = p₀)).card ≤ k.factorial := by
        intro j
        set Fj := S.filter (fun x => (x j : ℕ) = p₀)
        set T := (Finset.univ : Finset (Fin k → B)).filter (fun y => ∏ i, (y i : ℕ) = n / p₀)
        have hinj : ∀ x ∈ Fj, (fun i : Fin k => x (j.succAbove i)) ∈ T := by
          intro x hx
          have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
          have hxj : (x j : ℕ) = p₀ := (Finset.mem_filter.mp hx).2
          have hprod : ∏ i : Fin (k + 1), (x i : ℕ) = n := (Finset.mem_filter.mp hxS).2
          rw [Fin.prod_univ_succAbove _ j, hxj] at hprod
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.eq_div_of_mul_eq_right hp₀_prime.ne_zero hprod⟩
        have hcard_le : Fj.card ≤ T.card := by
          refine Finset.card_le_card_of_injOn (fun x i => x (j.succAbove i)) hinj ?_
          intro x₁ hx₁ x₂ hx₂ heq
          funext i
          by_cases hij : i = j
          · subst hij
            exact Subtype.ext ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
            exact congrFun heq r
        exact hcard_le.trans (ih (n / p₀))
      calc S.card
          ≤ (Finset.univ.biUnion (fun j : Fin (k + 1) =>
              S.filter (fun x => (x j : ℕ) = p₀))).card := Finset.card_le_card hcover
        _ ≤ ∑ j : Fin (k + 1), (S.filter (fun x => (x j : ℕ) = p₀)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin (k + 1), k.factorial := Finset.sum_le_sum fun j _ => hfiber j
        _ = (k + 1) * k.factorial := by simp
        _ = (k + 1).factorial := by rw [Nat.factorial_succ]

/-- Simple `2ℓ`-th moment bound for a prime-block Dirichlet polynomial `Q_B(t)` supported on
`B ⊆ [Y, Y']`, using only `mvt_dirpoly_general` and `card_prime_tuples_le_factorial`. -/
private lemma primeBlock_moment_bound (Y Y' T : ℝ) (hY : 2 ≤ Y) (hYY' : Y ≤ Y') (hT : 0 < T)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ Y ≤ (p : ℝ) ∧ (p : ℝ) ≤ Y')
    (f : ℕ → ℂ) (hf : ∀ p, ‖f p‖ ≤ 1) :
    ∫ t in (-T)..T, ‖(∑ p ∈ B, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ‖ ^ 2 ≤
      80 * (T + Y' ^ ℓ) * ((ℓ.factorial : ℝ) / Y ^ ℓ) * (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ := by
  have hY0 : 0 < Y := by linarith
  have hY'0 : 0 < Y' := by linarith
  have hYℓ1 : 1 ≤ Y ^ ℓ := one_le_pow₀ (by linarith)
  have hYℓ_le : Y ^ ℓ ≤ Y' ^ ℓ := pow_le_pow_left₀ (by linarith) hYY' ℓ
  set J := Finset.Icc ⌈Y ^ ℓ⌉₊ ⌊Y' ^ ℓ⌋₊
  set a : ℕ → ℂ := fun n =>
    ∑ x ∈ (Finset.univ : Finset (Fin ℓ → B)),
      if ∏ i, (x i : ℕ) = n then ∏ i, f (x i) else 0
  have hmem_J : ∀ x : Fin ℓ → B, (∏ i, (x i : ℕ)) ∈ J := by
    intro x
    have hlo : Y ^ ℓ ≤ ((∏ i : Fin ℓ, (x i : ℕ) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      calc Y ^ ℓ = ∏ _i : Fin ℓ, Y := by simp
        _ ≤ ∏ i : Fin ℓ, ((x i : ℕ) : ℝ) :=
          Finset.prod_le_prod (fun _ _ => by linarith) (fun i _ => (hB (x i).1 (x i).2).2.1)
    have hhi : ((∏ i : Fin ℓ, (x i : ℕ) : ℕ) : ℝ) ≤ Y' ^ ℓ := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin ℓ, ((x i : ℕ) : ℝ) ≤ ∏ _i : Fin ℓ, Y' :=
            Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hB (x i).1 (x i).2).2.2)
        _ = Y' ^ ℓ := by simp
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo, Nat.le_floor hhi⟩
  have hexpand : ∀ t : ℝ,
      (∑ p ∈ B, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ =
        ∑ n ∈ J, a n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t
    have h1 : (∑ p ∈ B, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ =
        ∑ x : Fin ℓ → B, ∏ i : Fin ℓ, (f (x i) * ((x i : ℕ) : ℂ) ^ (-(1 + Complex.I * t))) := by
      rw [← Finset.sum_attach B (fun p => f p * (p : ℂ) ^ (-(1 + Complex.I * t)))]
      exact Fintype.sum_pow _ ℓ
    rw [h1]
    have h2 : ∀ x : Fin ℓ → B,
        (∏ i : Fin ℓ, (f (x i) * ((x i : ℕ) : ℂ) ^ (-(1 + Complex.I * t)))) =
          (∏ i : Fin ℓ, f (x i)) * (((∏ i : Fin ℓ, (x i : ℕ)) : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
      intro x
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Nat.cast_prod]
      have hpos : ∀ i : Fin ℓ, (0 : ℝ) < ((x i : ℕ) : ℝ) := fun i =>
        by exact_mod_cast (hB (x i).1 (x i).2).1.pos
      have hprod_cpow : ∀ (s : Finset (Fin ℓ)),
          ∏ i ∈ s, (((x i : ℕ) : ℂ) ^ (-(1 + Complex.I * t))) =
            (∏ i ∈ s, ((x i : ℕ) : ℂ)) ^ (-(1 + Complex.I * t)) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ih]
          have hpi : (0 : ℝ) < ((x i : ℕ) : ℝ) := hpos i
          have hps : (0 : ℝ) < ∏ j ∈ s, ((x j : ℕ) : ℝ) :=
            Finset.prod_pos fun j _ => hpos j
          have hcast_s : (∏ j ∈ s, ((x j : ℕ) : ℂ)) = Complex.ofReal (∏ j ∈ s, ((x j : ℕ) : ℝ)) := by
            rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun _ _ => (Complex.ofReal_natCast _).symm
          have hcast_i : ((x i : ℕ) : ℂ) = Complex.ofReal ((x i : ℕ) : ℝ) := (Complex.ofReal_natCast _).symm
          rw [hcast_s, hcast_i, ← Complex.mul_cpow_ofReal_nonneg hpi.le hps.le]
      exact hprod_cpow Finset.univ
    simp_rw [h2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin ℓ → B => ∏ i, (x i : ℕ))
      (fun x _ => hmem_J x)]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [a]
    rw [← Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  simp_rw [hexpand]
  have hmvt := mvt_dirpoly_general (Y ^ ℓ) (Y' ^ ℓ) T hYℓ1 hYℓ_le hT a
  have hdiag : ∑ n ∈ J, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 ≤
      ((ℓ.factorial : ℝ) / Y ^ ℓ) * (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ := by
    have ha_le : ∀ n ∈ J, ‖a n‖ ≤
        (((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) := by
      intro n _
      calc ‖a n‖
          ≤ ∑ x ∈ (Finset.univ : Finset (Fin ℓ → B)),
              ‖if ∏ i, (x i : ℕ) = n then ∏ i, f (x i) else 0‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin ℓ → B)),
              if ∏ i, (x i : ℕ) = n then (1 : ℝ) else 0 := Finset.sum_le_sum fun x _ => by
            split_ifs
            · calc ‖∏ i, f (x i)‖ = ∏ i, ‖f (x i)‖ := norm_prod _ _
                _ ≤ ∏ _i : Fin ℓ, (1 : ℝ) := Finset.prod_le_prod (fun _ _ => norm_nonneg _)
                    (fun i _ => hf (x i))
                _ = 1 := by simp
            · simp
        _ = (((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) := by
            rw [Finset.sum_boole]
    have hterm : ∀ n ∈ J, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        ((ℓ.factorial : ℝ) / Y ^ ℓ) *
          ((((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) / n) := by
      intro n hn
      have hnY : Y ^ ℓ ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnY
      have hc_le : (((Finset.univ : Finset (Fin ℓ → B)).filter
          (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) ≤ (ℓ.factorial : ℝ) := by
        exact_mod_cast card_prime_tuples_le_factorial B (fun p hp => (hB p hp).1) ℓ n
      have ha1 := ha_le n hn
      have ha2 : ‖a n‖ ^ 2 ≤ (ℓ.factorial : ℝ) *
          (((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) := by
        calc ‖a n‖ ^ 2 = ‖a n‖ * ‖a n‖ := sq _
          _ ≤ (ℓ.factorial : ℝ) *
                (((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) :=
              mul_le_mul (ha1.trans hc_le) ha1 (norm_nonneg _) (by positivity)
      calc ‖a n‖ ^ 2 / (n : ℝ) ^ 2
          = (‖a n‖ ^ 2 / (n : ℝ)) / (n : ℝ) := by ring
        _ ≤ ((ℓ.factorial : ℝ) *
              (((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) /
              (n : ℝ)) / Y ^ ℓ :=
            div_le_div₀ (by positivity)
              (div_le_div_of_nonneg_right ha2 hn0.le) (by positivity) hnY
        _ = ((ℓ.factorial : ℝ) / Y ^ ℓ) *
              ((((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) / n) := by
            ring
    have hsum_inv : ∑ n ∈ J,
        ((((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) / n) =
        (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ := by
      have h1 : (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ =
          ∑ x : Fin ℓ → B, ((∏ i : Fin ℓ, (x i : ℕ) : ℕ) : ℝ)⁻¹ := by
        rw [← Finset.sum_coe_sort B (fun p => (1 : ℝ) / p), Fintype.sum_pow]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [one_div]
        rw [Nat.cast_prod, Finset.prod_inv_distrib]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun x : Fin ℓ → B => ∏ i, (x i : ℕ))
        (fun x _ => hmem_J x)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
      simp [div_eq_mul_inv]
    calc ∑ n ∈ J, ‖a n‖ ^ 2 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ J, ((ℓ.factorial : ℝ) / Y ^ ℓ) *
            ((((Finset.univ : Finset (Fin ℓ → B)).filter (fun x => ∏ i, (x i : ℕ) = n)).card : ℝ) / n) :=
          Finset.sum_le_sum hterm
      _ = ((ℓ.factorial : ℝ) / Y ^ ℓ) * (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ := by
          rw [← Finset.mul_sum, hsum_inv]
  calc ∫ t in (-T)..T, ‖∑ n ∈ J, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
      ≤ 80 * (T + Y' ^ ℓ) * ∑ n ∈ J, ‖a n‖ ^ 2 / (n : ℝ) ^ 2 := hmvt
    _ ≤ 80 * (T + Y' ^ ℓ) * (((ℓ.factorial : ℝ) / Y ^ ℓ) * (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ) :=
        mul_le_mul_of_nonneg_left hdiag (by positivity)
    _ = 80 * (T + Y' ^ ℓ) * ((ℓ.factorial : ℝ) / Y ^ ℓ) * (∑ p ∈ B, (1 : ℝ) / p) ^ ℓ := by ring

private lemma log_le_rpow_div (u a : ℝ) (hu : 0 < u) (ha : 0 < a) :
    Real.log u ≤ u ^ a / a := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu a)
  rw [Real.log_rpow hu] at h1
  rw [le_div_iff₀ ha]
  linarith

private lemma exp_sub_one_le_three_mul (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 3 * x := by
  have h1 : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
    have := Real.add_one_le_exp (-(x / 2)); linarith
  have hpos : 0 < 1 - x / 2 := by linarith
  have hinv : Real.exp (x / 2) ≤ (1 - x / 2)⁻¹ := by
    rw [← inv_inv (Real.exp (x / 2)), ← Real.exp_neg]
    exact inv_anti₀ hpos h1
  have hsq : Real.exp x ≤ ((1 - x / 2) ^ 2)⁻¹ := by
    calc Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ ((1 - x / 2)⁻¹) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hinv 2
      _ = ((1 - x / 2) ^ 2)⁻¹ := by rw [inv_pow]
  have hpoly : 1 ≤ (1 + 3 * x) * (1 - x / 2) ^ 2 := by
    have : (1 + 3 * x) * (1 - x / 2) ^ 2 - 1 = x * (1 - x) * (2 - 3 / 4 * x) := by ring
    nlinarith [mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1)) (show (0 : ℝ) ≤ 2 - 3 / 4 * x by linarith)]
  have h2 : ((1 - x / 2) ^ 2)⁻¹ ≤ 1 + 3 * x := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  linarith

private lemma log_P1_ge_sixty {P₁ : ℝ} (hP₀ : (10 ^ 30 : ℝ) ≤ P₁) : 60 ≤ Real.log P₁ := by
  have h1 : Real.exp 60 ≤ (10 ^ 30 : ℝ) := by
    have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    calc Real.exp 60 = Real.exp 1 ^ 60 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 60 := pow_le_pow_left₀ (Real.exp_pos 1).le he 60
      _ = (9 : ℝ) ^ 30 := by norm_num
      _ ≤ (10 : ℝ) ^ 30 := pow_le_pow_left₀ (by norm_num) (by norm_num) 30
  have h2 : Real.exp 60 ≤ P₁ := h1.trans hP₀
  have := Real.log_le_log (Real.exp_pos 60) h2
  rwa [Real.log_exp] at this

private lemma exists_max_activeScale {X P₁ Q₁ : ℝ}
    (hX : Real.exp (10 ^ 60 : ℝ) ≤ X) (hP₀ : (10 ^ 30 : ℝ) ≤ P₁)
    (hPQ : P₁ ≤ Q₁) (hQX : Q₁ ≤ Real.exp (Real.sqrt (Real.log X))) :
    ∃ J : ℕ, activeScale X Q₁ J ∧ ¬ activeScale X Q₁ (J + 1) := by
  have hlogP₁ : 60 ≤ Real.log P₁ := log_P1_ge_sixty hP₀
  have hlogQ₁ : 60 ≤ Real.log Q₁ :=
    hlogP₁.trans (Real.log_le_log (by positivity) hPQ)
  have hlogX : (10 ^ 60 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hactive_le : ∀ j : ℕ, activeScale X Q₁ j → j ≤ ⌈Real.sqrt (Real.log X)⌉₊ := by
    intro j ⟨hj1, hjQ⟩
    by_cases h1 : j = 1
    · subst h1
      have h1s : (1 : ℝ) ≤ Real.sqrt (Real.log X) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
      have hc := Nat.le_ceil (Real.sqrt (Real.log X))
      exact_mod_cast h1s.trans hc
    · have hj2 : 2 ≤ j := by omega
      have hlogQ_le : (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j ≤ Real.sqrt (Real.log X) := by
        have hQeq : Qscale Q₁ j = Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) := by
          simp [Qscale, h1]
        rw [hQeq] at hjQ
        exact Real.exp_le_exp.mp hjQ
      have hj_le : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
        have h1' : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
          calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ j)) (by omega)
        have h2' : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ (by linarith)
        nlinarith
      exact Nat.le_ceil _ |> fun hc => by
        exact_mod_cast (hj_le.trans hlogQ_le |>.trans hc)
  set A := (Finset.Icc 1 ⌈Real.sqrt (Real.log X)⌉₊).filter (fun j => activeScale X Q₁ j)
  have h1_active : activeScale X Q₁ 1 := ⟨le_rfl, by simp [Qscale, hQX]⟩
  have h1_mem : 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hactive_le 1 h1_active⟩, h1_active⟩
  have hne : A.Nonempty := ⟨1, h1_mem⟩
  refine ⟨A.max' hne, (Finset.mem_filter.mp (Finset.max'_mem A hne)).2, ?_⟩
  intro hnext
  have hmem : A.max' hne + 1 ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hactive_le _ hnext⟩, hnext⟩
  have hle := Finset.le_max' A (A.max' hne + 1) hmem
  omega

private lemma Pscale_ge_P1 {P₁ Q₁ : ℝ} (hP₀ : (10 ^ 30 : ℝ) ≤ P₁) (hPQ : P₁ ≤ Q₁)
    {j : ℕ} (hj : 1 ≤ j) : P₁ ≤ Pscale P₁ Q₁ j := by
  have hlogP₁ : 60 ≤ Real.log P₁ := log_P1_ge_sixty hP₀
  have hlogQ₁ : 60 ≤ Real.log Q₁ := hlogP₁.trans (Real.log_le_log (by positivity) hPQ)
  by_cases h1 : j = 1
  · simp [Pscale, h1]
  · simp only [Pscale, h1, ↓reduceIte]
    nth_rw 1 [← Real.exp_log (show (0 : ℝ) < P₁ by positivity)]
    apply Real.exp_le_exp.mpr
    have hj1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ (by exact_mod_cast hj)
    have hq1 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
    have hmul : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) :=
      one_le_mul_of_one_le_of_one_le hj1 hq1
    exact le_mul_of_one_le_left (by linarith) hmul

private lemma J_le_log_log_div_four {X P₁ Q₁ : ℝ} {J : ℕ}
    (hX : Real.exp (10 ^ 60 : ℝ) ≤ X) (hP₀ : (10 ^ 30 : ℝ) ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (hJ2 : 2 ≤ J) (hJact : activeScale X Q₁ J) :
    (J : ℝ) ≤ Real.log (Real.log X) / 4 := by
  have hlogP₁ : 60 ≤ Real.log P₁ := log_P1_ge_sixty hP₀
  have hlogQ₁ : 60 ≤ Real.log Q₁ := hlogP₁.trans (Real.log_le_log (by positivity) hPQ)
  have hlogX : (10 ^ 60 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hQeq : Qscale Q₁ J = Real.exp ((J : ℝ) ^ (4 * J + 2) * Real.log Q₁ ^ J) := by
    simp [Qscale, show J ≠ 1 by omega]
  have hbound : (J : ℝ) ^ (4 * J + 2) * Real.log Q₁ ^ J ≤ Real.sqrt (Real.log X) := by
    have := hJact.2; rw [hQeq] at this; exact Real.exp_le_exp.mp this
  have hJpow : (J : ℝ) ^ (4 * J) ≤ Real.sqrt (Real.log X) := by
    have h1 : (J : ℝ) ^ (4 * J) ≤ (J : ℝ) ^ (4 * J + 2) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ J)) (by omega)
    have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ J := one_le_pow₀ (by linarith)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ J by positivity) (4 * J)]
  have hlog_step : (4 * J : ℝ) * Real.log J ≤ (1 / 2 : ℝ) * Real.log (Real.log X) := by
    have h1 := Real.log_le_log (by positivity) hJpow
    rw [Real.log_pow, Real.log_sqrt (by positivity)] at h1
    push_cast at h1; linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at this
  have hlogJ : (1 / 2 : ℝ) ≤ Real.log J :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hJ2))
  nlinarith

private lemma log_Pscale_J_ge {X P₁ Q₁ : ℝ} {J : ℕ}
    (hX : Real.exp (10 ^ 60 : ℝ) ≤ X) (hP₀ : (10 ^ 30 : ℝ) ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (hJ2 : 2 ≤ J) (hJnext : ¬ activeScale X Q₁ (J + 1)) :
    Real.log X ^ (1 / 6 : ℝ) ≤ Real.log (Pscale P₁ Q₁ J) := by
  have hlogP₁ : 60 ≤ Real.log P₁ := log_P1_ge_sixty hP₀
  have hlogQ₁ : 60 ≤ Real.log Q₁ := hlogP₁.trans (Real.log_le_log (by positivity) hPQ)
  have hlogX : (10 ^ 60 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hQnext : Real.sqrt (Real.log X) < ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) * Real.log Q₁ ^ (J + 1) := by
    by_contra hle
    push Not at hle
    apply hJnext
    refine ⟨by omega, ?_⟩
    simp only [Qscale, show J + 1 ≠ 1 by omega, ↓reduceIte]
    exact Real.exp_le_exp.mpr hle
  have hPeq : Real.log (Pscale P₁ Q₁ J) = (J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁ := by
    simp [Pscale, show J ≠ 1 by omega]
  have hcube : Real.sqrt (Real.log X) ≤ Real.log (Pscale P₁ Q₁ J) ^ 3 := by
    rw [hPeq]
    have h1 : ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) ≤ (J : ℝ) ^ (12 * J) := by
      have hJge2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
      have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * J := by push_cast; linarith
      have hexp : 4 * (J + 1) + 2 ≤ 7 * J := by omega
      calc ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2)
          ≤ ((3 / 2 : ℝ) * J) ^ (4 * (J + 1) + 2) :=
            pow_le_pow_left₀ (by positivity) hJ1 _
        _ ≤ ((3 / 2 : ℝ) * J) ^ (7 * J) :=
            pow_le_pow_right₀ (by linarith) hexp
        _ = ((3 / 2 : ℝ) ^ 7) ^ J * (J : ℝ) ^ (7 * J) := by rw [mul_pow, pow_mul]
        _ ≤ ((2 : ℝ) ^ 5) ^ J * (J : ℝ) ^ (7 * J) := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by norm_num) J) (by positivity)
        _ ≤ ((J : ℝ) ^ 5) ^ J * (J : ℝ) ^ (7 * J) := by
            refine mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hJge2 5) J) (by positivity)
        _ = (J : ℝ) ^ (12 * J) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    have h2 : Real.log Q₁ ^ (J + 1) ≤ Real.log Q₁ ^ (3 * (J - 1)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : (1 : ℝ) ≤ Real.log P₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : ((J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁) ^ 3 =
        (J : ℝ) ^ (12 * J) * Real.log Q₁ ^ (3 * (J - 1)) * Real.log P₁ ^ 3 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      congr 1; congr 1; · congr 1; omega
      · congr 1; omega
    rw [h4]
    have hprod : ((J + 1 : ℕ) : ℝ) ^ (4 * (J + 1) + 2) * Real.log Q₁ ^ (J + 1) ≤
        (J : ℝ) ^ (12 * J) * Real.log Q₁ ^ (3 * (J - 1)) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [hQnext, hprod, h3, show (0 : ℝ) ≤ (J : ℝ) ^ (12 * J) * Real.log Q₁ ^ (3 * (J - 1)) by positivity]
  have hPpos : 0 ≤ Real.log (Pscale P₁ Q₁ J) := by
    rw [hPeq]; positivity
  have hpow3 : (Real.log X ^ (1 / 6 : ℝ)) ^ (3 : ℕ) ≤ Real.log (Pscale P₁ Q₁ J) ^ (3 : ℕ) := by
    calc (Real.log X ^ (1 / 6 : ℝ)) ^ (3 : ℕ)
        = Real.log X ^ ((1 / 6 : ℝ) * (3 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = Real.sqrt (Real.log X) := by rw [Real.sqrt_eq_rpow]; norm_num
      _ ≤ Real.log (Pscale P₁ Q₁ J) ^ 3 := hcube
  by_contra hlt
  push Not at hlt
  have hstrict : Real.log (Pscale P₁ Q₁ J) ^ (3 : ℕ) < (Real.log X ^ (1 / 6 : ℝ)) ^ (3 : ℕ) :=
    pow_lt_pow_left₀ hlt hPpos (by norm_num)
  linarith

private lemma Hscale_le_Pscale_div_exp {P₁ Q₁ : ℝ} {J : ℕ}
    (hP₀ : (10 ^ 30 : ℝ) ≤ P₁) (hPQ : P₁ ≤ Q₁) (hJ1 : 1 ≤ J) :
    (Hscale P₁ Q₁ J : ℝ) ≤ Pscale P₁ Q₁ J / Real.exp 1 := by
  have hlogP₁ : 60 ≤ Real.log P₁ := log_P1_ge_sixty hP₀
  have hlogQ₁ : 60 ≤ Real.log Q₁ := hlogP₁.trans (Real.log_le_log (by positivity) hPQ)
  have hlogQ13 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hP112 : P₁ ^ (1 / 12 : ℝ) ≤ P₁ / 100 := by
    have h1 : (100 : ℝ) ^ (12 : ℕ) ≤ P₁ ^ (11 : ℕ) := by
      calc (100 : ℝ) ^ (12 : ℕ) = (10 : ℝ) ^ 24 := by norm_num
        _ ≤ (10 ^ 30 : ℝ) ^ (11 : ℕ) := by norm_num
        _ ≤ P₁ ^ (11 : ℕ) := pow_le_pow_left₀ (by positivity) hP₀ 11
    have h2 : (100 * P₁ ^ (1 / 12 : ℝ)) ^ (12 : ℕ) ≤ P₁ ^ (12 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (P₁ ^ (1 / 12 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
      have : P₁ ^ 12 = P₁ ^ 11 * P₁ := by ring
      rw [this]; nlinarith [show (100 : ℝ) ^ 12 = 1000000000000000000000000 by norm_num]
    have h3 : 100 * P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 12 ≠ 0)
      linarith
    linarith
  have hH_le : (Hscale P₁ Q₁ J : ℝ) ≤ (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) + 1 := by
    have hratio : (J : ℝ) ^ 2 * (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) ≤
        (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := by
      refine mul_le_mul_of_nonneg_left (div_le_self (by positivity) hlogQ13) (by positivity)
    unfold Hscale
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le
    · have : (1 : ℝ) ≤ (J : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hJ1)
        have h2 : (1 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        nlinarith
      linarith
    · exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  by_cases h1 : J = 1
  · subst h1
    simp only [Pscale, ↓reduceIte, Nat.cast_one, one_pow, one_mul] at hH_le ⊢
    rw [le_div_iff₀ (Real.exp_pos 1)]
    nlinarith
  · have hJ2 : 2 ≤ J := by omega
    have hPscale_ge : (J : ℝ) ^ 2 * P₁ ≤ Pscale P₁ Q₁ J := by
      simp only [Pscale, h1, ↓reduceIte]
      have hJ_exp : (J : ℝ) ^ 2 ≤ Real.exp ((J : ℝ) ^ 2) := by
        have := Real.add_one_le_exp ((J : ℝ) ^ 2); linarith
      have hP1_exp : P₁ = Real.exp (Real.log P₁) := (Real.exp_log (by positivity)).symm
      calc (J : ℝ) ^ 2 * P₁ = (J : ℝ) ^ 2 * Real.exp (Real.log P₁) := by rw [← hP1_exp]
        _ ≤ Real.exp ((J : ℝ) ^ 2) * Real.exp (Real.log P₁) :=
            mul_le_mul_of_nonneg_right hJ_exp (Real.exp_pos _).le
        _ = Real.exp ((J : ℝ) ^ 2 + Real.log P₁) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁) := by
            apply Real.exp_le_exp.mpr
            have hJpow : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ (4 * J) :=
              pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ J)) (by omega)
            have hQpow : (60 : ℝ) ≤ Real.log Q₁ ^ (J - 1) := by
              calc (60 : ℝ) = 60 ^ 1 := by norm_num
                _ ≤ Real.log Q₁ ^ 1 := by linarith
                _ ≤ Real.log Q₁ ^ (J - 1) := pow_le_pow_right₀ (by linarith) (by omega)
            have hJ1' : (1 : ℝ) ≤ (J : ℝ) ^ (4 * J) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J))
            have hmul : (J : ℝ) ^ 2 * 60 ≤ (J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) :=
              mul_le_mul hJpow hQpow (by norm_num) (by positivity)
            have hmul2 : (J : ℝ) ^ 2 * 60 * Real.log P₁ ≤
                (J : ℝ) ^ (4 * J) * Real.log Q₁ ^ (J - 1) * Real.log P₁ :=
              mul_le_mul_of_nonneg_right hmul (by linarith)
            have hJsq1 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ J))
            have hJsq_le : (J : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 * Real.log P₁ :=
              le_mul_of_one_le_right (by positivity) (by linarith)
            have hLP_le : Real.log P₁ ≤ (J : ℝ) ^ 2 * Real.log P₁ :=
              le_mul_of_one_le_left (by linarith) hJsq1
            linarith
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have hJsq1 : (1 : ℝ) ≤ (J : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hJ1)
    nlinarith

set_option maxHeartbeats 1200000 in
/-- Scale-`J` measure bound on `T₃`: for `X ≥ exp(10^60)` and `P₁ ≥ 10^30`,
`∫ t in Ioc (-T) T ∩ T₃, 1 ≤ X^{1/3}` for any 1-bounded `f`. -/
lemma measure_T3_le (X P₁ Q₁ T : ℝ) (f : ℕ → ℂ)
    (hX : Real.exp (10 ^ 60 : ℝ) ≤ X)
    (hP₀ : (10 ^ 30 : ℝ) ≤ P₁)
    (hPQ_log : Real.log Q₁ ^ 480 ≤ P₁)
    (hPQ : P₁ ≤ Q₁)
    (hQX : Q₁ ≤ Real.exp (Real.sqrt (Real.log X)))
    (hT0 : 0 < T) (hTX : T ≤ X)
    (hf : ∀ p, ‖f p‖ ≤ 1) :
    ∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, (1 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
  have hlogP₁ : 60 ≤ Real.log P₁ := log_P1_ge_sixty hP₀
  have hlogQ₁ : 60 ≤ Real.log Q₁ := hlogP₁.trans (Real.log_le_log (by positivity) hPQ)
  have hlogX : (10 ^ 60 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX
    rwa [Real.log_exp] at this
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  obtain ⟨J, hJact, hJnext⟩ := exists_max_activeScale hX hP₀ hPQ hQX
  have hJ1 : 1 ≤ J := hJact.1
  set PJ := Pscale P₁ Q₁ J
  set QJ := Qscale Q₁ J
  set H : ℝ := (Hscale P₁ Q₁ J : ℝ)
  set α : ℝ := (1 / 6 : ℝ) - 1 / (24 * (J : ℝ))
  have hH1 : 1 ≤ H := Nat.one_le_cast.mpr (le_max_left 1 _)
  have hHpos : 0 < H := by linarith
  have hPJ_ge : P₁ ≤ PJ := Pscale_ge_P1 hP₀ hPQ hJ1
  have hPJ_pos : 0 < PJ := by linarith
  have hQJ_le : QJ ≤ Real.exp (Real.sqrt (Real.log X)) := hJact.2
  have hlogQJ_le : Real.log QJ ≤ Real.sqrt (Real.log X) := by
    have hQJ_pos : 0 < QJ := by
      by_cases h1 : J = 1
      · simp [QJ, Qscale, h1]; linarith
      · simp [QJ, Qscale, h1]; exact Real.exp_pos _
    have := Real.log_le_log hQJ_pos hQJ_le
    rwa [Real.log_exp] at this
  have hH_le_PJ : H ≤ PJ / Real.exp 1 := Hscale_le_Pscale_div_exp hP₀ hPQ hJ1
  have hα_pos : 0 < α := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    have : 1 / (24 * (J : ℝ)) ≤ 1 / 24 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    dsimp [α]; linarith
  -- Define the prime block B_v and exception set E_v for each v
  let Bv : ℕ → Finset ℕ := fun v =>
    (Finset.Icc ⌈PJ⌉₊ ⌊QJ⌋₊).filter
      (fun p : ℕ => p.Prime ∧ Real.exp ((v : ℝ) / H) ≤ (p : ℝ) ∧
        (p : ℝ) < Real.exp (((v + 1 : ℕ) : ℝ) / H))
  let Ev : ℕ → Set ℝ := fun v =>
    Set.Ioc (-T) T ∩ {t : ℝ | Real.exp (-α * (v : ℝ) / H) < ‖primeBlock P₁ Q₁ f J v t‖}
  set V : Finset ℕ := (Finset.Icc 0 ⌊H * Real.log QJ⌋₊).filter (fun v => (Bv v).Nonempty)
  -- Show Ioc (-T) T ∩ T3 ⊆ ⋃ v ∈ V, Ev v
  have hcover : Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f ⊆ ⋃ v ∈ V, Ev v := by
    intro t ⟨htI, htT3⟩
    have hnotSmall : ¬ smallScale P₁ Q₁ f J t := htT3 J hJact
    change ¬ (∀ v : ℕ, ‖primeBlock P₁ Q₁ f J v t‖ ≤
      Real.exp (-((1 / 6 : ℝ) - 1 / (24 * (J : ℝ))) * (v : ℝ) / (Hscale P₁ Q₁ J : ℝ))) at hnotSmall
    push Not at hnotSmall
    obtain ⟨v, hv⟩ := hnotSmall
    have hBv_ne : (Bv v).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : primeBlock P₁ Q₁ f J v t = 0 := by
        unfold primeBlock; dsimp only; change ∑ p ∈ Bv v, _ = 0; rw [hempty]
        simp
      rw [hzero, norm_zero] at hv
      linarith [Real.exp_pos (-α * (v : ℝ) / H)]
    obtain ⟨p, hp⟩ := hBv_ne
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le_QJ : (p : ℝ) ≤ QJ :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp_mem.1).2) (Nat.floor_le (by
        by_cases h1 : J = 1
        · simp [QJ, Qscale, h1]; linarith
        · simp [QJ, Qscale, h1]; exact (Real.exp_pos _).le))
    have hv_le : (v : ℝ) ≤ H * Real.log QJ := by
      have h1 : Real.exp ((v : ℝ) / H) ≤ QJ := hp_mem.2.2.1.trans hp_le_QJ
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp, div_le_iff₀ hHpos] at h2
      linarith
    have hv_V : v ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le v, Nat.le_floor hv_le⟩, ⟨p, hp⟩⟩
    exact Set.mem_biUnion hv_V ⟨htI, hv⟩
  -- Measure of Ioc (-T) T ∩ T3 is bounded by ∑ v ∈ V, ∫ t in Ev v, 1
  have hmeas_Ev : ∀ v, MeasurableSet (Ev v) := fun v =>
    measurableSet_Ioc.inter (isOpen_lt continuous_const (primeBlock_cont P₁ Q₁ f J v).norm).measurableSet
  have hsum_bound : ∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, (1 : ℝ) ≤
      ∑ v ∈ V, ∫ t in Ev v, (1 : ℝ) := by
    have h1 : ∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, (1 : ℝ) ≤
        ∫ t in (⋃ v ∈ V, Ev v), (1 : ℝ) := by
      apply setIntegral_mono_set
      · have hfinU : volume (⋃ v ∈ V, Ev v) ≠ ⊤ :=
          ne_top_of_lt ((measure_mono (Set.iUnion₂_subset fun v _ => Set.inter_subset_left)).trans_lt
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
        exact integrableOn_const (hs := hfinU)
      · exact ae_of_all _ fun _ => by norm_num
      · exact LE.le.eventuallyLE hcover
    have h2 : ∫ t in (⋃ v ∈ V, Ev v), (1 : ℝ) ≤ ∑ v ∈ V, ∫ t in Ev v, (1 : ℝ) := by
      simp only [setIntegral_const, smul_eq_mul, mul_one]
      have hmu_le : volume (⋃ v ∈ V, Ev v) ≤ ∑ v ∈ V, volume (Ev v) := measure_biUnion_finset_le V Ev
      have hfin : ∀ v ∈ V, volume (Ev v) ≠ ⊤ := fun v _ =>
        ((measure_mono Set.inter_subset_left).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne
      calc (volume (⋃ v ∈ V, Ev v)).toReal
          ≤ (∑ v ∈ V, volume (Ev v)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hmu_le
        _ = ∑ v ∈ V, (volume (Ev v)).toReal := ENNReal.toReal_sum hfin
    exact h1.trans h2
  -- Bound each ∫ t in Ev v, 1 for v ∈ V
  have hper_v : ∀ v ∈ V, ∫ t in Ev v, (1 : ℝ) ≤
      X ^ (1 / 3 : ℝ) / ((V.card : ℝ) + 1) := by
    intro v hv
    have hBv_ne : (Bv v).Nonempty := (Finset.mem_filter.mp hv).2
    obtain ⟨p₀, hp₀⟩ := hBv_ne
    have hp₀_m := Finset.mem_filter.mp hp₀
    have hp₀_ge_PJ : PJ ≤ (p₀ : ℝ) :=
      le_trans (Nat.le_ceil PJ) (Nat.cast_le.mpr (Finset.mem_Icc.mp hp₀_m.1).1)
    have hQJ_pos : 0 < QJ := by
      by_cases h1 : J = 1
      · simp [QJ, Qscale, h1]; linarith
      · simp [QJ, Qscale, h1]; exact Real.exp_pos _
    have hp₀_le_QJ : (p₀ : ℝ) ≤ QJ :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hp₀_m.1).2) (Nat.floor_le hQJ_pos.le)
    set Yv : ℝ := Real.exp ((v : ℝ) / H)
    set Y'v : ℝ := Real.exp (((v + 1 : ℕ) : ℝ) / H)
    have hYv_pos : 0 < Yv := Real.exp_pos _
    have hY'v_eq : Y'v = Yv * Real.exp (1 / H) := by
      dsimp [Yv, Y'v]; rw [← Real.exp_add]; congr 1; push_cast; ring
    have hYv_ge_PJ_e : PJ / Real.exp 1 ≤ Yv := by
      have h1 : PJ < Y'v := lt_of_le_of_lt hp₀_ge_PJ hp₀_m.2.2.2
      rw [hY'v_eq] at h1
      have h2 : Real.exp (1 / H) ≤ Real.exp 1 := Real.exp_le_exp.mpr (div_le_self zero_le_one hH1)
      have h3 : PJ ≤ Yv * Real.exp 1 := le_trans h1.le (mul_le_mul_of_nonneg_left h2 hYv_pos.le)
      exact (div_le_iff₀ (Real.exp_pos 1)).mpr h3
    have hYv_ge2 : 2 ≤ Yv := by
      have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have : (2 : ℝ) * Real.exp 1 ≤ PJ := by linarith
      exact le_trans ((le_div_iff₀ (Real.exp_pos 1)).mpr this) hYv_ge_PJ_e
    have hYv_le_QJ : Yv ≤ QJ := hp₀_m.2.2.1.trans hp₀_le_QJ
    have hYv_le_Y'v : Yv ≤ Y'v := by
      rw [hY'v_eq]; exact le_mul_of_one_le_right hYv_pos.le (Real.one_le_exp (by positivity))
    have hlogYv_pos : 0 < Real.log Yv := Real.log_pos (by linarith)
    -- Bound ∑ p ∈ Bv v, 1 / p ≤ 4 / H
    have hsum_inv_Bv : ∑ p ∈ Bv v, (1 : ℝ) / p ≤ 4 / H := by
      have hsub : Bv v ⊆ Finset.Icc ⌈Yv⌉₊ ⌊Y'v⌋₊ := by
        intro p hp
        have hm := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hm.2.2.1, Nat.le_floor hm.2.2.2.le⟩
      have hcard : ((Bv v).card : ℝ) ≤ 4 * Yv / H := by
        have hc1 : (Bv v).card ≤ ⌊Y'v⌋₊ + 1 - ⌈Yv⌉₊ :=
          (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
        have hc2 : ((Bv v).card : ℝ) ≤ Y'v - Yv + 1 := by
          by_cases hle : ⌈Yv⌉₊ ≤ ⌊Y'v⌋₊ + 1
          · have hcast : ((⌊Y'v⌋₊ + 1 - ⌈Yv⌉₊ : ℕ) : ℝ) = (⌊Y'v⌋₊ : ℝ) + 1 - (⌈Yv⌉₊ : ℝ) := by
              rw [Nat.cast_sub hle]; push_cast; rfl
            calc ((Bv v).card : ℝ) ≤ ((⌊Y'v⌋₊ + 1 - ⌈Yv⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc1
              _ = (⌊Y'v⌋₊ : ℝ) + 1 - (⌈Yv⌉₊ : ℝ) := hcast
              _ ≤ Y'v + 1 - Yv := by linarith [Nat.floor_le (by linarith : 0 ≤ Y'v), Nat.le_ceil Yv]
              _ = Y'v - Yv + 1 := by ring
          · have hzero : ⌊Y'v⌋₊ + 1 - ⌈Yv⌉₊ = 0 := Nat.sub_eq_zero_of_le (by omega)
            rw [hzero] at hc1
            have : (Bv v).card = 0 := Nat.eq_zero_of_le_zero hc1
            rw [this, Nat.cast_zero]; linarith
        have hdiff : Y'v - Yv ≤ 3 * Yv / H := by
          rw [hY'v_eq, show Yv * Real.exp (1 / H) - Yv = Yv * (Real.exp (1 / H) - 1) by ring]
          have hexp3 := exp_sub_one_le_three_mul (1 / H) (by positivity) (div_le_self zero_le_one hH1)
          calc Yv * (Real.exp (1 / H) - 1) ≤ Yv * (3 * (1 / H)) :=
                mul_le_mul_of_nonneg_left hexp3 hYv_pos.le
            _ = 3 * Yv / H := by ring
        have h1_le : 1 ≤ Yv / H := by
          rw [le_div_iff₀ hHpos, one_mul]; exact hH_le_PJ.trans hYv_ge_PJ_e
        have h4 : 3 * Yv / H + Yv / H = 4 * Yv / H := by ring
        linarith
      calc ∑ p ∈ Bv v, (1 : ℝ) / p
          ≤ ∑ _p ∈ Bv v, (1 : ℝ) / Yv := Finset.sum_le_sum fun p hp =>
            div_le_div_of_nonneg_left zero_le_one hYv_pos (Finset.mem_filter.mp hp).2.2.1
        _ = ((Bv v).card : ℝ) / Yv := by simp [div_eq_mul_inv]
        _ ≤ (4 * Yv / H) / Yv := div_le_div_of_nonneg_right hcard hYv_pos.le
        _ = 4 / H := by field_simp
    -- Choose ℓ = ⌈log X / log Yv⌉₊
    set ℓ : ℕ := ⌈Real.log X / Real.log Yv⌉₊
    have hℓ1 : 1 ≤ ℓ := by
      have hpos : 0 < Real.log X / Real.log Yv := div_pos (by linarith) hlogYv_pos
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hYvℓ_ge : X ≤ Yv ^ ℓ := by
      have h1 : Real.log X ≤ (ℓ : ℝ) * Real.log Yv :=
        (div_le_iff₀ hlogYv_pos).mp (Nat.le_ceil _)
      calc X = Real.exp (Real.log X) := (Real.exp_log hXpos).symm
        _ ≤ Real.exp ((ℓ : ℝ) * Real.log Yv) := Real.exp_le_exp.mpr h1
        _ = Yv ^ ℓ := by rw [← Real.log_pow, Real.exp_log (pow_pos hYv_pos ℓ)]
    have hYvℓ_le : Yv ^ ℓ ≤ X * QJ := by
      have h1 : (ℓ : ℝ) < Real.log X / Real.log Yv + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (ℓ : ℝ) * Real.log Yv ≤ Real.log X + Real.log Yv := by
        have := (mul_lt_mul_of_pos_right h1 hlogYv_pos).le
        rw [add_mul, div_mul_cancel₀ _ hlogYv_pos.ne', one_mul] at this
        exact this
      have h3 : Yv ^ ℓ ≤ X * Yv := by
        calc Yv ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log Yv) := by
              rw [← Real.log_pow, Real.exp_log (pow_pos hYv_pos ℓ)]
          _ ≤ Real.exp (Real.log X + Real.log Yv) := Real.exp_le_exp.mpr h2
          _ = X * Yv := by rw [Real.exp_add, Real.exp_log hXpos, Real.exp_log hYv_pos]
      exact h3.trans (mul_le_mul_of_nonneg_left hYv_le_QJ hXpos.le)
    -- Markov inequality + primeBlock_moment_bound
    have hmarkov : ∫ t in Ev v, (1 : ℝ) ≤
        Yv ^ (2 * α * (ℓ : ℝ)) * ∫ t in (-T)..T, ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) := by
      have hEv_sub : Ev v ⊆ Set.Ioc (-T) T := Set.inter_subset_left
      have hpow_le : ∀ t ∈ Ev v, 1 ≤ Yv ^ (2 * α * (ℓ : ℝ)) * ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) := by
        intro t ht
        have hgt : Real.exp (-α * (v : ℝ) / H) < ‖primeBlock P₁ Q₁ f J v t‖ := ht.2
        have hpow : (Real.exp (-α * (v : ℝ) / H)) ^ (2 * ℓ) ≤ ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hgt.le (2 * ℓ)
        have hprod1 : Yv ^ (2 * α * (ℓ : ℝ)) * (Real.exp (-α * (v : ℝ) / H)) ^ (2 * ℓ) = 1 := by
          rw [← Real.exp_nat_mul]
          dsimp [Yv]
          rw [← Real.exp_mul, ← Real.exp_add]
          convert Real.exp_zero
          push_cast; ring
        calc (1 : ℝ) = Yv ^ (2 * α * (ℓ : ℝ)) * (Real.exp (-α * (v : ℝ) / H)) ^ (2 * ℓ) := hprod1.symm
          _ ≤ Yv ^ (2 * α * (ℓ : ℝ)) * ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hYv_pos _).le
      have hcont_pow : Continuous (fun t => ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ)) :=
        (primeBlock_cont P₁ Q₁ f J v).norm.pow (2 * ℓ)
      have hint_Ioc : IntegrableOn (fun t => ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ)) (Set.Ioc (-T) T) :=
        hcont_pow.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      calc ∫ t in Ev v, (1 : ℝ)
          ≤ ∫ t in Ev v, Yv ^ (2 * α * (ℓ : ℝ)) * ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) :=
            setIntegral_mono_on (integrableOn_const (hs := ((measure_mono hEv_sub).trans_lt
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne))
              ((hint_Ioc.mono_set hEv_sub).const_mul _) (hmeas_Ev v) hpow_le
        _ = Yv ^ (2 * α * (ℓ : ℝ)) * ∫ t in Ev v, ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) :=
            integral_const_mul _ _
        _ ≤ Yv ^ (2 * α * (ℓ : ℝ)) * ∫ t in Set.Ioc (-T) T, ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_set hint_Ioc (ae_of_all _ fun _ => by positivity) (LE.le.eventuallyLE hEv_sub))
              (Real.rpow_pos_of_pos hYv_pos _).le
        _ = Yv ^ (2 * α * (ℓ : ℝ)) * ∫ t in (-T)..T, ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) := by
            rw [intervalIntegral.integral_of_le (by linarith)]
    have hmom := primeBlock_moment_bound Yv Y'v T hYv_ge2 hYv_le_Y'v hT0 ℓ hℓ1 (Bv v)
      (fun p hp => let hm := Finset.mem_filter.mp hp; ⟨hm.2.1, hm.2.2.1, hm.2.2.2.le⟩) f hf
    have hmom' : ∫ t in (-T)..T, ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) ≤
        160 * Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ := by
      have hTY' : T + Y'v ^ ℓ ≤ 2 * (Yv ^ ℓ * Real.exp ((ℓ : ℝ) / H)) := by
        have hY'pow : Y'v ^ ℓ = Yv ^ ℓ * Real.exp ((ℓ : ℝ) / H) := by
          rw [hY'v_eq, mul_pow, ← Real.exp_nat_mul (1 / H) ℓ]
          congr 1; congr 1; ring
        have hTle : T ≤ Yv ^ ℓ * Real.exp ((ℓ : ℝ) / H) :=
          hTX.trans (hYvℓ_ge.trans (le_mul_of_one_le_right (pow_nonneg hYv_pos.le ℓ)
            (Real.one_le_exp (by positivity))))
        linarith
      have hmom_eq : ∫ t in (-T)..T, ‖primeBlock P₁ Q₁ f J v t‖ ^ (2 * ℓ) =
          ∫ t in (-T)..T, ‖(∑ p ∈ Bv v, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ‖ ^ 2 := by
        congr 1; ext t; rw [norm_pow, ← pow_mul, mul_comm ℓ 2]; rfl
      rw [hmom_eq]
      calc ∫ t in (-T)..T, ‖(∑ p ∈ Bv v, f p * (p : ℂ) ^ (-(1 + Complex.I * t))) ^ ℓ‖ ^ 2
          ≤ 80 * (T + Y'v ^ ℓ) * ((ℓ.factorial : ℝ) / Yv ^ ℓ) * (∑ p ∈ Bv v, (1 : ℝ) / p) ^ ℓ := hmom
        _ ≤ 80 * (2 * (Yv ^ ℓ * Real.exp ((ℓ : ℝ) / H))) * ((ℓ.factorial : ℝ) / Yv ^ ℓ) * (4 / H) ^ ℓ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTY' (by norm_num))
              (by positivity)) (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hsum_inv_Bv ℓ)
              (by positivity) (by positivity)
        _ = 160 * Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ := by
            have hYvℓ_ne : Yv ^ ℓ ≠ 0 := (pow_pos hYv_pos ℓ).ne'
            field_simp; ring
    -- Bound Yv ^ (2 * α * ℓ) ≤ X^(1/3) * exp(-log X / (12 * J)) * QJ
    have hYv2α : Yv ^ (2 * α * (ℓ : ℝ)) ≤
        X ^ (1 / 3 : ℝ) * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ := by
      have h2α_eq : 2 * α = 1 / 3 - 1 / (12 * (J : ℝ)) := by dsimp [α]; ring
      have h2α_le1 : 2 * α ≤ 1 := by
        have hpos : (0 : ℝ) < 1 / (12 * (J : ℝ)) := by positivity
        linarith
      have hQJ1 : 1 ≤ QJ := hYv_ge2.trans hYv_le_QJ |> fun h => by linarith
      calc Yv ^ (2 * α * (ℓ : ℝ))
          = (Yv ^ ℓ) ^ (2 * α) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hYv_pos.le, mul_comm]
        _ ≤ (X * QJ) ^ (2 * α) := Real.rpow_le_rpow (pow_nonneg hYv_pos.le ℓ) hYvℓ_le (by positivity)
        _ = X ^ (2 * α) * QJ ^ (2 * α) := Real.mul_rpow hXpos.le (by linarith)
        _ ≤ X ^ (2 * α) * QJ ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQJ1 h2α_le1) (by positivity)
        _ = X ^ (1 / 3 : ℝ) * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ := by
            rw [Real.rpow_one, h2α_eq, Real.rpow_def_of_pos hXpos, Real.rpow_def_of_pos hXpos, ← Real.exp_add]
            congr 1; congr 1; ring
    -- Bound V.card + 1 ≤ exp(2 * √(log X))
    have hVcard : (V.card : ℝ) + 1 ≤ Real.exp (2 * Real.sqrt (Real.log X)) := by
      have hVsub : V ⊆ Finset.Icc 0 ⌊H * Real.log QJ⌋₊ := Finset.filter_subset _ _
      have hVc : (V.card : ℝ) ≤ H * Real.log QJ + 1 := by
        calc (V.card : ℝ) ≤ ((Finset.Icc 0 ⌊H * Real.log QJ⌋₊).card : ℝ) := by exact_mod_cast Finset.card_le_card hVsub
          _ = (⌊H * Real.log QJ⌋₊ : ℝ) + 1 := by rw [Nat.card_Icc]; push_cast; ring
          _ ≤ H * Real.log QJ + 1 := by
              have hlogQJ0 : 0 ≤ Real.log QJ := Real.log_nonneg (by linarith)
              linarith [Nat.floor_le (mul_nonneg hHpos.le hlogQJ0)]
      have hH_le_QJ : H ≤ QJ := hH_le_PJ.trans (hYv_ge_PJ_e.trans hYv_le_QJ)
      have hlogQJ_le_exp : Real.log QJ + 1 ≤ Real.exp (Real.sqrt (Real.log X)) := by
        have := Real.add_one_le_exp (Real.sqrt (Real.log X)); linarith
      calc (V.card : ℝ) + 1 ≤ H * Real.log QJ + 2 := by linarith
        _ ≤ QJ * (Real.log QJ + 1) := by
            have hQJ2 : 2 ≤ QJ := hYv_ge2.trans hYv_le_QJ
            have hlogQJ0 : 0 ≤ Real.log QJ := Real.log_nonneg (by linarith)
            nlinarith
        _ ≤ Real.exp (Real.sqrt (Real.log X)) * Real.exp (Real.sqrt (Real.log X)) :=
            mul_le_mul hQJ_le hlogQJ_le_exp (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ QJ by linarith)]) (Real.exp_pos _).le
        _ = Real.exp (2 * Real.sqrt (Real.log X)) := by rw [← Real.exp_add]; ring_nf
    -- Combine: sufficient to show 60 * exp(-log X / (12*J)) * QJ * (V.card + 1) * exp(ℓ/H) * ℓ! * (4/H)^ℓ ≤ 1
    suffices hsmall : 160 * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ * ((V.card : ℝ) + 1) *
        Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ ≤ 1 by
      rw [le_div_iff₀ (by positivity)]
      calc (∫ t in Ev v, (1 : ℝ)) * ((V.card : ℝ) + 1)
          ≤ (Yv ^ (2 * α * (ℓ : ℝ)) * (160 * Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ)) *
              ((V.card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (hmarkov.trans (mul_le_mul_of_nonneg_left hmom' (Real.rpow_pos_of_pos hYv_pos _).le))
              (by positivity)
        _ ≤ (X ^ (1 / 3 : ℝ) * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ *
              (160 * Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ)) * ((V.card : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hYv2α (by positivity)) (by positivity)
        _ = X ^ (1 / 3 : ℝ) * (160 * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ * ((V.card : ℝ) + 1) *
              Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ) := by ring
        _ ≤ X ^ (1 / 3 : ℝ) * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = X ^ (1 / 3 : ℝ) := mul_one _
    -- Case split: J = 1 vs J ≥ 2
    by_cases hJeq1 : J = 1
    · -- Case J = 1: H₁ is huge so 4 * ℓ ≤ H₁ and ℓ! * (4/H₁)^ℓ ≤ 1
      have hQ2 : Real.sqrt (Real.log X) < (2 : ℝ) ^ 10 * Real.log Q₁ ^ 2 := by
        by_contra hle; push Not at hle
        apply hJnext; rw [hJeq1]; refine ⟨by omega, ?_⟩
        simp only [Qscale, show 1 + 1 ≠ 1 by omega, ↓reduceIte]
        exact Real.exp_le_exp.mpr (by norm_num at hle ⊢; linarith)
      have hlogQ1_ge : Real.log X ^ (1 / 4 : ℝ) / 32 ≤ Real.log Q₁ := by
        have hsq : (Real.log X ^ (1 / 4 : ℝ) / 32) ^ (2 : ℕ) ≤ Real.log Q₁ ^ (2 : ℕ) := by
          rw [div_pow, ← Real.rpow_natCast (Real.log X ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by positivity)]
          norm_num; rw [← Real.sqrt_eq_rpow]
          have : (2 : ℝ) ^ 10 = 1024 := by norm_num
          linarith
        nlinarith [Real.rpow_pos_of_pos (show 0 < Real.log X by linarith) (1 / 4 : ℝ)]
      have hH_ge_4l : 4 * (ℓ : ℝ) ≤ H := by
        have hℓ_le : (ℓ : ℝ) ≤ Real.log X / Real.log 2 + 1 := by
          have h1 : (ℓ : ℝ) ≤ Real.log X / Real.log Yv + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          have h2 : Real.log 2 ≤ Real.log Yv := Real.log_le_log (by norm_num) hYv_ge2
          exact h1.trans (add_le_add_left (div_le_div_of_nonneg_left (by linarith) (Real.log_pos one_lt_two) h2) 1)
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have := Real.log_le_log (Real.exp_pos _) h2; rwa [Real.log_exp] at this
        have h4ℓ : 4 * (ℓ : ℝ) ≤ 9 * Real.log X := by
          have : Real.log X / Real.log 2 ≤ 2 * Real.log X := by
            rw [div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
          linarith
        have hH_ge_pow : Real.log Q₁ ^ (36 : ℕ) ≤ H := by
          have h1 : P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) ≤ H := by
            dsimp [H, Hscale]; rw [hJeq1]; push_cast
            have hc := Nat.le_ceil (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))
            have hm : (⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℝ) ≤ (max 1 ⌈P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)⌉₊ : ℕ) := by exact_mod_cast le_max_right 1 _
            simpa using hc.trans hm
          have h2 : Real.log Q₁ ^ (40 : ℝ) ≤ P₁ ^ (1 / 12 : ℝ) := by
            calc Real.log Q₁ ^ (40 : ℝ) = (Real.log Q₁ ^ (480 : ℕ)) ^ (1 / 12 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
              _ ≤ P₁ ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hPQ_log (by norm_num)
          have h3 : Real.log Q₁ ^ (36 : ℕ) * Real.log Q₁ ^ (1 / 3 : ℝ) ≤ Real.log Q₁ ^ (40 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          exact (le_div_iff₀ (by positivity)).mpr (h3.trans h2) |>.trans h1
        have h36 : 9 * Real.log X ≤ Real.log Q₁ ^ (36 : ℕ) := by
          have hstep : (Real.log X ^ (1 / 4 : ℝ) / 32) ^ (36 : ℕ) ≤ Real.log Q₁ ^ (36 : ℕ) :=
            pow_le_pow_left₀ (by positivity) hlogQ1_ge 36
          have hpow : (Real.log X ^ (1 / 4 : ℝ) / 32) ^ (36 : ℕ) = Real.log X ^ (9 : ℕ) / 32 ^ 36 := by
            rw [div_pow, ← Real.rpow_natCast (Real.log X ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hpow] at hstep
          have hbig : 9 * 32 ^ 36 ≤ Real.log X ^ (8 : ℕ) := by
            calc (9 : ℝ) * 32 ^ 36 ≤ (10 : ℝ) ^ 60 := by norm_num
              _ ≤ Real.log X := hlogX
              _ = Real.log X ^ 1 := (pow_one _).symm
              _ ≤ Real.log X ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
          have h9 : 9 * Real.log X ≤ Real.log X ^ (9 : ℕ) / 32 ^ 36 := by
            rw [le_div_iff₀ (by positivity)]
            have : Real.log X ^ (9 : ℕ) = Real.log X ^ (8 : ℕ) * Real.log X := by ring
            rw [this]; nlinarith
          exact h9.trans hstep
        exact h4ℓ.trans (h36.trans hH_ge_pow)
      have hfac_le1 : (ℓ.factorial : ℝ) * (4 / H) ^ ℓ ≤ 1 := by
        have hfac : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
        calc (ℓ.factorial : ℝ) * (4 / H) ^ ℓ
            ≤ (ℓ : ℝ) ^ ℓ * (4 / H) ^ ℓ := mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = (4 * (ℓ : ℝ) / H) ^ ℓ := by rw [← mul_pow]; congr 1; ring
          _ ≤ 1 ^ ℓ := pow_le_pow_left₀ (by positivity) ((div_le_one hHpos).mpr hH_ge_4l) ℓ
          _ = 1 := one_pow ℓ
      have hexp_lH : Real.exp ((ℓ : ℝ) / H) ≤ 3 := by
        have : (ℓ : ℝ) / H ≤ 1 := (div_le_one hHpos).mpr (by linarith)
        exact (Real.exp_le_exp.mpr this).trans (le_trans Real.exp_one_lt_d9.le (by norm_num))
      have h60_le : (160 : ℝ) * 3 ≤ Real.exp 7 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (160 : ℝ) * 3 = 480 := by norm_num
          _ ≤ (2.5 : ℝ) ^ 7 := by norm_num
          _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
          _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
      calc 160 * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ * ((V.card : ℝ) + 1) *
              Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ
          ≤ (160 * 3) * Real.exp (-(Real.log X) / 12) * Real.exp (Real.sqrt (Real.log X)) *
              Real.exp (2 * Real.sqrt (Real.log X)) * 1 := by
            rw [hJeq1, Nat.cast_one, mul_one]
            have h1 : Real.exp ((ℓ : ℝ) / H) * ((ℓ.factorial : ℝ) * (4 / H) ^ ℓ) ≤ 3 * 1 :=
              mul_le_mul hexp_lH hfac_le1 (by positivity) (by norm_num)
            have h2 : QJ * ((V.card : ℝ) + 1) ≤ Real.exp (Real.sqrt (Real.log X)) * Real.exp (2 * Real.sqrt (Real.log X)) :=
              mul_le_mul hQJ_le hVcard (by positivity) (Real.exp_pos _).le
            have h3 : 160 * Real.exp (-(Real.log X) / 12) * (QJ * ((V.card : ℝ) + 1)) *
                (Real.exp ((ℓ : ℝ) / H) * ((ℓ.factorial : ℝ) * (4 / H) ^ ℓ)) ≤
                160 * Real.exp (-(Real.log X) / 12) *
                (Real.exp (Real.sqrt (Real.log X)) * Real.exp (2 * Real.sqrt (Real.log X))) * (3 * 1) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h1 (by positivity) (by positivity)
            linarith only [h3]
        _ ≤ Real.exp 7 * Real.exp (-(Real.log X) / 12) * Real.exp (Real.sqrt (Real.log X)) *
              Real.exp (2 * Real.sqrt (Real.log X)) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h60_le
              (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (7 + 3 * Real.sqrt (Real.log X) - Real.log X / 12) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            have hsqrt : Real.sqrt (Real.log X) ≤ Real.log X / 100 := by
              rw [Real.sqrt_le_left (by positivity)]
              have h100 : (10000 : ℝ) ≤ Real.log X := le_trans (by norm_num) hlogX
              calc Real.log X = Real.log X * 1 := (mul_one _).symm
                _ ≤ Real.log X * (Real.log X / 10000) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
                _ = (Real.log X / 100) ^ 2 := by ring
            linarith
        _ = 1 := Real.exp_zero
    · -- Case J ≥ 2: log P_J ≥ (log X)^{1/6}, J ≤ (log log X)/4
      have hJ2 : 2 ≤ J := by omega
      have hJ_le : (J : ℝ) ≤ Real.log (Real.log X) / 4 :=
        J_le_log_log_div_four hX hP₀ hPQ hJ2 hJact
      have hlogPJ_ge : Real.log X ^ (1 / 6 : ℝ) ≤ Real.log PJ :=
        log_Pscale_J_ge hX hP₀ hPQ hJ2 hJnext
      have hlogYv_ge : (1 / 2 : ℝ) * Real.log X ^ (1 / 6 : ℝ) ≤ Real.log Yv := by
        have h1 := Real.log_le_log (by positivity) hYv_ge_PJ_e
        rw [Real.log_div hPJ_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
        have h2 : (2 : ℝ) ≤ Real.log X ^ (1 / 6 : ℝ) := by
          have : (2 : ℝ) ^ (6 : ℕ) ≤ Real.log X := by norm_num; linarith
          calc (2 : ℝ) = ((2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ Real.log X ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        linarith
      have hℓ_le : (ℓ : ℝ) ≤ 3 * Real.log X ^ (5 / 6 : ℝ) := by
        have h1 : (ℓ : ℝ) ≤ Real.log X / Real.log Yv + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        have h2 : Real.log X / Real.log Yv ≤ 2 * Real.log X ^ (5 / 6 : ℝ) := by
          rw [div_le_iff₀ hlogYv_pos]
          have hmul : 2 * Real.log X ^ (5 / 6 : ℝ) * ((1 / 2 : ℝ) * Real.log X ^ (1 / 6 : ℝ)) = Real.log X := by
            calc 2 * Real.log X ^ (5 / 6 : ℝ) * ((1 / 2 : ℝ) * Real.log X ^ (1 / 6 : ℝ))
                = Real.log X ^ (5 / 6 : ℝ) * Real.log X ^ (1 / 6 : ℝ) := by ring
              _ = Real.log X ^ ((5 / 6 : ℝ) + (1 / 6 : ℝ)) := (Real.rpow_add (by linarith) _ _).symm
              _ = Real.log X := by norm_num
          nlinarith [mul_le_mul_of_nonneg_left hlogYv_ge (show (0 : ℝ) ≤ 2 * Real.log X ^ (5 / 6 : ℝ) by positivity)]
        have h3 : (1 : ℝ) ≤ Real.log X ^ (5 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
        linarith
      have hfac_exp : Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ ≤
          Real.exp ((ℓ : ℝ) * (3 + Real.log (ℓ : ℝ))) := by
        have hfac : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
        have h4H : 4 / H ≤ 4 := div_le_self (by norm_num) hH1
        have hℓH : (ℓ : ℝ) / H ≤ (ℓ : ℝ) := div_le_self (by positivity) hH1
        have h4le : (4 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
            _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ
            ≤ Real.exp (ℓ : ℝ) * (ℓ : ℝ) ^ ℓ * 4 ^ ℓ := by
              refine mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hℓH) hfac (by positivity) (Real.exp_pos _).le)
                (pow_le_pow_left₀ (by positivity) h4H ℓ) (by positivity) (by positivity)
          _ ≤ Real.exp (ℓ : ℝ) * Real.exp ((ℓ : ℝ) * Real.log (ℓ : ℝ)) * Real.exp (2 * (ℓ : ℝ)) := by
              have hℓpow : (ℓ : ℝ) ^ ℓ = Real.exp ((ℓ : ℝ) * Real.log (ℓ : ℝ)) := by
                rw [← Real.log_pow, Real.exp_log (pow_pos (by exact_mod_cast hℓ1) ℓ)]
              have h4pow : (4 : ℝ) ^ ℓ ≤ Real.exp (2 * (ℓ : ℝ)) := by
                calc (4 : ℝ) ^ ℓ ≤ (Real.exp 2) ^ ℓ := pow_le_pow_left₀ (by norm_num) h4le ℓ
                  _ = Real.exp (2 * (ℓ : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
              rw [hℓpow]
              exact mul_le_mul_of_nonneg_left h4pow (by positivity)
          _ = Real.exp ((ℓ : ℝ) * (3 + Real.log (ℓ : ℝ))) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h60_le : (160 : ℝ) ≤ Real.exp 6 := by
        calc (160 : ℝ) ≤ (2.5 : ℝ) ^ 6 := by norm_num
          _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
          _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
      have hmain_exp : -(Real.log X) / (12 * (J : ℝ)) ≤ -(Real.log X) / (3 * Real.log (Real.log X)) := by
        have hll_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
        have h1 : 12 * (J : ℝ) ≤ 3 * Real.log (Real.log X) := by linarith
        have h2 : Real.log X / (3 * Real.log (Real.log X)) ≤ Real.log X / (12 * (J : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) h1
        rw [neg_div, neg_div]; linarith
      calc 160 * Real.exp (-(Real.log X) / (12 * (J : ℝ))) * QJ * ((V.card : ℝ) + 1) *
              Real.exp ((ℓ : ℝ) / H) * (ℓ.factorial : ℝ) * (4 / H) ^ ℓ
          ≤ Real.exp 6 * Real.exp (-(Real.log X) / (3 * Real.log (Real.log X))) *
              Real.exp (Real.sqrt (Real.log X)) * Real.exp (2 * Real.sqrt (Real.log X)) *
              Real.exp ((ℓ : ℝ) * (3 + Real.log (ℓ : ℝ))) := by
            have h1 : 160 * Real.exp (-(Real.log X) / (12 * (J : ℝ))) ≤
                Real.exp 6 * Real.exp (-(Real.log X) / (3 * Real.log (Real.log X))) :=
              mul_le_mul h60_le (Real.exp_le_exp.mpr hmain_exp) (Real.exp_pos _).le (Real.exp_pos _).le
            have h2 : QJ * ((V.card : ℝ) + 1) ≤
                Real.exp (Real.sqrt (Real.log X)) * Real.exp (2 * Real.sqrt (Real.log X)) :=
              mul_le_mul hQJ_le hVcard (by positivity) (Real.exp_pos _).le
            have h3 := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) hfac_exp
              (by positivity) (by positivity)
            linarith only [h3]
        _ = Real.exp (6 + 3 * Real.sqrt (Real.log X) + (ℓ : ℝ) * (3 + Real.log (ℓ : ℝ)) -
              Real.log X / (3 * Real.log (Real.log X))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp 0 := by
            apply Real.exp_le_exp.mpr
            set u := Real.log X
            have hu_pos : 0 < u := by linarith
            have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith)
            -- log u ≤ 24 * u^(1/24)
            have hlogu_le : Real.log u ≤ 24 * u ^ (1 / 24 : ℝ) := by
              have := log_le_rpow_div u (1 / 24 : ℝ) hu_pos (by norm_num); linarith
            -- 3 + log ℓ ≤ 3 + log(3 * u) ≤ 2 * log u
            have hlogℓ : 3 + Real.log (ℓ : ℝ) ≤ 2 * Real.log u := by
              have hℓ_u : (ℓ : ℝ) ≤ 3 * u := by
                have : u ^ (5 / 6 : ℝ) ≤ u := by
                  calc u ^ (5 / 6 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                    _ = u := Real.rpow_one u
                linarith
              have h1 : Real.log (ℓ : ℝ) ≤ Real.log (3 * u) :=
                Real.log_le_log (by exact_mod_cast hℓ1) hℓ_u
              rw [Real.log_mul (by norm_num) hu_pos.ne'] at h1
              have hlog3 : Real.log 3 ≤ 2 := by
                have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
              have hlogu5 : 5 ≤ Real.log u := by
                have : Real.exp 5 ≤ u := by
                  calc Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
                    _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le (le_trans Real.exp_one_lt_d9.le (by norm_num)) 5
                    _ ≤ u := by norm_num; linarith
                have := Real.log_le_log (Real.exp_pos 5) this; rwa [Real.log_exp] at this
              linarith
            -- 5 + 3 √u + ℓ*(3 + log ℓ) ≤ 7 * u^(5/6) * log u
            have hpos_part : 6 + 3 * Real.sqrt u + (ℓ : ℝ) * (3 + Real.log (ℓ : ℝ)) ≤
                7 * u ^ (5 / 6 : ℝ) * Real.log u := by
              have h5 : (6 : ℝ) ≤ (1 / 2 : ℝ) * (u ^ (5 / 6 : ℝ) * Real.log u) := by
                have h1 : (12 : ℝ) ≤ u ^ (5 / 6 : ℝ) := by
                  have : (12 : ℝ) ^ (6 : ℕ) ≤ u ^ (5 : ℕ) := by
                    calc (12 : ℝ) ^ 6 = 2985984 := by norm_num
                      _ ≤ (10 ^ 60 : ℝ) ^ 5 := by norm_num
                      _ ≤ u ^ 5 := pow_le_pow_left₀ (by positivity) hlogX 5
                  calc (12 : ℝ) = ((12 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) := by
                        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                    _ ≤ (u ^ (5 : ℕ)) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
                    _ = u ^ (5 / 6 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
                have h2 : (1 : ℝ) ≤ Real.log u := by
                  have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ u by
                    linarith [Real.exp_one_lt_d9])
                  rwa [Real.log_exp] at this
                have h12 : (12 : ℝ) ≤ u ^ (5 / 6 : ℝ) * Real.log u :=
                  (mul_one (12 : ℝ)).symm.le.trans (mul_le_mul h1 h2 (by norm_num) (by positivity))
                linarith only [h12]
              have hsqrt : 3 * Real.sqrt u ≤ (1 / 2 : ℝ) * (u ^ (5 / 6 : ℝ) * Real.log u) := by
                rw [Real.sqrt_eq_rpow]
                have h1 : u ^ (1 / 2 : ℝ) ≤ u ^ (5 / 6 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                have h2 : (6 : ℝ) ≤ Real.log u := by
                  have : Real.exp 6 ≤ u := by
                    calc Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
                      _ ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (le_trans Real.exp_one_lt_d9.le (by norm_num)) 6
                      _ ≤ u := by norm_num; linarith
                  have := Real.log_le_log (Real.exp_pos 6) this; rwa [Real.log_exp] at this
                have h6 : 6 * u ^ (1 / 2 : ℝ) ≤ u ^ (5 / 6 : ℝ) * Real.log u :=
                  calc 6 * u ^ (1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) * 6 := by ring
                    _ ≤ u ^ (5 / 6 : ℝ) * Real.log u := mul_le_mul h1 h2 (by norm_num) (by positivity)
                linarith only [h6]
              have hℓterm : (ℓ : ℝ) * (3 + Real.log (ℓ : ℝ)) ≤ 6 * u ^ (5 / 6 : ℝ) * Real.log u := by
                calc (ℓ : ℝ) * (3 + Real.log (ℓ : ℝ))
                    ≤ (3 * u ^ (5 / 6 : ℝ)) * (2 * Real.log u) :=
                      mul_le_mul hℓ_le hlogℓ (by positivity) (by positivity)
                  _ = 6 * u ^ (5 / 6 : ℝ) * Real.log u := by ring
              linarith only [h5, hsqrt, hℓterm]
            -- 7 * u^(5/6) * log u ≤ u / (3 * log u) ↔ 21 * (log u)^2 ≤ u^(1/6)
            have hneg_part : 7 * u ^ (5 / 6 : ℝ) * Real.log u ≤ u / (3 * Real.log u) := by
              rw [le_div_iff₀ (by positivity)]
              have h21 : 21 * Real.log u ^ 2 ≤ u ^ (1 / 6 : ℝ) := by
                have h1 : 21 * Real.log u ^ 2 ≤ 21 * (24 * u ^ (1 / 24 : ℝ)) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogu_pos.le hlogu_le 2) (by norm_num)
                have h2 : 21 * (24 * u ^ (1 / 24 : ℝ)) ^ 2 = 12096 * u ^ (1 / 12 : ℝ) := by
                  rw [mul_pow, ← Real.rpow_natCast (u ^ (1 / 24 : ℝ)), ← Real.rpow_mul hu_pos.le]
                  norm_num; ring
                have h3 : 12096 ≤ u ^ (1 / 12 : ℝ) := by
                  have : (12096 : ℝ) ^ (12 : ℕ) ≤ u := by
                    calc (12096 : ℝ) ^ 12 ≤ (10 ^ 5 : ℝ) ^ 12 :=
                          pow_le_pow_left₀ (by norm_num) (by norm_num) 12
                      _ = (10 ^ 60 : ℝ) := by norm_num
                      _ ≤ u := hlogX
                  calc (12096 : ℝ) = ((12096 : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ) := by
                        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                    _ ≤ u ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
                have h4 : 12096 * u ^ (1 / 12 : ℝ) ≤ u ^ (1 / 6 : ℝ) := by
                  calc 12096 * u ^ (1 / 12 : ℝ)
                      ≤ u ^ (1 / 12 : ℝ) * u ^ (1 / 12 : ℝ) :=
                        mul_le_mul_of_nonneg_right h3 (by positivity)
                    _ = u ^ ((1 / 12 : ℝ) + (1 / 12 : ℝ)) := (Real.rpow_add hu_pos _ _).symm
                    _ = u ^ (1 / 6 : ℝ) := by norm_num
                linarith
              have hmul : u ^ (5 / 6 : ℝ) * u ^ (1 / 6 : ℝ) = u := by
                rw [← Real.rpow_add hu_pos]; norm_num
              calc 7 * u ^ (5 / 6 : ℝ) * Real.log u * (3 * Real.log u)
                  = u ^ (5 / 6 : ℝ) * (21 * Real.log u ^ 2) := by ring
                _ ≤ u ^ (5 / 6 : ℝ) * u ^ (1 / 6 : ℝ) :=
                    mul_le_mul_of_nonneg_left h21 (by positivity)
                _ = u := hmul
            linarith
        _ = 1 := Real.exp_zero
  calc ∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ f, (1 : ℝ)
      ≤ ∑ v ∈ V, ∫ t in Ev v, (1 : ℝ) := hsum_bound
    _ ≤ ∑ _v ∈ V, (X ^ (1 / 3 : ℝ) / ((V.card : ℝ) + 1)) := Finset.sum_le_sum hper_v
    _ = (V.card : ℝ) * (X ^ (1 / 3 : ℝ) / ((V.card : ℝ) + 1)) := by simp
    _ ≤ ((V.card : ℝ) + 1) * (X ^ (1 / 3 : ℝ) / ((V.card : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = X ^ (1 / 3 : ℝ) := mul_div_cancel₀ _ (by positivity)





/- ## Section 2: Smooth–Rough Factorization & Brun Pure Sieve Identity -/

private noncomputable def smoothPart (Znat n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (· ≤ Znat), p ^ (n.factorization p)

private noncomputable def roughPart (Znat n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (Znat < ·), p ^ (n.factorization p)

private lemma smoothPart_pos (Znat n : ℕ) : 0 < smoothPart Znat n :=
  Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma roughPart_pos (Znat n : ℕ) : 0 < roughPart Znat n :=
  Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

private lemma smoothPart_mul_roughPart (Znat n : ℕ) (hn : n ≠ 0) :
    smoothPart Znat n * roughPart Znat n = n := by
  unfold smoothPart roughPart
  have h := Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ≤ Znat)
    (fun p => p ^ (n.factorization p))
  have hnot : n.primeFactors.filter (fun p => ¬ p ≤ Znat) = n.primeFactors.filter (Znat < ·) := by
    ext p; simp only [Finset.mem_filter, not_le]
  rw [hnot] at h
  rw [h]
  exact Nat.prod_factorization_pow_eq_self hn

private lemma prime_dvd_smoothPart_iff (Znat n p : ℕ) (hn : n ≠ 0) (hp : p.Prime) :
    p ∣ smoothPart Znat n ↔ p ∣ n ∧ p ≤ Znat := by
  unfold smoothPart
  constructor
  · intro hdvd
    obtain ⟨q, hq, hpdvdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    have hq_mem := Finset.mem_filter.mp hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpdvdq)
    subst hpq
    exact ⟨Nat.dvd_of_mem_primeFactors hq_mem.1, hq_mem.2⟩
  · rintro ⟨hdvd, hpZ⟩
    have hmem : p ∈ n.primeFactors.filter (· ≤ Znat) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩, hpZ⟩
    have hfac_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hmem).1))
    exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hmem)

private lemma smoothPart_primeFactors_le (Znat n p : ℕ)
    (hp : p ∈ (smoothPart Znat n).primeFactors) : p ≤ Znat := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ smoothPart Znat n := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpdvdq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hdvd
  have hq_mem := Finset.mem_filter.mp hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp (hp_pr.dvd_of_dvd_pow hpdvdq)
  rw [hpq]; exact hq_mem.2

private lemma roughPart_coprime_prime (Znat n p : ℕ) (hp : p.Prime) (hpZ : p ≤ Znat) :
    ¬ p ∣ roughPart Znat n := by
  intro hdvd
  unfold roughPart at hdvd
  obtain ⟨q, hq, hpdvdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
  have hq_mem := Finset.mem_filter.mp hq
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_pr).mp (hp.dvd_of_dvd_pow hpdvdq)
  have := hq_mem.2; omega

private lemma smooth_dvd_iff_dvd_smoothPart (Znat m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hsm : ∀ p ∈ m.primeFactors, p ≤ Znat) :
    m ∣ n ↔ m ∣ smoothPart Znat n := by
  have hmul := smoothPart_mul_roughPart Znat n hn
  constructor
  · intro hdvd
    have hcop : Nat.Coprime m (roughPart Znat n) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hp1 : p ∣ m := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ roughPart Znat n := hpdvd.trans (Nat.gcd_dvd_right _ _)
      have hpZ : p ≤ Znat := hsm p (Nat.mem_primeFactors.mpr ⟨hp, hp1, hm⟩)
      exact roughPart_coprime_prime Znat n p hp hpZ hp2
    exact hcop.dvd_of_dvd_mul_right (hmul.symm ▸ hdvd)
  · intro hdvd
    exact dvd_trans hdvd ⟨roughPart Znat n, hmul.symm⟩

private lemma prod_primes_dvd_iff (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (k : ℕ) :
    (∏ p ∈ A, p) ∣ k ↔ ∀ p ∈ A, p ∣ k := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [Finset.prod_insert ha]
    have haP : a.Prime := hA a (Finset.mem_insert_self a B)
    have hBP : ∀ p ∈ B, p.Prime := fun p hp => hA p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ B, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes haP (hBP p hp)).mpr (fun h => ha (h ▸ hp))
    constructor
    · intro h p hp
      rcases Finset.mem_insert.mp hp with rfl | hpB
      · exact dvd_trans (dvd_mul_right p _) h
      · exact (ih hBP).mp (dvd_trans (dvd_mul_left _ a) h) p hpB
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall a (Finset.mem_insert_self a B))
        ((ih hBP).mpr fun p hp => hall p (Finset.mem_insert_of_mem hp))

private lemma prod_primes_injOn (PZ : Finset ℕ) (hPZ : ∀ p ∈ PZ, p.Prime) :
    Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (PZ.powerset : Set (Finset ℕ)) := by
  intro A hA B hB heq
  dsimp only at heq
  have hAP : ∀ p ∈ A, p.Prime := fun p hp => hPZ p (Finset.mem_powerset.mp hA hp)
  have hBP : ∀ p ∈ B, p.Prime := fun p hp => hPZ p (Finset.mem_powerset.mp hB hp)
  ext p
  constructor
  · intro hpA
    have hp_pr := hAP p hpA
    have hdvd : p ∣ ∏ q ∈ B, q := heq ▸ Finset.dvd_prod_of_mem _ hpA
    obtain ⟨q, hqB, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hBP q hqB)).mp hpq]
  · intro hpB
    have hp_pr := hBP p hpB
    have hdvd : p ∣ ∏ q ∈ A, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hpB
    obtain ⟨q, hqA, hpq⟩ := (hp_pr.prime.dvd_finsetProd_iff _).mp hdvd
    rwa [(Nat.prime_dvd_prime_iff_eq hp_pr (hAP q hqA)).mp hpq]

private lemma sum_powerset_filter_card_neg_one (Q : Finset ℕ) (K : ℕ) (hQK : Q.card ≤ K) :
    ∑ A ∈ Q.powerset.filter (fun A => A.card ≤ K), (-1 : ℂ) ^ A.card =
      if Q = ∅ then 1 else 0 := by
  have hfilt : Q.powerset.filter (fun A => A.card ≤ K) = Q.powerset :=
    Finset.filter_true_of_mem fun A hA => (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans hQK
  rw [hfilt]
  have hprod : ∑ A ∈ Q.powerset, (-1 : ℂ) ^ A.card = ∏ _p ∈ Q, ((-1 : ℂ) + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => by simp
  rw [hprod]
  by_cases hQ : Q = ∅
  · subst hQ; simp
  · rw [if_neg hQ]
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
    exact Finset.prod_eq_zero hp (by ring)

private lemma smooth_mul_sum_le (PZ : Finset ℕ) (hPZ : ∀ p ∈ PZ, p.Prime)
    (N : ℕ) (h : ℕ → ℝ) (h0 : ∀ n, 0 ≤ h n) (h1 : h 1 = 1)
    (hmul : ∀ a b, Nat.Coprime a b → h (a * b) = h a * h b)
    (B : ℕ → ℝ) (hB : ∀ p ∈ PZ, ∑ k ∈ Finset.Icc 1 N, h (p ^ k) ≤ B p) :
    ∑ M ∈ (Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ), h M ≤
      ∏ p ∈ PZ, (1 + B p) := by
  have hfac_prod : ∀ M ∈ (Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ),
      h M = ∏ p ∈ PZ, h (p ^ (M.factorization p)) := by
    intro M hM
    have hMpos : M ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1; omega
    have hMsub : M.primeFactors ⊆ PZ := fun p hp => (Finset.mem_filter.mp hM).2 p hp
    have heq_M : M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hMpos).symm
    have hmul_fin : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
        h (∏ p ∈ s, p ^ (M.factorization p)) = ∏ p ∈ s, h (p ^ (M.factorization p)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [h1]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have haP : a.Prime := hs a (Finset.mem_insert_self a s)
        have hsP : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime (a ^ M.factorization a) (∏ p ∈ s, p ^ M.factorization p) :=
          Nat.Coprime.prod_right fun p hp =>
            ((Nat.coprime_primes haP (hsP p hp)).mpr (fun heq => ha (heq ▸ hp))).pow _ _
        rw [hmul _ _ hcop, ih hsP]
    calc h M = h (∏ p ∈ M.primeFactors, p ^ (M.factorization p)) := by conv_lhs => rw [heq_M]
      _ = ∏ p ∈ M.primeFactors, h (p ^ (M.factorization p)) :=
            hmul_fin M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      _ = ∏ p ∈ PZ, h (p ^ (M.factorization p)) := by
            refine Finset.prod_subset hMsub fun p _ hpnot => ?_
            have hz : M.factorization p = 0 :=
              Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
            simp [hz, h1]
  have hle_sum : ∀ M ∈ (Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ),
      ∀ p ∈ PZ, M.factorization p ≤ N := by
    intro M hM p hp
    have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
    have hMN : M ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).2
    have hle1 : p ^ M.factorization p ≤ M := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd M p)
    have hle2 : M.factorization p < 2 ^ M.factorization p := Nat.lt_two_pow_self
    have hle3 : 2 ^ M.factorization p ≤ p ^ M.factorization p :=
      Nat.pow_le_pow_left (hPZ p hp).two_le _
    omega
  set E := Fintype.piFinset (fun _p : PZ => Finset.range (N + 1))
  have hprod_eq : ∏ p ∈ PZ, ∑ k ∈ Finset.range (N + 1), h (p ^ k) =
      ∑ f ∈ E, ∏ p : PZ, h ((p : ℕ) ^ (f p)) := by
    rw [← Finset.prod_coe_sort PZ (fun p => ∑ k ∈ Finset.range (N + 1), h (p ^ k))]
    exact Finset.prod_univ_sum (t := fun _ : PZ => Finset.range (N + 1)) (f := fun (p : PZ) k => h ((p : ℕ) ^ k))
  have hinj : Set.InjOn (fun M (p : PZ) => M.factorization (p : ℕ))
      (((Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ)) : Set ℕ) := by
    intro M₁ hM₁ M₂ hM₂ heq
    have h1' : M₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM₁).1).1; omega
    have h2' : M₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM₂).1).1; omega
    have hrec : ∀ M : ℕ, M ≠ 0 → (∀ p ∈ M.primeFactors, p ∈ PZ) →
        M = ∏ p : PZ, (p : ℕ) ^ (M.factorization (p : ℕ)) := by
      intro M hM0 hMsub
      rw [Finset.prod_coe_sort PZ (fun p => p ^ (M.factorization p))]
      conv_lhs => rw [(Nat.prod_factorization_pow_eq_self hM0).symm]; rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_subset (fun p hp => hMsub p hp) fun p _ hpnot => ?_
      have hz : M.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hz]
    rw [hrec M₁ h1' (Finset.mem_filter.mp hM₁).2, hrec M₂ h2' (Finset.mem_filter.mp hM₂).2]
    dsimp only at heq
    exact Finset.prod_congr rfl fun p _ => by rw [congrFun heq p]
  have hmaps : (((Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ)).image
      (fun M (p : PZ) => M.factorization (p : ℕ))) ⊆ E := by
    intro f hf
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hf
    exact Fintype.mem_piFinset.mpr fun p => Finset.mem_range.mpr (by have := hle_sum M hM (p : ℕ) p.2; omega)
  calc ∑ M ∈ (Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ), h M
      = ∑ M ∈ (Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ),
          ∏ p : PZ, h ((p : ℕ) ^ (M.factorization (p : ℕ))) := by
        refine Finset.sum_congr rfl fun M hM => ?_
        rw [hfac_prod M hM, ← Finset.prod_coe_sort PZ]
    _ = ∑ f ∈ ((Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ)).image
          (fun M (p : PZ) => M.factorization (p : ℕ)), ∏ p : PZ, h ((p : ℕ) ^ (f p)) :=
        (Finset.sum_image (f := fun f : PZ → ℕ => ∏ p : PZ, h ((p : ℕ) ^ (f p))) (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ f ∈ E, ∏ p : PZ, h ((p : ℕ) ^ (f p)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Finset.prod_nonneg fun _ _ => h0 _)
    _ = ∏ p ∈ PZ, ∑ k ∈ Finset.range (N + 1), h (p ^ k) := hprod_eq.symm
    _ ≤ ∏ p ∈ PZ, (1 + B p) := by
        refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => h0 _) fun p hp => ?_
        have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp), pow_zero, h1]
        linarith [hB p hp]

/- ## Section 3: Elementary Divisor/Geometric Series & Rankin Bounds -/

private lemma succ_le_eight_mul_pow (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ≤ 8 * ((9 : ℝ) / 8) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m ≤ 7
    · interval_cases m <;> norm_num
    · have hstep : ((m + 2 : ℕ) : ℝ) ≤ (9 : ℝ) / 8 * ((m + 1 : ℕ) : ℝ) := by
        have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 8 ≤ m by omega)
        push_cast; linarith
      calc ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
        _ ≤ (9 : ℝ) / 8 * ((m + 1 : ℕ) : ℝ) := hstep
        _ ≤ (9 : ℝ) / 8 * (8 * ((9 : ℝ) / 8) ^ m) := by linarith
        _ = 8 * ((9 : ℝ) / 8) ^ (m + 1) := by rw [pow_succ]; ring

private lemma geom_sq_sum_le_const (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 5 / 8) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k ≤ 320 := by
  calc ∑ k ∈ Finset.Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k
      ≤ ∑ k ∈ Finset.Icc 1 N, 64 * ((4 : ℝ) / 3 * q) ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 64 * ((4 : ℝ) / 3) ^ k := by
          have hs := pow_le_pow_left₀ (by positivity) (succ_le_eight_mul_pow k) 2
          rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at hs
          calc ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 64 * (((9 : ℝ) / 8) ^ 2) ^ k := by linarith
            _ ≤ 64 * ((4 : ℝ) / 3) ^ k :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) k) (by norm_num)
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 k)
        linarith
    _ = 64 * ∑ k ∈ Finset.Icc 1 N, ((4 : ℝ) / 3 * q) ^ k := by rw [← Finset.mul_sum]
    _ ≤ 64 * ∑ k ∈ Finset.Icc 1 N, ((5 : ℝ) / 6) ^ k := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
        exact pow_le_pow_left₀ (by positivity) (by linarith) k
    _ ≤ 64 * 5 := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun k hk =>
          Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
        have h1 : ∑ k ∈ Finset.Icc 1 N, ((5 : ℝ) / 6) ^ k ≤
            ∑ k ∈ Finset.range (N + 1), ((5 : ℝ) / 6) ^ k - 1 := by
          have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp), pow_zero]; linarith
        have h2 : ∑ k ∈ Finset.range (N + 1), ((5 : ℝ) / 6) ^ k ≤ 6 := by
          rw [geom_sum_eq (by norm_num)]
          rw [div_le_iff_of_neg (by norm_num)]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) (N + 1)]
        linarith
    _ = 320 := by norm_num

private lemma geom_sq_sum_le_mul (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 8) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k ≤ 16 * q := by
  have hstep : ∀ k : ℕ, 1 ≤ k → ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ k := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · norm_num
    · have hk2' : 2 ≤ k := hk2
      clear hk hk2
      induction k, hk2' using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have : ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
          push_cast; nlinarith
        calc ((m + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := this
          _ ≤ 2 * (4 * (2 : ℝ) ^ m) := by linarith
          _ = 4 * (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  calc ∑ k ∈ Finset.Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k
      ≤ ∑ k ∈ Finset.Icc 1 N, 4 * (2 * q) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_pow]
        have := mul_le_mul_of_nonneg_right (hstep k (Finset.mem_Icc.mp hk).1) (pow_nonneg hq0 k)
        linarith
    _ = 4 * ∑ k ∈ Finset.Icc 1 N, (2 * q) ^ k := by rw [← Finset.mul_sum]
    _ ≤ 4 * (4 * q) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hgeom : ∑ k ∈ Finset.Icc 1 N, (2 * q) ^ k ≤
            (2 * q) * ∑ i ∈ Finset.range N, (2 * q) ^ i := by
          have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hI, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact le_of_eq (Finset.sum_congr rfl fun i _ => by rw [add_comm, pow_succ'])
        have hsum : ∑ i ∈ Finset.range N, (2 * q) ^ i ≤ 2 := by
          rw [geom_sum_eq (by linarith)]
          rw [div_le_iff_of_neg (by linarith)]
          nlinarith [pow_nonneg (by linarith : 0 ≤ 2 * q) N]
        nlinarith
    _ = 16 * q := by ring

private lemma divisors_card_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  rw [hcop.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

private lemma primeFactors_card_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint hcop.disjoint_primeFactors]

private lemma card_divisors_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_primeFactors_prime_pow (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    (p ^ k).primeFactors.card = 1 := by
  rw [Nat.primeFactors_prime_pow (by omega) hp, Finset.card_singleton]

private lemma euler_prod_smooth_bound (Z : ℝ) (hZ : Real.exp 100 ≤ Z)
    (α c : ℝ) (hα0 : 1 ≤ α) (hc0 : 1 ≤ c) (hσ : ∀ p : ℝ, 2 ≤ p → p ≤ Z → p ^ (1 / (8 * Real.log Z)) ≤ 5 / 4) :
    let PZ : Finset ℕ := (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime
    let σ : ℝ := 1 / (8 * Real.log Z)
    ∀ (N : ℕ) (use_σ : Bool),
      let s : ℝ := if use_σ then σ else 0
      ∑ M ∈ (Finset.Icc 1 N).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ),
        (M.divisors.card : ℝ) ^ 2 * α ^ M.primeFactors.card / (M : ℝ) ^ (1 - s) ≤
      (1 + 320 * α * c) ^ 16 * Real.exp (20 * α * c * (Real.log (Real.log Z) + 400)) := by
  intro PZ σ N use_σ s
  have hZ0 : 0 < Z := lt_of_lt_of_le (Real.exp_pos 100) hZ
  have hlogZ : 100 ≤ Real.log Z := by rw [← Real.log_exp 100]; exact Real.log_le_log (Real.exp_pos 100) hZ
  have hflZ3 : 3 ≤ ⌊Z⌋₊ := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (100 : ℝ)])
  set h : ℕ → ℝ := fun M => (M.divisors.card : ℝ) ^ 2 * α ^ M.primeFactors.card / (M : ℝ) ^ (1 - s)
  have hh0 : ∀ n, 0 ≤ h n := fun _ => by positivity
  have hh1 : h 1 = 1 := by simp [h]
  have hhmul : ∀ a b, Nat.Coprime a b → h (a * b) = h a * h b := by
    intro a b hcop
    by_cases ha : a = 0
    · subst ha; simp only [zero_mul, Nat.coprime_zero_left] at hcop ⊢; subst hcop; simp [h]
    by_cases hb : b = 0
    · subst hb; simp only [mul_zero, Nat.coprime_zero_right] at hcop ⊢; subst hcop; simp [h]
    simp only [h, divisors_card_coprime hcop, primeFactors_card_coprime ha hb hcop,
      Nat.cast_mul, mul_pow, pow_add, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  let B : ℕ → ℝ := fun p => if p < 16 then 320 * α * c else 20 * α * c / (p : ℝ)
  have hB : ∀ p ∈ PZ, ∑ k ∈ Finset.Icc 1 N, h (p ^ k) ≤ B p := by
    intro p hp
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_leZ : (p : ℝ) ≤ Z :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2).trans (Nat.floor_le hZ0.le)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have hps_le : (p : ℝ) ^ s ≤ 5 / 4 := by
      cases use_σ
      · simp [s]; norm_num
      · simpa [s, σ] using hσ (p : ℝ) hp2 hp_leZ
    set q : ℝ := (p : ℝ) ^ s / (p : ℝ)
    have hq0 : 0 ≤ q := by positivity
    have hterm_eq : ∀ k ∈ Finset.Icc 1 N, h (p ^ k) = α * (((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simp only [h, card_divisors_prime_pow p k hp_pr, card_primeFactors_prime_pow p k hp_pr hk1, pow_one]
      have hpow : ((p ^ k : ℕ) : ℝ) ^ (1 - s) = ((p : ℝ) / (p : ℝ) ^ s) ^ k := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            mul_comm (k : ℝ), Real.rpow_mul (by linarith), Real.rpow_natCast,
            Real.rpow_sub (by linarith), Real.rpow_one]
      rw [hpow]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hps0 : (p : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos (by linarith) s).ne'
      dsimp [q]; rw [div_pow, div_pow]; field_simp [hp0, hps0]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
    dsimp [B]
    split_ifs with hlt
    · have hq1 : q ≤ 5 / 8 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc α * ∑ k ∈ Finset.Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k
          ≤ α * 320 := mul_le_mul_of_nonneg_left (geom_sq_sum_le_const q hq0 hq1 N) (by linarith)
        _ ≤ 320 * α * c := by nlinarith
    · have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 16 ≤ p by omega)
      have hq1 : q ≤ 1 / 8 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      calc α * ∑ k ∈ Finset.Icc 1 N, ((k + 1 : ℕ) : ℝ) ^ 2 * q ^ k
          ≤ α * (16 * q) := mul_le_mul_of_nonneg_left (geom_sq_sum_le_mul q hq0 hq1 N) (by linarith)
        _ = 16 * α * (p : ℝ) ^ s / (p : ℝ) := by dsimp [q]; ring
        _ ≤ 16 * α * (5 / 4) / (p : ℝ) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hps_le (by linarith)) (by linarith)
        _ = 20 * α / (p : ℝ) := by ring
        _ ≤ 20 * α * c / (p : ℝ) := by
            refine div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have hprod := smooth_mul_sum_le PZ (fun p hp => (Finset.mem_filter.mp hp).2) N h hh0 hh1 hhmul B hB
  refine hprod.trans ?_
  have hsplit := (Finset.prod_filter_mul_prod_filter_not PZ (· < 16) (fun p => 1 + B p)).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ PZ.filter (· < 16), (1 + B p) ≤ (1 + 320 * α * c) ^ 16 := by
    calc ∏ p ∈ PZ.filter (· < 16), (1 + B p)
        ≤ ∏ _p ∈ PZ.filter (· < 16), (1 + 320 * α * c) :=
          Finset.prod_le_prod (fun p hp => by simp [B, (Finset.mem_filter.mp hp).2]; positivity)
            (fun p hp => by simp [B, (Finset.mem_filter.mp hp).2])
      _ = (1 + 320 * α * c) ^ (PZ.filter (· < 16)).card := by simp
      _ ≤ (1 + 320 * α * c) ^ 16 := by
          refine pow_le_pow_right₀ (by nlinarith) ?_
          have hsub : PZ.filter (· < 16) ⊆ Finset.range 16 := fun p hp =>
            Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
          exact (Finset.card_le_card hsub).trans (by simp)
  have hlarge : ∏ p ∈ PZ.filter (fun p => ¬ p < 16), (1 + B p) ≤
      Real.exp (20 * α * c * (Real.log (Real.log Z) + 400)) := by
    calc ∏ p ∈ PZ.filter (fun p => ¬ p < 16), (1 + B p)
        ≤ ∏ p ∈ PZ.filter (fun p => ¬ p < 16), Real.exp (20 * α * c / (p : ℝ)) := by
          refine Finset.prod_le_prod (fun p hp => by simp [B, (Finset.mem_filter.mp hp).2]; positivity)
            fun p hp => ?_
          have hnp := (Finset.mem_filter.mp hp).2
          simp only [B, if_neg hnp]
          linarith [Real.add_one_le_exp (20 * α * c / (p : ℝ))]
      _ = Real.exp (20 * α * c * ∑ p ∈ PZ.filter (fun p => ¬ p < 16), (1 : ℝ) / (p : ℝ)) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (20 * α * c * ∑ p ∈ PZ, (1 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (by positivity))
      _ ≤ Real.exp (20 * α * c * (Real.log (Real.log Z) + 400)) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hs := SieveHelpers.sum_inv_primes_le ⌊Z⌋₊ hflZ3
          have hlog_le : Real.log (Real.log (⌊Z⌋₊ : ℝ)) ≤ Real.log (Real.log Z) :=
            Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊Z⌋₊)))
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊Z⌋₊)) (Nat.floor_le hZ0.le))
          exact hs.trans (by linarith)
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hp => by simp [B, (Finset.mem_filter.mp hp).2]; positivity)
    (by positivity)

/- ## Section 4: First-Order Euler–Maclaurin & van der Corput on Dyadic Sums -/

private lemma euler_maclaurin_dyadic (Y t : ℝ) (hY : 1 ≤ Y) (ht : 0 < t) :
    ‖(∑ j ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) -
      ((2 * Y : ℂ) ^ (-(Complex.I * (t : ℂ))) - (Y : ℂ) ^ (-(Complex.I * (t : ℂ)))) /
        (-(Complex.I * (t : ℂ)))‖ ≤ 4 * (1 + t) / Y := by
  have hY0 : 0 < Y := by linarith
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))
  set G : ℝ → ℂ := fun x => (x : ℂ) ^ (-(Complex.I * (t : ℂ))) / (-(Complex.I * (t : ℂ)))
  have hG_deriv : ∀ x : ℝ, 0 < x → HasDerivAt G (g x) x := by
    intro x hx
    have hne : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have heq : (fun u : ℝ => (u : ℂ) ^ (-(Complex.I * (t : ℂ)))) =ᶠ[𝓝 x]
        fun u : ℝ => Complex.exp (-(Complex.I * (t : ℂ)) * (Real.log u : ℂ)) := by
      filter_upwards [eventually_gt_nhds hx] with u hu
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'), ← Complex.ofReal_log hu.le, mul_comm]
    have hd_log : HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) ((x⁻¹ : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (Real.hasDerivAt_log hx.ne')
    have hd_exp : HasDerivAt (fun u : ℝ => Complex.exp (-(Complex.I * (t : ℂ)) * (Real.log u : ℂ)))
        (Complex.exp (-(Complex.I * (t : ℂ)) * (Real.log x : ℂ)) *
          (-(Complex.I * (t : ℂ)) * ((x⁻¹ : ℝ) : ℂ))) x :=
      (hd_log.const_mul (-(Complex.I * (t : ℂ)))).cexp
    have hd_cpow := hd_exp.congr_of_eventuallyEq heq
    have hden_ne : -(Complex.I * (t : ℂ)) ≠ 0 := by
      simp [Complex.I_ne_zero, ht.ne']
    have hd_G := hd_cpow.div_const (-(Complex.I * (t : ℂ)))
    refine hd_G.congr_deriv ?_
    rw [show g x = (x : ℂ) ^ (-(Complex.I * (t : ℂ))) * (x : ℂ) ^ (-1 : ℂ) by
          dsimp [g]; rw [← Complex.cpow_add _ _ hne]; congr 1; ring,
        Complex.cpow_neg_one,
        Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hx.le, mul_comm (Real.log x : ℂ),
        Complex.ofReal_inv]
    field_simp [hden_ne]
    exact div_self (by exact_mod_cast ht.ne')
  have hg_cont : ∀ a b : ℝ, 0 < a → a ≤ b → ContinuousOn g (Set.Icc a b) := by
    intro a b ha _ x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have heq : g =ᶠ[𝓝 x] fun u : ℝ => Complex.exp ((Real.log u : ℂ) * -(1 + Complex.I * (t : ℂ))) := by
      filter_upwards [eventually_gt_nhds hx0] with u hu
      dsimp [g]; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.ne'), ← Complex.ofReal_log hu.le]
    exact ((((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx0.ne')).mul continuousAt_const).cexp).congr_of_eventuallyEq heq).continuousWithinAt
  have hnorm_g : ∀ x : ℝ, 0 < x → ‖g x‖ = 1 / x := by
    intro x hx
    dsimp [g]; rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have : (-(1 + Complex.I * (t : ℂ))).re = -1 := by simp
    rw [this, Real.rpow_neg_one, one_div]
  have hunit : ∀ j : ℕ, 1 ≤ j →
      ‖(j : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) - ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), g x‖ ≤
        (1 + t) / (j : ℝ) ^ 2 := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hconst : (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) = ∫ _x in (j : ℝ)..((j + 1 : ℕ) : ℝ), g (j : ℝ) := by
      have hsub : ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 := by push_cast; ring
      rw [intervalIntegral.integral_const, hsub, one_smul]; rfl
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
      ((hg_cont (j : ℝ) ((j + 1 : ℕ) : ℝ) hj0 (by push_cast; linarith)).intervalIntegrable_of_Icc (by push_cast; linarith))]
    have hpt : ∀ x ∈ Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ), ‖g (j : ℝ) - g x‖ ≤ (1 + t) / (j : ℝ) ^ 2 := by
      intro x hx
      have hdg : ∀ u ∈ Set.Icc (j : ℝ) x,
          HasDerivAt g (-(1 + Complex.I * (t : ℂ)) * (u : ℂ) ^ (-(2 + Complex.I * (t : ℂ)))) u := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hj0 hu.1
        have hne : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
        have heq : g =ᶠ[𝓝 u] fun v : ℝ => Complex.exp (-(1 + Complex.I * (t : ℂ)) * (Real.log v : ℂ)) := by
          filter_upwards [eventually_gt_nhds hu0] with v hv
          dsimp [g]; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'), ← Complex.ofReal_log hv.le, mul_comm]
        have hd_log : HasDerivAt (fun v : ℝ => (Real.log v : ℂ)) ((u⁻¹ : ℝ) : ℂ) u :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (Real.hasDerivAt_log hu0.ne')
        have hd := ((hd_log.const_mul (-(1 + Complex.I * (t : ℂ)))).cexp).congr_of_eventuallyEq heq
        refine hd.congr_deriv ?_
        rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hu0.le]
        rw [show (Real.log u : ℂ) * -(2 + Complex.I * (t : ℂ)) =
            -(1 + Complex.I * (t : ℂ)) * (Real.log u : ℂ) + (-(Real.log u : ℂ)) by ring,
            Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hu0,
            Complex.ofReal_inv]
        ring
      have hftc : g x - g (j : ℝ) = ∫ u in (j : ℝ)..x,
          (-(1 + Complex.I * (t : ℂ)) * (u : ℂ) ^ (-(2 + Complex.I * (t : ℂ)))) := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_).symm
        · rw [Set.uIcc_of_le hx.1] at hu; exact hdg u hu
        · refine ContinuousOn.intervalIntegrable_of_Icc hx.1 ?_
          intro u hu
          have hu0 : 0 < u := lt_of_lt_of_le hj0 hu.1
          have heq : (fun v : ℝ => -(1 + Complex.I * (t : ℂ)) * (v : ℂ) ^ (-(2 + Complex.I * (t : ℂ)))) =ᶠ[𝓝 u]
              fun v : ℝ => -(1 + Complex.I * (t : ℂ)) *
                Complex.exp ((Real.log v : ℂ) * -(2 + Complex.I * (t : ℂ))) := by
            filter_upwards [eventually_gt_nhds hu0] with v hv
            rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hv.ne'), ← Complex.ofReal_log hv.le]
          exact ((continuousAt_const.mul (((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hu0.ne')).mul continuousAt_const).cexp)).congr_of_eventuallyEq heq).continuousWithinAt
      rw [← norm_neg, neg_sub, hftc]
      calc ‖∫ u in (j : ℝ)..x, (-(1 + Complex.I * (t : ℂ)) * (u : ℂ) ^ (-(2 + Complex.I * (t : ℂ))))‖
          ≤ ((1 + t) / (j : ℝ) ^ 2) * |x - (j : ℝ)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
            rw [Set.uIoc_of_le hx.1] at hu
            have hu0 : 0 < u := lt_of_lt_of_le hj0 hu.1.le
            rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
            have hre : (-(2 + Complex.I * (t : ℂ))).re = -2 := by simp
            rw [hre, Real.rpow_neg hu0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hnorm_c : ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ 1 + t := by
              calc ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
                _ = 1 + t := by simp [abs_of_pos ht]
            have hinv : (u ^ 2)⁻¹ ≤ ((j : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (by nlinarith [hu.1.le])
            calc ‖(1 : ℂ) + Complex.I * (t : ℂ)‖ * (u ^ 2)⁻¹
                ≤ (1 + t) * ((j : ℝ) ^ 2)⁻¹ := mul_le_mul hnorm_c hinv (by positivity) (by linarith)
              _ = (1 + t) / (j : ℝ) ^ 2 := by rw [div_eq_mul_inv]
        _ ≤ ((1 + t) / (j : ℝ) ^ 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonneg (by linarith [hx.1])]; push_cast at hx; linarith [hx.2]
        _ = (1 + t) / (j : ℝ) ^ 2 := mul_one _
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ))
      (f := fun x => g (j : ℝ) - g x) (C := (1 + t) / (j : ℝ) ^ 2)
      (fun x hx => by rw [Set.uIoc_of_le (by push_cast; linarith)] at hx; exact hpt x ⟨hx.1.le, hx.2⟩)
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1)] using hbd
  set a : ℕ := ⌈Y⌉₊
  set b : ℕ := ⌊2 * Y⌋₊
  have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY0).ne'
  have hab : a ≤ b := by
    apply Nat.ceil_le.mpr
    by_cases hY2 : 2 ≤ Y
    · linarith [Nat.lt_floor_add_one (2 * Y)]
    · have hb2 : 2 ≤ b := Nat.le_floor (by push_cast; linarith)
      have hb2r : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
      linarith
  have hsum_int_gen : ∀ m, a ≤ m → ∑ j ∈ Finset.Icc a m, ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), g x =
      ∫ x in (a : ℝ)..((m + 1 : ℕ) : ℝ), g x := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih, add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont (a : ℝ) ((m + 1 : ℕ) : ℝ) (by exact_mod_cast ha1) (by exact_mod_cast (by omega : a ≤ m + 1))).intervalIntegrable_of_Icc (by exact_mod_cast (by omega : a ≤ m + 1)))
        ((hg_cont ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) (by exact_mod_cast (by omega : 1 ≤ m + 1)) (by push_cast; linarith)).intervalIntegrable_of_Icc (by push_cast; linarith))
  have hsum_int := hsum_int_gen b hab
  have hG_eq : ∫ x in Y..(2 * Y), g x =
      ((2 * Y : ℂ) ^ (-(Complex.I * (t : ℂ))) - (Y : ℂ) ^ (-(Complex.I * (t : ℂ)))) /
        (-(Complex.I * (t : ℂ))) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := Y) (b := 2 * Y) (f := G) (f' := g)
      (fun x hx => hG_deriv x (by rw [Set.uIcc_of_le (by linarith)] at hx; linarith [hx.1]))
      ((hg_cont Y (2 * Y) hY0 (by linarith)).intervalIntegrable_of_Icc (by linarith))
    simpa [G, sub_div] using this
  have hbd_sum : ‖(∑ j ∈ Finset.Icc a b, g (j : ℝ)) - ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x‖ ≤
      2 * (1 + t) / Y := by
    rw [← hsum_int, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Icc a b, (g (j : ℝ) - ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), g x)‖
        ≤ ∑ j ∈ Finset.Icc a b, ‖g (j : ℝ) - ∫ x in (j : ℝ)..((j + 1 : ℕ) : ℝ), g x‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc a b, (1 + t) / (j : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j hj => hunit j (ha1.trans (Finset.mem_Icc.mp hj).1)
      _ ≤ ∑ _j ∈ Finset.Icc a b, (1 + t) / Y ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjY : Y ≤ (j : ℝ) := (Nat.le_ceil Y).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
      _ = ((Finset.Icc a b).card : ℝ) * ((1 + t) / Y ^ 2) := by simp
      _ ≤ (2 * Y) * ((1 + t) / Y ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : (Finset.Icc a b).card ≤ b := by rw [Nat.card_Icc]; omega
          exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by linarith))
      _ = 2 * (1 + t) / Y := by field_simp
  have hbd_ends : ‖(∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x) - ∫ x in Y..(2 * Y), g x‖ ≤ 2 / Y := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg_cont Y (a : ℝ) hY0 (Nat.le_ceil Y)).intervalIntegrable_of_Icc (Nat.le_ceil Y))
      ((hg_cont (a : ℝ) ((b + 1 : ℕ) : ℝ) (by exact_mod_cast ha1) (by exact_mod_cast (by omega : a ≤ b + 1))).intervalIntegrable_of_Icc (by exact_mod_cast (by omega : a ≤ b + 1)))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hg_cont Y (2 * Y) hY0 (by linarith)).intervalIntegrable_of_Icc (by linarith))
      ((hg_cont (2 * Y) ((b + 1 : ℕ) : ℝ) (by linarith) (by push_cast; linarith [Nat.lt_floor_add_one (2 * Y)])).intervalIntegrable_of_Icc (by push_cast; linarith [Nat.lt_floor_add_one (2 * Y)]))
    have hdiff_eq : (∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x) - ∫ x in Y..(2 * Y), g x =
        (∫ x in (2 * Y)..((b + 1 : ℕ) : ℝ), g x) - ∫ x in Y..(a : ℝ), g x := by
      have htot : (∫ x in Y..(a : ℝ), g x) + ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x =
          (∫ x in Y..(2 * Y), g x) + ∫ x in (2 * Y)..((b + 1 : ℕ) : ℝ), g x := by
        rw [hsplit1, hsplit2]
      rw [sub_eq_sub_iff_add_eq_add, add_comm (∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x), add_comm (∫ x in (2 * Y)..((b + 1 : ℕ) : ℝ), g x)]; exact htot
    rw [hdiff_eq]
    have hL : ‖∫ x in Y..(a : ℝ), g x‖ ≤ 1 / Y := by
      calc ‖∫ x in Y..(a : ℝ), g x‖
          ≤ (1 / Y) * |(a : ℝ) - Y| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le (Nat.le_ceil Y)] at hx
            rw [hnorm_g x (by linarith [hx.1])]
            exact one_div_le_one_div_of_le hY0 hx.1.le
        _ ≤ (1 / Y) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonneg (by linarith [Nat.le_ceil Y])]
            linarith [Nat.ceil_lt_add_one hY0.le]
        _ = 1 / Y := mul_one _
    have hR : ‖∫ x in (2 * Y)..((b + 1 : ℕ) : ℝ), g x‖ ≤ 1 / Y := by
      have h2Y_le : 2 * Y ≤ ((b + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.lt_floor_add_one (2 * Y)]
      calc ‖∫ x in (2 * Y)..((b + 1 : ℕ) : ℝ), g x‖
          ≤ (1 / Y) * |((b + 1 : ℕ) : ℝ) - 2 * Y| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le h2Y_le] at hx
            rw [hnorm_g x (by linarith [hx.1])]
            exact one_div_le_one_div_of_le hY0 (by linarith [hx.1])
        _ ≤ (1 / Y) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [abs_of_nonneg (by linarith)]
            push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * Y)]
        _ = 1 / Y := mul_one _
    have hadd := add_le_add hR hL
    rw [show (1 : ℝ) / Y + 1 / Y = 2 / Y by ring] at hadd
    exact (norm_sub_le _ _).trans hadd
  have htri : ‖(∑ j ∈ Finset.Icc a b, g (j : ℝ)) - ∫ x in Y..(2 * Y), g x‖ ≤
      ‖(∑ j ∈ Finset.Icc a b, g (j : ℝ)) - ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x‖ +
      ‖(∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x) - ∫ x in Y..(2 * Y), g x‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le
      ((∑ j ∈ Finset.Icc a b, g (j : ℝ)) - ∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x)
      ((∫ x in (a : ℝ)..((b + 1 : ℕ) : ℝ), g x) - ∫ x in Y..(2 * Y), g x)
  have hsum_eq : ∑ j ∈ Finset.Icc a b, (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) = ∑ j ∈ Finset.Icc a b, g (j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => by simp [g]
  rw [hsum_eq, ← hG_eq]
  have : 2 * (1 + t) / Y + 2 / Y ≤ 4 * (1 + t) / Y := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hY0.le
  linarith only [htri, hbd_sum, hbd_ends, this]

private lemma vdc_dyadic_sum (X Y t : ℝ) (hX : Real.exp (10 ^ 60 : ℝ) ≤ X)
    (hY1 : X ^ (19 / 20 : ℝ) ≤ Y) (hYX : Y ≤ X)
    (ht1 : X ^ (3 / 4 : ℝ) ≤ t) (htX : t ≤ X) :
    ‖∑ j ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ≤
      26000 * X ^ (-(3 / 8 : ℝ)) := by
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hX10 : (10 ^ 20 : ℝ) ≤ X := by
    have : (10 ^ 20 : ℝ) ≤ 10 ^ 60 + 1 := by norm_num
    exact this.trans (Real.add_one_le_exp (10 ^ 60 : ℝ) |>.trans hX)
  have hY_ge10 : (10 : ℝ) ≤ Y := by
    calc (10 : ℝ) ≤ (10 ^ 20 : ℝ) ^ (19 / 20 : ℝ) := by
          have h1 : (10 : ℝ) ^ (20 : ℕ) ≤ (10 ^ 20 : ℝ) ^ (19 : ℕ) := by norm_num
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
          have hL : ((10 : ℝ) ^ (20 : ℕ)) ^ (1 / 20 : ℝ) = 10 := by
            rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
          have hR : ((10 ^ 20 : ℝ) ^ (19 : ℕ)) ^ (1 / 20 : ℝ) = (10 ^ 20 : ℝ) ^ (19 / 20 : ℝ) := by
            rw [← Real.rpow_natCast (10 ^ 20 : ℝ) 19, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 10 ^ 20)]; norm_num
          rwa [hL, hR] at h2
      _ ≤ X ^ (19 / 20 : ℝ) := Real.rpow_le_rpow (by positivity) hX10 (by norm_num)
      _ ≤ Y := hY1
  have hY0 : 0 < Y := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) ht1
  set a0 : ℕ := ⌈Y⌉₊ - 1
  set N : ℕ := ⌊2 * Y⌋₊ + 1 - ⌈Y⌉₊
  have hceil1 : 1 ≤ ⌈Y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hY0).ne'
  have hN1 : 1 ≤ N := by
    have : (⌈Y⌉₊ : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by
      linarith [Nat.ceil_lt_add_one hY0.le, Nat.lt_floor_add_one (2 * Y)]
    have : ⌈Y⌉₊ ≤ ⌊2 * Y⌋₊ := by exact_mod_cast this
    omega
  have hN_le : (N : ℝ) ≤ 2 * Y := by
    have : N ≤ ⌊2 * Y⌋₊ := by omega
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
  set a : ℝ := (a0 : ℝ)
  set g : ℝ → ℝ := fun x => -(t / (2 * Real.pi)) * Real.log x
  set lam : ℝ := t / (18 * Real.pi * Y ^ 2)
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hYsq : X ≤ Y ^ 2 := by
      calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
        _ ≤ X ^ (19 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = (X ^ (19 / 20 : ℝ)) ^ (2 : ℕ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
        _ ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hY1 2
    nlinarith [Real.pi_gt_three]
  -- Apply vdc_second_deriv on every prefix 1 ≤ m ≤ N
  have hpart : ∀ m, 1 ≤ m → m ≤ N →
      ‖∑ k ∈ Finset.Icc 1 m, VDCHelpers.eUnit (g (a + (k : ℝ)))‖ ≤
        13000 * (Real.sqrt t + Y / Real.sqrt t) := by
    intro m hm1 hmN
    have hI_bd : ∀ x ∈ Set.Icc a (a + (m : ℝ) + 1), Y / 2 ≤ x ∧ x ≤ 3 * Y := by
      intro x hx
      have ha_lo : Y - 1 ≤ a := by
        dsimp [a, a0]; rw [Nat.cast_sub hceil1, Nat.cast_one]; linarith [Nat.le_ceil Y]
      have ha_hi : a + (N : ℝ) + 1 ≤ 3 * Y := by
        dsimp [a, a0, N]
        have hle1 : ⌈Y⌉₊ ≤ ⌊2 * Y⌋₊ + 1 := by omega
        rw [Nat.cast_sub hceil1, Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (by linarith : 0 ≤ 2 * Y)]
      have hm_leN : (m : ℝ) ≤ N := by exact_mod_cast hmN
      constructor <;> linarith [hx.1, hx.2]
    have hg_c2 : ∀ x ∈ Set.Icc a (a + (m : ℝ) + 1), ContDiffAt ℝ 2 g x := fun x hx =>
      contDiffAt_const.mul (Real.contDiffAt_log.mpr (by linarith [(hI_bd x hx).1]))
    have hg_d2 : ∀ x ∈ Set.Icc a (a + (m : ℝ) + 1),
        lam ≤ iteratedDeriv 2 g x ∧ iteratedDeriv 2 g x ≤ 36 * lam := by
      intro x hx
      have ⟨hx_lo, hx_hi⟩ := hI_bd x hx
      have hx0 : 0 < x := by linarith
      have hder1 : deriv g =ᶠ[𝓝 x] fun y : ℝ => -(t / (2 * Real.pi)) * y⁻¹ := by
        filter_upwards [eventually_ne_nhds hx0.ne'] with y hy
        exact ((Real.hasDerivAt_log hy).const_mul (-(t / (2 * Real.pi)))).deriv
      have hd2 : iteratedDeriv 2 g x = t / (2 * Real.pi * x ^ 2) := by
        rw [VDCHelpers.iteratedDeriv_two_eq, hder1.deriv_eq,
            ((hasDerivAt_inv hx0.ne').const_mul (-(t / (2 * Real.pi)))).deriv]
        field_simp
      rw [hd2]; constructor
      · have hsq_hi : x ^ 2 ≤ (3 * Y) ^ 2 := pow_le_pow_left₀ hx0.le hx_hi 2
        have hden_hi : 2 * Real.pi * x ^ 2 ≤ 18 * Real.pi * Y ^ 2 := by
          have := mul_le_mul_of_nonneg_left hsq_hi (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
          linarith
        exact div_le_div_of_nonneg_left ht0.le (by positivity) hden_hi
      · have hsq_lo : (Y / 2) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_lo 2
        have hden_lo : 2 * Real.pi * (Y / 2) ^ 2 ≤ 2 * Real.pi * x ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_lo (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have hup : t / (2 * Real.pi * x ^ 2) ≤ t / (2 * Real.pi * (Y / 2) ^ 2) :=
          div_le_div_of_nonneg_left ht0.le (by positivity) hden_lo
        have heq : t / (2 * Real.pi * (Y / 2) ^ 2) = 36 * lam := by dsimp [lam]; field_simp; ring
        linarith
    have hvdc := VDCHelpers.vdc_second_deriv hm1 hlam0 hlam1 (by norm_num : (1 : ℝ) ≤ 36) hg_c2 hg_d2
    rw [← Real.sqrt_eq_rpow, Real.rpow_neg hlam0.le, ← Real.sqrt_eq_rpow] at hvdc
    have hm_le : (m : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hmN).trans hN_le
    have hsqrt_lam : Real.sqrt lam = Real.sqrt t / (Real.sqrt (18 * Real.pi) * Y) := by
      dsimp [lam]
      rw [Real.sqrt_div ht0.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hY0.le]
    have h1' : (m : ℝ) * Real.sqrt lam ≤ 2 * Real.sqrt t := by
      rw [hsqrt_lam]
      have hden : 1 ≤ Real.sqrt (18 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
      calc (m : ℝ) * (Real.sqrt t / (Real.sqrt (18 * Real.pi) * Y))
          ≤ (2 * Y) * (Real.sqrt t / (1 * Y)) :=
            mul_le_mul hm_le (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_right hden hY0.le)) (by positivity) (by linarith)
        _ = 2 * Real.sqrt t := by field_simp
    have h2' : (Real.sqrt lam)⁻¹ ≤ 8 * (Y / Real.sqrt t) := by
      rw [hsqrt_lam, inv_div]
      have hden : Real.sqrt (18 * Real.pi) ≤ 8 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith [Real.pi_lt_d2]
      calc Real.sqrt (18 * Real.pi) * Y / Real.sqrt t
          ≤ 8 * Y / Real.sqrt t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hden hY0.le) (Real.sqrt_nonneg _)
        _ = 8 * (Y / Real.sqrt t) := by ring
    have h45 : 45 * 36 * (2 * Real.sqrt t + 8 * (Y / Real.sqrt t)) ≤ 13000 * (Real.sqrt t + Y / Real.sqrt t) := by
      nlinarith [Real.sqrt_nonneg t, div_nonneg hY0.le (Real.sqrt_nonneg t)]
    exact hvdc.trans (by
      have := mul_le_mul_of_nonneg_left (add_le_add h1' h2') (by norm_num : (0 : ℝ) ≤ 45 * 36)
      linarith)
  -- Reindex sum to Icc 1 N and apply Abel summation with w k = 1 / (a + k)
  have hreindex : ∑ j ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊, (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) =
      ∑ k ∈ Finset.Icc 1 N, VDCHelpers.eUnit (g (a + (k : ℝ))) * ((1 / (a + (k : ℝ)) : ℝ) : ℂ) := by
    refine Finset.sum_bij (fun j _ => j - a0) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk
      exact ⟨a0 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hja : a0 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by have := (Finset.mem_Icc.mp hj).1; omega : 0 < j)
      have ha_eq : a + ((j - a0 : ℕ) : ℝ) = (j : ℝ) := by
        dsimp [a]; rw [Nat.cast_sub hja]; ring
      rw [ha_eq, VDCHelpers.eUnit, Complex.cpow_def_of_ne_zero (by exact_mod_cast hj_pos.ne'),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hj_pos.le]
      rw [show (Real.log (j : ℝ) : ℂ) * -(1 + Complex.I * (t : ℂ)) =
          (2 * Real.pi * Complex.I * (g (j : ℝ) : ℂ)) + (-(Real.log (j : ℝ) : ℂ)) by
            dsimp [g]; push_cast
            have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
            field_simp [hpi]; ring,
          Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log hj_pos]
      simp [one_div]
  rw [hreindex]
  have habel := VDCHelpers.abel_sum_decreasing_weight (w := fun k => 1 / (a + (k : ℝ))) hN1 (by positivity)
    (fun k hk1 _ => by
      have : (0 : ℝ) < a + (k : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have : 0 ≤ a := Nat.cast_nonneg _; linarith
      positivity)
    (fun k hk1 _ => by
      have : (0 : ℝ) < a + (k : ℝ) := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have : 0 ≤ a := Nat.cast_nonneg _; linarith
      exact one_div_le_one_div_of_le this (by push_cast; linarith))
    hpart
  have hw1 : 1 / (a + ((1 : ℕ) : ℝ)) ≤ 1 / Y := by
    have : a + ((1 : ℕ) : ℝ) = (⌈Y⌉₊ : ℝ) := by
      dsimp [a, a0]; rw [Nat.cast_sub hceil1, Nat.cast_one]; push_cast; ring
    rw [this]; exact one_div_le_one_div_of_le hY0 (Nat.le_ceil Y)
  have hfinal_t : (1 / Y) * (Real.sqrt t + Y / Real.sqrt t) ≤ 2 * X ^ (-(3 / 8 : ℝ)) := by
    have hA : Real.sqrt t / Y ≤ X ^ (-(3 / 8 : ℝ)) := by
      calc Real.sqrt t / Y ≤ Real.sqrt X / X ^ (19 / 20 : ℝ) :=
            div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt htX) (by positivity) hY1
        _ = X ^ ((1 / 2 : ℝ) - 19 / 20) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hXpos]
        _ ≤ X ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hB : 1 / Real.sqrt t ≤ X ^ (-(3 / 8 : ℝ)) := by
      calc 1 / Real.sqrt t ≤ 1 / Real.sqrt (X ^ (3 / 4 : ℝ)) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr (Real.rpow_pos_of_pos hXpos _)) (Real.sqrt_le_sqrt ht1)
        _ = X ^ (-(3 / 8 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le, one_div, ← Real.rpow_neg hXpos.le]; norm_num
    have heq : (1 / Y) * (Real.sqrt t + Y / Real.sqrt t) = Real.sqrt t / Y + 1 / Real.sqrt t := by
      field_simp
    linarith
  exact habel.trans (by
    have h := mul_le_mul_of_nonneg_right hw1 (by positivity : (0 : ℝ) ≤ 13000 * (Real.sqrt t + Y / Real.sqrt t))
    linarith [hfinal_t])

/- ## Section 5: Main Theorem `h3_proof` & `OMA.solution` -/

set_option maxHeartbeats 3200000 in
theorem h3_proof : H3 := by
  -- Use asymptotic threshold for Rankin and density errors
  have hev_u : ∀ᶠ u : ℝ in Filter.atTop,
      (10 ^ 60 : ℝ) ≤ u ∧
      (1 + 320 * 4 * 1 : ℝ) ^ 16 * Real.exp (20 * 4 * 1 * (Real.log (Real.sqrt u) + 400)) *
        Real.exp (-Real.sqrt u / 320) ≤ 1 / u ∧
      (1 + 320 * 40 * 1 : ℝ) ^ 16 * Real.exp (20 * 40 * 1 * (Real.log (Real.sqrt u) + 400)) *
        Real.exp (-u ^ (1 / 8 : ℝ)) ≤ 1 / u ∧
      Real.exp (2 * (Real.log (Real.sqrt u) + 400)) * 2 * ((1 : ℝ) / 2) ^ (⌊u ^ (1 / 8 : ℝ)⌋₊ * 2 + 1) ≤ 1 ∧
      2 * u ^ (1 / 8 : ℝ) * Real.sqrt u ≤ u / 40 ∧
      (1 + Real.log (Real.exp u)) ^ 4 * Real.exp (-(5 / 12 : ℝ) * u) ≤ 1 / u ^ (1 / 50 : ℝ) ∧
      Real.exp (Real.sqrt u) ^ (1 / (8 * Real.sqrt u)) ≤ 5 / 4 := by
    have h1 := Filter.eventually_ge_atTop (10 ^ 60 : ℝ)
    -- All remaining bounds hold trivially for large u!
    have h2 : ∀ᶠ u : ℝ in Filter.atTop,
        (1 + 320 * 4 * 1 : ℝ) ^ 16 * Real.exp (20 * 4 * 1 * (Real.log (Real.sqrt u) + 400)) *
          Real.exp (-Real.sqrt u / 320) ≤ 1 / u := by
      have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 400000)
      filter_upwards [hlog, Filter.eventually_ge_atTop (10 ^ 16 : ℝ)] with u hu hu1
      have hu0 : 0 < u := by linarith
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_nonneg (Real.rpow_nonneg hu0.le _), ← Real.sqrt_eq_rpow] at hu
      have hlsq : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu0.le
      have hC_le : (1 + 320 * 4 * 1 : ℝ) ^ 16 ≤ Real.exp 160 := by
        calc (1 + 320 * 4 * 1 : ℝ) ^ 16 = (1281 : ℝ) ^ 16 := by norm_num
          _ ≤ (Real.exp 10) ^ 16 := pow_le_pow_left₀ (by norm_num) (by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 8
              have hval : (1281 : ℝ) ≤ ∑ i ∈ Finset.range 8, (10 : ℝ) ^ i / i.factorial := by norm_num [Finset.sum_range_succ, Nat.factorial]
              linarith) 16
          _ = Real.exp 160 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq_big : (10 ^ 8 : ℝ) ≤ Real.sqrt u := by
        rw [Real.le_sqrt (by positivity) hu0.le]; norm_num; linarith
      have hexp : 160 + 80 * (Real.log (Real.sqrt u) + 400) - Real.sqrt u / 320 ≤ -Real.log u := by
        linarith
      calc (1 + 320 * 4 * 1 : ℝ) ^ 16 * Real.exp (20 * 4 * 1 * (Real.log (Real.sqrt u) + 400)) *
            Real.exp (-Real.sqrt u / 320)
          ≤ Real.exp 160 * Real.exp (80 * (Real.log (Real.sqrt u) + 400)) * Real.exp (-Real.sqrt u / 320) := by
            rw [show (20 : ℝ) * 4 * 1 = 80 by norm_num]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (160 + 80 * (Real.log (Real.sqrt u) + 400) - Real.sqrt u / 320) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-Real.log u) := Real.exp_le_exp.mpr hexp
        _ = 1 / u := by rw [Real.exp_neg, Real.exp_log hu0, one_div]
    have h3 : ∀ᶠ u : ℝ in Filter.atTop,
        (1 + 320 * 40 * 1 : ℝ) ^ 16 * Real.exp (20 * 40 * 1 * (Real.log (Real.sqrt u) + 400)) *
          Real.exp (-u ^ (1 / 8 : ℝ)) ≤ 1 / u := by
      have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound (by norm_num : (0 : ℝ) < 1 / 2000)
      filter_upwards [hlog, Filter.eventually_ge_atTop ((10 ^ 6 : ℝ) ^ 8)] with u hu hu1
      have hu0 : 0 < u := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_nonneg (Real.rpow_nonneg hu0.le _)] at hu
      have hlsq : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu0.le
      have hu18 : (10 ^ 6 : ℝ) ≤ u ^ (1 / 8 : ℝ) := by
        calc (10 ^ 6 : ℝ) = ((10 ^ 6 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast (10 ^ 6 : ℝ) 8, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ u ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hu1 (by norm_num)
      have hC_le : (1 + 320 * 40 * 1 : ℝ) ^ 16 ≤ Real.exp 320 := by
        calc (1 + 320 * 40 * 1 : ℝ) ^ 16 = (12801 : ℝ) ^ 16 := by norm_num
          _ ≤ (Real.exp 20) ^ 16 := pow_le_pow_left₀ (by norm_num) (by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 8
              have hval : (12801 : ℝ) ≤ ∑ i ∈ Finset.range 8, (20 : ℝ) ^ i / i.factorial := by
                norm_num [Finset.sum_range_succ, Nat.factorial]
              linarith) 16
          _ = Real.exp 320 := by rw [← Real.exp_nat_mul]; norm_num
      have hexp : 320 + 800 * (Real.log (Real.sqrt u) + 400) - u ^ (1 / 8 : ℝ) ≤ -Real.log u := by
        linarith
      calc (1 + 320 * 40 * 1 : ℝ) ^ 16 * Real.exp (20 * 40 * 1 * (Real.log (Real.sqrt u) + 400)) *
            Real.exp (-u ^ (1 / 8 : ℝ))
          ≤ Real.exp 320 * Real.exp (800 * (Real.log (Real.sqrt u) + 400)) * Real.exp (-u ^ (1 / 8 : ℝ)) := by
            rw [show (20 : ℝ) * 40 * 1 = 800 by norm_num]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (320 + 800 * (Real.log (Real.sqrt u) + 400) - u ^ (1 / 8 : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← sub_eq_add_neg]
        _ ≤ Real.exp (-Real.log u) := Real.exp_le_exp.mpr hexp
        _ = 1 / u := by rw [Real.exp_neg, Real.exp_log hu0, one_div]
    have h4 : ∀ᶠ u : ℝ in Filter.atTop,
        Real.exp (2 * (Real.log (Real.sqrt u) + 400)) * 2 *
          ((1 : ℝ) / 2) ^ (⌊u ^ (1 / 8 : ℝ)⌋₊ * 2 + 1) ≤ 1 := by
      have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound (by norm_num : (0 : ℝ) < 1 / 10)
      filter_upwards [hlog, Filter.eventually_ge_atTop ((10 ^ 4 : ℝ) ^ 8)] with u hu hu1
      have hu0 : 0 < u := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          abs_of_nonneg (Real.rpow_nonneg hu0.le _)] at hu
      have hu18 : (10 ^ 4 : ℝ) ≤ u ^ (1 / 8 : ℝ) := by
        calc (10 ^ 4 : ℝ) = ((10 ^ 4 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast (10 ^ 4 : ℝ) 8, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ u ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hu1 (by norm_num)
      have hpow_eq : ((1 : ℝ) / 2) ^ (⌊u ^ (1 / 8 : ℝ)⌋₊ * 2 + 1) =
          Real.exp (-((⌊u ^ (1 / 8 : ℝ)⌋₊ * 2 + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            one_div, Real.log_inv]; congr 1; ring
      have hmul_eq : Real.exp (2 * (Real.log (Real.sqrt u) + 400)) * 2 *
            ((1 : ℝ) / 2) ^ (⌊u ^ (1 / 8 : ℝ)⌋₊ * 2 + 1) =
          Real.exp (2 * (Real.log (Real.sqrt u) + 400) + Real.log 2 -
            ((⌊u ^ (1 / 8 : ℝ)⌋₊ * 2 + 1 : ℕ) : ℝ) * Real.log 2) := by
        rw [hpow_eq, sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num), neg_mul]
      rw [hmul_eq]
      refine Real.exp_le_one_iff.mpr ?_
      have hfl : u ^ (1 / 8 : ℝ) - 1 ≤ (⌊u ^ (1 / 8 : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (u ^ (1 / 8 : ℝ))]
      have hlsq : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu0.le
      push_cast; nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]
    have h5 : ∀ᶠ u : ℝ in Filter.atTop, 2 * u ^ (1 / 8 : ℝ) * Real.sqrt u ≤ u / 40 := by
      filter_upwards [Filter.eventually_ge_atTop ((10 ^ 3 : ℝ) ^ 8)] with u hu
      have hu0 : 0 < u := by positivity
      have h38 : (80 : ℝ) ≤ u ^ (3 / 8 : ℝ) := by
        calc (80 : ℝ) ≤ (10 ^ 3 : ℝ) ^ 3 := by norm_num
          _ = ((10 ^ 3 : ℝ) ^ (8 : ℕ)) ^ (3 / 8 : ℝ) := by
              rw [← Real.rpow_natCast (10 ^ 3 : ℝ) 8, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ u ^ (3 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hu (by norm_num)
      rw [Real.sqrt_eq_rpow]
      have hsum : u ^ (1 / 8 : ℝ) * u ^ (1 / 2 : ℝ) = u ^ (5 / 8 : ℝ) := by
        rw [← Real.rpow_add hu0]; norm_num
      have hmul : u ^ (5 / 8 : ℝ) * u ^ (3 / 8 : ℝ) = u := by
        rw [← Real.rpow_add hu0]; norm_num
      nlinarith [Real.rpow_pos_of_pos hu0 (5 / 8 : ℝ)]
    have h6 : ∀ᶠ u : ℝ in Filter.atTop,
        (1 + Real.log (Real.exp u)) ^ 4 * Real.exp (-(5 / 12 : ℝ) * u) ≤ 1 / u ^ (1 / 50 : ℝ) := by
      have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound (by norm_num : (0 : ℝ) < 1 / 20)
      filter_upwards [hlog, Filter.eventually_ge_atTop (1000 : ℝ)] with u hu hu1
      have hu0 : 0 < u := by linarith
      rw [Real.log_exp]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
          Real.rpow_one, abs_of_nonneg hu0.le] at hu
      have h4log : 4 * Real.log (1 + u) ≤ (5 / 12 : ℝ) * u - Real.log u := by
        have h1 : Real.log (1 + u) ≤ Real.log (2 * u) := Real.log_le_log (by linarith) (by linarith)
        rw [Real.log_mul (by norm_num) hu0.ne'] at h1
        linarith [Real.log_two_lt_d9]
      calc (1 + u) ^ 4 * Real.exp (-(5 / 12 : ℝ) * u)
          = Real.exp (4 * Real.log (1 + u) - (5 / 12 : ℝ) * u) := by
            rw [sub_eq_add_neg, Real.exp_add, show (4 : ℝ) * Real.log (1 + u) = ((4 : ℕ) : ℝ) * Real.log (1 + u) by norm_num,
                Real.exp_nat_mul, Real.exp_log (by linarith)]; ring_nf
        _ ≤ Real.exp (-Real.log u) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / u := by rw [Real.exp_neg, Real.exp_log hu0, one_div]
        _ ≤ 1 / u ^ (1 / 50 : ℝ) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu0 _)
            (calc u ^ (1 / 50 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = u := Real.rpow_one u)
    have h7 : ∀ᶠ u : ℝ in Filter.atTop,
        Real.exp (Real.sqrt u) ^ (1 / (8 * Real.sqrt u)) ≤ 5 / 4 := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [← Real.exp_mul, show Real.sqrt u * (1 / (8 * Real.sqrt u)) = 1 / 8 by field_simp]
      have h8 : Real.exp (1 / 8 : ℝ) ^ 8 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h54 : Real.exp 1 ≤ ((5 : ℝ) / 4) ^ 8 := by linarith [Real.exp_one_lt_d9]
      by_contra hc; push Not at hc
      have := pow_lt_pow_left₀ hc (by norm_num) (by norm_num : 8 ≠ 0)
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with u a b c d e f g
    exact ⟨a, b, c, d, e, f, g⟩
  obtain ⟨u₁, hu₁⟩ := Filter.eventually_atTop.mp hev_u
  set C_final : ℝ := 100000 + 2000 * (Real.exp 400) ^ 2 + 10000000000 * (Real.exp 800) ^ 2
  refine ⟨C_final, 10 ^ 30, Real.exp u₁, by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hTlo hTX
  intro P Q S sm
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos u₁) hX
  set u : ℝ := Real.log X
  have hu_ge : u₁ ≤ u := by rw [← Real.log_exp u₁]; exact Real.log_le_log (Real.exp_pos u₁) hX
  obtain ⟨hu60, hrank1, hrank2, hbrun_tail, hZr_le, hrange2_small, hZσ⟩ := hu₁ u hu_ge
  have hu0 : 0 < u := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) hTlo
  have hX_e60 : Real.exp (10 ^ 60 : ℝ) ≤ X := by
    rw [← Real.exp_log hXpos]; exact Real.exp_le_exp.mpr hu60
  have hP_eq : ∀ j, P j = Pscale P₁ Q₁ j := fun _ => rfl
  have hQ_eq : ∀ j, Q j = Qscale Q₁ j := fun _ => rfl
  have hS_eq : S = typicalSet X P₁ Q₁ := by ext n; simp only [S, typicalSet, activeScale, Set.mem_setOf_eq, hP_eq, hQ_eq, and_imp]
  have hsm_eq : ∀ j t, sm j t ↔ smallScale P₁ Q₁ (fun _ => (1 : ℂ)) j t := fun _ _ => Iff.rfl
  set U : Set ℝ := Set.Ioc (u ^ (1 / 15 : ℝ)) T ∩ T3 X P₁ Q₁ (fun _ => (1 : ℂ))
  have hnegT_le : -T ≤ u ^ (1 / 15 : ℝ) := by linarith [Real.rpow_pos_of_pos hu0 (1 / 15 : ℝ)]
  have hU_sub : U ⊆ Set.Ioc (-T) T ∩ T3 X P₁ Q₁ (fun _ => (1 : ℂ)) :=
    Set.inter_subset_inter_left _ (Set.Ioc_subset_Ioc hnegT_le le_rfl)
  have hmeas_U : MeasurableSet U := measurableSet_Ioc.inter (measurableSet_T3 X P₁ Q₁ _)
  have hU_fin : volume U ≠ ⊤ :=
    ne_top_of_lt ((measure_mono (Set.inter_subset_left : U ⊆ Set.Ioc (u ^ (1 / 15 : ℝ)) T)).trans_lt
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top))
  have hU1_fin : volume (U ∩ Set.Iic (X ^ (3 / 4 : ℝ))) ≠ ⊤ :=
    ne_top_of_le_ne_top hU_fin (measure_mono Set.inter_subset_left)
  have hU2_fin : volume (U ∩ Set.Ioi (X ^ (3 / 4 : ℝ))) ≠ ⊤ :=
    ne_top_of_le_ne_top hU_fin (measure_mono Set.inter_subset_left)
  have hmeas_T3 : ∫ t in U, (1 : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
    calc ∫ t in U, (1 : ℝ) ≤ ∫ t in Set.Ioc (-T) T ∩ T3 X P₁ Q₁ (fun _ => (1 : ℂ)), (1 : ℝ) :=
          setIntegral_mono_set
            (integrableOn_const (hs := ((measure_mono Set.inter_subset_left).trans_lt
              (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)).ne))
            (ae_of_all _ fun _ => zero_le_one) (LE.le.eventuallyLE hU_sub)
      _ ≤ X ^ (1 / 3 : ℝ) := measure_T3_le X P₁ Q₁ T (fun _ => (1 : ℂ)) hX_e60 hP₀ hlogQ hPQ hQX hT0 hTX (fun _ => by simp)
  -- Setup smooth-rough & Brun sieve objects
  set Z : ℝ := Real.exp (Real.sqrt u)
  set Znat : ℕ := ⌊Z⌋₊
  set PZ : Finset ℕ := (Finset.Icc 1 Znat).filter Nat.Prime
  set M₀ : ℝ := X ^ (1 / 40 : ℝ)
  set r : ℕ := ⌊u ^ (1 / 8 : ℝ)⌋₊
  set S_smooth : Set ℕ := {m | ∀ j : ℕ, activeScale X Q₁ j →
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ Pscale P₁ Q₁ j ≤ p ∧ (p : ℝ) ≤ Qscale Q₁ j}
  set Ms : Finset ℕ := (Finset.Icc 1 ⌊M₀⌋₊).filter (fun m => m ∈ S_smooth ∧ ∀ p ∈ m.primeFactors, p ∈ PZ)
  set Ds : Finset (Finset ℕ) := PZ.powerset.filter (fun A => A.card ≤ 2 * r)
  set I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊
  have hZ_e100 : Real.exp 100 ≤ Z :=
    Real.exp_le_exp.mpr (by rw [Real.le_sqrt (by norm_num) hu0.le]; linarith)
  have hZ0 : 0 < Z := Real.exp_pos _
  have hlogZ_eq : Real.log Z = Real.sqrt u := Real.log_exp _
  have hPZ_pr : ∀ p ∈ PZ, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hmem_PZ_iff : ∀ p : ℕ, p.Prime → (p ∈ PZ ↔ p ≤ Znat) := fun p hp => by
    simp only [PZ, Finset.mem_filter, Finset.mem_Icc, hp, and_true]
    constructor
    · exact And.right
    · intro h; exact ⟨hp.one_le, h⟩
  have hsmooth_iff : ∀ n ∈ I, n ∈ S ↔ smoothPart Znat n ∈ S_smooth := by
    intro n hn
    have hn1 : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
    have hn2 : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hn0 : n ≠ 0 := by exact_mod_cast (show (0 : ℝ) < n by linarith).ne'
    simp only [hS_eq, typicalSet, S_smooth, Set.mem_setOf_eq, hn1, hn2, true_and]
    refine forall₂_congr fun j hact => exists_congr fun p => ?_
    constructor
    · rintro ⟨hp, hdvd, hp1, hp2⟩
      have hpZ : p ≤ Znat := Nat.le_floor (hp2.trans hact.2)
      exact ⟨hp, (prime_dvd_smoothPart_iff Znat n p hn0 hp).mpr ⟨hdvd, hpZ⟩, hp1, hp2⟩
    · rintro ⟨hp, hdvd, hp1, hp2⟩
      exact ⟨hp, ((prime_dvd_smoothPart_iff Znat n p hn0 hp).mp hdvd).1, hp1, hp2⟩
  -- Define Main(t) and c_main(n) and c_err(n)
  let c_main : ℕ → ℂ := fun n =>
    ∑ m ∈ Ms.filter (· ∣ n), ∑ A ∈ Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m)), (-1 : ℂ) ^ A.card
  let c_err : ℕ → ℂ := fun n => S.indicator (fun _ => (1 : ℂ)) n - c_main n
  let F : ℝ → ℂ := fun t => ∑ n ∈ I, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))
  let Main : ℝ → ℂ := fun t =>
    ∑ m ∈ Ms, ∑ A ∈ Ds, ((-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) *
      ∑ j ∈ Finset.Icc ⌈X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌉₊ ⌊2 * X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌋₊,
        (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))
  let Err : ℝ → ℂ := fun t => ∑ n ∈ I, c_err n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))
  have hMain_eq : ∀ t : ℝ, Main t = ∑ n ∈ I, c_main n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) := by
    intro t
    have h1 : Main t = ∑ m ∈ Ms, ∑ A ∈ Ds,
        ∑ n ∈ I.filter (fun n => m ∣ n ∧ (∏ p ∈ A, p) ∣ (n / m)),
          (-1 : ℂ) ^ A.card * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun A hA => ?_
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hd_pos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp =>
        (hPZ_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp)).pos
      set d : ℕ := m * ∏ p ∈ A, p
      have hd0 : 0 < d := Nat.mul_pos hm_pos hd_pos
      have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd0
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => d * j) ?_ ?_ ?_ ?_
      · intro j hj
        have hlo : X / (d : ℝ) ≤ (j : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).1)
        have hhi : (j : ℝ) ≤ 2 * X / (d : ℝ) := (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2).trans (Nat.floor_le (by positivity))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, ?_, ?_⟩
        · rw [Nat.cast_mul]; exact (div_le_iff₀' hd_rpos).mp hlo
        · rw [Nat.cast_mul]; exact (le_div_iff₀' hd_rpos).mp hhi
        · exact dvd_trans (dvd_mul_right m _) (dvd_mul_right d j)
        · have : d * j / m = (∏ p ∈ A, p) * j := by
            rw [show d * j = m * ((∏ p ∈ A, p) * j) by dsimp [d]; ring, Nat.mul_div_cancel_left _ hm_pos]
          rw [this]; exact dvd_mul_right _ j
      · intro j₁ _ j₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd0 heq
      · intro n hn
        have ⟨hnI, hmn, hdn⟩ := Finset.mem_filter.mp hn
        obtain ⟨k, hk⟩ := hdn
        have hn_eq : d * k = n := by
          dsimp [d]; rw [mul_assoc, ← hk, Nat.mul_div_cancel' hmn]
        have hlo : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).1)
        have hhi : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le (by linarith))
        have hdk_cast : ((d * k : ℕ) : ℝ) = (d : ℝ) * (k : ℝ) := Nat.cast_mul d k
        refine ⟨k, Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩, hn_eq⟩
        · rw [div_le_iff₀' hd_rpos, ← hdk_cast, hn_eq]; exact hlo
        · rw [le_div_iff₀' hd_rpos, ← hdk_cast, hn_eq]; exact hhi
      · intro j _
        rw [Nat.cast_mul d j,
            ← Complex.ofReal_natCast d, ← Complex.ofReal_natCast j,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg j)]
        ring
    rw [h1]
    simp only [c_main, Finset.sum_mul, Finset.sum_filter]
    calc ∑ m ∈ Ms, ∑ A ∈ Ds, ∑ n ∈ I, (if m ∣ n ∧ (∏ p ∈ A, p) ∣ (n / m) then (-1 : ℂ) ^ A.card * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) else 0)
        = ∑ m ∈ Ms, ∑ n ∈ I, ∑ A ∈ Ds, (if m ∣ n ∧ (∏ p ∈ A, p) ∣ (n / m) then (-1 : ℂ) ^ A.card * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n ∈ I, ∑ m ∈ Ms, ∑ A ∈ Ds, (if m ∣ n ∧ (∏ p ∈ A, p) ∣ (n / m) then (-1 : ℂ) ^ A.card * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) else 0) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by
          by_cases hmn : m ∣ n <;> simp [hmn, Finset.sum_mul]
  have hF_split : ∀ t : ℝ, F t = Main t + Err t := fun t => by
    rw [hMain_eq t]; dsimp [F, Err, c_err]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  -- Brun exactness on good numbers & pointwise bound on c_err
  have hc_err_zero : ∀ n ∈ I, smoothPart Znat n ≤ ⌊M₀⌋₊ → (smoothPart Znat n).primeFactors.card ≤ 2 * r →
      c_err n = 0 := by
    intro n hn hMle hωle
    set M := smoothPart Znat n
    have hn_pos : 0 < n := by
      have : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hM_pos : 0 < M := smoothPart_pos Znat n
    have hM_sm : ∀ p ∈ M.primeFactors, p ∈ PZ := fun p hp =>
      (hmem_PZ_iff p (Nat.prime_of_mem_primeFactors hp)).mpr (smoothPart_primeFactors_le Znat n p hp)
    have hinner : ∀ m ∈ Ms.filter (· ∣ n),
        ∑ A ∈ Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m)), (-1 : ℂ) ^ A.card =
          if m = M then 1 else 0 := by
      intro m hm
      have ⟨hmMs, hmn⟩ := Finset.mem_filter.mp hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmMs).1).1
      have hm_sm : ∀ p ∈ m.primeFactors, p ≤ Znat := fun p hp =>
        ((hmem_PZ_iff p (Nat.prime_of_mem_primeFactors hp)).mp ((Finset.mem_filter.mp hmMs).2.2 p hp))
      have hmM : m ∣ M := (smooth_dvd_iff_dvd_smoothPart Znat m n hm_pos.ne' hn_pos.ne' hm_sm).mp hmn
      set Qm := (M / m).primeFactors
      have hfilt : Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m)) =
          Qm.powerset.filter (fun A => A.card ≤ 2 * r) := by
        ext A; simp only [Ds, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hAPZ, hAc⟩, hAdvd⟩
          refine ⟨fun p hpA => ?_, hAc⟩
          have hp_pr : p.Prime := hPZ_pr p (hAPZ hpA)
          have hpZ : p ≤ Znat := (hmem_PZ_iff p hp_pr).mp (hAPZ hpA)
          have hpdvd_nm : p ∣ n / m := (prod_primes_dvd_iff A (fun q hq => hPZ_pr q (hAPZ hq)) (n / m)).mp hAdvd p hpA
          have hnm_eq : n / m = (M / m) * roughPart Znat n := by
            have hmul := smoothPart_mul_roughPart Znat n hn_pos.ne'
            have : m * ((M / m) * roughPart Znat n) = n := by
              rw [← mul_assoc, Nat.mul_div_cancel' hmM]; exact hmul
            exact Nat.eq_div_of_mul_eq_right hm_pos.ne' this |>.symm
          rw [hnm_eq] at hpdvd_nm
          have hpdvd_Mm : p ∣ M / m := by
            rcases hp_pr.dvd_mul.mp hpdvd_nm with h | h
            · exact h
            · exact (roughPart_coprime_prime Znat n p hp_pr hpZ h).elim
          exact Nat.mem_primeFactors.mpr ⟨hp_pr, hpdvd_Mm, (Nat.div_pos (Nat.le_of_dvd hM_pos hmM) hm_pos).ne'⟩
        · rintro ⟨hAQ, hAc⟩
          have hAPZ : A ⊆ PZ := fun p hpA =>
            (hmem_PZ_iff p (Nat.prime_of_mem_primeFactors (hAQ hpA))).mpr
              (smoothPart_primeFactors_le Znat n p (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hmM) hM_pos.ne' (hAQ hpA)))
          refine ⟨⟨hAPZ, hAc⟩, (prod_primes_dvd_iff A (fun q hq => hPZ_pr q (hAPZ hq)) (n / m)).mpr fun p hpA => ?_⟩
          have hpdvd_Mm : p ∣ M / m := Nat.dvd_of_mem_primeFactors (hAQ hpA)
          exact dvd_trans hpdvd_Mm (by
            have hmul := smoothPart_mul_roughPart Znat n hn_pos.ne'
            refine ⟨roughPart Znat n, Nat.eq_div_of_mul_eq_right hm_pos.ne' ?_ |>.symm⟩
            rw [← mul_assoc, Nat.mul_div_cancel' hmM]; exact hmul)
      rw [hfilt]
      have hQm_le : Qm.card ≤ 2 * r :=
        (Finset.card_le_card (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hmM) hM_pos.ne')).trans hωle
      rw [sum_powerset_filter_card_neg_one Qm (2 * r) hQm_le]
      have hiff : Qm = ∅ ↔ m = M := by
        constructor
        · intro hemp
          have h1 : M / m = 1 := by
            have := Nat.primeFactors_eq_empty.mp hemp
            have hpos := Nat.div_pos (Nat.le_of_dvd hM_pos hmM) hm_pos
            omega
          have := Nat.mul_div_cancel' hmM
          rw [h1, mul_one] at this; exact this
        · rintro rfl; simp [Qm, Nat.div_self hM_pos]
      by_cases h1 : Qm = ∅
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h))]
    have hcm : c_main n = S.indicator (fun _ => (1 : ℂ)) n := by
      dsimp [c_main]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have hM_in_Ms : M ∈ Ms.filter (· ∣ n) ↔ M ∈ S_smooth := by
        simp only [Ms, Finset.mem_filter, Finset.mem_Icc]
        have hMdvd : M ∣ n := ⟨roughPart Znat n, (smoothPart_mul_roughPart Znat n hn_pos.ne').symm⟩
        constructor
        · exact fun h => h.1.2.1
        · intro h; exact ⟨⟨⟨hM_pos, hMle⟩, h, hM_sm⟩, hMdvd⟩
      rw [Set.indicator_apply, if_congr (hsmooth_iff n hn) rfl rfl]
      exact if_congr hM_in_Ms rfl rfl
    dsimp [c_err]; rw [hcm, sub_self]
  have hc_err_norm : ∀ n ∈ I, ‖c_err n‖ ≤
      2 * ((smoothPart Znat n).divisors.card : ℝ) * (2 : ℝ) ^ (smoothPart Znat n).primeFactors.card := by
    intro n hn
    set M := smoothPart Znat n
    have hn_pos : 0 < n := by
      have : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
      exact_mod_cast (show (0 : ℝ) < n by linarith)
    have hM_pos : 0 < M := smoothPart_pos Znat n
    have hcm_le : ‖c_main n‖ ≤ (M.divisors.card : ℝ) * (2 : ℝ) ^ M.primeFactors.card := by
      dsimp [c_main]
      calc ‖∑ m ∈ Ms.filter (· ∣ n), ∑ A ∈ Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m)), (-1 : ℂ) ^ A.card‖
          ≤ ∑ m ∈ Ms.filter (· ∣ n), ∑ A ∈ Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m)), ‖(-1 : ℂ) ^ A.card‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ = ∑ m ∈ Ms.filter (· ∣ n), ((Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m))).card : ℝ) := by
            simp [norm_pow]
        _ ≤ ∑ _m ∈ Ms.filter (· ∣ n), (2 : ℝ) ^ M.primeFactors.card := by
            refine Finset.sum_le_sum fun m hm => ?_
            have ⟨hmMs, hmn⟩ := Finset.mem_filter.mp hm
            have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmMs).1).1
            have hm_sm : ∀ p ∈ m.primeFactors, p ≤ Znat := fun p hp =>
              (hmem_PZ_iff p (Nat.prime_of_mem_primeFactors hp)).mp ((Finset.mem_filter.mp hmMs).2.2 p hp)
            have hmM : m ∣ M := (smooth_dvd_iff_dvd_smoothPart Znat m n hm_pos.ne' hn_pos.ne' hm_sm).mp hmn
            have hsub : Ds.filter (fun A => (∏ p ∈ A, p) ∣ (n / m)) ⊆ M.primeFactors.powerset := by
              intro A hA
              have ⟨hADs, hAdvd⟩ := Finset.mem_filter.mp hA
              have hAPZ := Finset.mem_powerset.mp (Finset.mem_filter.mp hADs).1
              refine Finset.mem_powerset.mpr fun p hpA => ?_
              have hp_pr := hPZ_pr p (hAPZ hpA)
              have hpZ := (hmem_PZ_iff p hp_pr).mp (hAPZ hpA)
              have hpdvd_n : p ∣ n := dvd_trans
                ((prod_primes_dvd_iff A (fun q hq => hPZ_pr q (hAPZ hq)) (n / m)).mp hAdvd p hpA)
                (Nat.div_dvd_of_dvd hmn)
              exact Nat.mem_primeFactors.mpr ⟨hp_pr, (prime_dvd_smoothPart_iff Znat n p hn_pos.ne' hp_pr).mpr ⟨hpdvd_n, hpZ⟩, hM_pos.ne'⟩
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_powerset _)
        _ = ((Ms.filter (· ∣ n)).card : ℝ) * (2 : ℝ) ^ M.primeFactors.card := by simp
        _ ≤ (M.divisors.card : ℝ) * (2 : ℝ) ^ M.primeFactors.card := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hsub : Ms.filter (· ∣ n) ⊆ M.divisors := fun m hm => by
              have ⟨hmMs, hmn⟩ := Finset.mem_filter.mp hm
              have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmMs).1).1
              have hm_sm : ∀ p ∈ m.primeFactors, p ≤ Znat := fun p hp =>
                (hmem_PZ_iff p (Nat.prime_of_mem_primeFactors hp)).mp ((Finset.mem_filter.mp hmMs).2.2 p hp)
              exact Nat.mem_divisors.mpr ⟨(smooth_dvd_iff_dvd_smoothPart Znat m n hm_pos.ne' hn_pos.ne' hm_sm).mp hmn, hM_pos.ne'⟩
            exact_mod_cast Finset.card_le_card hsub
    have h1_le : (1 : ℝ) ≤ (M.divisors.card : ℝ) * (2 : ℝ) ^ M.primeFactors.card := by
      have hd1 : (1 : ℝ) ≤ M.divisors.card := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hM_pos.ne'⟩
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ M.primeFactors.card := one_le_pow₀ (by norm_num)
      nlinarith
    have htri := norm_sub_le (S.indicator (fun _ => (1 : ℂ)) n) (c_main n)
    have hind : ‖S.indicator (fun _ => (1 : ℂ)) n‖ ≤ 1 := by
      by_cases h : n ∈ S <;> simp [h]
    dsimp [c_err]; linarith
  -- Part A: Err integral bound via MVT + Rankin
  have hErr_int : ∫ t in U, ‖Err t‖ ^ 2 ≤ 4000 * (T / X + 1) / u := by
    have hcont_E : Continuous (fun t : ℝ => ‖Err t‖ ^ 2) :=
      (dirpoly_cont I c_err fun n hn => by
        have : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (show (0 : ℝ) < n by linarith)).norm.pow 2
    have hsub_T : U ⊆ Set.Ioc (-T) T := Set.inter_subset_left.trans (Set.Ioc_subset_Ioc hnegT_le le_rfl)
    have h1 : ∫ t in U, ‖Err t‖ ^ 2 ≤ ∫ t in (-T)..T, ‖Err t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set hcont_E.integrableOn_Ioc (ae_of_all _ fun _ => sq_nonneg _) (LE.le.eventuallyLE hsub_T)
    have hmvt := mvt_dirpoly_general X (2 * X) T (by linarith [Real.add_one_le_exp (10 ^ 60 : ℝ)]) (by linarith) hT0 c_err
    -- Group n ∈ I by M = smoothPart Znat n
    set Nmax : ℕ := ⌊2 * X⌋₊
    set SmoothAll : Finset ℕ := (Finset.Icc 1 Nmax).filter (fun M => ∀ p ∈ M.primeFactors, p ∈ PZ)
    set Bad1 : Finset ℕ := SmoothAll.filter (fun M => ⌊M₀⌋₊ < M)
    set Bad2 : Finset ℕ := SmoothAll.filter (fun M => M ≤ ⌊M₀⌋₊ ∧ 2 * r < M.primeFactors.card)
    have hsum_err : ∑ n ∈ I, ‖c_err n‖ ^ 2 / (n : ℝ) ^ 2 ≤
        (12 / X) * (∑ M ∈ Bad1, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) +
                    ∑ M ∈ Bad2, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)) := by
      have hmaps : ∀ n ∈ I, smoothPart Znat n ∈ SmoothAll := fun n hn => by
        have hn1 : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
        have hn2 : n ≤ Nmax := (Finset.mem_Icc.mp hn).2
        have hn0 : n ≠ 0 := by exact_mod_cast (show (0 : ℝ) < n by linarith).ne'
        have hMdvd : smoothPart Znat n ∣ n := ⟨roughPart Znat n, (smoothPart_mul_roughPart Znat n hn0).symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨smoothPart_pos Znat n,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hMdvd).trans hn2⟩,
          fun p hp => (hmem_PZ_iff p (Nat.prime_of_mem_primeFactors hp)).mpr (smoothPart_primeFactors_le Znat n p hp)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ M ∈ SmoothAll,
          ∑ n ∈ I.filter (fun n => smoothPart Znat n = M), ‖c_err n‖ ^ 2 / (n : ℝ) ^ 2 ≤
            if M ∈ Bad1 ∪ Bad2 then (12 / X) * ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)) else 0 := by
        intro M hM
        have hM_pos : 0 < M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
        have hM_le2X : (M : ℝ) ≤ 2 * X := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).2).trans (Nat.floor_le (by linarith))
        split_ifs with hbad
        · calc ∑ n ∈ I.filter (fun n => smoothPart Znat n = M), ‖c_err n‖ ^ 2 / (n : ℝ) ^ 2
              ≤ ∑ _n ∈ I.filter (fun n => smoothPart Znat n = M),
                  (4 * (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card) / X ^ 2 := by
                refine Finset.sum_le_sum fun n hn => ?_
                have ⟨hnI, hnM⟩ := Finset.mem_filter.mp hn
                have hnX : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).1)
                have hc := hc_err_norm n hnI; rw [hnM] at hc
                have hcsq : ‖c_err n‖ ^ 2 ≤ 4 * (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card := by
                  have := pow_le_pow_left₀ (norm_nonneg _) hc 2
                  rw [mul_pow, mul_pow, ← pow_mul, mul_comm M.primeFactors.card 2, pow_mul] at this
                  norm_num at this; exact this
                exact div_le_div₀ (by positivity) hcsq (by positivity) (by nlinarith)
            _ = ((I.filter (fun n => smoothPart Znat n = M)).card : ℝ) *
                  ((4 * (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card) / X ^ 2) := by simp
            _ ≤ (3 * X / (M : ℝ)) * ((4 * (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card) / X ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hinj : (I.filter (fun n => smoothPart Znat n = M)).card ≤
                    (Finset.Icc 1 ⌊2 * X / (M : ℝ)⌋₊).card := by
                  refine Finset.card_le_card_of_injOn (fun n => n / M) (fun n hn => ?_) (fun n₁ h₁ n₂ h₂ heq => ?_)
                  · have ⟨hnI, hnM⟩ := Finset.mem_filter.mp hn
                    have hn1 : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).1)
                    have hn2 : (n : ℝ) ≤ 2 * X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hnI).2).trans (Nat.floor_le (by linarith))
                    have hn0 : n ≠ 0 := by exact_mod_cast (show (0 : ℝ) < n by linarith).ne'
                    have hMdvd : M ∣ n := ⟨roughPart Znat n, by rw [← hnM]; exact (smoothPart_mul_roughPart Znat n hn0).symm⟩
                    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hMdvd) hM_pos,
                      Nat.le_floor (by
                        have : ((n / M : ℕ) : ℝ) * (M : ℝ) = (n : ℝ) := by exact_mod_cast Nat.div_mul_cancel hMdvd
                        exact (le_div_iff₀ (by exact_mod_cast hM_pos)).mpr (by linarith))⟩
                  · have ⟨hn1I, hn1M⟩ := Finset.mem_filter.mp h₁
                    have ⟨hn2I, hn2M⟩ := Finset.mem_filter.mp h₂
                    have h10 : n₁ ≠ 0 := by
                      have : X ≤ (n₁ : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn1I).1)
                      exact_mod_cast (show (0 : ℝ) < n₁ by linarith).ne'
                    have h20 : n₂ ≠ 0 := by
                      have : X ≤ (n₂ : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn2I).1)
                      exact_mod_cast (show (0 : ℝ) < n₂ by linarith).ne'
                    have hd1 : M ∣ n₁ := ⟨roughPart Znat n₁, by rw [← hn1M]; exact (smoothPart_mul_roughPart Znat n₁ h10).symm⟩
                    have hd2 : M ∣ n₂ := ⟨roughPart Znat n₂, by rw [← hn2M]; exact (smoothPart_mul_roughPart Znat n₂ h20).symm⟩
                    dsimp only at heq; rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
                have hc : ((I.filter (fun n => smoothPart Znat n = M)).card : ℝ) ≤ 2 * X / (M : ℝ) := by
                  have h1 : (I.filter (fun n => smoothPart Znat n = M)).card ≤ ⌊2 * X / (M : ℝ)⌋₊ :=
                    hinj.trans (by rw [Nat.card_Icc]; omega)
                  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
                have hXM : 0 < X / (M : ℝ) := div_pos hXpos (by exact_mod_cast hM_pos); linarith [hc, hXM, show 3 * X / (M : ℝ) = 2 * X / (M : ℝ) + X / (M : ℝ) by ring]
            _ = (12 / X) * ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)) := by field_simp; ring
        · refine le_of_eq (Finset.sum_eq_zero fun n hn => ?_)
          have ⟨hnI, hnM⟩ := Finset.mem_filter.mp hn
          have hgood : M ≤ ⌊M₀⌋₊ ∧ M.primeFactors.card ≤ 2 * r := by
            simp only [Bad1, Bad2, Finset.mem_union, Finset.mem_filter, hM, true_and] at hbad
            push Not at hbad; exact ⟨hbad.1, hbad.2 hbad.1⟩
          rw [← hnM] at hgood
          simp [hc_err_zero n hnI hgood.1 hgood.2]
      calc ∑ M ∈ SmoothAll, ∑ n ∈ I.filter (fun n => smoothPart Znat n = M), ‖c_err n‖ ^ 2 / (n : ℝ) ^ 2
          ≤ ∑ M ∈ SmoothAll, if M ∈ Bad1 ∪ Bad2
              then (12 / X) * ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)) else 0 :=
            Finset.sum_le_sum hfib
        _ = (12 / X) * ∑ M ∈ Bad1 ∪ Bad2, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have : SmoothAll.filter (· ∈ Bad1 ∪ Bad2) = Bad1 ∪ Bad2 := by
              ext M; simp only [Finset.mem_filter, and_iff_right_iff_imp]
              intro hM; rcases Finset.mem_union.mp hM with h | h <;> exact (Finset.mem_filter.mp h).1
            rw [this]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := Finset.sum_union_inter (s₁ := Bad1) (s₂ := Bad2)
              (f := fun M => (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ))
            have hnn : 0 ≤ ∑ M ∈ Bad1 ∩ Bad2, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) :=
              Finset.sum_nonneg fun _ _ => by positivity
            linarith
    have hBad1_bd : ∑ M ∈ Bad1, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ≤ 1 / u := by
      set σ : ℝ := 1 / (8 * Real.log Z)
      have hM0_pow : M₀ ^ (-σ) = Real.exp (-Real.sqrt u / 320) := by
        dsimp [M₀, σ]; rw [hlogZ_eq, ← Real.rpow_mul hXpos.le, Real.rpow_def_of_pos hXpos]
        congr 1
        have hsq : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
        have heq : u * (1 / 40 * -(1 / (8 * Real.sqrt u))) = -(u / (320 * Real.sqrt u)) := by field_simp; ring
        rw [heq]; field_simp; nlinarith [Real.sq_sqrt hu0.le]
      have hstep : ∑ M ∈ Bad1, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ≤
          M₀ ^ (-σ) * ∑ M ∈ SmoothAll,
            (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ^ (1 - σ) := by
        rw [Finset.mul_sum]
        calc ∑ M ∈ Bad1, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)
            ≤ ∑ M ∈ Bad1, M₀ ^ (-σ) *
                ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ^ (1 - σ)) := by
              refine Finset.sum_le_sum fun M hM => ?_
              have hM0_pos : 0 < M₀ := Real.rpow_pos_of_pos hXpos _
              have hσ_pos : 0 < σ := by dsimp [σ]; rw [hlogZ_eq]; positivity
              have hM_gt : M₀ < (M : ℝ) := by
                have hgt : ⌊M₀⌋₊ + 1 ≤ M := (Finset.mem_filter.mp hM).2
                have h1 : M₀ < (⌊M₀⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one M₀
                have h2 : (⌊M₀⌋₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hgt
                linarith
              have hM_pos : (0 : ℝ) < M := lt_trans hM0_pos hM_gt
              have hwt : 1 ≤ M₀ ^ (-σ) * (M : ℝ) ^ σ := by
                have : M₀ ^ σ ≤ (M : ℝ) ^ σ := Real.rpow_le_rpow hM0_pos.le hM_gt.le hσ_pos.le
                calc (1 : ℝ) = M₀ ^ (-σ) * M₀ ^ σ := by rw [← Real.rpow_add hM0_pos, neg_add_cancel, Real.rpow_zero]
                  _ ≤ M₀ ^ (-σ) * (M : ℝ) ^ σ := mul_le_mul_of_nonneg_left this (Real.rpow_pos_of_pos hM0_pos _).le
              have hpow : (M : ℝ) ^ σ / (M : ℝ) = 1 / (M : ℝ) ^ (1 - σ) := by
                rw [Real.rpow_sub hM_pos, Real.rpow_one, one_div_div]
              calc (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)
                  ≤ (M₀ ^ (-σ) * (M : ℝ) ^ σ) *
                      ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)) :=
                    le_mul_of_one_le_left (by positivity) hwt
                _ = M₀ ^ (-σ) * ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card * ((M : ℝ) ^ σ / (M : ℝ))) := by ring
                _ = _ := by rw [hpow]; ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have heul := euler_prod_smooth_bound Z hZ_e100 4 1 (by norm_num) le_rfl
        (fun p hp2 hpZ => by
          have : p ^ (1 / (8 * Real.log Z)) ≤ Z ^ (1 / (8 * Real.log Z)) :=
            Real.rpow_le_rpow (by linarith) hpZ (by rw [hlogZ_eq]; positivity)
          rw [hlogZ_eq] at this ⊢; exact this.trans hZσ)
        Nmax true
      simp only [if_true] at heul
      rw [hM0_pow] at hstep
      exact hstep.trans (by
        have heul' : ∑ M ∈ SmoothAll,
            (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ^ (1 - σ) ≤
            (1 + 320 * 4 * 1 : ℝ) ^ 16 * Real.exp (20 * 4 * 1 * (Real.log (Real.sqrt u) + 400)) := by
          simpa [SmoothAll, PZ, σ, hlogZ_eq] using heul
        calc Real.exp (-Real.sqrt u / 320) *
              ∑ M ∈ SmoothAll, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ^ (1 - σ)
            ≤ Real.exp (-Real.sqrt u / 320) *
                ((1 + 320 * 4 * 1 : ℝ) ^ 16 * Real.exp (20 * 4 * 1 * (Real.log (Real.sqrt u) + 400))) :=
              mul_le_mul_of_nonneg_left heul' (Real.exp_pos _).le
          _ = (1 + 320 * 4 * 1 : ℝ) ^ 16 * Real.exp (20 * 4 * 1 * (Real.log (Real.sqrt u) + 400)) *
                Real.exp (-Real.sqrt u / 320) := by ring
          _ ≤ 1 / u := hrank1)
    have hBad2_bd : ∑ M ∈ Bad2, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ≤ 1 / u := by
      have hstep : ∑ M ∈ Bad2, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ) ≤
          Real.exp (-u ^ (1 / 8 : ℝ)) * ∑ M ∈ SmoothAll,
            (M.divisors.card : ℝ) ^ 2 * (40 : ℝ) ^ M.primeFactors.card / (M : ℝ) ^ (1 - (0 : ℝ)) := by
        rw [Finset.mul_sum]
        calc ∑ M ∈ Bad2, (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)
            ≤ ∑ M ∈ Bad2, Real.exp (-u ^ (1 / 8 : ℝ)) *
                ((M.divisors.card : ℝ) ^ 2 * (40 : ℝ) ^ M.primeFactors.card / (M : ℝ) ^ (1 - (0 : ℝ))) := by
              refine Finset.sum_le_sum fun M hM => ?_
              have hω : 2 * r < M.primeFactors.card := (Finset.mem_filter.mp hM).2.2
              have h10 : Real.exp (u ^ (1 / 8 : ℝ)) ≤ (10 : ℝ) ^ M.primeFactors.card := by
                have h2r : u ^ (1 / 8 : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) := by
                  have : u ^ (1 / 8 : ℝ) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
                  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; push_cast; linarith
                have h1 : Real.exp (u ^ (1 / 8 : ℝ)) ≤ Real.exp ((M.primeFactors.card : ℝ) * Real.log 10) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hlog10 : (1 : ℝ) ≤ Real.log 10 := by
                    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
                  have hcr : ((2 * r + 1 : ℕ) : ℝ) ≤ M.primeFactors.card := by exact_mod_cast (show 2 * r + 1 ≤ M.primeFactors.card by omega)
                  nlinarith
                rwa [Real.exp_nat_mul, Real.exp_log (by norm_num)] at h1
              have hwt : 1 ≤ Real.exp (-u ^ (1 / 8 : ℝ)) * (10 : ℝ) ^ M.primeFactors.card := by
                calc (1 : ℝ) = Real.exp (-u ^ (1 / 8 : ℝ)) * Real.exp (u ^ (1 / 8 : ℝ)) := by
                      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
                  _ ≤ _ := mul_le_mul_of_nonneg_left h10 (Real.exp_pos _).le
              rw [sub_zero, Real.rpow_one]
              calc (M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)
                  ≤ (Real.exp (-u ^ (1 / 8 : ℝ)) * (10 : ℝ) ^ M.primeFactors.card) *
                      ((M.divisors.card : ℝ) ^ 2 * (4 : ℝ) ^ M.primeFactors.card / (M : ℝ)) :=
                    le_mul_of_one_le_left (by positivity) hwt
                _ = Real.exp (-u ^ (1 / 8 : ℝ)) *
                      ((M.divisors.card : ℝ) ^ 2 * (40 : ℝ) ^ M.primeFactors.card / (M : ℝ)) := by
                    rw [show (40 : ℝ) ^ M.primeFactors.card = (10 : ℝ) ^ M.primeFactors.card * (4 : ℝ) ^ M.primeFactors.card by rw [← mul_pow]; norm_num]
                    ring
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have heul := euler_prod_smooth_bound Z hZ_e100 40 1 (by norm_num) le_rfl
        (fun p hp2 hpZ => by
          have : p ^ (1 / (8 * Real.log Z)) ≤ Z ^ (1 / (8 * Real.log Z)) :=
            Real.rpow_le_rpow (by linarith) hpZ (by rw [hlogZ_eq]; positivity)
          rw [hlogZ_eq] at this ⊢; exact this.trans hZσ)
        Nmax false
      simp only [Bool.false_eq_true, if_false] at heul
      exact hstep.trans (by
        rw [hlogZ_eq] at heul
        calc Real.exp (-u ^ (1 / 8 : ℝ)) * _
            ≤ Real.exp (-u ^ (1 / 8 : ℝ)) *
                ((1 + 320 * 40 * 1 : ℝ) ^ 16 * Real.exp (20 * 40 * 1 * (Real.log (Real.sqrt u) + 400))) :=
              mul_le_mul_of_nonneg_left heul (Real.exp_pos _).le
          _ = (1 + 320 * 40 * 1 : ℝ) ^ 16 * Real.exp (20 * 40 * 1 * (Real.log (Real.sqrt u) + 400)) *
                Real.exp (-u ^ (1 / 8 : ℝ)) := by ring
          _ ≤ 1 / u := hrank2)
    have hcoeff : 80 * (T + 2 * X) * (12 / X) * (2 / u) ≤ 4000 * (T / X + 1) / u := by
      have heq : 80 * (T + 2 * X) * (12 / X) * (2 / u) = 1920 * (T / X + 2) / u := by field_simp; ring
      rw [heq]; refine div_le_div_of_nonneg_right ?_ hu0.le
      nlinarith [div_nonneg hT0.le hXpos.le]
    calc ∫ t in U, ‖Err t‖ ^ 2
        ≤ 80 * (T + 2 * X) * ∑ n ∈ I, ‖c_err n‖ ^ 2 / (n : ℝ) ^ 2 := h1.trans hmvt
      _ ≤ 80 * (T + 2 * X) * ((12 / X) * (2 / u)) :=
          mul_le_mul_of_nonneg_left (hsum_err.trans (mul_le_mul_of_nonneg_left (by linarith [hBad1_bd, hBad2_bd, show (1 : ℝ) / u + 1 / u = 2 / u by ring]) (by positivity))) (by positivity)
      _ ≤ 4000 * (T / X + 1) / u := by linarith
  -- Common bounds on Ms and Ds
  have hPZ_sum_inv : ∑ p ∈ PZ, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.sqrt u) + 400 := by
    have hflZ3 : 3 ≤ Znat := Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (100 : ℝ)])
    have hs := SieveHelpers.sum_inv_primes_le Znat hflZ3
    have hll : Real.log (Real.log (Znat : ℝ)) ≤ Real.log (Real.sqrt u) := by
      rw [← hlogZ_eq]
      exact Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < Znat)))
        (Real.log_le_log (by exact_mod_cast (by omega : 0 < Znat)) (Nat.floor_le hZ0.le))
    exact hs.trans (by linarith)
  have hMs_inv_le_prod : ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) ≤ ∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    have hsub : Ms ⊆ (Finset.Icc 1 ⌊M₀⌋₊).filter (fun m => ∀ p ∈ m.primeFactors, p ∈ PZ) :=
      fun m hm => by have := Finset.mem_filter.mp hm; exact Finset.mem_filter.mpr ⟨this.1, this.2.2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    have h := smooth_mul_sum_le PZ hPZ_pr ⌊M₀⌋₊ (fun m => (1 : ℝ) / (m : ℝ))
      (fun _ => by positivity) (by simp)
      (fun a b _ => by rw [Nat.cast_mul]; ring)
      (fun p => (1 : ℝ) / ((p : ℝ) - 1))
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
        have h1 : ∑ k ∈ Finset.Icc 1 ⌊M₀⌋₊, (1 : ℝ) / ((p : ℝ) ^ k) =
            (1 / (p : ℝ)) * ∑ i ∈ Finset.range ⌊M₀⌋₊, (1 / (p : ℝ)) ^ i := by
          have hI : Finset.Icc 1 ⌊M₀⌋₊ = Finset.Ico 1 (⌊M₀⌋₊ + 1) := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hI, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [add_comm, pow_succ', one_div_pow]; ring
        have h2 : ∑ i ∈ Finset.range ⌊M₀⌋₊, (1 / (p : ℝ)) ^ i ≤ (1 - 1 / (p : ℝ))⁻¹ := by
          have hp_lt : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
          rw [geom_sum_eq (by linarith), inv_eq_one_div,
              show ((1 / (p : ℝ)) ^ ⌊M₀⌋₊ - 1) / (1 / (p : ℝ) - 1) =
                (1 - (1 / (p : ℝ)) ^ ⌊M₀⌋₊) / (1 - 1 / (p : ℝ)) by rw [← neg_div_neg_eq]; ring_nf]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) ⌊M₀⌋₊]) (by linarith)
        calc ∑ k ∈ Finset.Icc 1 ⌊M₀⌋₊, (1 : ℝ) / ((p ^ k : ℕ) : ℝ)
            = ∑ k ∈ Finset.Icc 1 ⌊M₀⌋₊, (1 : ℝ) / (p : ℝ) ^ k := by simp [Nat.cast_pow]
          _ ≤ (1 / (p : ℝ)) * (1 - 1 / (p : ℝ))⁻¹ := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 1 / ((p : ℝ) - 1) := by field_simp)
    refine h.trans (le_of_eq (Finset.prod_congr rfl fun p hp => ?_))
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
    have hp_ne : (p : ℝ) ≠ 0 := by linarith
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [show 1 - (1 : ℝ) / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) by field_simp [hp_ne], inv_div]
    field_simp [hp1_ne]
    ring
  have hprod_inv_le_exp : ∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
      Real.exp (2 * (Real.log (Real.sqrt u) + 400)) := by
    calc ∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹
        ≤ ∏ p ∈ PZ, Real.exp (2 / (p : ℝ)) := by
          refine Finset.prod_le_prod (fun p hp => by
            have : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
            have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
            positivity) fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
          have h1 : 1 - 1 / (p : ℝ) ≥ Real.exp (-(2 / (p : ℝ))) := by
            have hinv : Real.exp (2 / (p : ℝ)) ≥ 1 + 2 / (p : ℝ) := by linarith [Real.add_one_le_exp (2 / (p : ℝ))]
            have hmul : (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ≥ 1 := by
              have : (1 + 2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) - 1 = (p - 2) / (p : ℝ) ^ 2 := by field_simp; ring
              rw [ge_iff_le, ← sub_nonneg, this]; positivity
            have : Real.exp (2 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ≥ 1 := by
              have hpos : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
              nlinarith
            rw [ge_iff_le, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
          rw [inv_le_iff_one_le_mul₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith)]
          rw [ge_iff_le, Real.exp_neg] at h1
          have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 / (p : ℝ))).le
          rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
      _ = Real.exp (2 * ∑ p ∈ PZ, (1 : ℝ) / (p : ℝ)) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ Real.exp (2 * (Real.log (Real.sqrt u) + 400)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPZ_sum_inv (by norm_num))
  have hbrun_prod : (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) *
      |∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)| ≤ 2 := by
    set Lsum : ℝ := ∑ p ∈ PZ, (1 : ℝ) / (p : ℝ)
    have hLsum_nn : 0 ≤ Lsum := Finset.sum_nonneg fun _ _ => by positivity
    have hsplit : ∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ)) =
        (∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)) +
        ∑ k ∈ Finset.Icc (2 * r + 1) PZ.card, (-1 : ℝ) ^ k * ∑ A ∈ PZ.powersetCard k, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
      rw [SieveHelpers.prod_one_sub_eq_sum_powersetCard PZ (fun p => (1 : ℝ) / (p : ℝ))]
      have hds_eq : ∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) =
          ∑ k ∈ Finset.range (min (2 * r + 1) (PZ.card + 1)),
            (-1 : ℝ) ^ k * ∑ A ∈ PZ.powersetCard k, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
        have hbi : Ds = (Finset.range (min (2 * r + 1) (PZ.card + 1))).biUnion (fun k => PZ.powersetCard k) := by
          ext A; simp only [Ds, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hA, hc⟩; exact ⟨A.card, lt_min (by omega) (Nat.lt_succ_of_le (Finset.card_le_card hA)), hA, rfl⟩
          · rintro ⟨k, hk, hA, hc⟩; rw [lt_min_iff] at hk; exact ⟨hA, by omega⟩
        have hdisj : Set.PairwiseDisjoint (Finset.range (min (2 * r + 1) (PZ.card + 1)) : Set ℕ) (fun k => PZ.powersetCard k) := by
          intro a _ b _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
          intro A ha hb; exact hne ((Finset.mem_powersetCard.mp ha).2.symm.trans (Finset.mem_powersetCard.mp hb).2)
        rw [hbi, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [(Finset.mem_powersetCard.mp hA).2, Finset.prod_div_distrib, Finset.prod_const_one, div_eq_mul_one_div]
      rw [hds_eq]
      by_cases hle : 2 * r + 1 ≤ PZ.card + 1
      · rw [min_eq_left hle]
        have hpart : Finset.range (PZ.card + 1) = Finset.range (2 * r + 1) ∪ Finset.Icc (2 * r + 1) PZ.card := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj : Disjoint (Finset.range (2 * r + 1)) (Finset.Icc (2 * r + 1) PZ.card) := by
          rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj]
      · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
    have htail_le : |∑ k ∈ Finset.Icc (2 * r + 1) PZ.card, (-1 : ℝ) ^ k * ∑ A ∈ PZ.powersetCard k, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)| ≤
        2 * ((1 : ℝ) / 2) ^ (r * 2 + 1) := by
      have hcond : 2 * Real.exp 1 * Lsum ≤ ((2 * r + 1 : ℕ) : ℝ) := by
        have hfl : u ^ (1 / 8 : ℝ) - 1 < (r : ℝ) := by linarith [Nat.lt_floor_add_one (u ^ (1 / 8 : ℝ))]
        have h1 : Real.log (Real.sqrt u) ≤ u ^ (1 / 8 : ℝ) / 100 := by
          have h16 := log_le_rpow_div u (1 / 16 : ℝ) hu0 (by norm_num)
          have h16_ge : (5000 : ℝ) ≤ u ^ (1 / 16 : ℝ) := by
            have hval : (5000 : ℝ) ^ (16 : ℕ) ≤ (10 ^ 60 : ℝ) := by norm_num
            calc (5000 : ℝ) = ((5000 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ u ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) (hval.trans hu60) (by norm_num)
          have hlsq : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu0.le
          have hprod16 : u ^ (1 / 16 : ℝ) * u ^ (1 / 16 : ℝ) = u ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_add hu0]; norm_num
          nlinarith
        have hu18 : (10 ^ 7 : ℝ) ≤ u ^ (1 / 8 : ℝ) := by
          calc (10 ^ 7 : ℝ) = ((10 ^ 7 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
                rw [← Real.rpow_natCast (10 ^ 7 : ℝ) 8, ← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ u ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
        have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        push_cast; nlinarith [hPZ_sum_inv, hLsum_nn]
      calc _ ≤ ∑ k ∈ Finset.Icc (2 * r + 1) PZ.card, |(-1 : ℝ) ^ k * ∑ A ∈ PZ.powersetCard k, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc (2 * r + 1) PZ.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)]
            exact SieveHelpers.sum_powersetCard_prod_le PZ _ (fun _ _ => by positivity) k
        _ ≤ 2 * ((1 : ℝ) / 2) ^ (r * 2 + 1) := by
            simpa [mul_comm 2 r] using SieveHelpers.tail_bound Lsum hLsum_nn (2 * r + 1) PZ.card hcond (by omega)
    have hprod_nn : 0 ≤ ∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
        have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
    have habs_ds : |∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)| ≤
        (∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))) + 2 * ((1 : ℝ) / 2) ^ (r * 2 + 1) := by
      have : ∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ) =
          (∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))) -
          ∑ k ∈ Finset.Icc (2 * r + 1) PZ.card, (-1 : ℝ) ^ k * ∑ A ∈ PZ.powersetCard k, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) := by
        linarith
      rw [this]
      calc _ ≤ |∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))| +
              |∑ k ∈ Finset.Icc (2 * r + 1) PZ.card, (-1 : ℝ) ^ k * ∑ A ∈ PZ.powersetCard k, ∏ p ∈ A, (1 : ℝ) / (p : ℝ)| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg hprod_nn]; linarith
    have hcancel : (∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => inv_mul_cancel₀ ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
      rw [sub_ne_zero]; exact ne_of_gt (by rw [div_lt_one (by linarith)]; linarith)
    calc (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) * |∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)|
        ≤ (∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
            ((∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))) + 2 * ((1 : ℝ) / 2) ^ (r * 2 + 1)) :=
          mul_le_mul hMs_inv_le_prod habs_ds (abs_nonneg _)
            (Finset.prod_nonneg fun p hp => by
              have : (2 : ℝ) ≤ p := by exact_mod_cast (hPZ_pr p hp).two_le
              have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
              positivity)
      _ = 1 + (∏ p ∈ PZ, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * 2 * ((1 : ℝ) / 2) ^ (r * 2 + 1) := by
          rw [mul_add, hcancel]; ring
      _ ≤ 1 + Real.exp (2 * (Real.log (Real.sqrt u) + 400)) * 2 * ((1 : ℝ) / 2) ^ (r * 2 + 1) := by
          gcongr
      _ ≤ 2 := by linarith [hbrun_tail]
  -- Bounds on prod A ≤ X^(1/40) and Ds.card ≤ X^(1/40)
  have hDs_prod : ∀ A ∈ Ds, ((∏ p ∈ A, p : ℕ) : ℝ) ≤ M₀ := by
    intro A hA
    have ⟨hAPZ, hAc⟩ := Finset.mem_filter.mp hA
    calc ((∏ p ∈ A, p : ℕ) : ℝ) = ∏ p ∈ A, (p : ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _p ∈ A, Z := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun p hp =>
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hAPZ hp)).1).2).trans
            (Nat.floor_le hZ0.le)
      _ = Z ^ A.card := by simp
      _ ≤ Z ^ (2 * r) := pow_le_pow_right₀ (by linarith [Real.add_one_le_exp (100 : ℝ)]) hAc
      _ = Real.exp ((2 * r : ℕ) * Real.sqrt u) := by dsimp [Z]; rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (u / 40) := Real.exp_le_exp.mpr (by
          have hr_le : (r : ℝ) ≤ u ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
          push_cast; nlinarith [Real.sqrt_nonneg u])
      _ = M₀ := by dsimp [M₀]; rw [Real.rpow_def_of_pos hXpos]; congr 1; ring
  have hDs_card : (Ds.card : ℝ) ≤ M₀ := by
    have hinj := (prod_primes_injOn PZ hPZ_pr).mono (show (Ds : Set (Finset ℕ)) ⊆ (PZ.powerset : Set (Finset ℕ)) from
      fun A hA => (Finset.mem_filter.mp hA).1)
    have hsub : Ds.image (fun A => ∏ p ∈ A, p) ⊆ Finset.Icc 1 ⌊M₀⌋₊ := by
      intro d hd; obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun p hp => (hPZ_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp)).pos,
        Nat.le_floor (hDs_prod A hA)⟩
    have hc : Ds.card ≤ ⌊M₀⌋₊ := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  have hMs_card : (Ms.card : ℝ) ≤ M₀ := by
    have hc : Ms.card ≤ ⌊M₀⌋₊ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))
  -- Split U into U₁ (t ≤ X^{3/4}) and U₂ (t > X^{3/4})
  set U₁ : Set ℝ := U ∩ Set.Iic (X ^ (3 / 4 : ℝ))
  set U₂ : Set ℝ := U ∩ Set.Ioi (X ^ (3 / 4 : ℝ))
  have hU_eq : U = U₁ ∪ U₂ := by
    ext t; simp only [U₁, U₂, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    constructor
    · intro h; rcases le_or_gt t (X ^ (3 / 4 : ℝ)) with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hMain_cont : Continuous (fun t : ℝ => ‖Main t‖ ^ 2) := by
    have hcont : Continuous Main := by
      have : Main = fun t : ℝ => ∑ n ∈ I, c_main n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) := funext hMain_eq
      rw [this]; exact dirpoly_cont I c_main fun n hn => by
        have : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (show (0 : ℝ) < n by linarith)
    exact hcont.norm.pow 2
  have hU_int_Main : IntegrableOn (fun t : ℝ => ‖Main t‖ ^ 2) U :=
    hMain_cont.integrableOn_Ioc.mono_set (Set.inter_subset_left.trans (Set.Ioc_subset_Ioc hnegT_le le_rfl))
  -- Part B: Range 1 (Euler–Maclaurin + Brun cancellation)
  have hRange1 : ∫ t in U₁, ‖Main t‖ ^ 2 ≤ 32 / u ^ (1 / 15 : ℝ) + 128 / u ^ (1 / 50 : ℝ) := by
    have hpt1 : ∀ t ∈ U₁, ‖Main t‖ ^ 2 ≤ 32 / t ^ 2 + 128 * X ^ (-(2 / 5 : ℝ)) := by
      intro t ⟨⟨htI, _⟩, ht_hi⟩
      have ht0 : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) htI.1.le
      set lead : ℂ := ((∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) * (∑ A ∈ Ds, (-1 : ℝ) ^ A.card / ∏ p ∈ A, (p : ℝ)) : ℝ) *
        (((2 * X : ℂ) ^ (-(Complex.I * (t : ℂ))) - (X : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (-(Complex.I * (t : ℂ))))
      have hdiff : ‖Main t - lead‖ ≤ 8 * X ^ (-(1 / 5 : ℝ)) := by
        have hlead_eq : lead = ∑ m ∈ Ms, ∑ A ∈ Ds,
            ((-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) *
              (((2 * (X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) : ℂ) ^ (-(Complex.I * (t : ℂ))) -
                ((X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (-(Complex.I * (t : ℂ)))) := by
          dsimp [lead]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun A hA => ?_
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hd_pos : (0 : ℝ) < ∏ p ∈ A, (p : ℝ) := Finset.prod_pos fun p hp => by
            exact_mod_cast (hPZ_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp)).pos
          set D : ℝ := (m : ℝ) * (∏ p ∈ A, (p : ℝ))
          have hD0 : 0 < D := mul_pos hm_pos hd_pos
          have hD_cast : (m : ℂ) * (∏ p ∈ A, (p : ℂ)) = (D : ℂ) := by dsimp [D]; push_cast; rfl
          have hD_ne : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
          have hfac : (D : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) = (D : ℂ)⁻¹ * (D : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
            rw [show -(1 + Complex.I * (t : ℂ)) = (-1 : ℂ) + -(Complex.I * (t : ℂ)) by ring,
                Complex.cpow_add _ _ hD_ne, Complex.cpow_neg_one]
          have hmul1 : (D : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((2 * (X / D) : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) =
              (2 * X : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
            rw [← Complex.mul_cpow_ofReal_nonneg hD0.le (by positivity)]
            congr 1; push_cast; field_simp
          have hmul2 : (D : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((X / D : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) =
              (X : ℂ) ^ (-(Complex.I * (t : ℂ))) := by
            rw [← Complex.mul_cpow_ofReal_nonneg hD0.le (by positivity)]
            congr 1; push_cast; field_simp
          rw [hD_cast, hfac]
          have h2X : (2 : ℂ) * ((X / D : ℝ) : ℂ) = ((2 * (X / D) : ℝ) : ℂ) := by push_cast; rfl
          rw [show (2 * (X / D) : ℂ) = (2 : ℂ) * ((X / D : ℝ) : ℂ) by push_cast; rfl, h2X,
              show (X / D : ℂ) = ((X / D : ℝ) : ℂ) by push_cast; rfl]
          calc (1 / (m : ℂ)) * ((-1 : ℂ) ^ A.card / ∏ p ∈ A, (p : ℂ)) *
                  (((2 * X : ℂ) ^ (-(Complex.I * (t : ℂ))) - (X : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (-(Complex.I * (t : ℂ))))
              = ((D : ℂ)⁻¹ * (-1 : ℂ) ^ A.card) *
                  (((D : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((2 * (X / D) : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) -
                    (D : ℂ) ^ (-(Complex.I * (t : ℂ))) * ((X / D : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) /
                    (-(Complex.I * (t : ℂ)))) := by
                  rw [hmul1, hmul2, ← hD_cast]; simp only [one_div, div_eq_mul_inv, mul_inv]; ring
            _ = (-1 : ℂ) ^ A.card * ((D : ℂ)⁻¹ * (D : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
                  ((((2 * (X / D) : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ))) - ((X / D : ℝ) : ℂ) ^ (-(Complex.I * (t : ℂ)))) /
                    (-(Complex.I * (t : ℂ)))) := by ring
        rw [hlead_eq]; dsimp [Main]
        calc ‖(∑ m ∈ Ms, ∑ A ∈ Ds,
                  (-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) *
                    ∑ j ∈ Finset.Icc ⌈X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌉₊ ⌊2 * X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌋₊,
                      (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) -
                (∑ m ∈ Ms, ∑ A ∈ Ds,
                  (-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ))) *
                    (((2 * (X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) : ℂ) ^ (-(Complex.I * (t : ℂ))) -
                      ((X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (-(Complex.I * (t : ℂ)))))‖
            ≤ ∑ m ∈ Ms, ∑ A ∈ Ds,
                ‖(-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ *
                ‖(∑ j ∈ Finset.Icc ⌈X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌉₊ ⌊2 * X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌋₊,
                    (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))) -
                  ((2 * (X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) : ℂ) ^ (-(Complex.I * (t : ℂ))) -
                    ((X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) : ℂ) ^ (-(Complex.I * (t : ℂ)))) / (-(Complex.I * (t : ℂ)))‖ := by
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ => ?_)
              rw [← mul_sub, norm_mul]
          _ ≤ ∑ m ∈ Ms, ∑ A ∈ Ds, (1 / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) *
                (4 * (1 + t) / (X / ((m * ∏ p ∈ A, p : ℕ) : ℝ))) := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun A hA => ?_
              have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              have hd_pos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp =>
                (hPZ_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp)).pos
              set D : ℝ := ((m * ∏ p ∈ A, p : ℕ) : ℝ)
              have hD0 : 0 < D := by dsimp only [D]; exact_mod_cast Nat.mul_pos hm_pos hd_pos
              have hD_le : D ≤ X ^ (1 / 20 : ℝ) := by
                have hm_le : (m : ℝ) ≤ M₀ := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2).trans (Nat.floor_le (by positivity))
                calc D = (m : ℝ) * ((∏ p ∈ A, p : ℕ) : ℝ) := Nat.cast_mul _ _
                  _ ≤ M₀ * M₀ := mul_le_mul hm_le (hDs_prod A hA) (Nat.cast_nonneg _) (by positivity)
                  _ = X ^ (1 / 20 : ℝ) := by dsimp [M₀]; rw [← Real.rpow_add hXpos]; norm_num
              have hY1 : 1 ≤ X / D := by
                rw [le_div_iff₀ hD0, one_mul]
                exact hD_le.trans (calc X ^ (1 / 20 : ℝ) ≤ X ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10 ^ 60 : ℝ)]) (by norm_num)
                  _ = X := Real.rpow_one X)
              have hn1 : ‖(-1 : ℂ) ^ A.card * (D : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ = 1 / D := by
                rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                    Complex.norm_cpow_eq_rpow_re_of_pos hD0]
                have : (-(1 + Complex.I * (t : ℂ))).re = -1 := by simp
                rw [this, Real.rpow_neg_one, one_div]
              have hn1' : ‖(-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ = 1 / D := by
                simpa [D] using hn1
              rw [hn1']
              have hem := euler_maclaurin_dyadic (X / D) t hY1 ht0
              rw [show 2 * (X / D) = 2 * X / D by ring, Complex.ofReal_div X D] at hem
              exact mul_le_mul_of_nonneg_left hem (by positivity)
          _ = (4 * (1 + t) / X) * (Ms.card : ℝ) * (Ds.card : ℝ) := by
              have : ∀ m ∈ Ms, ∀ A ∈ Ds, (1 / ((m * ∏ p ∈ A, p : ℕ) : ℝ)) *
                  (4 * (1 + t) / (X / ((m * ∏ p ∈ A, p : ℕ) : ℝ))) = 4 * (1 + t) / X := by
                intro m hm A hA
                have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                have hd_pos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp =>
                  (hPZ_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp)).pos
                have hD0 : ((m * ∏ p ∈ A, p : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm_pos hd_pos).ne'
                field_simp
              rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun A hA => this m hm A hA]
              simp; ring
          _ ≤ (8 * X ^ (3 / 4 : ℝ) / X) * M₀ * M₀ := by
              have h1t : 1 + t ≤ 2 * X ^ (3 / 4 : ℝ) := by
                have h1 : (1 : ℝ) ≤ X ^ (3 / 4 : ℝ) := Real.one_le_rpow (by linarith [Real.add_one_le_exp (10 ^ 60 : ℝ)]) (by norm_num)
                have htle : t ≤ X ^ (3 / 4 : ℝ) := ht_hi
                linarith
              exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (by linarith) hXpos.le) hMs_card (Nat.cast_nonneg _) (by positivity))
                hDs_card (Nat.cast_nonneg _) (by positivity)
          _ = 8 * X ^ (-(1 / 5 : ℝ)) := by
              dsimp [M₀]; rw [mul_assoc, ← Real.rpow_add hXpos]
              have : 8 * X ^ (3 / 4 : ℝ) / X * X ^ (1 / 40 + 1 / 40 : ℝ) =
                  8 * (X ^ (3 / 4 : ℝ) * X ^ (1 / 20 : ℝ) / X ^ (1 : ℝ)) := by
                rw [Real.rpow_one]; norm_num; ring
              rw [this, ← Real.rpow_add hXpos, ← Real.rpow_sub hXpos]; norm_num
      have hlead_norm : ‖lead‖ ≤ 4 / t := by
        dsimp [lead]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity), norm_div]
        have hnum : ‖(2 * X : ℂ) ^ (-(Complex.I * (t : ℂ))) - (X : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ≤ 2 := by
          have h2X0 : (0 : ℝ) < 2 * X := by linarith
          have hn1 : ‖(2 * X : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
            rw [show (2 * X : ℂ) = ((2 * X : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos h2X0]
            simp
          have hn2 : ‖(X : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ = 1 := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos]; simp
          exact (norm_sub_le _ _).trans (by linarith [hn1, hn2])
        have hden : ‖-(Complex.I * (t : ℂ))‖ = t := by simp [abs_of_pos ht0]
        rw [hden]
        calc _ ≤ 2 * (2 / t) := mul_le_mul hbrun_prod (div_le_div_of_nonneg_right hnum ht0.le) (by positivity) (by norm_num)
          _ = 4 / t := by ring
      have htri : ‖Main t‖ ≤ 4 / t + 8 * X ^ (-(1 / 5 : ℝ)) := by
        have := norm_add_le lead (Main t - lead)
        rw [add_sub_cancel] at this; linarith
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have ham : (4 / t + 8 * X ^ (-(1 / 5 : ℝ))) ^ 2 ≤ 2 * (4 / t) ^ 2 + 2 * (8 * X ^ (-(1 / 5 : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg (4 / t - 8 * X ^ (-(1 / 5 : ℝ)))]
      have heq : 2 * (4 / t) ^ 2 + 2 * (8 * X ^ (-(1 / 5 : ℝ))) ^ 2 = 32 / t ^ 2 + 128 * X ^ (-(2 / 5 : ℝ)) := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (X ^ (-(1 / 5 : ℝ))), ← Real.rpow_mul hXpos.le]; norm_num; ring
      linarith
    have hU1_m : MeasurableSet U₁ := hmeas_U.inter measurableSet_Iic
    have hinv_sq_int : ∫ t in U₁, 32 / t ^ 2 ≤ 32 / u ^ (1 / 15 : ℝ) := by
      set t₀ : ℝ := u ^ (1 / 15 : ℝ)
      have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hu0 _
      have hsub : U₁ ⊆ Set.Ioc t₀ (max T t₀) := fun t ht => ⟨ht.1.1.1, ht.1.1.2.trans (le_max_left _ _)⟩
      have hcont_inv : ContinuousOn (fun t : ℝ => 32 / t ^ 2) (Set.Icc t₀ (max T t₀)) := fun t ht =>
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (lt_of_lt_of_le ht₀_pos ht.1).ne')).continuousWithinAt
      calc ∫ t in U₁, 32 / t ^ 2
          ≤ ∫ t in Set.Ioc t₀ (max T t₀), 32 / t ^ 2 :=
            setIntegral_mono_set (hcont_inv.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (ae_of_all _ fun _ => by positivity) (LE.le.eventuallyLE hsub)
        _ = ∫ t in t₀..(max T t₀), 32 / t ^ 2 := (intervalIntegral.integral_of_le (le_max_right _ _)).symm
        _ = (-32 / max T t₀) - (-32 / t₀) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -32 / t) (f' := fun t => 32 / t ^ 2)
              (fun t ht => by
                rw [Set.uIcc_of_le (le_max_right _ _)] at ht
                have htp : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
                have hfun : (fun x : ℝ => (-32 : ℝ) / x) = fun x => (-32 : ℝ) * x⁻¹ := by ext x; ring
                rw [hfun]
                exact ((hasDerivAt_inv htp.ne').const_mul (-32 : ℝ)).congr_deriv (by rw [mul_neg, neg_mul, neg_neg, div_eq_mul_inv]))
              (hcont_inv.intervalIntegrable_of_Icc (le_max_right _ _))
        _ ≤ 32 / t₀ := by
            have hnn : 0 ≤ 32 / max T t₀ := div_nonneg (by norm_num) (le_trans ht₀_pos.le (le_max_right _ _))
            rw [neg_div, neg_div, sub_neg_eq_add]; linarith only [hnn]
    have hconst_int : ∫ _t in U₁, 128 * X ^ (-(2 / 5 : ℝ)) ≤ 128 / u ^ (1 / 50 : ℝ) := by
      have hvol : ∫ _t in U₁, (1 : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
        (setIntegral_mono_set (integrableOn_const (hs := hU_fin))
          (ae_of_all _ fun _ => zero_le_one) (LE.le.eventuallyLE Set.inter_subset_left)).trans hmeas_T3
      rw [show (∫ _t in U₁, 128 * X ^ (-(2 / 5 : ℝ))) = (128 * X ^ (-(2 / 5 : ℝ))) * ∫ _t in U₁, (1 : ℝ) by rw [← integral_const_mul]; simp]
      calc (128 * X ^ (-(2 / 5 : ℝ))) * ∫ _t in U₁, (1 : ℝ)
          ≤ 128 * X ^ (-(2 / 5 : ℝ)) * X ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = 128 * X ^ (-(1 / 15 : ℝ)) := by rw [mul_assoc, ← Real.rpow_add hXpos]; norm_num
        _ ≤ 128 / u ^ (1 / 50 : ℝ) := by
            rw [show 128 / u ^ (1 / 50 : ℝ) = 128 * (1 / u ^ (1 / 50 : ℝ)) by ring,
                show X ^ (-(1 / 15 : ℝ)) = 1 / X ^ (1 / 15 : ℝ) by rw [Real.rpow_neg hXpos.le, inv_eq_one_div]]
            refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu0 _) ?_) (by norm_num)
            have huX : u ≤ X := by linarith [Real.log_le_sub_one_of_pos hXpos]
            calc u ^ (1 / 50 : ℝ) ≤ u ^ (1 / 15 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ ≤ X ^ (1 / 15 : ℝ) := Real.rpow_le_rpow hu0.le huX (by norm_num)
    have h1_int : IntegrableOn (fun t : ℝ => 32 / t ^ 2) U₁ := by
      set t₀ : ℝ := u ^ (1 / 15 : ℝ)
      have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hu0 _
      have hcont_inv : ContinuousOn (fun t : ℝ => 32 / t ^ 2) (Set.Icc t₀ (max T t₀)) := fun t ht =>
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (lt_of_lt_of_le ht₀_pos ht.1).ne')).continuousWithinAt
      exact (hcont_inv.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).mono_set
        (fun t ht => ⟨ht.1.1.1, ht.1.1.2.trans (le_max_left _ _)⟩)
    have hc_int : IntegrableOn (fun _t : ℝ => 128 * X ^ (-(2 / 5 : ℝ))) U₁ :=
      integrableOn_const (hs := hU1_fin)
    calc ∫ t in U₁, ‖Main t‖ ^ 2
        ≤ ∫ t in U₁, (32 / t ^ 2 + 128 * X ^ (-(2 / 5 : ℝ))) :=
          setIntegral_mono_on (hU_int_Main.mono_set Set.inter_subset_left) (h1_int.add hc_int) hU1_m hpt1
      _ = (∫ t in U₁, 32 / t ^ 2) + ∫ _t in U₁, 128 * X ^ (-(2 / 5 : ℝ)) := integral_add h1_int hc_int
      _ ≤ 32 / u ^ (1 / 15 : ℝ) + 128 / u ^ (1 / 50 : ℝ) := add_le_add hinv_sq_int hconst_int
  -- Part C: Range 2 (van der Corput + measure_T3_le)
  have hRange2 : ∫ t in U₂, ‖Main t‖ ^ 2 ≤ (60000 * Real.exp 800) ^ 2 / u ^ (1 / 50 : ℝ) := by
    have hDs_inv : ∑ A ∈ Ds, (1 : ℝ) / ∏ p ∈ A, (p : ℝ) ≤ Real.exp (Real.log (Real.sqrt u) + 400) := by
      have hsub : Ds ⊆ PZ.powerset := Finset.filter_subset _ _
      calc ∑ A ∈ Ds, (1 : ℝ) / ∏ p ∈ A, (p : ℝ)
          ≤ ∑ A ∈ PZ.powerset, ∏ p ∈ A, (1 : ℝ) / (p : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (le_of_eq (Finset.sum_congr rfl fun A _ => by rw [Finset.prod_div_distrib, Finset.prod_const_one]))
        _ = ∏ p ∈ PZ, (1 + (1 : ℝ) / (p : ℝ)) := (Finset.prod_one_add (s := PZ) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))).symm
        _ ≤ ∏ p ∈ PZ, Real.exp ((1 : ℝ) / (p : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / (p : ℝ))]
        _ = Real.exp (∑ p ∈ PZ, (1 : ℝ) / (p : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (Real.log (Real.sqrt u) + 400) := Real.exp_le_exp.mpr hPZ_sum_inv
    have hMs_inv : ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) ≤ 1 + u := by
      calc ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) / (m : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) fun _ _ _ => by positivity
            have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
            have : M₀ ≤ X := calc M₀ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (10 ^ 60 : ℝ)]) (by norm_num)
              _ = X := Real.rpow_one X
            exact Finset.mem_Icc.mpr ⟨hmI.1, hmI.2.trans (Nat.floor_mono this)⟩
        _ ≤ 1 + Real.log (⌊X⌋₊ : ℝ) := by
            have hharm : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => simp
              | succ k hk ih =>
                have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hsplit, Finset.sum_insert (by simp)]
                have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
                have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
                  have := Real.log_le_sub_one_of_pos (div_pos hk0 (by positivity : (0 : ℝ) < (k + 1 : ℕ)))
                  rw [Real.log_div hk0.ne' (by positivity)] at this
                  have : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
                  linarith
                linarith
            exact hharm ⌊X⌋₊ (Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (10 ^ 60 : ℝ)]))
        _ ≤ 1 + u := by
            have hfl1 : (0 : ℝ) < ⌊X⌋₊ := by exact_mod_cast Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp (10 ^ 60 : ℝ)])
            linarith [Real.log_le_log hfl1 (Nat.floor_le hXpos.le)]
    have hpt2 : ∀ t ∈ U₂, ‖Main t‖ ^ 2 ≤ (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) := by
      intro t ⟨⟨htI, _⟩, ht_gt⟩
      have hmt : ‖Main t‖ ≤ 26000 * Real.exp 400 * (1 + u) ^ 2 * X ^ (-(3 / 8 : ℝ)) := by
        dsimp [Main]
        calc ‖∑ m ∈ Ms, ∑ A ∈ Ds, _‖
            ≤ ∑ m ∈ Ms, ∑ A ∈ Ds,
                ‖(-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ *
                ‖∑ j ∈ Finset.Icc ⌈X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌉₊ ⌊2 * X / ((m * ∏ p ∈ A, p : ℕ) : ℝ)⌋₊,
                    (j : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul _ _ |> le_of_eq))
          _ ≤ ∑ m ∈ Ms, ∑ A ∈ Ds, (1 / ((m : ℝ) * ∏ p ∈ A, (p : ℝ))) * (26000 * X ^ (-(3 / 8 : ℝ))) := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun A hA => ?_
              have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              have hd_pos : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp =>
                (hPZ_pr p (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1 hp)).pos
              set D : ℝ := ((m * ∏ p ∈ A, p : ℕ) : ℝ)
              have hD0 : 0 < D := by dsimp only [D]; exact_mod_cast Nat.mul_pos hm_pos hd_pos
              have hD1 : 1 ≤ D := by dsimp only [D]; exact_mod_cast Nat.mul_pos hm_pos hd_pos
              have hD_le : D ≤ X ^ (1 / 20 : ℝ) := by
                have hm_le : (m : ℝ) ≤ M₀ := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2).trans (Nat.floor_le (by positivity))
                calc D = (m : ℝ) * ((∏ p ∈ A, p : ℕ) : ℝ) := Nat.cast_mul _ _
                  _ ≤ M₀ * M₀ := mul_le_mul hm_le (hDs_prod A hA) (Nat.cast_nonneg _) (by positivity)
                  _ = X ^ (1 / 20 : ℝ) := by dsimp [M₀]; rw [← Real.rpow_add hXpos]; norm_num
              have hY_lo : X ^ (19 / 20 : ℝ) ≤ X / D := by
                rw [le_div_iff₀ hD0]
                calc X ^ (19 / 20 : ℝ) * D ≤ X ^ (19 / 20 : ℝ) * X ^ (1 / 20 : ℝ) :=
                      mul_le_mul_of_nonneg_left hD_le (by positivity)
                  _ = X := by rw [← Real.rpow_add hXpos]; norm_num
              have hn : ‖(-1 : ℂ) ^ A.card * ((m * ∏ p ∈ A, p : ℕ) : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ =
                  1 / ((m : ℝ) * ∏ p ∈ A, (p : ℝ)) := by
                rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                    ← Complex.ofReal_natCast (m * ∏ p ∈ A, p),
                    Complex.norm_cpow_eq_rpow_re_of_pos hD0]
                have : (-(1 + Complex.I * (t : ℂ))).re = -1 := by simp
                rw [this, Real.rpow_neg_one, one_div]; dsimp [D]; push_cast; rfl
              rw [hn]
              have hvdc := vdc_dyadic_sum X (X / D) t hX_e60 hY_lo (div_le_self hXpos.le hD1) (le_of_lt ht_gt) (htI.2.trans hTX)
              rw [show 2 * (X / D) = 2 * X / D by ring] at hvdc
              exact mul_le_mul_of_nonneg_left hvdc (by positivity)
          _ = (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) * (∑ A ∈ Ds, (1 : ℝ) / ∏ p ∈ A, (p : ℝ)) * (26000 * X ^ (-(3 / 8 : ℝ))) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun A _ => by simp only [one_div, mul_inv]
          _ ≤ (1 + u) * (Real.exp (Real.log (Real.sqrt u) + 400)) * (26000 * X ^ (-(3 / 8 : ℝ))) := by
              gcongr
          _ ≤ (1 + u) * (Real.exp 400 * (1 + u)) * (26000 * X ^ (-(3 / 8 : ℝ))) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (by positivity)
              rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hu0), mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              have : Real.sqrt u ≤ u := by
                rw [Real.sqrt_le_left hu0.le, sq]
                exact le_mul_of_one_le_left hu0.le (by linarith)
              linarith
          _ = 26000 * Real.exp 400 * (1 + u) ^ 2 * X ^ (-(3 / 8 : ℝ)) := by ring
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hmt 2
      have hE : Real.exp 400 ^ 2 = Real.exp 800 := by rw [← Real.exp_nat_mul]; norm_num
      have hXp : (X ^ (-(3 / 8 : ℝ))) ^ 2 = X ^ (-(3 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      calc ‖Main t‖ ^ 2 ≤ (26000 * Real.exp 400 * (1 + u) ^ 2 * X ^ (-(3 / 8 : ℝ))) ^ 2 := hsq
        _ = 26000 ^ 2 * Real.exp 800 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) := by
            rw [mul_pow, mul_pow, mul_pow, hE, hXp]; ring
        _ ≤ (26000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) := by
            rw [mul_pow]
            have hE_le : Real.exp 800 ≤ (Real.exp 800) ^ 2 := by
              rw [sq]; exact le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp (by norm_num))
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le (by norm_num)) (by positivity)
        _ ≤ (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) := by gcongr; norm_num
    have hvol : ∫ _t in U₂, (1 : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
      (setIntegral_mono_set (integrableOn_const (hs := hU_fin))
        (ae_of_all _ fun _ => zero_le_one) (LE.le.eventuallyLE Set.inter_subset_left)).trans hmeas_T3
    have hc_int : IntegrableOn (fun _t : ℝ => (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ)))) U₂ :=
      integrableOn_const (hs := hU2_fin)
    calc ∫ t in U₂, ‖Main t‖ ^ 2
        ≤ ∫ _t in U₂, (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) :=
          setIntegral_mono_on (hU_int_Main.mono_set Set.inter_subset_left) hc_int (hmeas_U.inter measurableSet_Ioi) hpt2
      _ = (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) * ∫ _t in U₂, (1 : ℝ) := by
          rw [show (∫ _t in U₂, (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ)))) =
            ((60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ)))) * ∫ _t in U₂, (1 : ℝ) by
            rw [← integral_const_mul]; simp]
      _ ≤ (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * X ^ (-(3 / 4 : ℝ))) * X ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = (60000 * Real.exp 800) ^ 2 * ((1 + u) ^ 4 * Real.exp (-(5 / 12 : ℝ) * u)) := by
          rw [mul_assoc ((60000 * Real.exp 800) ^ 2), mul_assoc ((1 + u) ^ 4), ← Real.rpow_add hXpos]
          congr 2; rw [Real.rpow_def_of_pos hXpos]; congr 1; norm_num; ring
      _ ≤ (60000 * Real.exp 800) ^ 2 / u ^ (1 / 50 : ℝ) := by
          rw [div_eq_mul_one_div ((60000 * Real.exp 800) ^ 2)]
          have hr2 : (1 + u) ^ 4 * Real.exp (-(5 / 12 : ℝ) * u) ≤ 1 / u ^ (1 / 50 : ℝ) := by
            rw [Real.log_exp] at hrange2_small; exact hrange2_small
          exact mul_le_mul_of_nonneg_left hr2 (by positivity)
  -- Combine everything
  have hMain_all : ∫ t in U, ‖Main t‖ ^ 2 ≤
      32 / u ^ (1 / 15 : ℝ) + 128 / u ^ (1 / 50 : ℝ) + (60000 * Real.exp 800) ^ 2 / u ^ (1 / 50 : ℝ) := by
    have hdisj : Disjoint U₁ U₂ := by
      rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge (show t ≤ X ^ (3 / 4 : ℝ) from h1.2) (show X ^ (3 / 4 : ℝ) < t from h2.2)
    rw [hU_eq, setIntegral_union hdisj (hmeas_U.inter measurableSet_Ioi)
      (hU_int_Main.mono_set Set.inter_subset_left) (hU_int_Main.mono_set Set.inter_subset_left)]
    linarith [hRange1, hRange2]
  have hF_le : ∫ t in U, ‖F t‖ ^ 2 ≤ 2 * (∫ t in U, ‖Main t‖ ^ 2) + 2 * (∫ t in U, ‖Err t‖ ^ 2) := by
    have hcont_F : Continuous (fun t : ℝ => ‖F t‖ ^ 2) :=
      (dirpoly_cont I _ fun n hn => by
        have : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (show (0 : ℝ) < n by linarith)).norm.pow 2
    have hcont_E : Continuous (fun t : ℝ => ‖Err t‖ ^ 2) :=
      (dirpoly_cont I c_err fun n hn => by
        have : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).1)
        exact_mod_cast (show (0 : ℝ) < n by linarith)).norm.pow 2
    have hF_int : IntegrableOn (fun t : ℝ => ‖F t‖ ^ 2) U :=
      hcont_F.integrableOn_Ioc.mono_set (Set.inter_subset_left.trans (Set.Ioc_subset_Ioc hnegT_le le_rfl))
    have hE_int : IntegrableOn (fun t : ℝ => ‖Err t‖ ^ 2) U :=
      hcont_E.integrableOn_Ioc.mono_set (Set.inter_subset_left.trans (Set.Ioc_subset_Ioc hnegT_le le_rfl))
    have hadd_int : IntegrableOn (fun t : ℝ => 2 * ‖Main t‖ ^ 2 + 2 * ‖Err t‖ ^ 2) U :=
      (hU_int_Main.const_mul 2).add (hE_int.const_mul 2)
    calc ∫ t in U, ‖F t‖ ^ 2
        ≤ ∫ t in U, (2 * ‖Main t‖ ^ 2 + 2 * ‖Err t‖ ^ 2) :=
          setIntegral_mono_on hF_int hadd_int hmeas_U fun t _ => by
            rw [hF_split t]
            have hle := norm_add_le (Main t) (Err t)
            have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
            nlinarith [hsq, sq_nonneg (‖Main t‖ - ‖Err t‖)]
      _ = 2 * (∫ t in U, ‖Main t‖ ^ 2) + 2 * (∫ t in U, ‖Err t‖ ^ 2) := by
          rw [integral_add (hU_int_Main.const_mul 2) (hE_int.const_mul 2), integral_const_mul, integral_const_mul]
  have hu15 : 1 / u ^ (1 / 15 : ℝ) ≤ 1 / u ^ (1 / 50 : ℝ) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu0 _) (Real.rpow_le_rpow_of_exponent_le (by linarith only [hu60]) (by norm_num))
  have hu1 : 1 / u ≤ 1 / u ^ (1 / 50 : ℝ) :=
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos hu0 _)
      (calc u ^ (1 / 50 : ℝ) ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hu60]) (by norm_num)
        _ = u := Real.rpow_one u)
  have hTXQ : T / X + 1 ≤ T / (X / Q₁) + 1 := by
    have hQ1 : 1 ≤ Q₁ := by linarith only [hP₀, hPQ]
    have : X / Q₁ ≤ X := div_le_self hXpos.le hQ1
    linarith only [div_le_div_of_nonneg_left hT0.le (div_pos hXpos (by linarith only [hQ1])) this]
  have hrhs_nn : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
    have : 0 ≤ Real.log Q₁ := Real.log_nonneg (by linarith only [hP₀, hPQ]); positivity
  have hTX1 : 1 ≤ T / (X / Q₁) + 1 := by
    linarith only [div_nonneg hT0.le (div_pos hXpos (by linarith only [hP₀, hPQ] : 0 < Q₁)).le]
  calc ∫ t in Set.Ioc (u ^ (1 / 15 : ℝ)) T ∩ {t | ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt u) → ¬ sm j t},
          ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * (t : ℂ)))‖ ^ 2
      = ∫ t in U, ‖F t‖ ^ 2 := by
          have hU_set_eq : Set.Ioc (u ^ (1 / 15 : ℝ)) T ∩ {t | ∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt u) → ¬ sm j t} = U := by
            ext t; simp only [U, T3, activeScale, Set.mem_inter_iff, Set.mem_setOf_eq, hQ_eq, hsm_eq, and_imp]; rfl
          rw [hU_set_eq]
    _ ≤ 2 * (32 / u ^ (1 / 15 : ℝ) + 128 / u ^ (1 / 50 : ℝ) + (60000 * Real.exp 800) ^ 2 / u ^ (1 / 50 : ℝ)) +
          2 * (4000 * (T / X + 1) / u) := by linarith only [hF_le, hMain_all, hErr_int]
    _ ≤ C_final * (T / (X / Q₁) + 1) * (1 / u ^ (1 / 50 : ℝ)) := by
        have hA : 2 * (32 / u ^ (1 / 15 : ℝ) + 128 / u ^ (1 / 50 : ℝ) + (60000 * Real.exp 800) ^ 2 / u ^ (1 / 50 : ℝ)) ≤
            (320 + 2 * (60000 * Real.exp 800) ^ 2) * (1 / u ^ (1 / 50 : ℝ)) := by
          have ha1 : 32 / u ^ (1 / 15 : ℝ) = 32 * (1 / u ^ (1 / 15 : ℝ)) := by ring
          have ha2 : 128 / u ^ (1 / 50 : ℝ) = 128 * (1 / u ^ (1 / 50 : ℝ)) := by ring
          have ha3 : (60000 * Real.exp 800) ^ 2 / u ^ (1 / 50 : ℝ) = (60000 * Real.exp 800) ^ 2 * (1 / u ^ (1 / 50 : ℝ)) := by ring
          linarith only [ha1, ha2, ha3, hu15]
        have hB : 2 * (4000 * (T / X + 1) / u) ≤ 8000 * (T / (X / Q₁) + 1) * (1 / u ^ (1 / 50 : ℝ)) := by
          rw [show 2 * (4000 * (T / X + 1) / u) = 8000 * (T / X + 1) * (1 / u) by ring]
          exact mul_le_mul (by linarith only [hTXQ]) hu1 (by positivity) (by positivity)
        have hC_ge : 8000 + 320 + 2 * (60000 * Real.exp 800) ^ 2 ≤ C_final := by
          dsimp [C_final]
          have h1 : (60000 * Real.exp 800) ^ 2 = 3600000000 * (Real.exp 800) ^ 2 := by ring
          have h2 : (1 : ℝ) ≤ (Real.exp 400) ^ 2 := one_le_pow₀ (Real.one_le_exp (by norm_num))
          linarith only [h1, h2, show (0 : ℝ) ≤ (Real.exp 800) ^ 2 by positivity]
        have hsum_le : (320 + 2 * (60000 * Real.exp 800) ^ 2) * (1 / u ^ (1 / 50 : ℝ)) +
              8000 * (T / (X / Q₁) + 1) * (1 / u ^ (1 / 50 : ℝ)) ≤
            C_final * (T / (X / Q₁) + 1) * (1 / u ^ (1 / 50 : ℝ)) := by
          have h1 : (320 + 2 * (60000 * Real.exp 800) ^ 2) ≤ (320 + 2 * (60000 * Real.exp 800) ^ 2) * (T / (X / Q₁) + 1) :=
            le_mul_of_one_le_right (by positivity) hTX1
          have h2 : (320 + 2 * (60000 * Real.exp 800) ^ 2 + 8000) * (T / (X / Q₁) + 1) ≤
              C_final * (T / (X / Q₁) + 1) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_ge]) (by linarith only [hTX1])
          have h3 : (320 + 2 * (60000 * Real.exp 800) ^ 2) * (T / (X / Q₁) + 1) +
              8000 * (T / (X / Q₁) + 1) ≤ C_final * (T / (X / Q₁) + 1) := by linarith only [h2]
          calc (320 + 2 * (60000 * Real.exp 800) ^ 2) * (1 / u ^ (1 / 50 : ℝ)) +
                8000 * (T / (X / Q₁) + 1) * (1 / u ^ (1 / 50 : ℝ))
              = ((320 + 2 * (60000 * Real.exp 800) ^ 2) + 8000 * (T / (X / Q₁) + 1)) * (1 / u ^ (1 / 50 : ℝ)) := by ring
            _ ≤ (C_final * (T / (X / Q₁) + 1)) * (1 / u ^ (1 / 50 : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith only [h1, h3]) (by positivity)
        linarith only [hA, hB, hsum_le]
    _ ≤ C_final * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / u ^ (1 / 50 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (by linarith only [hrhs_nn]) (by positivity)

end Erdos67F1H3

theorem OMA.solution :
    OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  Erdos67F1H3.h3_proof
