import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @Pampasgras

/-! Elementary Chebyshev lower bound for the Cesaro-weighted von Mangoldt sum
   psi_1(X) = sum_{n=1}^X Lambda(n) * (1 - n / X) >= (9 / 20) * X for X >= 155^6.

   1. Reversing the order of summation gives X * psi_1(X) = sum_{k=1}^{X-1} psi(k).
   2. Using T(n) = sum_{m=1}^n log m = sum_{d=1}^n Lambda(d) * floor(n / d) and the
      30-periodic integer inequality m - m/2 - m/3 - m/5 + m/30 <= 1, we obtain
      T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30) <= psi(n).
   3. Elementary inductive bounds m log m - m <= T(m) <= (m+1) log(m+1) - m yield
      psi(n) >= (11/12) * n - 4 log n - 3 for n >= 30, since
      (1/30) * log(2^14 * 3^9 * 5^5) >= 11/12 (verified via exp(1) < 2.72).
   4. Summing over k = 1 .. X-1 gives psi_1(X) >= (11/24) * X - O(log X) >= (9/20) * X
      for all X >= 155^6. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace OeisA236511H1Chebyshev

private noncomputable def T (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 n, Real.log (m : ℝ)

private noncomputable def h (x : ℝ) : ℝ :=
  x * Real.log x - x

private lemma T_succ (n : ℕ) : T (n + 1) = T n + Real.log ((n + 1 : ℕ) : ℝ) := by
  simp [T, Finset.sum_Icc_succ_top]

private lemma h_le_T (n : ℕ) : h (n : ℝ) ≤ T n := by
  induction n with
  | zero => simp [h, T]
  | succ k ih =>
    rw [T_succ]
    rcases k with _ | m
    · simp [h, T]
    · have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hlog
      have hmul : ((m + 1 : ℕ) : ℝ) *
          (Real.log (((m + 1 : ℕ) : ℝ) + 1) - Real.log ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hlog hk_pos.le
        have h2 : ((m + 1 : ℕ) : ℝ) * ((((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp
          ring
        linarith
      simp only [h, Nat.cast_add, Nat.cast_one] at ih hmul ⊢
      linarith

private lemma T_le_h (n : ℕ) : T n ≤ h ((n : ℝ) + 1) + 1 := by
  induction n with
  | zero => simp [h, T]
  | succ k ih =>
    rw [T_succ]
    have h1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos h1_pos h2_pos)
    rw [Real.log_div h1_pos.ne' h2_pos.ne'] at hlog
    have hmul : 1 ≤ ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog h2_pos.le
      have h2 : ((k : ℝ) + 2) * (((k : ℝ) + 1) / ((k : ℝ) + 2) - 1) = -1 := by
        field_simp
        ring
      linarith
    simp only [h, Nat.cast_add, Nat.cast_one] at ih ⊢
    have hcast : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hcast]
    linarith

private lemma h_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : h u ≤ h v := by
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
  rw [Real.log_div hu_pos.ne' hv_pos.ne'] at hlog
  have hmul : v - u ≤ v * (Real.log v - Real.log u) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hv_pos.le
    have h2 : v * (u / v - 1) = u - v := by field_simp
    linarith
  have hvu : 0 ≤ (v - u) * Real.log u := mul_nonneg (by linarith) (Real.log_nonneg hu)
  dsimp [h]
  linarith

private lemma h_sub_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    h v - h u ≤ (v - u) * Real.log v := by
  have hv_pos : 0 < v := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu)
  rw [Real.log_div hv_pos.ne' hu.ne'] at hlog
  have hmul : u * (Real.log v - Real.log u) ≤ v - u := by
    have h1 := mul_le_mul_of_nonneg_left hlog hu.le
    have h2 : u * (v / u - 1) = v - u := by field_simp
    linarith
  dsimp [h]
  linarith

private lemma card_filter_dvd_Icc (n d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 n).filter (fun m => d ∣ m)).card = n / d := by
  have hbij : ((Icc 1 n).filter (fun m => d ∣ m)).card = (Icc 1 (n / d)).card := by
    symm
    refine Finset.card_bij (fun q _ => d * q) ?_ ?_ ?_
    · intro q hq
      simp only [mem_Icc, mem_filter] at hq ⊢
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d q⟩
      exact (Nat.le_div_iff_mul_le (by omega)).mp hq.2 |> fun h => by rwa [mul_comm] at h
    · intro q1 _ q2 _ heq
      exact Nat.eq_of_mul_eq_mul_left (by omega) heq
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      rcases hm.2 with ⟨q, rfl⟩
      refine ⟨q, mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · by_contra hq0
        have hq : q = 0 := by omega
        subst hq
        omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm.1.2)
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma T_eq_sum_vonMangoldt (n N : ℕ) (hn : n ≤ N) :
    T n = ∑ d ∈ Icc 1 N, Λ d * ((n / d : ℕ) : ℝ) := by
  have h1 : T n = ∑ m ∈ Icc 1 n, ∑ d ∈ Icc 1 n, (if d ∣ m then Λ d else 0) := by
    dsimp [T]
    refine sum_congr rfl fun m hm => ?_
    have hm_pos : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_le : m ≤ n := (mem_Icc.mp hm).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdvd, hm0⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hd_pos, le_trans hd_le hm_le⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
  have h2 : T n = ∑ d ∈ Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
    rw [h1, Finset.sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_filter_dvd_Icc n d (mem_Icc.mp hd).1, mul_comm]
  rw [h2]
  refine Finset.sum_subset (Icc_subset_Icc_right hn) fun d hd hdn => ?_
  have hd_gt : n < d := by
    simp only [mem_Icc] at hd hdn
    omega
  rw [Nat.div_eq_of_lt hd_gt]
  simp

private lemma chebyshev_U_le_psi (n : ℕ) :
    T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) ≤ ∑ d ∈ Icc 1 n, Λ d := by
  rw [T_eq_sum_vonMangoldt n n le_rfl,
      T_eq_sum_vonMangoldt (n / 2) n (Nat.div_le_self n 2),
      T_eq_sum_vonMangoldt (n / 3) n (Nat.div_le_self n 3),
      T_eq_sum_vonMangoldt (n / 5) n (Nat.div_le_self n 5),
      T_eq_sum_vonMangoldt (n / 30) n (Nat.div_le_self n 30)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  have hdiv : ∀ a : ℕ, n / a / d = n / d / a := fun a => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [hdiv 2, hdiv 3, hdiv 5, hdiv 30]
  set m : ℕ := n / d
  have hm_ineq : m + m / 30 ≤ m / 2 + m / 3 + m / 5 + 1 := by omega
  have hm_real : ((m : ℝ) - ((m / 2 : ℕ) : ℝ) - ((m / 3 : ℕ) : ℝ) -
      ((m / 5 : ℕ) : ℝ) + ((m / 30 : ℕ) : ℝ)) ≤ 1 := by
    have : (m : ℝ) + ((m / 30 : ℕ) : ℝ) ≤
        ((m / 2 : ℕ) : ℝ) + ((m / 3 : ℕ) : ℝ) + ((m / 5 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hm_ineq
    linarith
  have hnonneg : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  calc
    Λ d * (m : ℝ) - Λ d * ((m / 2 : ℕ) : ℝ) - Λ d * ((m / 3 : ℕ) : ℝ) -
        Λ d * ((m / 5 : ℕ) : ℝ) + Λ d * ((m / 30 : ℕ) : ℝ)
      = Λ d * ((m : ℝ) - ((m / 2 : ℕ) : ℝ) - ((m / 3 : ℕ) : ℝ) -
          ((m / 5 : ℕ) : ℝ) + ((m / 30 : ℕ) : ℝ)) := by ring
    _ ≤ Λ d * 1 := mul_le_mul_of_nonneg_left hm_real hnonneg
    _ = Λ d := mul_one _

private lemma h_chebyshev_comb {x : ℝ} (hx : 0 < x) :
    h x - h (x / 2) - h (x / 3) - h (x / 5) + h (x / 30) =
      x * (Real.log ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) / 30) := by
  dsimp [h]
  rw [Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num)]
  have h30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have hbig : Real.log ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) =
      14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    norm_num
  rw [h30, hbig]
  ring

private lemma chebyshev_const_ge :
    (11 : ℝ) / 12 ≤ Real.log ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) / 30 := by
  have hexp1 : Real.exp 1 < (272 : ℝ) / 100 := by
    linarith [Real.exp_one_lt_d9]
  have hexp55 : Real.exp (55 : ℝ) ≤ ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) ^ 2 := by
    have h55 : Real.exp (55 : ℝ) = (Real.exp 1) ^ 55 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h55]
    calc
      (Real.exp 1) ^ 55 ≤ ((272 : ℝ) / 100) ^ 55 := by gcongr
      _ ≤ ((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) ^ 2 := by norm_num
  have hlog : (55 : ℝ) ≤ Real.log (((2 : ℝ) ^ 14 * (3 : ℝ) ^ 9 * (5 : ℝ) ^ 5) ^ 2) := by
    rw [← Real.log_exp (55 : ℝ)]
    exact Real.log_le_log (Real.exp_pos 55) hexp55
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

private lemma T_div_upper (n a : ℕ) (ha : 2 ≤ a) (hn : 30 ≤ n) :
    T (n / a) ≤ h ((n : ℝ) / (a : ℝ)) + Real.log (n : ℝ) + 1 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hm_le : ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ ha_pos]
    exact_mod_cast Nat.div_mul_le_self n a
  have hx_pos : 0 < (n : ℝ) / (a : ℝ) := by positivity
  have h1 : T (n / a) ≤ h (((n / a : ℕ) : ℝ) + 1) + 1 := T_le_h (n / a)
  have h2 : h (((n / a : ℕ) : ℝ) + 1) ≤ h ((n : ℝ) / (a : ℝ) + 1) :=
    h_mono (by linarith [Nat.cast_nonneg (α := ℝ) (n / a)]) (by linarith)
  have h3 : h ((n : ℝ) / (a : ℝ) + 1) - h ((n : ℝ) / (a : ℝ)) ≤
      Real.log ((n : ℝ) / (a : ℝ) + 1) := by
    have := h_sub_le hx_pos (by linarith : (n : ℝ) / (a : ℝ) ≤ (n : ℝ) / (a : ℝ) + 1)
    linarith
  have h4 : Real.log ((n : ℝ) / (a : ℝ) + 1) ≤ Real.log (n : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have : 2 ≤ n := by omega
      exact_mod_cast this
    have hdiv2 : (n : ℝ) / (a : ℝ) ≤ (n : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) ha2
    linarith
  linarith

private lemma T_div30_lower (n : ℕ) (hn : 30 ≤ n) :
    h ((n : ℝ) / 30) - Real.log (n : ℝ) ≤ T (n / 30) := by
  have hm_ge1 : 1 ≤ n / 30 := Nat.div_pos hn (by omega)
  have hm_pos : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by positivity
  have hm_le : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) / 30 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 30
  have hsub1 : (n : ℝ) / 30 - ((n / 30 : ℕ) : ℝ) ≤ 1 := by
    have hlt : n < 30 * (n / 30 + 1) := by omega
    have hlt_r : (n : ℝ) < 30 * (((n / 30 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    linarith
  have h1 : h ((n / 30 : ℕ) : ℝ) ≤ T (n / 30) := h_le_T (n / 30)
  have h2 := h_sub_le hm_pos hm_le
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / 30) := by
    apply Real.log_nonneg
    have : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_le : Real.log ((n : ℝ) / 30) ≤ Real.log (n : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have h3 : ((n : ℝ) / 30 - ((n / 30 : ℕ) : ℝ)) * Real.log ((n : ℝ) / 30) ≤ Real.log (n : ℝ) := by
    calc
      ((n : ℝ) / 30 - ((n / 30 : ℕ) : ℝ)) * Real.log ((n : ℝ) / 30)
        ≤ 1 * Real.log ((n : ℝ) / 30) := mul_le_mul_of_nonneg_right hsub1 hlog_nonneg
      _ = Real.log ((n : ℝ) / 30) := one_mul _
      _ ≤ Real.log (n : ℝ) := hlog_le
  linarith

private lemma psi_lower_ge30 (n : ℕ) (hn : 30 ≤ n) :
    (11 : ℝ) / 12 * (n : ℝ) - 4 * Real.log (n : ℝ) - 3 ≤ ∑ d ∈ Icc 1 n, Λ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hU := chebyshev_U_le_psi n
  have hTn := h_le_T n
  have hT2 := T_div_upper n 2 (by omega) hn
  have hT3 := T_div_upper n 3 (by omega) hn
  have hT5 := T_div_upper n 5 (by omega) hn
  have hT30 := T_div30_lower n hn
  have hcomb := h_chebyshev_comb hn_pos
  have hconst := mul_le_mul_of_nonneg_left chebyshev_const_ge hn_pos.le
  norm_num at hT2 hT3 hT5
  linarith

private lemma cesaro_eq_sum_psi (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * ∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ)) =
      ∑ k ∈ Icc 1 (X - 1), ∑ n ∈ Icc 1 k, Λ n := by
  have hX_ne : (X : ℝ) ≠ 0 := by positivity
  have hlhs : (X : ℝ) * ∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ)) =
      ∑ n ∈ Icc 1 X, ∑ k ∈ Icc 1 (X - 1), (if n ≤ k then Λ n else 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Icc 1 (X - 1)).filter (fun k => n ≤ k) = Icc n (X - 1) := by
      ext k
      simp only [mem_filter, mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    have hcard : ((X - 1 + 1 - n : ℕ) : ℝ) = (X : ℝ) - (n : ℝ) := by
      have hsub : X - 1 + 1 - n = X - n := by omega
      rw [hsub, Nat.cast_sub hnX]
    rw [hcard]
    field_simp
  have hrhs : ∑ k ∈ Icc 1 (X - 1), ∑ n ∈ Icc 1 X, (if n ≤ k then Λ n else 0) =
      ∑ k ∈ Icc 1 (X - 1), ∑ n ∈ Icc 1 k, Λ n := by
    refine sum_congr rfl fun k hk => ?_
    have hkX : k ≤ X := by
      have := (mem_Icc.mp hk).2
      omega
    rw [← Finset.sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [mem_filter, mem_Icc]
    omega
  rw [hlhs, Finset.sum_comm, hrhs]

private lemma sum_Icc_cast (m : ℕ) :
    ∑ k ∈ Icc 1 m, (k : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

theorem cesaro_chebyshev_lower : ∀ X : ℕ, 155 ^ 6 ≤ X →
    (9 : ℝ) / 20 * (X : ℝ) ≤ ∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ)) := by
  intro X hX
  have hX1 : 1 ≤ X := by
    have : 1 ≤ 155 ^ 6 := by decide
    omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hX1
  have hterm : ∀ k ∈ Icc 1 (X - 1),
      (11 : ℝ) / 12 * (k : ℝ) - (4 * Real.log (X : ℝ) + 30) ≤ ∑ n ∈ Icc 1 k, Λ n := by
    intro k hk
    have hk_le : k ≤ X := by
      have := (mem_Icc.mp hk).2
      omega
    by_cases hk30 : 30 ≤ k
    · have hpsi := psi_lower_ge30 k hk30
      have hlog_le : Real.log (k : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hk_le)
      linarith
    · have hnonneg : 0 ≤ ∑ n ∈ Icc 1 k, Λ n :=
        Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hk_r : (k : ℝ) ≤ 30 := by
        have : k ≤ 30 := by omega
        exact_mod_cast this
      linarith
  have hsum :
      ∑ k ∈ Icc 1 (X - 1), ((11 : ℝ) / 12 * (k : ℝ) - (4 * Real.log (X : ℝ) + 30)) ≤
        ∑ k ∈ Icc 1 (X - 1), ∑ n ∈ Icc 1 k, Λ n :=
    Finset.sum_le_sum hterm
  rw [← cesaro_eq_sum_psi X hX1] at hsum
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_Icc_cast, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul] at hsum
  have hcard1 : ((X - 1 + 1 - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    have : X - 1 + 1 - 1 = X - 1 := by omega
    rw [this, Nat.cast_sub hX1, Nat.cast_one]
  have hXm1 : ((X - 1 : ℕ) : ℝ) = (X : ℝ) - 1 := by
    rw [Nat.cast_sub hX1, Nat.cast_one]
  rw [hcard1, hXm1] at hsum
  have hlog_upper : Real.log (X : ℝ) ≤ 998 + (X : ℝ) / 1000 := by
    have hdiv : (X : ℝ) = 1000 * ((X : ℝ) / 1000) := by ring
    rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)
    have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (X : ℝ) / 1000)
    linarith
  have hX_big : (155 : ℝ) ^ 6 ≤ (X : ℝ) := by exact_mod_cast hX
  have hmain : (X : ℝ) * ((9 : ℝ) / 20 * (X : ℝ)) ≤
      (X : ℝ) * ∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / (X : ℝ)) := by
    have halg : (11 : ℝ) / 12 * (((X : ℝ) - 1) * ((X : ℝ) - 1 + 1) / 2) -
        ((X : ℝ) - 1) * (4 * Real.log (X : ℝ) + 30) ≥
        (X : ℝ) * ((9 : ℝ) / 20 * (X : ℝ)) := by
      have hsub : (X : ℝ) - 1 ≤ (X : ℝ) := by linarith
      have hpos_err : 0 ≤ 4 * Real.log (X : ℝ) + 30 := by linarith
      have hmul_err : ((X : ℝ) - 1) * (4 * Real.log (X : ℝ) + 30) ≤
          (X : ℝ) * (4 * (998 + (X : ℝ) / 1000) + 30) := by
        calc
          ((X : ℝ) - 1) * (4 * Real.log (X : ℝ) + 30)
            ≤ (X : ℝ) * (4 * Real.log (X : ℝ) + 30) := mul_le_mul_of_nonneg_right hsub hpos_err
          _ ≤ (X : ℝ) * (4 * (998 + (X : ℝ) / 1000) + 30) := by
              refine mul_le_mul_of_nonneg_left ?_ hX_pos.le
              linarith
      have hdiff : (11 : ℝ) / 12 * (((X : ℝ) - 1) * ((X : ℝ) - 1 + 1) / 2) -
          (X : ℝ) * (4 * (998 + (X : ℝ) / 1000) + 30) -
          (X : ℝ) * ((9 : ℝ) / 20 * (X : ℝ)) =
          (X : ℝ) * ((13 : ℝ) / 3000 * (X : ℝ) - 96539 / 24) := by ring
      have hpos_fac : 0 ≤ (13 : ℝ) / 3000 * (X : ℝ) - 96539 / 24 := by
        have hnum : (96539 : ℝ) / 24 ≤ (13 : ℝ) / 3000 * (155 : ℝ) ^ 6 := by norm_num
        linarith
      have hprod : 0 ≤ (X : ℝ) * ((13 : ℝ) / 3000 * (X : ℝ) - 96539 / 24) :=
        mul_nonneg hX_pos.le hpos_fac
      linarith
    linarith
  exact le_of_mul_le_mul_left hmain hX_pos

end OeisA236511H1Chebyshev

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  OeisA236511H1Chebyshev.cesaro_chebyshev_lower
