import OMAReductions.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction PartitionParity.bellaiche_nicolas.odd_explicit.R1.H2.R1.H2.R1.H2.R1
-- Credit: @ordinarybob

/-! Elementary Mertens (1874) lower bound for `∑_{p ≤ Y, p ≡ 5 (mod 8)} 1 / p`
via shifted Abel summation, Dirichlet hyperbola identity, Chebyshev's `ψ(N)` bound,
and discrete Abel summation from `P₀ = 200`. -/

namespace MertensMod8

open Real Filter Finset Topology
open scoped BigOperators ArithmeticFunction

noncomputable section

/- ### 1. Real mod-8 characters and shifted partial-sum bounds -/

def chiM4R (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def chi8R (n : ℕ) : ℝ :=
  if n % 8 = 1 ∨ n % 8 = 7 then 1 else if n % 8 = 3 ∨ n % 8 = 5 then -1 else 0

def chiM8R (n : ℕ) : ℝ :=
  if n % 8 = 1 ∨ n % 8 = 3 then 1 else if n % 8 = 5 ∨ n % 8 = 7 then -1 else 0

lemma chiM4R_mul (a b : ℕ) : chiM4R (a * b) = chiM4R a * chiM4R b := by
  unfold chiM4R
  rw [Nat.mul_mod]
  have ha : a % 4 < 4 := Nat.mod_lt a (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt b (by decide)
  interval_cases (a % 4) <;> interval_cases (b % 4) <;> norm_num

lemma chi8R_mul (a b : ℕ) : chi8R (a * b) = chi8R a * chi8R b := by
  unfold chi8R
  rw [Nat.mul_mod]
  have ha : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hb : b % 8 < 8 := Nat.mod_lt b (by decide)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> norm_num

lemma chiM8R_mul (a b : ℕ) : chiM8R (a * b) = chiM8R a * chiM8R b := by
  unfold chiM8R
  rw [Nat.mul_mod]
  have ha : a % 8 < 8 := Nat.mod_lt a (by decide)
  have hb : b % 8 < 8 := Nat.mod_lt b (by decide)
  interval_cases (a % 8) <;> interval_cases (b % 8) <;> norm_num

lemma abs_chiM4R_le_one (n : ℕ) : |chiM4R n| ≤ 1 := by
  unfold chiM4R; split_ifs <;> norm_num

lemma abs_chi8R_le_one (n : ℕ) : |chi8R n| ≤ 1 := by
  unfold chi8R; split_ifs <;> norm_num

lemma abs_chiM8R_le_one (n : ℕ) : |chiM8R n| ≤ 1 := by
  unfold chiM8R; split_ifs <;> norm_num

def psum (f : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 k, f j

lemma psum_succ (f : ℕ → ℝ) (k : ℕ) : psum f (k + 1) = psum f k + f (k + 1) := by
  unfold psum
  rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
  ring

lemma psum_chiM4R (k : ℕ) : psum chiM4R k = if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0 := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    rw [psum_succ, ih]
    unfold chiM4R
    have hk : k % 4 < 4 := Nat.mod_lt k (by decide)
    have hk1 : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    rw [hk1]
    interval_cases (k % 4) <;> norm_num

lemma psum_chi8R (k : ℕ) :
    psum chi8R k = if k % 8 = 1 ∨ k % 8 = 2 then 1 else if k % 8 = 5 ∨ k % 8 = 6 then -1 else 0 := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    rw [psum_succ, ih]
    unfold chi8R
    have hk : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hk1 : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
    rw [hk1]
    interval_cases (k % 8) <;> norm_num

lemma psum_chiM8R (k : ℕ) :
    psum chiM8R k =
      if k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 5 ∨ k % 8 = 6 then 1
      else if k % 8 = 3 ∨ k % 8 = 4 then 2 else 0 := by
  induction k with
  | zero => simp [psum]
  | succ k ih =>
    rw [psum_succ, ih]
    unfold chiM8R
    have hk : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hk1 : (k + 1) % 8 = (k % 8 + 1) % 8 := by omega
    rw [hk1]
    interval_cases (k % 8) <;> norm_num

lemma shifted_psum_chiM4R (k : ℕ) : |psum chiM4R k - 1 / 2| ≤ 1 / 2 := by
  rw [psum_chiM4R]; split_ifs <;> norm_num

lemma shifted_psum_chi8R (k : ℕ) : |psum chi8R k - 0| ≤ 1 := by
  rw [psum_chi8R]; split_ifs <;> norm_num

lemma shifted_psum_chiM8R (k : ℕ) : |psum chiM8R k - 1| ≤ 1 := by
  rw [psum_chiM8R]; split_ifs <;> norm_num

/- ### 2. Shifted Abel summation, finite-sum bounds, and `L(1, χ)` tail bounds -/

lemma abel_sum_Icc_shifted (f g : ℕ → ℝ) (c : ℝ) (M N : ℕ) (hMN : M < N) :
    ∑ n ∈ Finset.Icc (M + 1) N, f n * g n =
      (psum f N - c) * g N - (psum f M - c) * g (M + 1) +
        ∑ n ∈ Finset.Icc (M + 1) (N - 1), (psum f n - c) * (g n - g (n + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = M + 1 + d := ⟨N - (M + 1), by omega⟩
  induction d with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have hIcc : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, add_zero, psum_succ]
    ring
  | succ d ih =>
    have hlt : M < M + 1 + d := by omega
    have hsplit1 : Finset.Icc (M + 1) (M + 1 + (d + 1)) =
        insert (M + 1 + d + 1) (Finset.Icc (M + 1) (M + 1 + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.Icc (M + 1) (M + 1 + (d + 1) - 1) =
        insert (M + 1 + d) (Finset.Icc (M + 1) (M + 1 + d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp), ih hlt,
        hsplit2, Finset.sum_insert (by simp)]
    have hps : psum f (M + 1 + (d + 1)) = psum f (M + 1 + d) + f (M + 1 + d + 1) := by
      rw [show M + 1 + (d + 1) = M + 1 + d + 1 by omega, psum_succ]
    rw [hps]
    ring

lemma abel_sum_abs_le (f g : ℕ → ℝ) (c B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ k, |psum f k - c| ≤ B) (M N : ℕ)
    (hg_nn : ∀ n, M + 1 ≤ n → 0 ≤ g n)
    (hg_anti : ∀ n, M + 1 ≤ n → g (n + 1) ≤ g n) :
    |∑ n ∈ Finset.Icc (M + 1) N, f n * g n| ≤ (|psum f M - c| + B) * g (M + 1) := by
  by_cases hMN : M < N
  · rw [abel_sum_Icc_shifted f g c M N hMN]
    have hsum_le : |∑ n ∈ Finset.Icc (M + 1) (N - 1), (psum f n - c) * (g n - g (n + 1))| ≤
        B * (g (M + 1) - g N) := by
      have htele : ∑ n ∈ Finset.Icc (M + 1) (N - 1), (g n - g (n + 1)) = g (M + 1) - g N := by
        obtain ⟨d, rfl⟩ : ∃ d, N = M + 1 + d := ⟨N - (M + 1), by omega⟩
        induction d with
        | zero =>
          rw [show Finset.Icc (M + 1) (M + 1 + 0 - 1) = ∅ from Finset.Icc_eq_empty (by omega)]
          simp
        | succ d ih =>
          have h1 : Finset.Icc (M + 1) (M + 1 + (d + 1) - 1) =
              insert (M + 1 + d) (Finset.Icc (M + 1) (M + 1 + d - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp), ih (by omega)]
          have : M + 1 + (d + 1) = M + 1 + d + 1 := by omega
          rw [this]; ring
      calc |∑ n ∈ Finset.Icc (M + 1) (N - 1), (psum f n - c) * (g n - g (n + 1))|
          ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), |(psum f n - c) * (g n - g (n + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc (M + 1) (N - 1), B * (g n - g (n + 1)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hg_anti n (Finset.mem_Icc.mp hn).1))]
            exact mul_le_mul_of_nonneg_right (hT n) (sub_nonneg.mpr (hg_anti n (Finset.mem_Icc.mp hn).1))
        _ = B * ∑ n ∈ Finset.Icc (M + 1) (N - 1), (g n - g (n + 1)) := by rw [← Finset.mul_sum]
        _ = B * (g (M + 1) - g N) := by rw [htele]
    have h1 : |(psum f N - c) * g N| ≤ B * g N := by
      rw [abs_mul, abs_of_nonneg (hg_nn N (by omega))]
      exact mul_le_mul_of_nonneg_right (hT N) (hg_nn N (by omega))
    have h2 : |(psum f M - c) * g (M + 1)| = |psum f M - c| * g (M + 1) := by
      rw [abs_mul, abs_of_nonneg (hg_nn (M + 1) le_rfl)]
    have htri := abs_add_le ((psum f N - c) * g N - (psum f M - c) * g (M + 1))
      (∑ n ∈ Finset.Icc (M + 1) (N - 1), (psum f n - c) * (g n - g (n + 1)))
    have htri2 := abs_sub ((psum f N - c) * g N) ((psum f M - c) * g (M + 1))
    linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    exact mul_nonneg (by linarith [abs_nonneg (psum f M - c)]) (hg_nn (M + 1) le_rfl)

lemma abel_inv_exists_limit (f : ℕ → ℝ) (c B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ k, |psum f k - c| ≤ B) :
    ∃ L : ℝ,
      Tendsto (fun N => ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ)) atTop (𝓝 L) ∧
      ∀ M : ℕ, |L - ∑ m ∈ Finset.Icc 1 M, f m / (m : ℝ)| ≤ 2 * B / ((M : ℝ) + 1) := by
  let S : ℕ → ℝ := fun N => ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ)
  have hdiff : ∀ M N : ℕ, M ≤ N → |S N - S M| ≤ 2 * B / ((M : ℝ) + 1) := by
    intro M N hMN
    have hsplit : S N - S M = ∑ m ∈ Finset.Icc (M + 1) N, f m * ((m : ℝ)⁻¹) := by
      simp only [S, ← div_eq_mul_inv]
      have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right hMN
      have hsdiff : Finset.Icc 1 N \ Finset.Icc 1 M = Finset.Icc (M + 1) N := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
      rw [← Finset.sum_sdiff hsub, hsdiff]
      ring
    rw [hsplit]
    have hbd := abel_sum_abs_le f (fun m => (m : ℝ)⁻¹) c B hB hT M N
      (fun m _ => by positivity)
      (fun m hm => inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : m ≤ m + 1)))
    have h1 : |psum f M - c| + B ≤ 2 * B := by linarith [hT M]
    have hinv_eq : (((M + 1 : ℕ) : ℝ)⁻¹) = 1 / ((M : ℝ) + 1) := by push_cast; rw [one_div]
    rw [hinv_eq] at hbd
    have hmul : (|psum f M - c| + B) * (1 / ((M : ℝ) + 1)) ≤ (2 * B) * (1 / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [show (2 * B) * (1 / ((M : ℝ) + 1)) = 2 * B / ((M : ℝ) + 1) by ring]
  have hcauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * B / ε)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hle | hle
    · rw [abs_sub_comm]
      calc |S n - S m| ≤ 2 * B / ((m : ℝ) + 1) := hdiff m n hle
        _ ≤ 2 * B / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ m + 1))
        _ < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have : 2 * B < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
            linarith
    · calc |S m - S n| ≤ 2 * B / ((n : ℝ) + 1) := hdiff n m hle
        _ ≤ 2 * B / ((K : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast (by omega : K + 1 ≤ n + 1))
        _ < ε := by
            rw [div_lt_iff₀ (by positivity)]
            have : 2 * B < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
            linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L, hL, fun M => ?_⟩
  have htend : Tendsto (fun N => |S N - S M|) atTop (𝓝 |L - S M|) :=
    (hL.sub_const (S M)).abs
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop M] with N hN
  exact hdiff M N hN

/- ### 3. Bounds on `|∑_{n ≤ N} χ(n) log n / n|` and lower bounds on `L(1, χ)` -/

private lemma log_div_anti (n : ℕ) (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  -- Need n * log (n + 1) ≤ (n + 1) * log n, i.e., n * (log (n + 1) - log n) ≤ log n
  have hdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
    have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith
  have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hdiff hn_pos.le
      _ = 1 := by field_simp [hn_pos.ne']
  have hlog3 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    rw [Real.le_log_iff_exp_le hn_pos]
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  push_cast at hmul ⊢
  nlinarith

private lemma log_three_div_three_lt : Real.log 3 / 3 ≤ 0.40 := by
  have hlog3 : Real.log 3 ≤ 1.2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he02 : (1.2 : ℝ) ≤ Real.exp 0.2 := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
    have h12 : Real.exp 1.2 = Real.exp 1 * Real.exp 0.2 := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [h12]; nlinarith
  linarith

lemma sum_chi_log_div_le (f : ℕ → ℝ) (c B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ k, |psum f k - c| ≤ B) (hf2 : f 2 = 0) (N : ℕ) :
    |∑ n ∈ Finset.Icc 1 N, f n * (Real.log (n : ℝ) / (n : ℝ))| ≤
      (|psum f 2 - c| + B) * 0.40 := by
  have hrew : ∑ n ∈ Finset.Icc 1 N, f n * (Real.log (n : ℝ) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 3 N, f n * (Real.log (n : ℝ) / (n : ℝ)) := by
    by_cases hN2 : N ≤ 2
    · have h3 : Finset.Icc 3 N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h3, Finset.sum_empty]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn_le : n = 1 ∨ n = 2 := by simp only [Finset.mem_Icc] at hn; omega
      rcases hn_le with rfl | rfl
      · simp
      · simp [hf2]
    · have hsub : Finset.Icc 3 N ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_left (by decide)
      refine (Finset.sum_subset hsub fun n hn hnot => ?_).symm
      have hn_le : n = 1 ∨ n = 2 := by simp only [Finset.mem_Icc] at hn hnot; omega
      rcases hn_le with rfl | rfl
      · simp
      · simp [hf2]
  rw [hrew]
  have hbd := abel_sum_abs_le f (fun n => Real.log (n : ℝ) / (n : ℝ)) c B hB hT 2 N
    (fun n hn => div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (Nat.cast_nonneg n))
    (fun n hn => log_div_anti n hn)
  have h3 : Real.log ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≤ 0.40 := by
    simpa using log_three_div_three_lt
  exact hbd.trans (mul_le_mul_of_nonneg_left h3 (by linarith [abs_nonneg (psum f 2 - c)]))

lemma L1_chiM4R_ge {L : ℝ}
    (hL : Tendsto (fun N => ∑ m ∈ Finset.Icc 1 N, chiM4R m / (m : ℝ)) atTop (𝓝 L)) :
    (3 / 4 : ℝ) ≤ L := by
  let S : ℕ → ℝ := fun N => ∑ m ∈ Finset.Icc 1 N, chiM4R m / (m : ℝ)
  have hS_succ : ∀ m : ℕ, S (m + 1) = S m + chiM4R (m + 1) / ((m + 1 : ℕ) : ℝ) := fun m => by
    simp only [S]
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    ring
  have hstep : ∀ k : ℕ, S (4 * k) ≤ S (4 * (k + 1)) := by
    intro k
    have h4 : S (4 * (k + 1)) = S (4 * k) +
        (1 / ((4 * k + 1 : ℕ) : ℝ) - 1 / ((4 * k + 3 : ℕ) : ℝ)) := by
      rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega,
          hS_succ, hS_succ, hS_succ, hS_succ]
      have c1 : chiM4R (4 * k + 1) = 1 := by unfold chiM4R; rw [show (4 * k + 1) % 4 = 1 by omega]; simp
      have c2 : chiM4R (4 * k + 1 + 1) = 0 := by unfold chiM4R; rw [show (4 * k + 1 + 1) % 4 = 2 by omega]; simp
      have c3 : chiM4R (4 * k + 1 + 1 + 1) = -1 := by unfold chiM4R; rw [show (4 * k + 1 + 1 + 1) % 4 = 3 by omega]; simp
      have c4 : chiM4R (4 * k + 1 + 1 + 1 + 1) = 0 := by unfold chiM4R; rw [show (4 * k + 1 + 1 + 1 + 1) % 4 = 0 by omega]; simp
      rw [c1, c2, c3, c4]
      have e3 : 4 * k + 1 + 1 + 1 = 4 * k + 3 := by omega
      rw [e3]; ring
    rw [h4]
    have hge : 0 ≤ 1 / ((4 * k + 1 : ℕ) : ℝ) - 1 / ((4 * k + 3 : ℕ) : ℝ) := by
      have := one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega : 0 < 4 * k + 1))
        (show ((4 * k + 1 : ℕ) : ℝ) ≤ ((4 * k + 3 : ℕ) : ℝ) by exact_mod_cast (by omega : 4 * k + 1 ≤ 4 * k + 3))
      linarith
    linarith
  have hmono : ∀ k : ℕ, 4 ≤ k → (3 / 4 : ℝ) ≤ S (4 * k) := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
    induction d with
    | zero =>
      have h16 : S 16 = 1 - 1 / 3 + 1 / 5 - 1 / 7 + 1 / 9 - 1 / 11 + 1 / 13 - 1 / 15 := by
        simp only [S]
        rw [show Finset.Icc 1 16 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16} by decide]
        norm_num [chiM4R]
      change (3 / 4 : ℝ) ≤ S 16
      rw [h16]; norm_num
    | succ d ih =>
      exact (ih (by omega)).trans (hstep (4 + d))
  have hsub : Tendsto (fun k => S (4 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) fun b => ⟨b, by omega⟩)
  exact ge_of_tendsto hsub (eventually_atTop.mpr ⟨4, hmono⟩)

lemma L1_chi8R_ge {L : ℝ}
    (hL : Tendsto (fun N => ∑ m ∈ Finset.Icc 1 N, chi8R m / (m : ℝ)) atTop (𝓝 L)) :
    (3 / 5 : ℝ) ≤ L := by
  let S : ℕ → ℝ := fun N => ∑ m ∈ Finset.Icc 1 N, chi8R m / (m : ℝ)
  have hS_succ : ∀ m : ℕ, S (m + 1) = S m + chi8R (m + 1) / ((m + 1 : ℕ) : ℝ) := fun m => by
    simp only [S]
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    ring
  have hstep : ∀ k : ℕ, S (8 * k) ≤ S (8 * (k + 1)) := by
    intro k
    have h8 : S (8 * (k + 1)) = S (8 * k) +
        ((1 / ((8 * k + 1 : ℕ) : ℝ) - 1 / ((8 * k + 3 : ℕ) : ℝ)) -
         (1 / ((8 * k + 5 : ℕ) : ℝ) - 1 / ((8 * k + 7 : ℕ) : ℝ))) := by
      rw [show 8 * (k + 1) = 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega,
          hS_succ, hS_succ, hS_succ, hS_succ, hS_succ, hS_succ, hS_succ, hS_succ]
      have c1 : chi8R (8 * k + 1) = 1 := by unfold chi8R; rw [show (8 * k + 1) % 8 = 1 by omega]; simp
      have c2 : chi8R (8 * k + 1 + 1) = 0 := by unfold chi8R; rw [show (8 * k + 1 + 1) % 8 = 2 by omega]; simp
      have c3 : chi8R (8 * k + 1 + 1 + 1) = -1 := by unfold chi8R; rw [show (8 * k + 1 + 1 + 1) % 8 = 3 by omega]; simp
      have c4 : chi8R (8 * k + 1 + 1 + 1 + 1) = 0 := by unfold chi8R; rw [show (8 * k + 1 + 1 + 1 + 1) % 8 = 4 by omega]; simp
      have c5 : chi8R (8 * k + 1 + 1 + 1 + 1 + 1) = -1 := by unfold chi8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1) % 8 = 5 by omega]; simp
      have c6 : chi8R (8 * k + 1 + 1 + 1 + 1 + 1 + 1) = 0 := by unfold chi8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 6 by omega]; simp
      have c7 : chi8R (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 1 := by unfold chi8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 7 by omega]; simp
      have c8 : chi8R (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 0 := by unfold chi8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 0 by omega]; simp
      rw [c1, c2, c3, c4, c5, c6, c7, c8]
      rw [show 8 * k + 1 + 1 + 1 = 8 * k + 3 by omega,
          show 8 * k + 3 + 1 + 1 = 8 * k + 5 by omega,
          show 8 * k + 5 + 1 + 1 = 8 * k + 7 by omega]
      ring
    rw [h8]
    set m : ℝ := 8 * (k : ℝ)
    have hm : 0 ≤ m := by positivity
    push_cast
    rw [show (1 / (m + 1) - 1 / (m + 3)) - (1 / (m + 5) - 1 / (m + 7)) =
        2 / ((m + 1) * (m + 3)) - 2 / ((m + 5) * (m + 7)) by field_simp; ring]
    have hge := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 < (m + 1) * (m + 3)) (by nlinarith : (m + 1) * (m + 3) ≤ (m + 5) * (m + 7))
    linarith
  have hmono : ∀ k : ℕ, 1 ≤ k → (3 / 5 : ℝ) ≤ S (8 * k) := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = 1 + d := ⟨k - 1, by omega⟩
    induction d with
    | zero =>
      have h8 : S 8 = 1 - 1 / 3 - 1 / 5 + 1 / 7 := by
        simp only [S]
        rw [show Finset.Icc 1 8 = {1,2,3,4,5,6,7,8} by decide]
        norm_num [chi8R]
      change (3 / 5 : ℝ) ≤ S 8
      rw [h8]; norm_num
    | succ d ih =>
      exact (ih (by omega)).trans (hstep (1 + d))
  have hsub : Tendsto (fun k => S (8 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) fun b => ⟨b, by omega⟩)
  exact ge_of_tendsto hsub (eventually_atTop.mpr ⟨1, hmono⟩)

lemma L1_chiM8R_ge {L : ℝ}
    (hL : Tendsto (fun N => ∑ m ∈ Finset.Icc 1 N, chiM8R m / (m : ℝ)) atTop (𝓝 L)) :
    (1 : ℝ) ≤ L := by
  let S : ℕ → ℝ := fun N => ∑ m ∈ Finset.Icc 1 N, chiM8R m / (m : ℝ)
  have hS_succ : ∀ m : ℕ, S (m + 1) = S m + chiM8R (m + 1) / ((m + 1 : ℕ) : ℝ) := fun m => by
    simp only [S]
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
    ring
  have hstep : ∀ k : ℕ, S (8 * k) ≤ S (8 * (k + 1)) := by
    intro k
    have h8 : S (8 * (k + 1)) = S (8 * k) +
        ((1 / ((8 * k + 1 : ℕ) : ℝ) - 1 / ((8 * k + 5 : ℕ) : ℝ)) +
         (1 / ((8 * k + 3 : ℕ) : ℝ) - 1 / ((8 * k + 7 : ℕ) : ℝ))) := by
      rw [show 8 * (k + 1) = 8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega,
          hS_succ, hS_succ, hS_succ, hS_succ, hS_succ, hS_succ, hS_succ, hS_succ]
      have c1 : chiM8R (8 * k + 1) = 1 := by unfold chiM8R; rw [show (8 * k + 1) % 8 = 1 by omega]; simp
      have c2 : chiM8R (8 * k + 1 + 1) = 0 := by unfold chiM8R; rw [show (8 * k + 1 + 1) % 8 = 2 by omega]; simp
      have c3 : chiM8R (8 * k + 1 + 1 + 1) = 1 := by unfold chiM8R; rw [show (8 * k + 1 + 1 + 1) % 8 = 3 by omega]; simp
      have c4 : chiM8R (8 * k + 1 + 1 + 1 + 1) = 0 := by unfold chiM8R; rw [show (8 * k + 1 + 1 + 1 + 1) % 8 = 4 by omega]; simp
      have c5 : chiM8R (8 * k + 1 + 1 + 1 + 1 + 1) = -1 := by unfold chiM8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1) % 8 = 5 by omega]; simp
      have c6 : chiM8R (8 * k + 1 + 1 + 1 + 1 + 1 + 1) = 0 := by unfold chiM8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 6 by omega]; simp
      have c7 : chiM8R (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) = -1 := by unfold chiM8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 7 by omega]; simp
      have c8 : chiM8R (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = 0 := by unfold chiM8R; rw [show (8 * k + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) % 8 = 0 by omega]; simp
      rw [c1, c2, c3, c4, c5, c6, c7, c8]
      rw [show 8 * k + 1 + 1 + 1 = 8 * k + 3 by omega,
          show 8 * k + 3 + 1 + 1 = 8 * k + 5 by omega,
          show 8 * k + 5 + 1 + 1 = 8 * k + 7 by omega]
      ring
    rw [h8]
    have h1 := one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega : 0 < 8 * k + 1))
      (show ((8 * k + 1 : ℕ) : ℝ) ≤ ((8 * k + 5 : ℕ) : ℝ) by exact_mod_cast (by omega : 8 * k + 1 ≤ 8 * k + 5))
    have h2 := one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega : 0 < 8 * k + 3))
      (show ((8 * k + 3 : ℕ) : ℝ) ≤ ((8 * k + 7 : ℕ) : ℝ) by exact_mod_cast (by omega : 8 * k + 3 ≤ 8 * k + 7))
    linarith
  have hmono : ∀ k : ℕ, 2 ≤ k → (1 : ℝ) ≤ S (8 * k) := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
    induction d with
    | zero =>
      have h16 : S 16 = 1 + 1 / 3 - 1 / 5 - 1 / 7 + 1 / 9 + 1 / 11 - 1 / 13 - 1 / 15 := by
        simp only [S]
        rw [show Finset.Icc 1 16 = {1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16} by decide]
        norm_num [chiM8R]
      change (1 : ℝ) ≤ S 16
      rw [h16]; norm_num
    | succ d ih =>
      exact (ih (by omega)).trans (hstep (2 + d))
  have hsub : Tendsto (fun k => S (8 * k)) atTop (𝓝 L) :=
    hL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) fun b => ⟨b, by omega⟩)
  exact ge_of_tendsto hsub (eventually_atTop.mpr ⟨2, hmono⟩)

/- ### 4. Dirichlet hyperbola identity and Mertens (1874) bound for `∑ Λ(d) χ(d) / d` -/

lemma hyperbola_vonMangoldt (f : ℕ → ℝ) (hf_mul : ∀ a b, f (a * b) = f a * f b) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n * (Real.log (n : ℝ) / (n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, (f d * Λ d / (d : ℝ)) *
        (∑ m ∈ Finset.Icc 1 (N / d), f m / (m : ℝ)) := by
  have hlog : ∀ n ∈ Finset.Icc 1 N,
      f n * (Real.log (n : ℝ) / (n : ℝ)) =
        ∑ d ∈ n.divisors, (f d * Λ d / (d : ℝ)) * (f (n / d) / ((n / d : ℕ) : ℝ)) := by
    intro n hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hΛ : Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d :=
      (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
    rw [hΛ, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
    have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hd_dvd) hd_pos
    have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    have hfn : f n = f d * f (n / d) := by conv_lhs => rw [← hmul]; rw [hf_mul]
    rw [hfn, hcast]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hm_ne : ((n / d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    field_simp [hd_ne, hm_ne]
  rw [Finset.sum_congr rfl hlog]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 hp.1.1
    have hd_le_n : d ≤ n := Nat.le_of_dvd hp.1.1 hp.2.1
    exact ⟨⟨hd_pos, le_trans hd_le_n hp.1.2⟩,
      ⟨Nat.div_pos hd_le_n hd_pos, Nat.div_le_div_right hp.1.2⟩⟩
  · intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h1 h2
    have hd_eq : d1 = d2 := congrArg Sigma.fst heq
    have hq_eq : n1 / d1 = n2 / d2 := by
      have := congrArg Sigma.snd heq; simpa using this
    subst hd_eq
    have hn_eq : n1 = n2 := by
      rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, hq_eq]
    subst hn_eq; rfl
  · intro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, ?_⟩, dvd_mul_right d m, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩
      exact le_trans (Nat.mul_le_mul_left d hp.2.2) (Nat.mul_div_le N d)
    · simp [Nat.mul_div_cancel_left m hp.1.1]
  · intro ⟨n, d⟩ _; rfl

lemma psi_div_le_146 {N : ℕ} (hN : 100000 ≤ N) :
    Chebyshev.psi (N : ℝ) ≤ 1.46 * (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpsi := Chebyshev.psi_le hN1
  have hlog4 : Real.log 4 ≤ 1.387 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he387 : (1.472 : ℝ) ≤ Real.exp 0.387 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.387) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hsum : Real.exp 1.387 = Real.exp 1 * Real.exp 0.387 := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsum]; nlinarith
  have htail : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 0.073 * (N : ℝ) := by
    have hN_pos : (0 : ℝ) < N := by linarith
    have hsq_ge : (316 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      have : (100000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    -- Use log(x) ≤ 4 * x^(1/4) ? Simpler: log(N) = 4 * log(N^(1/4)), and for u = sqrt(N) ≥ 316,
    -- log(u) / u ≤ 0.0365 / 2 => actually log(u) ≤ 0.01825 * u? Check at u = 316: log 316 = 5.756, 0.01825 * 316 = 5.767!
    -- Even easier: log(u / 316) ≤ u / 316 - 1, so log u ≤ log 316 + u / 316 - 1 ≤ 5.76 + u/316 - 1 = 4.76 + u/316!
    -- Then 4.76 + u/316 ≤ 0.01825 * u <=> 4.76 ≤ (0.01825 - 1/316) * u = 0.015085 * u; at u = 316: 0.015085 * 316 = 4.767 > 4.76!!
    have hlog316 : Real.log 316 ≤ 5.76 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he5 : (148.41 : ℝ) ≤ Real.exp 5 := by
        have h := pow_le_pow_left₀ (by norm_num) he1.le 5
        rw [← Real.exp_nat_mul] at h
        norm_num at h ⊢; linarith
      have he76 : (2.13 : ℝ) ≤ Real.exp 0.76 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.76) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      have hsum : Real.exp 5.76 = Real.exp 5 * Real.exp 0.76 := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsum]; nlinarith
    have hlog_u : Real.log (Real.sqrt (N : ℝ)) ≤ 4.76 + Real.sqrt (N : ℝ) / 316 := by
      have hu_pos : 0 < Real.sqrt (N : ℝ) := by linarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos (by norm_num : (0 : ℝ) < 316))
      rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
      linarith
    have hlog_N : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
      rw [Real.log_sqrt hN_pos.le]; ring
    have hsq_mul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have hbound_u : 4 * (4.76 + Real.sqrt (N : ℝ) / 316) ≤ 0.073 * Real.sqrt (N : ℝ) := by
      nlinarith
    have hbound_log : 2 * Real.log (N : ℝ) ≤ 0.073 * Real.sqrt (N : ℝ) := by linarith
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  nlinarith

lemma abs_sum_chi_vonMangoldt_div_le (f : ℕ → ℝ) (c B Lmin : ℝ) (hB : 0 ≤ B) (hLmin : 0 < Lmin)
    (hf_mul : ∀ a b, f (a * b) = f a * f b)
    (hf_bd : ∀ n, |f n| ≤ 1) (hf2 : f 2 = 0)
    (hT : ∀ k, |psum f k - c| ≤ B)
    (hL_ge : ∀ L : ℝ, Tendsto (fun N => ∑ m ∈ Finset.Icc 1 N, f m / (m : ℝ)) atTop (𝓝 L) → Lmin ≤ L)
    {N : ℕ} (hN : 100000 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, f d * Λ d / (d : ℝ)| ≤
      ((|psum f 2 - c| + B) * 0.40 + 2 * B * 1.46) / Lmin := by
  obtain ⟨L, hL_tend, hL_tail⟩ := abel_inv_exists_limit f c B hB hT
  have hL_pos : Lmin ≤ L := hL_ge L hL_tend
  have hhyp := hyperbola_vonMangoldt f hf_mul N
  have hsplit : L * (∑ d ∈ Finset.Icc 1 N, f d * Λ d / (d : ℝ)) =
      (∑ n ∈ Finset.Icc 1 N, f n * (Real.log (n : ℝ) / (n : ℝ))) +
        ∑ d ∈ Finset.Icc 1 N, (f d * Λ d / (d : ℝ)) *
          (L - ∑ m ∈ Finset.Icc 1 (N / d), f m / (m : ℝ)) := by
    rw [hhyp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have h1 := sum_chi_log_div_le f c B hB hT hf2 N
  have h2 : |∑ d ∈ Finset.Icc 1 N, (f d * Λ d / (d : ℝ)) *
        (L - ∑ m ∈ Finset.Icc 1 (N / d), f m / (m : ℝ))| ≤ 2 * B * 1.46 := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    calc |∑ d ∈ Finset.Icc 1 N, (f d * Λ d / (d : ℝ)) *
            (L - ∑ m ∈ Finset.Icc 1 (N / d), f m / (m : ℝ))|
        ≤ ∑ d ∈ Finset.Icc 1 N, |(f d * Λ d / (d : ℝ)) *
            (L - ∑ m ∈ Finset.Icc 1 (N / d), f m / (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (2 * B / (N : ℝ)) * Λ d := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_pos hd_pos]
          have htail_d := hL_tail (N / d)
          have hfloor : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
            have hlt : N < d * (N / d + 1) := by
              have h1 := Nat.div_add_mod N d
              have h2 := Nat.mod_lt N (Finset.mem_Icc.mp hd).1
              nlinarith
            rw [div_lt_iff₀ hd_pos]
            have hltR : (N : ℝ) < (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
            linarith
          have htail_bd : 2 * B / (((N / d : ℕ) : ℝ) + 1) ≤ 2 * B * (d : ℝ) / (N : ℝ) := by
            have hinv : 1 / (((N / d : ℕ) : ℝ) + 1) ≤ (d : ℝ) / (N : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hN_pos, one_mul]
              exact (div_lt_iff₀ hd_pos).mp hfloor |>.le |> fun h => by linarith
            calc 2 * B / (((N / d : ℕ) : ℝ) + 1) = (2 * B) * (1 / (((N / d : ℕ) : ℝ) + 1)) := by ring
              _ ≤ (2 * B) * ((d : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_left hinv (by linarith)
              _ = 2 * B * (d : ℝ) / (N : ℝ) := by ring
          have hflam : |f d| * Λ d / (d : ℝ) ≤ Λ d / (d : ℝ) :=
            div_le_div_of_nonneg_right
              (by nlinarith [hf_bd d, ArithmeticFunction.vonMangoldt_nonneg (n := d)]) hd_pos.le
          calc |f d| * Λ d / (d : ℝ) * |L - ∑ m ∈ Finset.Icc 1 (N / d), f m / (m : ℝ)|
              ≤ (Λ d / (d : ℝ)) * (2 * B * (d : ℝ) / (N : ℝ)) :=
                mul_le_mul hflam (htail_d.trans htail_bd) (abs_nonneg _) (by positivity)
            _ = (2 * B / (N : ℝ)) * Λ d := by field_simp [hd_pos.ne', hN_pos.ne']
      _ = (2 * B / (N : ℝ)) * ∑ d ∈ Finset.Icc 1 N, Λ d := by rw [← Finset.mul_sum]
      _ = (2 * B / (N : ℝ)) * Chebyshev.psi (N : ℝ) := by
          congr 1
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          refine Finset.sum_subset (Finset.Icc_subset_Icc_left (b := N) (Nat.zero_le 1)) fun d hd hnot => ?_
          have hd0 : d = 0 := by simp only [Finset.mem_Icc] at hd hnot; omega
          subst hd0; simp
      _ ≤ (2 * B / (N : ℝ)) * (1.46 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (psi_div_le_146 hN) (by positivity)
      _ = 2 * B * 1.46 := by field_simp [hN_pos.ne']
  have hmul_bd : |L * (∑ d ∈ Finset.Icc 1 N, f d * Λ d / (d : ℝ))| ≤
      (|psum f 2 - c| + B) * 0.40 + 2 * B * 1.46 := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [abs_mul, abs_of_pos (lt_of_lt_of_le hLmin hL_pos)] at hmul_bd
  rw [le_div_iff₀ hLmin]
  have h3 : Lmin * |∑ d ∈ Finset.Icc 1 N, f d * Λ d / (d : ℝ)| ≤
      L * |∑ d ∈ Finset.Icc 1 N, f d * Λ d / (d : ℝ)| :=
    mul_le_mul_of_nonneg_right hL_pos (abs_nonneg _)
  linarith

/- ### 5. Principal sum `∑ Λ(d)/d ≥ log N - 1`, prime-power tails, and Mertens mod 8 -/

private lemma sum_log_Icc_ge (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have ih' := ih (by omega)
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff : (N : ℝ) * (Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ)) ≤ 1 := by
        rw [← Real.log_div hN1_pos.ne' hN_pos'.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hN1_pos hN_pos')
        have h2 : ((N + 1 : ℕ) : ℝ) / (N : ℝ) - 1 = 1 / (N : ℝ) := by
          push_cast; field_simp [hN_pos'.ne']; ring
        have h3 : Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 / (N : ℝ) := by linarith
        calc (N : ℝ) * Real.log (((N + 1 : ℕ) : ℝ) / (N : ℝ))
            ≤ (N : ℝ) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left h3 hN_pos'.le
          _ = 1 := by field_simp [hN_pos'.ne']
      push_cast at hdiff ⊢
      have hid : ((N : ℝ) + 1) * Real.log ((N : ℝ) + 1) - ((N : ℝ) + 1) =
          ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)) +
          ((N : ℝ) * (Real.log ((N : ℝ) + 1) - Real.log (N : ℝ)) - 1) +
          Real.log ((N : ℝ) + 1) := by ring
      linarith

private lemma sum_tele_Icc_sub (a d : ℕ) (ha : 1 ≤ a) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc a (a + d - 1), (f n - f (n + 1)) = f a - f (a + d) := by
  induction d with
  | zero =>
    rw [show Finset.Icc a (a + 0 - 1) = ∅ from Finset.Icc_eq_empty (by omega)]
    simp
  | succ d ih =>
    have h1 : Finset.Icc a (a + (d + 1) - 1) = insert (a + d) (Finset.Icc a (a + d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
    rw [show a + (d + 1) = a + d + 1 by omega]
    ring

private lemma sum_abel_Icc (a d : ℕ) (ha : 1 ≤ a) (A g : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc (a + 1) (a + d), (A n - A (n - 1)) * g n =
      A (a + d) * g (a + d) - A a * g a +
        ∑ n ∈ Finset.Icc a (a + d - 1), A n * (g n - g (n + 1)) := by
  induction d with
  | zero =>
    rw [show Finset.Icc (a + 1) (a + 0) = ∅ from Finset.Icc_eq_empty (by omega),
        show Finset.Icc a (a + 0 - 1) = ∅ from Finset.Icc_eq_empty (by omega)]
    simp
  | succ d ih =>
    have h1 : Finset.Icc (a + 1) (a + (d + 1)) = insert (a + d + 1) (Finset.Icc (a + 1) (a + d)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc a (a + (d + 1) - 1) = insert (a + d) (Finset.Icc a (a + d - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        h2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [show a + (d + 1) = a + d + 1 by omega, show a + d + 1 - 1 = a + d by omega]
    ring

lemma sum_vonMangoldt_div_ge (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) - 1 ≤ ∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Step 1: ∑_{n=1}^N log n = ∑_{d=1}^N Λ(d) * ⌊N/d⌋ ≤ N * ∑_{d=1}^N Λ(d) / d
  have hfac : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) ≤ (N : ℝ) * ∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) =
        ∑ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
      have hlog : ∀ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) = ∑ d ∈ n.divisors, Λ d := fun n _ =>
        (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
      rw [Finset.sum_congr rfl hlog]
      have hrew : ∀ d ∈ Finset.Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) = ∑ _m ∈ Finset.Icc 1 (N / d), Λ d :=
        fun d _ => by rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
      · intro ⟨n, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 hp.1.1
        have hd_le : d ≤ n := Nat.le_of_dvd hp.1.1 hp.2.1
        exact ⟨⟨hd_pos, le_trans hd_le hp.1.2⟩, ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hp.1.2⟩⟩
      · intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at h1 h2
        have hd_eq : d1 = d2 := congrArg Sigma.fst heq
        have hq_eq : n1 / d1 = n2 / d2 := by have := congrArg Sigma.snd heq; simpa using this
        subst hd_eq
        have : n1 = n2 := by rw [← Nat.mul_div_cancel' h1.2.1, ← Nat.mul_div_cancel' h2.2.1, hq_eq]
        subst this; rfl
      · intro ⟨d, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        refine ⟨⟨d * m, d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨Nat.mul_pos hp.1.1 hp.2.1, le_trans (Nat.mul_le_mul_left d hp.2.2) (Nat.mul_div_le N d)⟩,
            dvd_mul_right d m, (Nat.mul_pos hp.1.1 hp.2.1).ne'⟩
        · simp [Nat.mul_div_cancel_left m hp.1.1]
      · intro _ _; rfl
    rw [h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast (Nat.div_mul_le_self N d)
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := d)
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hq_le hΛ
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hstirling := sum_log_Icc_ge N hN
  rw [show Real.log (N : ℝ) - 1 = ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)) / (N : ℝ) by
        field_simp [hN_pos.ne']]
  rw [div_le_iff₀ hN_pos]
  linarith

lemma sum_even_vonMangoldt_div_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (if Even n then Λ n / (n : ℝ) else 0) ≤ 0.70 := by
  let K := Nat.log 2 N
  have hsub : (Finset.Icc 1 N).filter (fun n => Even n ∧ Λ n ≠ 0) ⊆
      (Finset.Icc 1 K).image (fun k => 2 ^ k) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hn ⊢
    rcases ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2 with ⟨p, k, hp_pr, hk_pos, rfl⟩
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp_pr
    have hp2 : p = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_nat).mp
        (Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp hn.2.1))).symm
    subst hp2
    exact ⟨k, ⟨hk_pos, Nat.le_log_of_pow_le (by decide) hn.1.2⟩, rfl⟩
  have hrew : ∑ n ∈ Finset.Icc 1 N, (if Even n then Λ n / (n : ℝ) else 0) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Even n ∧ Λ n ≠ 0), Λ n / (n : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases he : Even n
    · by_cases hL : Λ n = 0 <;> simp [he, hL]
    · simp [he]
  rw [hrew]
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Even n ∧ Λ n ≠ 0), Λ n / (n : ℝ)
      ≤ ∑ n ∈ (Finset.Icc 1 K).image (fun k => 2 ^ k), Λ n / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ = ∑ k ∈ Finset.Icc 1 K, Real.log 2 / (2 : ℝ) ^ k := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.pow_right_injective (by decide : 2 ≤ 2) h)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
        rw [ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
            ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        push_cast; rfl
    _ = Real.log 2 * ∑ k ∈ Finset.Icc 1 K, ((1 / 2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ Real.log 2 * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
        have hgeom : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, ((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ M := by
          intro M; induction M with
          | zero => simp
          | succ M ih =>
            rw [show Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp), ih]
            ring
        rw [hgeom K]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
    _ ≤ 0.70 := by
        rw [mul_one, Real.log_le_iff_le_exp (by norm_num)]
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.70) 5
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith

lemma sum_nonprime_mod8_five_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (if n % 8 = 5 ∧ ¬ n.Prime then Λ n / (n : ℝ) else 0) ≤ 0.25 := by
  let S := (Finset.Icc 1 N).filter (fun n => n % 8 = 5 ∧ ¬ n.Prime ∧ Λ n ≠ 0)
  have hrew : ∑ n ∈ Finset.Icc 1 N, (if n % 8 = 5 ∧ ¬ n.Prime then Λ n / (n : ℝ) else 0) =
      ∑ n ∈ S, Λ n / (n : ℝ) := by
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : n % 8 = 5 ∧ ¬ n.Prime
    · by_cases h2 : Λ n = 0 <;> simp [h1.1, h1.2, h2]
    · have hnot : ¬ (n % 8 = 5 ∧ ¬ n.Prime ∧ Λ n ≠ 0) := fun h => h1 ⟨h.1, h.2.1⟩
      rw [if_neg h1, if_neg hnot]
  rw [hrew]
  let K := Nat.log 2 N + 3
  have hsub : S ⊆ ((Finset.Icc 5 N) ×ˢ (Finset.Icc 3 K)).image (fun pk => pk.1 ^ pk.2) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_product] at hn ⊢
    rcases ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hn.2.2.2 with ⟨p, k, hp_pr, hk_pos, rfl⟩
    have hp_nat : p.Prime := Nat.prime_iff.mpr hp_pr
    have hk_ne1 : k ≠ 1 := fun h => by
      subst h; simp only [pow_one] at hn; exact hn.2.2.1 hp_nat
    have hk_ne2 : k ≠ 2 := by
      intro h; subst h
      have hodd : p % 2 = 1 := by
        by_contra h2
        have hp2 : p = 2 * (p / 2) := by omega
        have hsq4 : p ^ 2 = 4 * (p / 2) ^ 2 := by (conv_lhs => rw [hp2]); ring
        have : p ^ 2 % 8 = 0 ∨ p ^ 2 % 8 = 4 := by rw [hsq4]; omega
        omega
      have hsq : p ^ 2 % 8 = 1 := by
        have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
        rw [Nat.pow_mod]
        have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases this with h | h | h | h <;> rw [h]
      omega
    have hk3 : 3 ≤ k := by omega
    have hp_ge5 : 5 ≤ p := by
      by_contra hlt; push Not at hlt
      have hp4 : p ≠ 4 := fun h => by subst h; exact absurd hp_nat (by decide)
      have hp23 : p = 2 ∨ p = 3 := by have := hp_nat.two_le; omega
      rcases hp23 with rfl | rfl
      · have : 2 ^ k % 8 = 0 := by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
          rw [pow_add]; omega
        omega
      · have h3 : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
          clear hn hk_pos hk_ne1 hk_ne2 hk3 hp_nat hp_pr hp4 hlt
          induction k with
          | zero => left; rfl
          | succ m ihm =>
            rw [pow_succ, Nat.mul_mod]
            rcases ihm with h | h <;> rw [h] <;> decide
        omega
    have hp_leN : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hn.1.2
    have hk_leK : k ≤ K := by
      have h2k : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left (by omega : 2 ≤ p) k) hn.1.2
      have := Nat.le_log_of_pow_le (by decide : 1 < 2) h2k
      omega
    exact ⟨(p, k), ⟨⟨hp_ge5, hp_leN⟩, ⟨hk3, hk_leK⟩⟩, rfl⟩
  have hbd1 : ∑ n ∈ S, Λ n / (n : ℝ) ≤
      ∑ pk ∈ (Finset.Icc 5 N) ×ˢ (Finset.Icc 3 K), Real.log (pk.1 : ℝ) / (pk.1 : ℝ) ^ pk.2 := by
    have hstep1 : ∑ n ∈ S, Λ n / (n : ℝ) ≤
        ∑ n ∈ ((Finset.Icc 5 N) ×ˢ (Finset.Icc 3 K)).image (fun pk => pk.1 ^ pk.2),
          Λ n / (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hstep2 : ∑ n ∈ ((Finset.Icc 5 N) ×ˢ (Finset.Icc 3 K)).image (fun pk => pk.1 ^ pk.2),
          Λ n / (n : ℝ) ≤
        ∑ pk ∈ (Finset.Icc 5 N) ×ˢ (Finset.Icc 3 K), Λ (pk.1 ^ pk.2) / ((pk.1 ^ pk.2 : ℕ) : ℝ) :=
      Finset.sum_image_le_of_nonneg fun _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    refine (hstep1.trans hstep2).trans (Finset.sum_le_sum fun pk hpk => ?_)
    have hk3 : 3 ≤ pk.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpk).2).1
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega)]
    push_cast
    exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (by positivity)
  have hbd2 : ∑ pk ∈ (Finset.Icc 5 N) ×ˢ (Finset.Icc 3 K), Real.log (pk.1 : ℝ) / (pk.1 : ℝ) ^ pk.2 ≤
      ∑ p ∈ Finset.Icc 5 N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp5 : 5 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hp_ge5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hgeom : ∑ k ∈ Finset.Icc 3 K, ((p : ℝ) ^ k)⁻¹ ≤ 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
      have hsub_g : ∀ M : ℕ, 2 ≤ M →
          ∑ k ∈ Finset.Icc 3 M, ((p : ℝ) ^ k)⁻¹ =
            (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) * (1 - 1 / (p : ℝ) ^ (M - 2)) := by
        intro M hM
        obtain ⟨d, rfl⟩ : ∃ d, M = 2 + d := ⟨M - 2, by omega⟩
        induction d with
        | zero =>
          rw [show Finset.Icc 3 (2 + 0) = ∅ from Finset.Icc_eq_empty (by omega)]
          simp
        | succ d ih =>
          rw [show Finset.Icc 3 (2 + (d + 1)) = insert (d + 3) (Finset.Icc 3 (2 + d)) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp; omega), ih (by omega)]
          have h1 : 2 + d - 2 = d := by omega
          have h2 : 2 + (d + 1) - 2 = d + 1 := by omega
          rw [h1, h2, show d + 3 = d + 1 + 2 by omega, pow_add, pow_succ]
          have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hp_ne, hpm1]
          ring
      rw [hsub_g K (by omega)]
      have hnn : 0 ≤ 1 / (p : ℝ) ^ (K - 2) := by positivity
      have hpos_f : 0 ≤ 1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1)) := by
        have : 0 < (p : ℝ) - 1 := by linarith
        positivity
      nlinarith
    have hlog_le : Real.log (p : ℝ) ≤ (p : ℝ) - 1 := Real.log_le_sub_one_of_pos hp_pos
    calc ∑ k ∈ Finset.Icc 3 K, Real.log (p : ℝ) / (p : ℝ) ^ k
        = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 3 K, ((p : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => div_eq_mul_inv _ _
      _ ≤ ((p : ℝ) - 1) * (1 / ((p : ℝ) ^ 2 * ((p : ℝ) - 1))) :=
          mul_le_mul hlog_le hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by linarith)
      _ = 1 / (p : ℝ) ^ 2 := by
          have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hp_pos.ne', hpm1]
      _ ≤ 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) := by
          have hpm1 : 0 < (p : ℝ) - 1 := by linarith
          rw [show 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * (p : ℝ)) by
                field_simp [hp_pos.ne', hpm1.ne']; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htele : ∑ p ∈ Finset.Icc 5 N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 0.25 := by
    by_cases hN5 : N < 5
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
    · have hval := sum_tele_Icc_sub 5 (N - 4) (by omega) (fun n => 1 / ((n : ℝ) - 1))
      have heq1 : 5 + (N - 4) - 1 = N := by omega
      have hrew : ∑ p ∈ Finset.Icc 5 N, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) =
          ∑ n ∈ Finset.Icc 5 (5 + (N - 4) - 1), (1 / ((n : ℝ) - 1) - 1 / (((n + 1 : ℕ) : ℝ) - 1)) := by
        rw [heq1]
        refine Finset.sum_congr rfl fun n _ => by push_cast; ring
      rw [hrew, hval]
      have h4 : (1 / ((5 : ℝ) - 1) : ℝ) = 0.25 := by norm_num
      have hnn : 0 ≤ 1 / (((5 + (N - 4) : ℕ) : ℝ) - 1) := by
        have : (1 : ℝ) < ((5 + (N - 4) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 5 + (N - 4))
        exact div_nonneg zero_le_one (by linarith)
      linarith
  exact (hbd1.trans hbd2).trans htele

def S5 (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), Real.log (p : ℝ) / (p : ℝ)

lemma S5_ge (N : ℕ) (hN : 1 ≤ N) :
    (1 / 4 : ℝ) * Real.log (N : ℝ) - 3.70 ≤ S5 N := by
  by_cases hbig : 100000 ≤ N
  · have hprin := sum_vonMangoldt_div_ge N hN
    have hm4 := abs_sum_chi_vonMangoldt_div_le chiM4R (1 / 2) (1 / 2) (3 / 4) (by norm_num) (by norm_num)
      chiM4R_mul abs_chiM4R_le_one (by unfold chiM4R; norm_num) shifted_psum_chiM4R
      (fun _ h => L1_chiM4R_ge h) hbig
    have h8 := abs_sum_chi_vonMangoldt_div_le chi8R 0 1 (3 / 5) (by norm_num) (by norm_num)
      chi8R_mul abs_chi8R_le_one (by unfold chi8R; norm_num) shifted_psum_chi8R
      (fun _ h => L1_chi8R_ge h) hbig
    have hm8 := abs_sum_chi_vonMangoldt_div_le chiM8R 1 1 1 (by norm_num) (by norm_num)
      chiM8R_mul abs_chiM8R_le_one (by unfold chiM8R; norm_num) shifted_psum_chiM8R
      (fun _ h => L1_chiM8R_ge h) hbig
    have hp2_m4 : |psum chiM4R 2 - 1 / 2| = 1 / 2 := by rw [psum_chiM4R]; norm_num
    have hp2_8 : |psum chi8R 2 - 0| = 1 := by rw [psum_chi8R]; norm_num
    have hp2_m8 : |psum chiM8R 2 - 1| = 0 := by rw [psum_chiM8R]; norm_num
    rw [hp2_m4] at hm4; rw [hp2_8] at h8; rw [hp2_m8] at hm8
    have heven := sum_even_vonMangoldt_div_le N
    have hnp := sum_nonprime_mod8_five_le N
    -- Identity: S5 N = (1/4)*(∑ Λ/d + ∑ χm4 Λ/d - ∑ χ8 Λ/d - ∑ χm8 Λ/d) - (1/4)*even - nonprime
    have hid : S5 N =
        (1 / 4 : ℝ) * ((∑ d ∈ Finset.Icc 1 N, Λ d / (d : ℝ)) +
          (∑ d ∈ Finset.Icc 1 N, chiM4R d * Λ d / (d : ℝ)) -
          (∑ d ∈ Finset.Icc 1 N, chi8R d * Λ d / (d : ℝ)) -
          (∑ d ∈ Finset.Icc 1 N, chiM8R d * Λ d / (d : ℝ))) -
        (1 / 4 : ℝ) * (∑ d ∈ Finset.Icc 1 N, if Even d then Λ d / (d : ℝ) else 0) -
        (∑ d ∈ Finset.Icc 1 N, if d % 8 = 5 ∧ ¬ d.Prime then Λ d / (d : ℝ) else 0) := by
      unfold S5
      rw [Finset.sum_filter]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hmod4 : d % 4 = (d % 8) % 4 := by omega
      have hmod2 : d % 2 = (d % 8) % 2 := by omega
      have hlt : d % 8 < 8 := Nat.mod_lt d (by decide)
      unfold chiM4R chi8R chiM8R
      rw [hmod4]
      simp only [Nat.even_iff, hmod2]
      by_cases hp : d.Prime
      · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        interval_cases (d % 8) <;> (simp [hp]; try ring)
      · interval_cases (d % 8) <;> (simp [hp]; try ring)
    rw [abs_le] at hm4 h8 hm8
    linarith only [hid, hprin, hm4.1, h8.2, hm8.2, heven, hnp]
  · push Not at hbig
    have hS_nn : 0 ≤ S5 N := Finset.sum_nonneg fun p hp =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)) (Nat.cast_nonneg p)
    have hlog_le : Real.log (N : ℝ) ≤ 12 := by
      rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hN)]
      have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he12 : (2.718 : ℝ) ^ 12 ≤ Real.exp 12 := by
        have h := pow_le_pow_left₀ (by norm_num) he1 12
        rwa [← Real.exp_nat_mul, show ((12 : ℕ) : ℝ) * 1 = 12 by norm_num] at h
      have hN_le : (N : ℝ) ≤ 100000 := by exact_mod_cast hbig.le
      have hnum : (100000 : ℝ) ≤ (2.718 : ℝ) ^ 12 := by norm_num
      linarith
    linarith

/- ### 6. Explicit base at `P₀ = 200` (13 primes) and zero-integral discrete Abel summation -/

private lemma filter_200_eq :
    (Finset.Icc 1 200).filter (fun p => p.Prime ∧ p % 8 = 5) =
      {5, 13, 29, 37, 53, 61, 101, 109, 149, 157, 173, 181, 197} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp, h5⟩
    have hq : p / 8 ≤ 24 := by omega
    have hpeq : p = 8 * (p / 8) + 5 := by omega
    interval_cases hdiv : p / 8
    all_goals
      norm_num at hpeq
      subst hpeq
      first | (simp; done) | (exfalso; norm_num at hp)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    all_goals exact ⟨by omega, by norm_num, by omega⟩

private lemma sum_inv_200_ge :
    (0.422 : ℝ) ≤ ∑ p ∈ (Finset.Icc (1 : ℕ) 200).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹ := by
  rw [filter_200_eq]
  norm_num [Finset.sum_insert, Finset.sum_singleton]

private lemma S5_200_le : S5 200 ≤ 1.31 := by
  unfold S5
  rw [filter_200_eq]
  have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_nat : ∀ (n k : ℕ), 0 < n → (n : ℝ) ≤ (2.718 : ℝ) ^ k → Real.log (n : ℝ) ≤ (k : ℝ) := by
    intro n k hn hle
    rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr hn)]
    have hpow := pow_le_pow_left₀ (by norm_num) he1 k
    rw [← Real.exp_nat_mul, mul_one] at hpow
    linarith
  have l5 : Real.log (5 : ℝ) ≤ 2 := by simpa using hlog_nat 5 2 (by decide) (by norm_num)
  have l13 : Real.log (13 : ℝ) ≤ 3 := by simpa using hlog_nat 13 3 (by decide) (by norm_num)
  have l29 : Real.log (29 : ℝ) ≤ 4 := by simpa using hlog_nat 29 4 (by decide) (by norm_num)
  have l37 : Real.log (37 : ℝ) ≤ 4 := by simpa using hlog_nat 37 4 (by decide) (by norm_num)
  have l53 : Real.log (53 : ℝ) ≤ 4 := by simpa using hlog_nat 53 4 (by decide) (by norm_num)
  have l61 : Real.log (61 : ℝ) ≤ 5 := by simpa using hlog_nat 61 5 (by decide) (by norm_num)
  have l101 : Real.log (101 : ℝ) ≤ 5 := by simpa using hlog_nat 101 5 (by decide) (by norm_num)
  have l109 : Real.log (109 : ℝ) ≤ 5 := by simpa using hlog_nat 109 5 (by decide) (by norm_num)
  have l149 : Real.log (149 : ℝ) ≤ 6 := by simpa using hlog_nat 149 6 (by decide) (by norm_num)
  have l157 : Real.log (157 : ℝ) ≤ 6 := by simpa using hlog_nat 157 6 (by decide) (by norm_num)
  have l173 : Real.log (173 : ℝ) ≤ 6 := by simpa using hlog_nat 173 6 (by decide) (by norm_num)
  have l181 : Real.log (181 : ℝ) ≤ 6 := by simpa using hlog_nat 181 6 (by decide) (by norm_num)
  have l197 : Real.log (197 : ℝ) ≤ 6 := by simpa using hlog_nat 197 6 (by decide) (by norm_num)
  norm_num [Finset.sum_insert, Finset.sum_singleton]
  linarith

private lemma log_200_bounds :
    (5.25 : ℝ) ≤ Real.log 200 ∧ Real.log 200 ≤ 5.30 ∧ Real.log (Real.log 200) ≤ 1.67 := by
  have he1_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h5_lo : (148.413 : ℝ) ≤ Real.exp 5 := by
    have h := pow_le_pow_left₀ (by norm_num) he1_lo.le 5
    rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
  have h5_hi : Real.exp 5 ≤ 148.414 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi.le 5
    rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
  have hlo : (5.25 : ℝ) ≤ Real.log 200 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have he25 : Real.exp 0.25 ≤ 1.29 := by
      have h4 : (Real.exp 0.25) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      have hp := Real.exp_pos 0.25
      nlinarith [pow_nonneg hp.le 2, pow_nonneg hp.le 3]
    have h525 : Real.exp 5.25 = Real.exp 5 * Real.exp 0.25 := by rw [← Real.exp_add]; congr 1; norm_num
    rw [h525]; nlinarith [Real.exp_pos 5, Real.exp_pos 0.25]
  have hhi : Real.log 200 ≤ 5.30 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he30 : (1.349 : ℝ) ≤ Real.exp 0.30 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.30) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have h530 : Real.exp 5.30 = Real.exp 5 * Real.exp 0.30 := by rw [← Real.exp_add]; congr 1; norm_num
    rw [h530]; nlinarith
  have hll : Real.log (Real.log 200) ≤ 1.67 := by
    refine (Real.log_le_log (by linarith) hhi).trans ?_
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he67 : (1.952 : ℝ) ≤ Real.exp 0.67 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.67) 5
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have h167 : Real.exp 1.67 = Real.exp 1 * Real.exp 0.67 := by rw [← Real.exp_add]; congr 1; norm_num
    rw [h167]; nlinarith
  exact ⟨hlo, hhi, hll⟩

lemma mertens_mod8_five_nat_ge (N : ℕ) (hN : 200 ≤ N) :
    (1 / 4 : ℝ) * Real.log (Real.log (N : ℝ)) - 0.705 ≤
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹ := by
  have hsplit : ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹ =
      (∑ p ∈ (Finset.Icc (1 : ℕ) 200).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹) +
        ∑ n ∈ Finset.Icc 201 N, (S5 n - S5 (n - 1)) / Real.log (n : ℝ) := by
    have hsub : (Finset.Icc (1 : ℕ) 200).filter (fun p => p.Prime ∧ p % 8 = 5) ⊆
        (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hN)
    rw [← Finset.sum_sdiff hsub, add_comm]
    refine congrArg ((∑ p ∈ (Finset.Icc (1 : ℕ) 200).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹) + ·) ?_
    have hsdiff : (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % 8 = 5) \
        (Finset.Icc (1 : ℕ) 200).filter (fun p => p.Prime ∧ p % 8 = 5) =
        (Finset.Icc 201 N).filter (fun p => p.Prime ∧ p % 8 = 5) := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hp, h5⟩, hnot⟩
        refine ⟨⟨?_, h2⟩, hp, h5⟩
        by_contra hlt; exact hnot ⟨⟨h1, by omega⟩, hp, h5⟩
      · rintro ⟨⟨h1, h2⟩, hp, h5⟩
        exact ⟨⟨⟨by omega, h2⟩, hp, h5⟩, fun h => by omega⟩
    rw [hsdiff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn201 : 201 ≤ n := (Finset.mem_Icc.mp hn).1
    have hS_step : S5 n - S5 (n - 1) =
        if n.Prime ∧ n % 8 = 5 then Real.log (n : ℝ) / (n : ℝ) else 0 := by
      unfold S5
      have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.filter_insert]
      by_cases hcond : n.Prime ∧ n % 8 = 5
      · rw [if_pos hcond, Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), if_pos hcond]; ring
      · rw [if_neg hcond, if_neg hcond, sub_self]
    rw [hS_step]
    split_ifs
    · have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hlog_ne]
    · simp
  have habel : ∑ n ∈ Finset.Icc 201 N, (S5 n - S5 (n - 1)) / Real.log (n : ℝ) =
      S5 N / Real.log (N : ℝ) - S5 200 / Real.log 200 +
        ∑ n ∈ Finset.Icc 200 (N - 1), S5 n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have h := sum_abel_Icc 200 (N - 200) (by omega) S5 (fun n => 1 / Real.log (n : ℝ))
    have heq : 200 + (N - 200) = N := by omega
    rw [heq] at h
    have hlhs : ∑ n ∈ Finset.Icc 201 N, (S5 n - S5 (n - 1)) / Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc (200 + 1) N, (S5 n - S5 (n - 1)) * (1 / Real.log (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hlhs, h]
    push_cast
    ring
  have hN_log_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hS5N := S5_ge N (by omega)
  have htermN : (1 / 4 : ℝ) - 3.70 / Real.log (N : ℝ) ≤ S5 N / Real.log (N : ℝ) := by
    rw [show (1 / 4 : ℝ) - 3.70 / Real.log (N : ℝ) = ((1 / 4 : ℝ) * Real.log (N : ℝ) - 3.70) / Real.log (N : ℝ) by
          field_simp [hN_log_pos.ne']]
    exact div_le_div_of_nonneg_right hS5N hN_log_pos.le
  have habel_low : (1 / 4 : ℝ) * (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 200)) - 0.001 +
        3.70 * (1 / Real.log (N : ℝ) - 1 / Real.log 200) ≤
      ∑ n ∈ Finset.Icc 200 (N - 1), S5 n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    have hstep1 : ∑ n ∈ Finset.Icc 200 (N - 1),
          ((1 / 4 : ℝ) * Real.log (n : ℝ) - 3.70) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        ∑ n ∈ Finset.Icc 200 (N - 1), S5 n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn200 : 200 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n ≤ n + 1))
      have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
        have := one_div_le_one_div_of_le hlog_pos hlog_le; linarith
      exact mul_le_mul_of_nonneg_right (S5_ge n (by omega)) hdiff_nn
    have hsplit_s : ∑ n ∈ Finset.Icc 200 (N - 1),
          ((1 / 4 : ℝ) * Real.log (n : ℝ) - 3.70) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (1 / 4 : ℝ) * (∑ n ∈ Finset.Icc 200 (N - 1), (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ))) -
          3.70 * (∑ n ∈ Finset.Icc 200 (N - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn200 : 200 ≤ n := (Finset.mem_Icc.mp hn).1
      have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hlog_ne]
    have htele_inv : ∑ n ∈ Finset.Icc 200 (N - 1), (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        1 / Real.log 200 - 1 / Real.log (N : ℝ) := by
      have h := sum_tele_Icc_sub 200 (N - 200) (by omega) (fun n => 1 / Real.log (n : ℝ))
      rw [show 200 + (N - 200) = N by omega] at h
      simpa using h
    have htele_ll : Real.log (Real.log (N : ℝ)) - Real.log (Real.log 200) - 0.004 ≤
        ∑ n ∈ Finset.Icc 200 (N - 1), (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) := by
      have hsum_ll : Real.log (Real.log (N : ℝ)) - Real.log (Real.log 200) =
          ∑ n ∈ Finset.Icc 200 (N - 1), (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) := by
        have h := sum_tele_Icc_sub 200 (N - 200) (by omega) (fun n => -Real.log (Real.log (n : ℝ)))
        rw [show 200 + (N - 200) = N by omega] at h
        have h2 : ∑ n ∈ Finset.Icc 200 (N - 1), (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
            ∑ n ∈ Finset.Icc 200 (N - 1), (-Real.log (Real.log (n : ℝ)) - -Real.log (Real.log ((n + 1 : ℕ) : ℝ))) :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h2, h]; push_cast; ring
      have htele_err : ∑ n ∈ Finset.Icc 200 (N - 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤ 1 / 199 := by
        have h := sum_tele_Icc_sub 200 (N - 200) (by omega) (fun n => 1 / ((n : ℝ) - 1))
        rw [show 200 + (N - 200) = N by omega] at h
        have hrew : ∑ n ∈ Finset.Icc 200 (N - 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            ∑ n ∈ Finset.Icc 200 (N - 1), (1 / ((n : ℝ) - 1) - 1 / (((n + 1 : ℕ) : ℝ) - 1)) :=
          Finset.sum_congr rfl fun _ _ => by push_cast; ring
        rw [hrew, h]
        have h199 : (1 / ((200 : ℝ) - 1) : ℝ) = 1 / 199 := by norm_num
        have hnn : 0 ≤ 1 / ((N : ℝ) - 1) := by
          have : (200 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_nonneg zero_le_one (by linarith)
        push_cast; linarith
      have hterm_diff : ∀ n ∈ Finset.Icc 200 (N - 1),
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
            (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
            (1 / 25 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
        intro n hn
        have hn200 : 200 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        set x := Real.log (n : ℝ)
        set y := Real.log ((n + 1 : ℕ) : ℝ)
        have hx_ge : (5 : ℝ) ≤ x := by
          have : Real.log 200 ≤ x := Real.log_le_log (by norm_num) (by exact_mod_cast hn200)
          linarith [log_200_bounds.1]
        have hxy : x ≤ y := Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
        have hy_pos : 0 < y := by linarith
        have hx_pos : 0 < x := by linarith
        have hlog_yx : Real.log y - Real.log x ≤ (y - x) / x := by
          rw [← Real.log_div hy_pos.ne' hx_pos.ne']
          have := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
          have h1 : y / x - 1 = (y - x) / x := by field_simp [hx_pos.ne']
          linarith
        have hyx_le : y - x ≤ 1 / (n : ℝ) := by
          rw [show y - x = Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) from (Real.log_div hn1_pos.ne' hn_pos.ne').symm]
          have := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
          have h1 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
            push_cast; field_simp [hn_pos.ne']; ring
          linarith
        have hdiff_id : (y - x) / x - (1 - x / y) = (y - x) ^ 2 / (x * y) := by
          field_simp [hx_pos.ne', hy_pos.ne']
        have hsq_le : (y - x) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith : 0 ≤ y - x) hyx_le 2
          simpa [one_div, inv_pow] using this
        have hxy25 : (25 : ℝ) ≤ x * y := by nlinarith
        have h1 : (y - x) ^ 2 / (x * y) ≤ (1 / (n : ℝ) ^ 2) / 25 :=
          div_le_div₀ (by positivity) hsq_le (by norm_num) hxy25
        have h2 : 1 / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
          have hn200R : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn200
          have hnm1 : 0 < (n : ℝ) - 1 := by linarith
          rw [show 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) by
                field_simp [hn_pos.ne', hnm1.ne']; ring]
          exact one_div_le_one_div_of_le (mul_pos hnm1 hn_pos) (by nlinarith)
        linarith
      have hdiff_sum : (Real.log (Real.log (N : ℝ)) - Real.log (Real.log 200)) -
          ∑ n ∈ Finset.Icc 200 (N - 1), (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
          (1 / 25 : ℝ) * (1 / 199) := by
        rw [hsum_ll, ← Finset.sum_sub_distrib]
        calc ∑ n ∈ Finset.Icc 200 (N - 1),
              ((Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) -
                (1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ)))
            ≤ ∑ n ∈ Finset.Icc 200 (N - 1), (1 / 25 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
              Finset.sum_le_sum hterm_diff
          _ = (1 / 25 : ℝ) * ∑ n ∈ Finset.Icc 200 (N - 1), (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (1 / 25 : ℝ) * (1 / 199) := mul_le_mul_of_nonneg_left htele_err (by norm_num)
      linarith
    linarith [hstep1, hsplit_s, htele_inv, htele_ll]
  have h200_inv := sum_inv_200_ge
  have h200_S := S5_200_le
  have h200_b := log_200_bounds
  have hdiv_le : (S5 200 + 3.70) / Real.log 200 ≤ (1.31 + 3.70) / 5.25 :=
    div_le_div₀ (by norm_num) (by linarith) (by norm_num) h200_b.1
  have hdiv_split : S5 200 / Real.log 200 + 3.70 / Real.log 200 = (S5 200 + 3.70) / Real.log 200 := by
    rw [add_div]
  have hmul1 : (3.70 : ℝ) * (1 / Real.log (N : ℝ) - 1 / Real.log 200) =
      3.70 / Real.log (N : ℝ) - 3.70 / Real.log 200 := by ring
  linarith [hsplit, habel, htermN, habel_low, h200_inv, h200_b.2.2, hdiv_le, hdiv_split, hmul1]

theorem mertens_mod8_five_ge (Y : ℝ) (hY : 200 ≤ Y) :
    (1 / 4 : ℝ) * Real.log (Real.log Y) - 0.71 ≤
      ∑ p ∈ (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5), (p : ℝ)⁻¹ := by
  have hY_pos : 0 < Y := by linarith
  have hfl_ge : 200 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnat := mertens_mod8_five_nat_ge ⌊Y⌋₊ hfl_ge
  have hset_eq : (Finset.range (⌊Y⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 8 = 5) =
      (Finset.Icc 1 ⌊Y⌋₊).filter (fun p => p.Prime ∧ p % 8 = 5) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · intro ⟨h1, hp, h5⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp h1⟩, hp, h5⟩
    · intro ⟨⟨_, h2⟩, hp, h5⟩; exact ⟨Nat.lt_succ_of_le h2, hp, h5⟩
  rw [hset_eq]
  have hll_diff : Real.log (Real.log Y) - Real.log (Real.log (⌊Y⌋₊ : ℝ)) ≤ 0.02 := by
    have hfl_gt : Y - 1 < (⌊Y⌋₊ : ℝ) := Nat.sub_one_lt_floor Y
    have hlog_fl : (5.25 : ℝ) ≤ Real.log (⌊Y⌋₊ : ℝ) := by
      have : Real.log 200 ≤ Real.log (⌊Y⌋₊ : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hfl_ge)
      linarith [log_200_bounds.1]
    have hlog_fl_pos : 0 < Real.log (⌊Y⌋₊ : ℝ) := by linarith
    have hlog_Y_pos : 0 < Real.log Y := lt_of_lt_of_le hlog_fl_pos
      (Real.log_le_log hfl_pos (Nat.floor_le hY_pos.le))
    have hlog_diff : Real.log Y - Real.log (⌊Y⌋₊ : ℝ) ≤ 1 / 199 := by
      rw [← Real.log_div hY_pos.ne' hfl_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hY_pos hfl_pos)
      have h2 : Y / (⌊Y⌋₊ : ℝ) - 1 ≤ 1 / 199 := by
        rw [div_sub_one hfl_pos.ne', div_le_div_iff₀ hfl_pos (by norm_num)]
        have : (200 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hfl_ge
        linarith
      linarith
    rw [← Real.log_div hlog_Y_pos.ne' hlog_fl_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_Y_pos hlog_fl_pos)
    have h2 : Real.log Y / Real.log (⌊Y⌋₊ : ℝ) - 1 ≤ (1 / 199) / 5.25 := by
      rw [div_sub_one hlog_fl_pos.ne']
      exact div_le_div₀ (by norm_num) hlog_diff (by norm_num) hlog_fl
    linarith
  linarith

end

end MertensMod8

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R1_H2_R1_H2_R1_H2_R1.H3 :=
  MertensMod8.mertens_mod8_five_ge
