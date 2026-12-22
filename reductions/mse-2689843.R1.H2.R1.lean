import OMAReductions.R_mse_2689843_R1
import Mathlib

-- Reduction mse-2689843.R1.H2.R1 of Graham's Boole-map orbit problem
-- (x_{n+1} = x_n - 1/x_n, x_0 = 2; integer pair T(a, b) = (a^2 - b^2, a * b)).
-- Proves unconditionally:
--   1. Complete arithmetic and modular tower (IsCoprime a_n b_n, |a_n| >= 3, |b_{n+1}| >= 3*|b_n|,
--      b_n % 4 = 2, a_n % 8 = 5, a_n % 24 = 13, pairwise coprime numerators, modular tower
--      a_{m+k} == a_m^(2^k) [ZMOD b_m^2], and strict injectivity of x_n);
--   2. Exact Gaussian/Pythagorean norm identities a_{n+1}^2 + 4*b_{n+1}^2 = (a_n^2 + b_n^2)^2 and
--      N_{n+1} = N_n^2 - 3*a_n^2*b_n^2 in [N_n^2/4, N_n^2);
--   3. Exact telescoping conservation laws (sum 1/x_n^2 = 2N + x_N^2 - 4, sum 1/x_n = 2 - x_N,
--      sum (1/x_n^4 - 4*x_n^2) = 2N + x_N^4 + 4*x_N^2 - 32), unconditional null-recurrence
--      sufficiency (zero lower return density -> R1.H2), and unconditional escape from x^2 >= 1/2;
--   4. Exact 4-way equivalences of OMA.R_mse_2689843_R1.H2 with positive-numerator runs, near-zero
--      rational hits, coprime factor ratio |a_n - b_n| vs |a_n + b_n|, and pure polynomial norm
--      ratio K*a_n^2*b_n^2 < (a_n^2 + b_n^2)^2;
--   5. Canonical-height reduction splitting into H1 (general canonical-height convergence and
--      zero-defect-to-norm-ratio theorem for all integer orbits with 5 <= a_0^2 + b_0^2) and
--      H2 (exact canonical-height zero-defect reformulation for (2, 1)), with H1 -> (H2 <-> R1.H2).

namespace OMA.R_mse_2689843_R1_H2_R1

open OMA.S_mse_2689843
open Filter Topology

-- ============================================================================
-- Section 1: Exact arithmetic invariants, coprimality, and modular tower
-- ============================================================================

theorem coprime_and_parity (n : ℕ) :
    IsCoprime ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ∧
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ≠ 0 ∧
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ≠ 0 ∧
    ((Even ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ∧
      Odd ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2) ∨
     (Odd ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ∧
      Even ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2)) := by
  induction n with
  | zero =>
    refine ⟨?_, by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
    exact ⟨1, -1, by norm_num⟩
  | succ n ih =>
    set q := (fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)
    obtain ⟨hcop, ha, hb, hpar⟩ := ih
    have hodd : Odd (q.1 ^ 2 - q.2 ^ 2) := by
      rcases hpar with ⟨ae, bo⟩ | ⟨ao, be⟩
      · exact (ae.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).sub_odd bo.pow
      · exact ao.pow.sub_even (be.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0))
    have heven : Even (q.1 * q.2) := by
      rcases hpar with ⟨ae, _⟩ | ⟨_, be⟩
      · exact ae.mul_right _
      · exact be.mul_left _
    have hnum : q.1 ^ 2 - q.2 ^ 2 ≠ 0 := fun h => Int.not_odd_zero (h ▸ hodd)
    have hcop1 : IsCoprime (q.1 ^ 2 - q.2 ^ 2) q.1 := by
      have hsq : IsCoprime (q.2 ^ 2) q.1 := (hcop.symm).pow_left
      obtain ⟨u, v, huv⟩ := hsq
      exact ⟨-u, u * q.1 + v, by linear_combination huv⟩
    have hcop2 : IsCoprime (q.1 ^ 2 - q.2 ^ 2) q.2 := by
      have hsq : IsCoprime (q.1 ^ 2) q.2 := hcop.pow_left
      obtain ⟨u, v, huv⟩ := hsq
      exact ⟨u, u * q.2 + v, by linear_combination huv⟩
    rw [Function.iterate_succ_apply']
    exact ⟨hcop1.mul_right hcop2, hnum, mul_ne_zero ha hb, Or.inr ⟨hodd, heven⟩⟩

theorem parity_succ (n : ℕ) (hn : 1 ≤ n) :
    Odd ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ∧
    Even ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, _, _, hpar⟩ := coprime_and_parity m
  rw [Function.iterate_succ_apply']
  rcases hpar with ⟨ae, bo⟩ | ⟨ao, be⟩
  · exact ⟨(ae.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).sub_odd bo.pow, ae.mul_right _⟩
  · exact ⟨ao.pow.sub_even (be.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)), be.mul_left _⟩

theorem abs_num_ge_three (n : ℕ) (hn : 1 ≤ n) :
    3 ≤ |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1| := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, ha, hb, _⟩ := coprime_and_parity m
  have hodd := (parity_succ (m + 1) (by omega)).1
  rw [Function.iterate_succ_apply'] at hodd ⊢
  dsimp only at hodd ⊢
  set a := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1
  set b := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2
  have ha1 : 1 ≤ |a| := Int.one_le_abs ha
  have hb1 : 1 ≤ |b| := Int.one_le_abs hb
  have hne1 : |a ^ 2 - b ^ 2| ≠ 1 := by
    intro h1
    have hfac : |a - b| * |a + b| = 1 := by
      rw [← abs_mul, show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]
      exact h1
    have hpos1 : 1 ≤ |a - b| := by
      have hnn1 := abs_nonneg (a - b)
      by_contra h0
      have hz : |a - b| = 0 := by omega
      rw [hz, zero_mul] at hfac; omega
    have hpos2 : 1 ≤ |a + b| := by
      have hnn2 := abs_nonneg (a + b)
      by_contra h0
      have hz : |a + b| = 0 := by omega
      rw [hz, mul_zero] at hfac; omega
    have hle1 : |a - b| ≤ 1 := by nlinarith
    have hle2 : |a + b| ≤ 1 := by nlinarith
    have hsum : |2 * a| ≤ 2 := by
      calc |2 * a| = |(a - b) + (a + b)| := by ring_nf
        _ ≤ |a - b| + |a + b| := abs_add_le _ _
        _ ≤ 2 := by omega
    have hdiff : |2 * b| ≤ 2 := by
      calc |2 * b| = |(a + b) - (a - b)| := by ring_nf
        _ ≤ |a + b| + |a - b| := abs_sub _ _
        _ ≤ 2 := by omega
    have ha_eq : |a| = 1 := by
      have : 2 * |a| ≤ 2 := by simpa [abs_mul] using hsum
      omega
    have hb_eq : |b| = 1 := by
      have : 2 * |b| ≤ 2 := by simpa [abs_mul] using hdiff
      omega
    have hsq : a ^ 2 = b ^ 2 := by
      rw [← sq_abs a, ← sq_abs b, ha_eq, hb_eq]
    rw [hsq, sub_self, abs_zero] at h1
    omega
  have hne0 : |a ^ 2 - b ^ 2| ≠ 0 := by
    intro h0
    have hz : a ^ 2 - b ^ 2 = 0 := abs_eq_zero.mp h0
    exact Int.not_odd_zero (hz ▸ hodd)
  have hne2 : |a ^ 2 - b ^ 2| ≠ 2 := by
    intro h2
    obtain ⟨t, ht⟩ := hodd
    rcases abs_cases (a ^ 2 - b ^ 2) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
  have hnn : 0 ≤ |a ^ 2 - b ^ 2| := abs_nonneg _
  omega

theorem abs_den_strict_growth (n : ℕ) (hn : 1 ≤ n) :
    3 * |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| ≤
      |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).2| := by
  rw [Function.iterate_succ_apply']
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_num_ge_three n hn) (abs_nonneg _)

theorem abs_den_strictMono :
    StrictMono (fun n : ℕ => |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2|) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  by_cases hn : n = 0
  · subst hn; decide
  · have hpos : 0 < |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| :=
      abs_pos.mpr (coprime_and_parity n).2.2.1
    have h3 := abs_den_strict_growth n (by omega)
    linarith

theorem den_mod_four (n : ℕ) (hn : 1 ≤ n) :
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 % 4 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have hprev := ih (by omega)
    have hodd := (parity_succ (m + 1) (by omega)).1
    rw [Function.iterate_succ_apply']
    dsimp only
    obtain ⟨t, ht⟩ := hodd
    set b := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + 1] (2, 1)).2
    have hb : b = 4 * (b / 4) + 2 := by omega
    rw [ht, hb]
    have : (2 * t + 1) * (4 * (b / 4) + 2) = 4 * ((2 * t + 1) * (b / 4) + t) + 2 := by ring
    rw [this]; omega

theorem num_mod_eight (n : ℕ) (hn : 2 ≤ n) :
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 % 8 = 5 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hodd := (parity_succ m (by omega)).1
  have hb4 := den_mod_four m (by omega)
  rw [Function.iterate_succ_apply']
  dsimp only
  obtain ⟨t, ht⟩ := hodd
  set b := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2
  have hb : b = 4 * (b / 4) + 2 := by omega
  set s := b / 4
  have hsq1 : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    have hev : 2 ∣ t * (t + 1) := by
      rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨u * (t + 1), by rw [hu]; ring⟩
      · exact ⟨t * (u + 1), by rw [hu]; ring⟩
    obtain ⟨w, hw⟩ := hev
    rw [this, hw]; omega
  have hsq2 : (4 * s + 2) ^ 2 % 8 = 4 := by
    have : (4 * s + 2) ^ 2 = 8 * (2 * s ^ 2 + 2 * s) + 4 := by ring
    rw [this]; omega
  rw [ht, hb]; omega

theorem den_dvd_den_of_le {m n : ℕ} (hmn : m ≤ n) :
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2 ∣
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem num_dvd_den_of_lt {m n : ℕ} (hmn : m < n) :
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1 ∣
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 := by
  have h1 : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1 ∣
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + 1] (2, 1)).2 := by
    rw [Function.iterate_succ_apply']; exact dvd_mul_right _ _
  exact h1.trans (den_dvd_den_of_le (by omega))

theorem num_pairwise_coprime {m n : ℕ} (hmn : m < n) :
    IsCoprime ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 := by
  have hdvd := num_dvd_den_of_lt hmn
  exact (coprime_and_parity n).1.symm.of_isCoprime_of_dvd_left hdvd

theorem num_mod_twentyfour (n : ℕ) (hn : 3 ≤ n) :
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 % 24 = 13 := by
  have h8 := num_mod_eight n (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h3a1 : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[1] (2, 1)).1 = 3 := by decide
  have h3b : (3 : ℤ) ∣ ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2 :=
    h3a1 ▸ num_dvd_den_of_lt (by omega : 1 < m)
  have h3cop : IsCoprime (3 : ℤ) ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1 :=
    h3a1 ▸ num_pairwise_coprime (by omega : 1 < m)
  have h3not : ¬ (3 : ℤ) ∣ ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1 := by
    intro h3a
    obtain ⟨u, v, huv⟩ := h3cop
    have h1 : (3 : ℤ) ∣ 1 := by
      rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right (dvd_refl 3) u) (dvd_mul_of_dvd_right h3a v)
    omega
  have hmod3 : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + 1] (2, 1)).1 % 3 = 1 := by
    rw [Function.iterate_succ_apply']
    dsimp only
    obtain ⟨t, ht⟩ := h3b
    set a := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1
    have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by
      have : a % 3 ≠ 0 := fun h0 => h3not (Int.dvd_of_emod_eq_zero h0)
      omega
    rcases ha3 with h1 | h2
    · have ha_eq : a = 3 * (a / 3) + 1 := by omega
      rw [ha_eq, ht]; ring_nf; omega
    · have ha_eq : a = 3 * (a / 3) + 2 := by omega
      rw [ha_eq, ht]; ring_nf; omega
  omega

theorem modular_tower (m k : ℕ) :
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).1 ≡
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).1 ^ (2 ^ k)
      [ZMOD ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2 ^ 2] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    dsimp only
    have hd : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2 ^ 2 ∣
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).2 ^ 2 :=
      pow_dvd_pow_of_dvd (den_dvd_den_of_le (by omega)) 2
    have hstep : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).1 ^ 2 -
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).2 ^ 2 ≡
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).1 ^ 2
        [ZMOD ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m] (2, 1)).2 ^ 2] := by
      apply Int.modEq_iff_dvd.mpr
      have : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).1 ^ 2 -
          (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).1 ^ 2 -
            ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).2 ^ 2) =
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[m + k] (2, 1)).2 ^ 2 := by ring
      rw [this]; exact hd
    have hsq := ih.pow 2
    rw [← pow_mul, ← pow_succ] at hsq
    exact hstep.trans hsq

-- ============================================================================
-- Section 2: Real orbit shadow, strict injectivity, and Gaussian norm identities
-- ============================================================================

theorem x_eq_div (n : ℕ) :
    x n = (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 : ℝ) /
      (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 : ℝ) := by
  induction n with
  | zero => norm_num [x]
  | succ n ih =>
    rw [x, ih, Function.iterate_succ_apply']
    dsimp only
    set q := (fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)
    have ha : (q.1 : ℝ) ≠ 0 := by exact_mod_cast (coprime_and_parity n).2.1
    have hb : (q.2 : ℝ) ≠ 0 := by exact_mod_cast (coprime_and_parity n).2.2.1
    push_cast
    field_simp

theorem x_ne_zero (n : ℕ) : x n ≠ 0 := by
  rw [x_eq_div]
  have ha := (coprime_and_parity n).2.1
  have hb := (coprime_and_parity n).2.2.1
  exact div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)

theorem x_injective : Function.Injective x := by
  intro i j hij
  by_contra hne
  have hxi := x_eq_div i
  have hxj := x_eq_div j
  rw [hxi, hxj] at hij
  set ai := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[i] (2, 1)).1
  set bi := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[i] (2, 1)).2
  set aj := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[j] (2, 1)).1
  set bj := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[j] (2, 1)).2
  have hbi0 : bi ≠ 0 := (coprime_and_parity i).2.2.1
  have hbj0 : bj ≠ 0 := (coprime_and_parity j).2.2.1
  have hbi : (bi : ℝ) ≠ 0 := by exact_mod_cast hbi0
  have hbj : (bj : ℝ) ≠ 0 := by exact_mod_cast hbj0
  have hcrossR : (ai : ℝ) * (bj : ℝ) = (aj : ℝ) * (bi : ℝ) := by
    field_simp at hij; linarith
  have hcross : ai * bj = aj * bi := by exact_mod_cast hcrossR
  have hd1 : bi ∣ bj := (coprime_and_parity i).1.symm.dvd_of_dvd_mul_left ⟨aj, by linarith⟩
  have hd2 : bj ∣ bi := (coprime_and_parity j).1.symm.dvd_of_dvd_mul_left ⟨ai, by linarith⟩
  have hnat1 : bi.natAbs ≤ bj.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hbj0) (Int.natAbs_dvd_natAbs.mpr hd1)
  have hnat2 : bj.natAbs ≤ bi.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hbi0) (Int.natAbs_dvd_natAbs.mpr hd2)
  have habs_eq : |bi| = |bj| := by
    rw [← Int.natCast_natAbs bi, ← Int.natCast_natAbs bj]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd habs_eq (ne_of_lt (abs_den_strictMono hlt))
  · exact absurd habs_eq (ne_of_gt (abs_den_strictMono hgt))

theorem gaussian_norm_step (a b : ℤ) :
    (a ^ 2 - b ^ 2) ^ 2 + 4 * (a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 ∧
    (a ^ 2 - b ^ 2) ^ 2 + (a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 - 3 * a ^ 2 * b ^ 2 := by
  constructor <;> ring

theorem norm_bounds (n : ℕ) :
    0 < ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ^ 2 +
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ^ 2 ∧
    (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ^ 2 +
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ^ 2) ^ 2 ≤
      4 * (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).1 ^ 2 +
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).2 ^ 2) ∧
    ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).1 ^ 2 +
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).2 ^ 2 <
      (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ^ 2 +
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ^ 2) ^ 2 := by
  set a := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1
  set b := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2
  have ha : a ≠ 0 := (coprime_and_parity n).2.1
  have hb : b ≠ 0 := (coprime_and_parity n).2.2.1
  have hstep : ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).1 ^ 2 +
      ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).2 ^ 2 =
      (a ^ 2 + b ^ 2) ^ 2 - 3 * a ^ 2 * b ^ 2 := by
    rw [Function.iterate_succ_apply']
    exact (gaussian_norm_step a b).2
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hstep]; nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  · rw [hstep]
    have hab : 0 < a ^ 2 * b ^ 2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
    linarith

-- ============================================================================
-- Section 3: Exact telescoping conservation laws & null-recurrence sufficiency
-- ============================================================================

theorem telescope_inv_sq (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / (x n) ^ 2) = 2 * (N : ℝ) + (x N) ^ 2 - 4 := by
  induction N with
  | zero => norm_num [x]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hxn : x N ≠ 0 := x_ne_zero N
    have hstep : (x (N + 1)) ^ 2 = (x N) ^ 2 - 2 + 1 / (x N) ^ 2 := by
      rw [x]; field_simp; ring
    push_cast
    linarith

theorem telescope_inv (N : ℕ) :
    (∑ n ∈ Finset.range N, 1 / x n) = 2 - x N := by
  induction N with
  | zero => norm_num [x]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, x]
    ring

theorem telescope_fourth (N : ℕ) :
    (∑ n ∈ Finset.range N, (1 / (x n) ^ 4 - 4 * (x n) ^ 2)) =
      2 * (N : ℝ) + (x N) ^ 4 + 4 * (x N) ^ 2 - 32 := by
  induction N with
  | zero => norm_num [x]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hxn : x N ≠ 0 := x_ne_zero N
    have hcomb : (x (N + 1)) ^ 4 + 4 * (x (N + 1)) ^ 2 =
        (x N) ^ 4 + 1 / (x N) ^ 4 - 2 := by
      rw [x]; field_simp; ring
    push_cast
    linarith

theorem null_recurrence_implies_H2
    (hnull : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 5 ≤ N ∧
      (((Finset.range N).filter (fun n =>
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + 1] (2, 1)).1 < 0)).card : ℝ) <
        ε * (N : ℝ)) :
    OMA.R_mse_2689843_R1.H2 := by
  rw [← OMA.R_mse_2689843_R1.unbounded_iff_runs]
  by_contra hbdd
  push Not at hbdd
  obtain ⟨B, hB⟩ := hbdd
  set M : ℝ := max B 1
  have hM1 : 1 ≤ M := le_max_right B 1
  have hBM : ∀ n : ℕ, |x n| ≤ M := fun n => (hB n).trans (le_max_left B 1)
  have hlo : ∀ n : ℕ, 1 / (M + 1) ≤ |x n| := by
    intro n
    by_contra hlt
    push Not at hlt
    have hpos : 0 < |x n| := abs_pos.mpr (x_ne_zero n)
    have hinv : M + 1 < 1 / |x n| := by
      rw [lt_div_iff₀ hpos]
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp hlt
      linarith
    have hnext : 1 / |x n| - |x n| ≤ |x (n + 1)| := by
      rw [x]
      have h1 : |1 / x n| - |x n| ≤ |1 / x n - x n| := abs_sub_abs_le_abs_sub (1 / x n) (x n)
      simpa [abs_div, abs_sub_comm] using h1
    have hleM := hBM (n + 1)
    have hlt1 : |x n| < 1 := lt_of_lt_of_le hlt (by rw [div_le_iff₀ (by linarith)]; linarith)
    linarith
  set ε : ℝ := 1 / (5 * (M + 1) ^ 2)
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN5, hcard⟩ := hnull ε hε
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  have hsum := telescope_inv_sq N
  have hterm : ∀ n ∈ Finset.range N,
      1 / (x n) ^ 2 ≤ 1 + (if (T^[n + 1] (2, 1)).1 < 0 then (M + 1) ^ 2 else 0) := by
    intro n _
    have hxn2 : (x n) ^ 2 = |x n| ^ 2 := (sq_abs (x n)).symm
    have ha_next : (T^[n + 1] (2, 1)).1 = (T^[n] (2, 1)).1 ^ 2 - (T^[n] (2, 1)).2 ^ 2 := by
      rw [Function.iterate_succ_apply']
    split_ifs with hneg
    · have hlo_sq : (1 / (M + 1)) ^ 2 ≤ (x n) ^ 2 := by
        rw [hxn2]; exact pow_le_pow_left₀ (by positivity) (hlo n) 2
      have hinv_le : 1 / (x n) ^ 2 ≤ (M + 1) ^ 2 := by
        rw [div_le_iff₀ (sq_pos_of_ne_zero (x_ne_zero n))]
        have := mul_le_mul_of_nonneg_right hlo_sq (by positivity : (0 : ℝ) ≤ (M + 1) ^ 2)
        have h1 : (1 / (M + 1)) ^ 2 * (M + 1) ^ 2 = 1 := by field_simp
        linarith
      linarith
    · push Not at hneg
      have hba : (T^[n] (2, 1)).2 ^ 2 ≤ (T^[n] (2, 1)).1 ^ 2 := by linarith
      have hb0 : ((T^[n] (2, 1)).2 : ℝ) ≠ 0 := by exact_mod_cast (coprime_and_parity n).2.2.1
      have hxge1 : 1 ≤ (x n) ^ 2 := by
        rw [x_eq_div, div_pow, one_le_div (sq_pos_of_ne_zero hb0)]
        exact_mod_cast hba
      have : 1 / (x n) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_ne_zero (x_ne_zero n))]; exact hxge1
      linarith
  have hle_sum : (∑ n ∈ Finset.range N, 1 / (x n) ^ 2) ≤
      (N : ℝ) + ((Finset.range N).filter (fun n => (T^[n + 1] (2, 1)).1 < 0)).card * (M + 1) ^ 2 := by
    calc (∑ n ∈ Finset.range N, 1 / (x n) ^ 2)
        ≤ ∑ n ∈ Finset.range N, (1 + (if (T^[n + 1] (2, 1)).1 < 0 then (M + 1) ^ 2 else 0)) :=
          Finset.sum_le_sum hterm
      _ = (N : ℝ) + ∑ n ∈ Finset.range N, (if (T^[n + 1] (2, 1)).1 < 0 then (M + 1) ^ 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ = (N : ℝ) + ((Finset.range N).filter (fun n => (T^[n + 1] (2, 1)).1 < 0)).card * (M + 1) ^ 2 := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  have hN_ge5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN5
  have hmul_card : (((Finset.range N).filter (fun n => (T^[n + 1] (2, 1)).1 < 0)).card : ℝ) * (M + 1) ^ 2 <
      (N : ℝ) / 5 := by
    have h1 := mul_lt_mul_of_pos_right hcard (by positivity : (0 : ℝ) < (M + 1) ^ 2)
    have h2 : ε * (N : ℝ) * (M + 1) ^ 2 = (N : ℝ) / 5 := by
      dsimp [ε]; field_simp
    linarith
  nlinarith [sq_nonneg (x N)]

theorem escape_below_inv_sqrt_two (N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ (x n) ^ 2 < 1 / 2 := by
  by_contra hall
  push Not at hall
  have hstrict : ∀ n : ℕ, N₀ ≤ n → (x (n + 1)) ^ 2 < (x n) ^ 2 := by
    intro n hn
    have hge : 1 / 2 ≤ (x n) ^ 2 := hall n hn
    have hne_half : (x n) ^ 2 ≠ 1 / 2 := by
      rw [x_eq_div, div_pow]
      set a := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1
      set b := ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (coprime_and_parity n).2.2.1
      intro heq
      have h2R : 2 * (a : ℝ) ^ 2 = (b : ℝ) ^ 2 := by field_simp at heq; linarith
      have h2Z : 2 * a ^ 2 = b ^ 2 := by exact_mod_cast h2R
      by_cases hn0 : n = 0
      · subst hn0; norm_num [a, b] at h2Z
      · have hodd : Odd a := (parity_succ n (by omega)).1
        have hb4 : b % 4 = 2 := den_mod_four n (by omega)
        obtain ⟨t, ht⟩ := hodd
        have hb_eq : b = 4 * (b / 4) + 2 := by omega
        rw [ht, hb_eq] at h2Z
        have h1 : (2 * (2 * t + 1) ^ 2) % 4 = 2 := by ring_nf; omega
        have h2 : ((4 * (b / 4) + 2) ^ 2) % 4 = 0 := by ring_nf; omega
        omega
    have hgt : 1 / 2 < (x n) ^ 2 := lt_of_le_of_ne hge hne_half.symm
    have hstep : (x (n + 1)) ^ 2 = (x n) ^ 2 - 2 + 1 / (x n) ^ 2 := by
      have hxn := x_ne_zero n
      rw [x]; field_simp; ring
    have hinv : 1 / (x n) ^ 2 < 2 := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (x n) ^ 2)]; linarith
    linarith
  have hanti : Antitone (fun k : ℕ => (x (N₀ + k)) ^ 2) :=
    antitone_nat_of_succ_le fun k => le_of_lt (by simpa [Nat.add_assoc] using hstrict (N₀ + k) (by omega))
  have hbdd : BddBelow (Set.range (fun k : ℕ => (x (N₀ + k)) ^ 2)) :=
    ⟨1 / 2, by rintro _ ⟨k, rfl⟩; exact hall (N₀ + k) (by omega)⟩
  set L := ⨅ k : ℕ, (x (N₀ + k)) ^ 2
  have hlim : Tendsto (fun k : ℕ => (x (N₀ + k)) ^ 2) atTop (nhds L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_ge : 1 / 2 ≤ L := le_ciInf fun k => hall (N₀ + k) (by omega)
  have hL_pos : 0 < L := by linarith
  have hlim_shift : Tendsto (fun k : ℕ => (x (N₀ + (k + 1))) ^ 2) atTop (nhds L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hlim_rhs : Tendsto (fun k : ℕ => (x (N₀ + k)) ^ 2 - 2 + 1 / (x (N₀ + k)) ^ 2) atTop
      (nhds (L - 2 + 1 / L)) :=
    (hlim.sub tendsto_const_nhds).add (tendsto_const_nhds.div hlim hL_pos.ne')
  have heq_fn : (fun k : ℕ => (x (N₀ + (k + 1))) ^ 2) =
      (fun k : ℕ => (x (N₀ + k)) ^ 2 - 2 + 1 / (x (N₀ + k)) ^ 2) := by
    ext k
    have hxn := x_ne_zero (N₀ + k)
    rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, x]
    field_simp; ring
  rw [heq_fn] at hlim_shift
  have hL_eq : L - 2 + 1 / L = L := tendsto_nhds_unique hlim_rhs hlim_shift
  have hL_half : L = 1 / 2 := by
    have : 1 / L = 2 := by linarith
    have : 1 = 2 * L := (div_eq_iff hL_pos.ne').mp this
    linarith
  have hlt1 : ∀ᶠ k in atTop, (x (N₀ + k)) ^ 2 < 1 := by
    rw [hL_half] at hlim
    exact hlim.eventually (Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨k, hk⟩ := hlt1.exists
  have hge_half : 1 / 2 < (x (N₀ + k)) ^ 2 := by
    have hlt_next := hstrict (N₀ + k) (by omega)
    have hnext_ge := hall (N₀ + k + 1) (by omega)
    linarith
  have hnext_lt : (x (N₀ + k + 1)) ^ 2 < 1 / 2 := by
    have hxn := x_ne_zero (N₀ + k)
    have hstep : (x (N₀ + k + 1)) ^ 2 = (x (N₀ + k)) ^ 2 - 2 + 1 / (x (N₀ + k)) ^ 2 := by
      rw [x]; field_simp; ring
    rw [hstep]
    set u := (x (N₀ + k)) ^ 2
    have hu_pos : 0 < u := by linarith
    have hdiff : u - 2 + 1 / u - 1 / 2 = (2 * u - 1) * (u - 2) / (2 * u) := by
      field_simp; ring
    have hneg : (2 * u - 1) * (u - 2) / (2 * u) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
    linarith
  linarith [hall (N₀ + k + 1) (by omega)]

-- ============================================================================
-- Section 4: Exact 4-way equivalences with OMA.R_mse_2689843_R1.H2
-- ============================================================================

theorem runs_iff_pos_num :
    OMA.R_mse_2689843_R1.H2 ↔
      ∀ L : ℕ, ∃ n : ℕ, ∀ j < L,
        0 < ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + j] (2, 1)).1 := by
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  change (∀ L : ℕ, ∃ n : ℕ, ∀ j < L, (T^[n + j] (2, 1)).2 ^ 2 < (T^[n + j] (2, 1)).1 ^ 2) ↔ _
  constructor
  · intro h L
    obtain ⟨n, hn⟩ := h L
    refine ⟨n + 1, fun j hj => ?_⟩
    rw [show n + 1 + j = (n + j) + 1 by omega, Function.iterate_succ_apply']
    have hlt := hn j hj
    linarith
  · intro h L
    obtain ⟨n, hn⟩ := h (L + 1)
    refine ⟨n, fun j hj => ?_⟩
    have hpos := hn (j + 1) (by omega)
    rw [show n + (j + 1) = (n + j) + 1 by omega, Function.iterate_succ_apply'] at hpos
    linarith

theorem H2_iff_near_zero :
    OMA.R_mse_2689843_R1.H2 ↔
      ∀ K : ℕ, ∃ n : ℕ,
        (K : ℤ) * |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1| <
          |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| := by
  classical
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  rw [← OMA.R_mse_2689843_R1.unbounded_iff_runs]
  constructor
  · intro hub K
    set B : ℝ := max ((K : ℝ) + 2) 3
    obtain ⟨m, hm⟩ := hub B
    have hex : ∃ n : ℕ, B < |x n| := ⟨m, hm⟩
    let n₀ := Nat.find hex
    have hn₀ : B < |x n₀| := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have h0' : n₀ = 0 := by omega
      rw [h0'] at hn₀
      have hx0 : |x 0| = 2 := by norm_num [x]
      have hB3 : 3 ≤ B := le_max_right _ _
      linarith
    have hprev_le : |x (n₀ - 1)| ≤ B := by
      by_contra hgt
      push Not at hgt
      exact Nat.find_min hex (by omega : n₀ - 1 < n₀) hgt
    set p := n₀ - 1
    have hp1 : p + 1 = n₀ := by omega
    have hxp_lt1 : |x p| < 1 := by
      by_contra hge1
      push Not at hge1
      have hsq : (x n₀) ^ 2 < (x p) ^ 2 := by
        rw [← hp1, x]
        have hxp0 := x_ne_zero p
        have hstep : (x p - 1 / x p) ^ 2 = (x p) ^ 2 - 2 + 1 / (x p) ^ 2 := by field_simp; ring
        rw [hstep]
        have h1 : 1 ≤ (x p) ^ 2 := by rw [← sq_abs]; nlinarith
        have hinv : 1 / (x p) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
        linarith
      have hle : |x n₀| < |x p| := by
        nlinarith [sq_abs (x n₀), sq_abs (x p), abs_nonneg (x n₀), abs_nonneg (x p)]
      linarith
    have hinv_gt : B < 1 / |x p| := by
      have hsq_eq : (x n₀) ^ 2 = (1 / |x p| - |x p|) ^ 2 := by
        rw [← hp1, x]
        have hxp0 := x_ne_zero p
        have h1 : (x p - 1 / x p) ^ 2 = (x p) ^ 2 - 2 + 1 / (x p) ^ 2 := by field_simp; ring
        have h2 : (1 / |x p| - |x p|) ^ 2 = |x p| ^ 2 - 2 + 1 / |x p| ^ 2 := by
          have : |x p| ≠ 0 := abs_ne_zero.mpr hxp0
          field_simp; ring
        rw [h1, h2, sq_abs]
      have h1gt : |x p| < 1 / |x p| := by
        rw [lt_div_iff₀ (abs_pos.mpr (x_ne_zero p))]; nlinarith [abs_nonneg (x p)]
      have heq_abs : |x n₀| = 1 / |x p| - |x p| := by
        have h1 : |x n₀| ^ 2 = (1 / |x p| - |x p|) ^ 2 := by rw [sq_abs, hsq_eq]
        nlinarith [abs_nonneg (x n₀)]
      linarith [abs_nonneg (x p)]
    have hK_lt : (K : ℝ) * |x p| < 1 := by
      have hxp_pos : 0 < |x p| := abs_pos.mpr (x_ne_zero p)
      have h1 : B * |x p| < 1 := (lt_div_iff₀ hxp_pos).mp hinv_gt
      have hKB : (K : ℝ) < B := by have := le_max_left ((K : ℝ) + 2) 3; linarith
      nlinarith
    refine ⟨p, ?_⟩
    rw [x_eq_div, abs_div] at hK_lt
    have hb_pos : (0 : ℝ) < |((T^[p] (2, 1)).2 : ℝ)| :=
      abs_pos.mpr (by exact_mod_cast (coprime_and_parity p).2.2.1)
    have hmul : (K : ℝ) * |((T^[p] (2, 1)).1 : ℝ)| < |((T^[p] (2, 1)).2 : ℝ)| := by
      have := mul_lt_mul_of_pos_right hK_lt hb_pos
      rwa [mul_assoc, div_mul_cancel₀ _ hb_pos.ne', one_mul] at this
    exact_mod_cast hmul
  · intro hnz B
    obtain ⟨K, hK⟩ := exists_nat_gt (max B 0 + 2)
    obtain ⟨n, hn⟩ := hnz K
    have hb_pos : (0 : ℝ) < |((T^[n] (2, 1)).2 : ℝ)| :=
      abs_pos.mpr (by exact_mod_cast (coprime_and_parity n).2.2.1)
    have hmulR : (K : ℝ) * |((T^[n] (2, 1)).1 : ℝ)| < |((T^[n] (2, 1)).2 : ℝ)| := by
      exact_mod_cast hn
    have hK_pos : (2 : ℝ) < (K : ℝ) := by have := le_max_right B 0; linarith
    have hx_lt : |x n| < 1 / (K : ℝ) := by
      rw [x_eq_div, abs_div, div_lt_div_iff₀ hb_pos (by linarith)]
      linarith
    have hx_lt1 : |x n| < 1 := by
      have : 1 / (K : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have hinv_gt : (K : ℝ) < 1 / |x n| := by
      rw [lt_div_iff₀ (abs_pos.mpr (x_ne_zero n))]
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < (K : ℝ))).mp hx_lt
      linarith
    have hnext : 1 / |x n| - |x n| ≤ |x (n + 1)| := by
      rw [x]
      have h1 : |1 / x n| - |x n| ≤ |1 / x n - x n| := abs_sub_abs_le_abs_sub _ _
      simpa [abs_div, abs_sub_comm] using h1
    refine ⟨n + 1, ?_⟩
    have := le_max_left B 0
    linarith

theorem H2_iff_norm_ratio :
    OMA.R_mse_2689843_R1.H2 ↔
      ∀ K : ℕ, ∃ n : ℕ,
        (K : ℤ) * ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ^ 2 *
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ^ 2 <
          (((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ^ 2 +
            ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ^ 2) ^ 2 := by
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  constructor
  · intro hR K
    obtain ⟨n, hn⟩ := H2_iff_near_zero.mp hR (K + 1)
    refine ⟨n, ?_⟩
    set a := (T^[n] (2, 1)).1
    set b := (T^[n] (2, 1)).2
    have hsq : ((K + 1 : ℕ) : ℤ) ^ 2 * a ^ 2 < b ^ 2 := by
      have h2 : (((K + 1 : ℕ) : ℤ) * |a|) ^ 2 < |b| ^ 2 :=
        sq_lt_sq' (by nlinarith [abs_nonneg a, abs_nonneg b]) hn
      simpa [mul_pow, sq_abs] using h2
    have hK_le : (K : ℤ) ≤ ((K + 1 : ℕ) : ℤ) ^ 2 := by push_cast; nlinarith
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (coprime_and_parity n).2.2.1
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero (coprime_and_parity n).2.1
    have h1 : (K : ℤ) * a ^ 2 * b ^ 2 < b ^ 4 := by
      have : (K : ℤ) * a ^ 2 < b ^ 2 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg a, sq_nonneg b]
  · intro hnr
    rw [← OMA.R_mse_2689843_R1.unbounded_iff_runs]
    intro B
    obtain ⟨M, hM⟩ := exists_nat_gt (max B 0 + 2)
    obtain ⟨n, hn⟩ := hnr (4 * (M + 1) ^ 2)
    set a := (T^[n] (2, 1)).1
    set b := (T^[n] (2, 1)).2
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero (coprime_and_parity n).2.1
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (coprime_and_parity n).2.2.1
    have hbR2 : (0 : ℝ) < (b : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast (coprime_and_parity n).2.2.1)
    have hM_gt2 : (2 : ℝ) < (M : ℝ) := by have := le_max_right B 0; linarith
    have hB_le : B ≤ (M : ℝ) - 2 := by have := le_max_left B 0; linarith
    by_cases hle : a ^ 2 ≤ b ^ 2
    · have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ 4 * b ^ 4 := by nlinarith
      have hltZ : ((M + 1 : ℕ) : ℤ) ^ 2 * a ^ 2 < b ^ 2 := by
        have h' : (4 * ((M + 1 : ℕ) : ℤ) ^ 2) * a ^ 2 * b ^ 2 < 4 * b ^ 4 := by
          push_cast at hn ⊢; linarith
        nlinarith
      have hltR : ((M + 1 : ℕ) : ℝ) ^ 2 * (a : ℝ) ^ 2 < (b : ℝ) ^ 2 := by exact_mod_cast hltZ
      have hx2 : (x n) ^ 2 < 1 / ((M + 1 : ℕ) : ℝ) ^ 2 := by
        rw [x_eq_div, div_pow, div_lt_div_iff₀ hbR2 (by positivity)]
        linarith
      have hx_lt : |x n| < 1 / ((M + 1 : ℕ) : ℝ) := by
        have h1 : |x n| ^ 2 < (1 / ((M + 1 : ℕ) : ℝ)) ^ 2 := by
          rw [sq_abs, one_div_pow]; exact hx2
        have hnn : (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) := by positivity
        nlinarith [abs_nonneg (x n)]
      have hinv_gt : ((M + 1 : ℕ) : ℝ) < 1 / |x n| := by
        rw [lt_div_iff₀ (abs_pos.mpr (x_ne_zero n))]
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < ((M + 1 : ℕ) : ℝ))).mp hx_lt
        linarith
      have hx_lt1 : |x n| < 1 := by
        have : 1 / ((M + 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; push_cast; linarith
        linarith
      have hnext : 1 / |x n| - |x n| ≤ |x (n + 1)| := by
        rw [x]
        have h1 : |1 / x n| - |x n| ≤ |1 / x n - x n| := abs_sub_abs_le_abs_sub _ _
        simpa [abs_div, abs_sub_comm] using h1
      refine ⟨n + 1, ?_⟩
      push_cast at hinv_gt
      linarith
    · push Not at hle
      have h4 : (a ^ 2 + b ^ 2) ^ 2 ≤ 4 * a ^ 4 := by nlinarith
      have hltZ : ((M + 1 : ℕ) : ℤ) ^ 2 * b ^ 2 < a ^ 2 := by
        have h' : (4 * ((M + 1 : ℕ) : ℤ) ^ 2) * a ^ 2 * b ^ 2 < 4 * a ^ 4 := by
          push_cast at hn ⊢; linarith
        nlinarith
      have hltR : ((M + 1 : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by exact_mod_cast hltZ
      have hx2 : ((M + 1 : ℕ) : ℝ) ^ 2 < (x n) ^ 2 := by
        rw [x_eq_div, div_pow, lt_div_iff₀ hbR2]
        exact hltR
      have hx_gt : ((M + 1 : ℕ) : ℝ) < |x n| := by
        nlinarith [sq_abs (x n), abs_nonneg (x n)]
      refine ⟨n, ?_⟩
      push_cast at hx_gt
      linarith

theorem H2_iff_factor_ratio :
    OMA.R_mse_2689843_R1.H2 ↔
      ∀ K : ℕ, ∃ n : ℕ,
        (K : ℤ) * |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 -
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| <
          |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 +
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| ∨
        (K : ℤ) * |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 +
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| <
          |((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 -
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2| := by
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  rw [H2_iff_near_zero]
  constructor
  · intro hnz K
    obtain ⟨m, hm⟩ := hnz (K + 2)
    have hm_pos : 0 < m := by
      by_contra h0
      have h0' : m = 0 := by omega
      rw [h0'] at hm
      norm_num at hm
      omega
    set n := m - 1
    have hn1 : n + 1 = m := by omega
    rw [← hn1, Function.iterate_succ_apply'] at hm
    set a := (T^[n] (2, 1)).1
    set b := (T^[n] (2, 1)).2
    have hprod : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
      rw [← abs_mul]; congr 1; ring
    have hbm : |a * b| = |a| * |b| := abs_mul a b
    change ((K + 2 : ℕ) : ℤ) * |a ^ 2 - b ^ 2| < |a * b| at hm
    rw [hprod, hbm] at hm
    have h2a : 2 * |a| ≤ |a - b| + |a + b| := by
      calc 2 * |a| = |2 * a| := by rw [abs_mul]; norm_num
        _ = |(a - b) + (a + b)| := by ring_nf
        _ ≤ |a - b| + |a + b| := abs_add_le _ _
    have h2b : 2 * |b| ≤ |a - b| + |a + b| := by
      calc 2 * |b| = |2 * b| := by rw [abs_mul]; norm_num
        _ = |(a + b) - (a - b)| := by ring_nf
        _ ≤ |a + b| + |a - b| := abs_sub _ _
        _ = |a - b| + |a + b| := by ring
    refine ⟨n, ?_⟩
    by_cases hle : |a - b| ≤ |a + b|
    · left
      change (K : ℤ) * |a - b| < |a + b|
      have ha_le : |a| ≤ |a + b| := by omega
      have hb_le : |b| ≤ |a + b| := by omega
      have hab_le : |a| * |b| ≤ |a + b| * |a + b| := mul_le_mul ha_le hb_le (abs_nonneg _) (abs_nonneg _)
      push_cast at hm
      have hnn : 0 ≤ |a - b| * |a + b| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hstep : (K : ℤ) * |a - b| * |a + b| < |a + b| * |a + b| := by
        calc (K : ℤ) * |a - b| * |a + b|
            = (K : ℤ) * (|a - b| * |a + b|) := by ring
          _ ≤ ((K : ℤ) + 2) * (|a - b| * |a + b|) := by nlinarith
          _ < |a| * |b| := hm
          _ ≤ |a + b| * |a + b| := hab_le
      exact lt_of_mul_lt_mul_right hstep (abs_nonneg _)
    · right
      change (K : ℤ) * |a + b| < |a - b|
      have ha_le : |a| ≤ |a - b| := by omega
      have hb_le : |b| ≤ |a - b| := by omega
      have hab_le : |a| * |b| ≤ |a - b| * |a - b| := mul_le_mul ha_le hb_le (abs_nonneg _) (abs_nonneg _)
      push_cast at hm
      have hnn : 0 ≤ |a - b| * |a + b| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hstep : (K : ℤ) * |a + b| * |a - b| < |a - b| * |a - b| := by
        calc (K : ℤ) * |a + b| * |a - b|
            = (K : ℤ) * (|a - b| * |a + b|) := by ring
          _ ≤ ((K : ℤ) + 2) * (|a - b| * |a + b|) := by nlinarith
          _ < |a| * |b| := hm
          _ ≤ |a - b| * |a - b| := hab_le
      exact lt_of_mul_lt_mul_right hstep (abs_nonneg _)
  · intro hfr K
    obtain ⟨n, hn⟩ := hfr (16 * K + 16)
    set a := (T^[n] (2, 1)).1
    set b := (T^[n] (2, 1)).2
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    change (K : ℤ) * |a ^ 2 - b ^ 2| < |a * b|
    have hprod : |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
      rw [← abs_mul]; congr 1; ring
    rw [hprod, abs_mul]
    have hsum1 : |a + b| - |a - b| ≤ 2 * |a| := by
      have h1 : |a + b| ≤ |2 * a| + |a - b| := by
        calc |a + b| = |(2 * a) + (b - a)| := by congr 1; ring
          _ ≤ |2 * a| + |b - a| := abs_add_le _ _
          _ = |2 * a| + |a - b| := by rw [abs_sub_comm]
      have h2 : |2 * a| = 2 * |a| := by rw [abs_mul]; norm_num
      linarith
    have hsum2 : |a + b| - |a - b| ≤ 2 * |b| := by
      have h1 : |a + b| - |a - b| ≤ |(a + b) - (a - b)| := abs_sub_abs_le_abs_sub (a + b) (a - b)
      have h2 : |(a + b) - (a - b)| = 2 * |b| := by
        rw [show (a + b) - (a - b) = 2 * b by ring, abs_mul]; norm_num
      linarith
    have hsum3 : |a - b| - |a + b| ≤ 2 * |a| := by
      have h1 : |a - b| ≤ |2 * a| + |a + b| := by
        calc |a - b| = |(2 * a) - (a + b)| := by congr 1; ring
          _ ≤ |2 * a| + |a + b| := abs_sub _ _
      have h2 : |2 * a| = 2 * |a| := by rw [abs_mul]; norm_num
      linarith
    have hsum4 : |a - b| - |a + b| ≤ 2 * |b| := by
      have h1 : |a - b| - |a + b| ≤ |(a - b) - (a + b)| := abs_sub_abs_le_abs_sub (a - b) (a + b)
      have h2 : |(a - b) - (a + b)| = 2 * |b| := by
        rw [show (a - b) - (a + b) = -(2 * b) by ring, abs_neg, abs_mul]; norm_num
      linarith
    rcases hn with h1 | h2
    · push_cast at h1
      have hpos : 0 < |a + b| := by nlinarith [abs_nonneg (a - b)]
      have hhalf : |a + b| ≤ 4 * |a| := by nlinarith [abs_nonneg (a - b)]
      have hhalf' : |a + b| ≤ 4 * |b| := by nlinarith [abs_nonneg (a - b)]
      have hsq : |a + b| * |a + b| ≤ 16 * (|a| * |b|) := by
        nlinarith [abs_nonneg a, abs_nonneg b]
      nlinarith [abs_nonneg (a - b)]
    · push_cast at h2
      have hpos : 0 < |a - b| := by nlinarith [abs_nonneg (a + b)]
      have hhalf : |a - b| ≤ 4 * |a| := by nlinarith [abs_nonneg (a + b)]
      have hhalf' : |a - b| ≤ 4 * |b| := by nlinarith [abs_nonneg (a + b)]
      have hsq : |a - b| * |a - b| ≤ 16 * (|a| * |b|) := by
        nlinarith [abs_nonneg a, abs_nonneg b]
      nlinarith [abs_nonneg (a + b)]

-- ============================================================================
-- Section 5: Canonical-height telescoping helpers (used for R1.H2 -> H2)
-- ============================================================================

private theorem slowFall_local (n j : ℕ) : (x n) ^ 2 - 2 * (j : ℝ) ≤ (x (n + j)) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : (x (n + j)) ^ 2 - 2 ≤ (x (n + j + 1)) ^ 2 := by
      have hxn := x_ne_zero (n + j)
      have h1 : (x (n + j + 1)) ^ 2 = (x (n + j)) ^ 2 - 2 + 1 / (x (n + j)) ^ 2 := by
        rw [x]; field_simp; ring
      linarith [one_div_nonneg.mpr (sq_nonneg (x (n + j)))]
    push_cast
    rw [← Nat.add_assoc]
    linarith

private theorem height_telescope (n m : ℕ) :
    Real.log ((((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).1 ^ 2 +
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (2, 1)).2 ^ 2 : ℤ) : ℝ) -
      (2 : ℝ) ^ (-(m : ℤ)) *
        Real.log ((((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + m] (2, 1)).1 ^ 2 +
          ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + m] (2, 1)).2 ^ 2 : ℤ) : ℝ) =
      ∑ j ∈ Finset.range m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
        Real.log (((((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + j] (2, 1)).1 ^ 2 +
            ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + j] (2, 1)).2 ^ 2 : ℤ) : ℝ) ^ 2 /
          ((((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + j + 1] (2, 1)).1 ^ 2 +
            ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + j + 1] (2, 1)).2 ^ 2 : ℤ) : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    set N1 : ℝ := ((((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + m] (2, 1)).1 ^ 2 +
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + m] (2, 1)).2 ^ 2 : ℤ) : ℝ)
    set N2 : ℝ := ((((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + m + 1] (2, 1)).1 ^ 2 +
        ((fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n + m + 1] (2, 1)).2 ^ 2 : ℤ) : ℝ)
    have hN1 : 0 < N1 := by dsimp only [N1]; exact_mod_cast (norm_bounds (n + m)).1
    have hN2 : 0 < N2 := by dsimp only [N2]; exact_mod_cast (norm_bounds (n + m + 1)).1
    have hlog : Real.log (N1 ^ 2 / N2) = 2 * Real.log N1 - Real.log N2 := by
      rw [Real.log_div (pow_ne_zero 2 hN1.ne') hN2.ne', Real.log_pow]
      norm_num
    rw [show n + (m + 1) = n + m + 1 by omega]
    change Real.log _ - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * Real.log N2 =
      Real.log _ - (2 : ℝ) ^ (-(m : ℤ)) * Real.log N1 +
        (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * Real.log (N1 ^ 2 / N2)
    rw [hlog]
    have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have hmul : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * (2 * Real.log N1 - Real.log N2) =
        (2 : ℝ) ^ (-(m : ℤ)) * Real.log N1 - (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * Real.log N2 := by
      rw [mul_sub, ← mul_assoc, hpow]
    linarith

private theorem sum_inv_two_pow (m : ℕ) :
    (∑ j ∈ Finset.range m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) = 1 - (2 : ℝ) ^ (-(m : ℤ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) * 2 = (2 : ℝ) ^ (-(m : ℤ)) := by
      rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    linarith

-- ============================================================================
-- Section 6: Reduced hypotheses H1, H2, main reduction, and equivalence
-- ============================================================================

/-- General canonical-height convergence and zero-defect-to-norm-ratio theorem for all
integer orbits of `T(a, b) = (a^2 - b^2, a * b)` with initial norm `5 <= a_0^2 + b_0^2`. -/
def H1 : Prop :=
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  ∀ a₀ b₀ : ℤ, 5 ≤ a₀ ^ 2 + b₀ ^ 2 →
    ∃ α : ℝ, 0 < α ∧
      Filter.Tendsto (fun n : ℕ =>
        (2 : ℝ) ^ (-(n : ℤ)) * Real.log (((T^[n] (a₀, b₀)).1 ^ 2 + (T^[n] (a₀, b₀)).2 ^ 2 : ℤ) : ℝ))
        Filter.atTop (nhds α) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
          Real.log (((T^[n] (a₀, b₀)).1 ^ 2 + (T^[n] (a₀, b₀)).2 ^ 2 : ℤ) : ℝ) - (2 : ℝ) ^ n * α < ε) →
        ∀ K : ℕ, ∃ n : ℕ,
          (K : ℤ) * (T^[n] (a₀, b₀)).1 ^ 2 * (T^[n] (a₀, b₀)).2 ^ 2 <
            ((T^[n] (a₀, b₀)).1 ^ 2 + (T^[n] (a₀, b₀)).2 ^ 2) ^ 2)

/-- Exact canonical-height zero-defect formulation of Graham's conjecture for `(2, 1)`:
along the canonical height `α = lim 2^{-n} log(a_n^2 + b_n^2)`, the height defect
`log(a_n^2 + b_n^2) - 2^n * α` becomes arbitrarily small. -/
def H2 : Prop :=
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  ∀ α : ℝ, 0 < α →
    Filter.Tendsto (fun n : ℕ =>
      (2 : ℝ) ^ (-(n : ℤ)) * Real.log (((T^[n] (2, 1)).1 ^ 2 + (T^[n] (2, 1)).2 ^ 2 : ℤ) : ℝ))
      Filter.atTop (nhds α) →
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      Real.log (((T^[n] (2, 1)).1 ^ 2 + (T^[n] (2, 1)).2 ^ 2 : ℤ) : ℝ) - (2 : ℝ) ^ n * α < ε

theorem main : H1 → H2 → OMA.R_mse_2689843_R1.H2 := by
  intro h1 h2
  obtain ⟨α, hα, hlim, hbridge⟩ := h1 2 1 (by decide)
  exact H2_iff_norm_ratio.mpr (hbridge (h2 α hα hlim))

theorem H2_of_R1_H2 : OMA.R_mse_2689843_R1.H2 → H2 := by
  intro hR α _ hlim ε hε
  let T := fun q : ℤ × ℤ => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2)
  let N := fun k : ℕ => (((T^[k] (2, 1)).1 ^ 2 + (T^[k] (2, 1)).2 ^ 2 : ℤ) : ℝ)
  have hub := OMA.R_mse_2689843_R1.unbounded_iff_runs.mpr hR
  obtain ⟨L, hL⟩ := exists_nat_gt (8 / ε)
  have hL_pow : 4 * (2 : ℝ) ^ (-(L : ℤ)) < ε / 2 := by
    have h2L : (L : ℝ) < (2 : ℝ) ^ L := by
      exact_mod_cast Nat.lt_two_pow_self (n := L)
    have h2L_gt : 8 / ε < (2 : ℝ) ^ L := lt_trans hL h2L
    rw [zpow_neg, zpow_natCast]
    have hmul : 8 < (2 : ℝ) ^ L * ε := (div_lt_iff₀ hε).mp h2L_gt
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos2]
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max (12 / ε) 6)
  have hM6 : (6 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM
  have hM_eps : 6 / (M : ℝ) < ε / 2 := by
    have h1 : 12 / ε < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
    have h2 : 12 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (M : ℝ))]
    linarith
  obtain ⟨n, hn⟩ := hub ((M : ℝ) + 2 * (L : ℝ) + 1)
  refine ⟨n, ?_⟩
  have hxn_sq : (M : ℝ) + 2 * (L : ℝ) < (x n) ^ 2 := by
    have h1 : (M : ℝ) + 2 * (L : ℝ) + 1 < |x n| := hn
    have h2 : 1 ≤ (M : ℝ) + 2 * (L : ℝ) + 1 := by linarith
    nlinarith [sq_abs (x n)]
  have hbound : ∀ m : ℕ, L ≤ m →
      Real.log (N n) - (2 : ℝ) ^ (-(m : ℤ)) * Real.log (N (n + m)) ≤
        6 / (M : ℝ) + 4 * (2 : ℝ) ^ (-(L : ℤ)) := by
    intro m hm
    have htel := height_telescope n m
    change Real.log (N n) - (2 : ℝ) ^ (-(m : ℤ)) * Real.log (N (n + m)) =
      ∑ j ∈ Finset.range m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
        Real.log ((N (n + j)) ^ 2 / N (n + j + 1)) at htel
    rw [htel]
    have hsplit : (∑ j ∈ Finset.range m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
        Real.log ((N (n + j)) ^ 2 / N (n + j + 1))) =
        (∑ j ∈ Finset.range L, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
          Real.log ((N (n + j)) ^ 2 / N (n + j + 1))) +
        (∑ j ∈ Finset.Ico L m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
          Real.log ((N (n + j)) ^ 2 / N (n + j + 1))) := by
      have hdisj : Disjoint (Finset.range L) (Finset.Ico L m) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
      have hunion : Finset.range L ∪ Finset.Ico L m = Finset.range m := by
        ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit]
    have hhead : (∑ j ∈ Finset.range L, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
        Real.log ((N (n + j)) ^ 2 / N (n + j + 1))) ≤ 6 / (M : ℝ) := by
      have hterm : ∀ j ∈ Finset.range L,
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * Real.log ((N (n + j)) ^ 2 / N (n + j + 1)) ≤
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * (6 / (M : ℝ)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hxj : (M : ℝ) ≤ (x (n + j)) ^ 2 := by
          have hjR : (j : ℝ) < (L : ℝ) := by exact_mod_cast hj
          linarith [slowFall_local n j]
        set aZ := (T^[n + j] (2, 1)).1
        set bZ := (T^[n + j] (2, 1)).2
        have hb0 : (bZ : ℝ) ≠ 0 := by exact_mod_cast (coprime_and_parity (n + j)).2.2.1
        have hb2 : (0 : ℝ) < (bZ : ℝ) ^ 2 := sq_pos_of_ne_zero hb0
        have ha_ge : (M : ℝ) * (bZ : ℝ) ^ 2 ≤ (aZ : ℝ) ^ 2 := by
          have hdiv := x_eq_div (n + j)
          rw [hdiv, div_pow, le_div_iff₀ hb2] at hxj
          exact hxj
        have hN_eq : N (n + j) = (aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2 := by dsimp [N]; push_cast; rfl
        have hN1_eq : N (n + j + 1) = ((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2) ^ 2 - 3 * (aZ : ℝ) ^ 2 * (bZ : ℝ) ^ 2 := by
          have hstepZ : (T^[n + j + 1] (2, 1)).1 ^ 2 + (T^[n + j + 1] (2, 1)).2 ^ 2 =
              (aZ ^ 2 + bZ ^ 2) ^ 2 - 3 * aZ ^ 2 * bZ ^ 2 := by
            rw [Function.iterate_succ_apply']
            exact (gaussian_norm_step aZ bZ).2
          have hstepR : (((T^[n + j + 1] (2, 1)).1 ^ 2 + (T^[n + j + 1] (2, 1)).2 ^ 2 : ℤ) : ℝ) =
              (((aZ ^ 2 + bZ ^ 2) ^ 2 - 3 * aZ ^ 2 * bZ ^ 2 : ℤ) : ℝ) := by exact_mod_cast hstepZ
          change (((T^[n + j + 1] (2, 1)).1 ^ 2 + (T^[n + j + 1] (2, 1)).2 ^ 2 : ℤ) : ℝ) = _
          rw [hstepR]; push_cast; rfl
        have hN_pos : 0 < N (n + j) := by dsimp [N]; exact_mod_cast (norm_bounds (n + j)).1
        have hN1_pos : 0 < N (n + j + 1) := by dsimp [N]; exact_mod_cast (norm_bounds (n + j + 1)).1
        have hratio : (N (n + j)) ^ 2 / N (n + j + 1) ≤ 1 + 6 / (M : ℝ) := by
          rw [div_le_iff₀ hN1_pos, hN_eq, hN1_eq]
          have h3ab : (M : ℝ) * (3 * (aZ : ℝ) ^ 2 * (bZ : ℝ) ^ 2) ≤ 3 * ((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (aZ : ℝ), sq_nonneg (bZ : ℝ)]
          have hsub : (M : ℝ) * (((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2) ^ 2 - 3 * (aZ : ℝ) ^ 2 * (bZ : ℝ) ^ 2) ≥
              ((M : ℝ) - 3) * ((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2) ^ 2 := by linarith
          have hmul_pos : 0 < (M : ℝ) := by linarith
          have hkey : ((M : ℝ) + 6) * ((M : ℝ) - 3) ≥ (M : ℝ) * (M : ℝ) := by nlinarith
          have h1 : (1 + 6 / (M : ℝ)) * (((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2) ^ 2 - 3 * (aZ : ℝ) ^ 2 * (bZ : ℝ) ^ 2) =
              (((M : ℝ) + 6) / (M : ℝ)) * (((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2) ^ 2 - 3 * (aZ : ℝ) ^ 2 * (bZ : ℝ) ^ 2) := by
            field_simp
          rw [h1, mul_comm, ← mul_div_assoc, le_div_iff₀ hmul_pos]
          nlinarith [sq_nonneg ((aZ : ℝ) ^ 2 + (bZ : ℝ) ^ 2)]
        calc Real.log ((N (n + j)) ^ 2 / N (n + j + 1))
            ≤ (N (n + j)) ^ 2 / N (n + j + 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hN_pos) hN1_pos)
          _ ≤ 6 / (M : ℝ) := by linarith
      calc (∑ j ∈ Finset.range L, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
            Real.log ((N (n + j)) ^ 2 / N (n + j + 1)))
          ≤ ∑ j ∈ Finset.range L, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * (6 / (M : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.range L, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) * (6 / (M : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = (1 - (2 : ℝ) ^ (-(L : ℤ))) * (6 / (M : ℝ)) := by rw [sum_inv_two_pow]
        _ ≤ 1 * (6 / (M : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(L : ℤ)) by positivity]
        _ = 6 / (M : ℝ) := one_mul _
    have htail : (∑ j ∈ Finset.Ico L m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
        Real.log ((N (n + j)) ^ 2 / N (n + j + 1))) ≤ 4 * (2 : ℝ) ^ (-(L : ℤ)) := by
      have hterm : ∀ j ∈ Finset.Ico L m,
          (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * Real.log ((N (n + j)) ^ 2 / N (n + j + 1)) ≤
            (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * 4 := by
        intro j _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hN_pos : 0 < N (n + j) := by dsimp [N]; exact_mod_cast (norm_bounds (n + j)).1
        have hN1_pos : 0 < N (n + j + 1) := by dsimp [N]; exact_mod_cast (norm_bounds (n + j + 1)).1
        have h4 : (N (n + j)) ^ 2 ≤ 4 * N (n + j + 1) := by dsimp [N]; exact_mod_cast (norm_bounds (n + j)).2.1
        have hrat : (N (n + j)) ^ 2 / N (n + j + 1) ≤ 4 := (div_le_iff₀ hN1_pos).mpr h4
        calc Real.log ((N (n + j)) ^ 2 / N (n + j + 1))
            ≤ (N (n + j)) ^ 2 / N (n + j + 1) - 1 :=
              Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos hN_pos) hN1_pos)
          _ ≤ 4 := by linarith
      have hsum_ico : (∑ j ∈ Finset.Ico L m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) =
          (2 : ℝ) ^ (-(L : ℤ)) - (2 : ℝ) ^ (-(m : ℤ)) := by
        have hdisj : Disjoint (Finset.range L) (Finset.Ico L m) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
        have hunion : Finset.range L ∪ Finset.Ico L m = Finset.range m := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hadd := Finset.sum_union hdisj (f := fun j => (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
        rw [hunion, sum_inv_two_pow, sum_inv_two_pow] at hadd
        linarith
      calc (∑ j ∈ Finset.Ico L m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) *
            Real.log ((N (n + j)) ^ 2 / N (n + j + 1)))
          ≤ ∑ j ∈ Finset.Ico L m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) * 4 :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ Finset.Ico L m, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ))) * 4 := by
            rw [← Finset.sum_mul]
        _ = ((2 : ℝ) ^ (-(L : ℤ)) - (2 : ℝ) ^ (-(m : ℤ))) * 4 := by rw [hsum_ico]
        _ ≤ 4 * (2 : ℝ) ^ (-(L : ℤ)) := by
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(m : ℤ)) by positivity]
    linarith
  have hlim_shift : Tendsto (fun m : ℕ =>
      Real.log (N n) - (2 : ℝ) ^ (-(m : ℤ)) * Real.log (N (n + m)))
      atTop (nhds (Real.log (N n) - (2 : ℝ) ^ n * α)) := by
    have h0 : Tendsto (fun m : ℕ => (2 : ℝ) ^ n *
        ((2 : ℝ) ^ (-((m + n : ℕ) : ℤ)) * Real.log (N (m + n)))) atTop (nhds ((2 : ℝ) ^ n * α)) :=
      (hlim.comp (tendsto_add_atTop_nat n)).const_mul ((2 : ℝ) ^ n)
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ) ^ n *
        ((2 : ℝ) ^ (-((n + m : ℕ) : ℤ)) * Real.log (N (n + m)))) atTop (nhds ((2 : ℝ) ^ n * α)) := by
      simpa [Nat.add_comm] using h0
    have h2 : (fun m : ℕ => (2 : ℝ) ^ n *
        ((2 : ℝ) ^ (-((n + m : ℕ) : ℤ)) * Real.log (N (n + m)))) =
        (fun m : ℕ => (2 : ℝ) ^ (-(m : ℤ)) * Real.log (N (n + m))) := by
      ext m
      rw [← mul_assoc]
      congr 1
      rw [← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega
    rw [h2] at h1
    exact tendsto_const_nhds.sub h1
  have hle_lim : Real.log (N n) - (2 : ℝ) ^ n * α ≤ 6 / (M : ℝ) + 4 * (2 : ℝ) ^ (-(L : ℤ)) :=
    le_of_tendsto hlim_shift (eventually_atTop.mpr ⟨L, hbound⟩)
  exact lt_of_le_of_lt hle_lim (by linarith)

theorem equivalence_under_H1 (h1 : H1) : H2 ↔ OMA.R_mse_2689843_R1.H2 :=
  ⟨main h1, H2_of_R1_H2⟩

end OMA.R_mse_2689843_R1_H2_R1
