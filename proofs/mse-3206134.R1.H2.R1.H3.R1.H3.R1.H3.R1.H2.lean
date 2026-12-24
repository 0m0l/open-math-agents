import OMAReductions.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open Finset

/-- Weierstrass product inequality, scaled by `C`. -/
theorem lower (C : ℝ) (hC : 0 < C) (x : ℕ → ℝ) (n : ℕ)
    (h0 : ∀ i < n, 0 ≤ x i) (h1 : ∀ i < n, x i ≤ C) :
    C ^ n * (C - ∑ i ∈ range n, x i) ≤ C * ∏ i ∈ range n, (C - x i) ∧
      ∏ i ∈ range n, (C - x i) ≤ C ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨p1, p2⟩ := ih (fun i hi => h0 i (by omega)) (fun i hi => h1 i (by omega))
    have hx0 := h0 n (by omega)
    have hx1 := h1 n (by omega)
    have hp : 0 < C ^ n := pow_pos hC n
    rw [prod_range_succ, sum_range_succ, pow_succ]
    constructor
    · have e1 := mul_le_mul_of_nonneg_right p1 (sub_nonneg.mpr hx1)
      have hs : 0 ≤ ∑ i ∈ range n, x i := sum_nonneg fun i hi => h0 i (by have := mem_range.mp hi; omega)
      have e2 : 0 ≤ C ^ n * ((∑ i ∈ range n, x i) * x n) := by positivity
      nlinarith only [e1, e2]
    · have e3 := mul_le_mul p2 (show C - x n ≤ C by linarith) (sub_nonneg.mpr hx1) hp.le
      exact e3

theorem amgm (n : ℕ) (hn : 0 < n) (z : ℕ → ℝ) (hz : ∀ i ∈ range n, 0 ≤ z i) :
    ∏ i ∈ range n, z i ≤ ((∑ i ∈ range n, z i) / n) ^ n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := Real.geom_mean_le_arith_mean_weighted (range n) (fun _ => (n : ℝ)⁻¹) z
    (fun _ _ => by positivity) (by simp [hn']) hz
  have hr : ∀ i ∈ range n, 0 ≤ z i ^ (n : ℝ)⁻¹ := fun i hi => Real.rpow_nonneg (hz i hi) _
  have h2 := pow_le_pow_left₀ (prod_nonneg hr) h n
  rw [← prod_pow] at h2
  calc ∏ i ∈ range n, z i = ∏ i ∈ range n, (z i ^ (n : ℝ)⁻¹) ^ n :=
        prod_congr rfl fun i hi => (Real.rpow_inv_natCast_pow (hz i hi) (by omega)).symm
    _ ≤ (∑ i ∈ range n, (n : ℝ)⁻¹ * z i) ^ n := h2
    _ = _ := by rw [← mul_sum, div_eq_inv_mul]

theorem sumsq (n : ℕ) (d : ℝ) :
    3 * ∑ i ∈ range n, (((n : ℝ) - 1 - 2 * i) * d) ^ 2 = n * ((n : ℝ) ^ 2 - 1) * d ^ 2 := by
  have key : ∀ (m : ℕ) (t : ℝ), 3 * ∑ i ∈ range m, ((t - 1 - 2 * i) * d) ^ 2 =
      (3 * m * (t - 1) ^ 2 - 6 * (t - 1) * (m * ((m : ℝ) - 1)) +
        2 * (m * ((m : ℝ) - 1) * (2 * m - 1))) * d ^ 2 := by
    intro m t
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring
  rw [key]; ring

theorem result : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n a d hn ha P
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hnn : ((n ^ 2 - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]; simp
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hdr : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set c : ℕ := 2 * a + (n - 1) * d with hc
  have hcr : (c : ℝ) = 2 * a + ((n : ℝ) - 1) * d := by rw [hc]; push_cast [hn1]; ring
  have hcd : ((n : ℝ) - 1) * d ≤ c := by rw [hcr]; linarith
  have hnd : 0 ≤ ((n : ℝ) - 1) * d := mul_nonneg (by linarith) hdr
  have hcpos : (0 : ℝ) < c := by rw [hcr]; linarith
  set x : ℕ → ℝ := fun i => (((n : ℝ) - 1 - 2 * i) * d) ^ 2 with hx
  have hx1 : ∀ i < n, x i ≤ (c : ℝ) ^ 2 := by
    intro i hi
    have hi' : (i : ℝ) ≤ (n : ℝ) - 1 := by
      have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      linarith
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    apply sq_le_sq'
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hi') hdr, hcd]
    · nlinarith only [mul_nonneg hi0 hdr, hcd]
  have hS : 3 * ∑ i ∈ range n, x i = n * ((n : ℝ) ^ 2 - 1) * (d : ℝ) ^ 2 := sumsq n d
  have hP : (4 : ℝ) ^ n * (P : ℝ) ^ 2 = ∏ i ∈ range n, ((c : ℝ) ^ 2 - x i) := by
    have hPr : (P : ℝ) = ∏ i ∈ range n, ((a : ℝ) + i * d) := by
      simp only [P]; push_cast; rfl
    have hrev : (P : ℝ) = ∏ i ∈ range n, ((a : ℝ) + ((n : ℝ) - 1 - i) * d) := by
      rw [hPr, ← prod_range_reflect]
      refine prod_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [show n - 1 - i = n - (1 + i) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    have h4 : (4 : ℝ) ^ n = ∏ _i ∈ range n, (4 : ℝ) := by simp
    rw [sq]
    nth_rewrite 1 [hPr]
    rw [hrev, h4, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [hx, hcr]; ring
  have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
  constructor
  · by_cases hle : n * (n ^ 2 - 1) * d ^ 2 ≤ 3 * c ^ 2
    · obtain ⟨l1, _⟩ := lower _ hc2 x n (fun i _ => sq_nonneg _) hx1
      rw [← hP] at l1
      have e : ((c : ℝ) ^ 2) ^ n = (c : ℝ) ^ 2 * (c : ℝ) ^ (2 * n - 2) := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [e, mul_assoc] at l1
      have l2 := le_of_mul_le_mul_left l1 hc2
      have goal : ((c ^ (2 * n - 2) * (3 * c ^ 2 - n * (n ^ 2 - 1) * d ^ 2) : ℕ) : ℝ) ≤
          ((3 * 4 ^ n * P ^ 2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle]
        push_cast [hnn]
        have : (3 : ℝ) * (c : ℝ) ^ 2 - n * ((n : ℝ) ^ 2 - 1) * (d : ℝ) ^ 2 =
            3 * ((c : ℝ) ^ 2 - ∑ i ∈ range n, x i) := by rw [← hS]; ring
        rw [this]
        linarith
      exact_mod_cast goal
    · have hz : 3 * c ^ 2 - n * (n ^ 2 - 1) * d ^ 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [hz, Nat.mul_zero]
      exact Nat.zero_le _
  · have hle : (n ^ 2 - 1) * d ^ 2 ≤ 3 * c ^ 2 := by
      have : (((n ^ 2 - 1) * d ^ 2 : ℕ) : ℝ) ≤ ((3 * c ^ 2 : ℕ) : ℝ) := by
        push_cast [hnn]
        have h1 : (((n : ℝ) - 1) * d) ^ 2 ≤ (c : ℝ) ^ 2 := pow_le_pow_left₀ hnd hcd 2
        have h2 : 0 ≤ ((n : ℝ) - 1) * (2 * n - 4) * (d : ℝ) ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
        nlinarith only [h1, h2]
      exact_mod_cast this
    have g := amgm n (by omega) (fun i => (c : ℝ) ^ 2 - x i)
      (fun i hi => sub_nonneg.mpr (hx1 i (mem_range.mp hi)))
    rw [← hP] at g
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have e : 3 * ((∑ i ∈ range n, ((c : ℝ) ^ 2 - x i)) / n) =
        3 * (c : ℝ) ^ 2 - ((n : ℝ) ^ 2 - 1) * (d : ℝ) ^ 2 := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      field_simp
      linear_combination (-1 : ℝ) * hS
    have goal : ((12 ^ n * P ^ 2 : ℕ) : ℝ) ≤
        (((3 * c ^ 2 - (n ^ 2 - 1) * d ^ 2) ^ n : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_sub hle]
      push_cast [hnn]
      rw [← e, mul_pow, show (12 : ℝ) = 3 * 4 by norm_num, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left g (by positivity)
    exact_mod_cast goal

end OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 :=
  OMA.P_mse_3206134_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2.result
