import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
noncomputable section
open Polynomial MeasureTheory Set Filter
open scoped ENNReal Topology
namespace EHP
theorem large_reciprocal_degree_bounds (n : ℕ) (hn : 6≤ n) :
    0 < (n:ℝ)⁻¹ ∧ (n:ℝ)⁻¹ ≤ 1/6 := by
  have h : (6:ℝ)≤ n := by exact_mod_cast hn
  exact ⟨inv_pos.mpr (by linarith), by rw [←one_div]; gcongr⟩

theorem short_arc_straight_error (n : ℕ) (hn : 6≤ n) (τ E : ℝ)
    (hτ : 0≤τ) (ht : τ≤ 1/1000) (hE₀ : 0≤ E) (hE : E≤ (n:ℝ)/3) :
    (4*(Real.sqrt E*(3:ℝ)^(n:ℝ)⁻¹*(1/2)^2 /
          ((2-(n:ℝ)⁻¹)*Real.sqrt (1-(1/2:ℝ)^4))) +
      2*(2*E*(3/2:ℝ)^(4*(n:ℝ)⁻¹)*(3:ℝ)^(-3*(n:ℝ)⁻¹) /
          (3*(n:ℝ)⁻¹*(1-(1/2:ℝ)^4))))*τ/(1/3-τ) ≤ (3*(n:ℝ)^2+4*(n:ℝ))*τ := by
  let N : ℝ := n
  let x : ℝ := (n:ℝ)⁻¹
  have hN : 6≤ N := by change (6:ℝ)≤ n; exact_mod_cast hn
  have hN₀ : 0< N := by linarith
  have hnx : N*x=1 := mul_inv_cancel₀ hN₀.ne'
  obtain ⟨hx₀,hx⟩ : 0< x ∧ x≤ 1/6 := large_reciprocal_degree_bounds n hn
  change E≤ N/3 at hE
  have hH : Real.sqrt E ≤ N/3 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤ N/3)).mp
    rw [Real.sq_sqrt hE₀]
    have hprod := mul_nonneg (show 0≤ N/3 by linarith) (show 0≤ N/3-1 by linarith)
    nlinarith only [hE,hprod]
  have h3 : (3:ℝ)^x ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3) (show x≤ 1 by linarith)
  have hr : (3/4:ℝ)≤ Real.sqrt (1-(1/2:ℝ)^4) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤ 1-(1/2:ℝ)^4),
      Real.sqrt_nonneg (1-(1/2:ℝ)^4)]
  have hden : 1≤ (2-x)*Real.sqrt (1-(1/2:ℝ)^4) := by
    have h := mul_le_mul (show 3/2≤ 2-x by linarith) hr (by norm_num) (by linarith)
    linarith
  have hA : Real.sqrt E*(3:ℝ)^x*(1/2)^2/((2-x)*Real.sqrt (1-(1/2:ℝ)^4)) ≤ N/4 := by
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).mpr
    have h := mul_le_mul hH h3 (by positivity : 0≤ (3:ℝ)^x) (by positivity : 0≤ N/3)
    nlinarith only [h,mul_le_mul_of_nonneg_left hden (show 0≤ N/4 by positivity)]
  have hc : (3/2:ℝ)^(4*x) ≤ 3/2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3/2) (show 4*x≤ 1 by linarith)
  have hneg : (3:ℝ)^(-3*x) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤ 3) (show -3*x≤ 0 by linarith)
  have hB : 2*E*(3/2:ℝ)^(4*x)*(3:ℝ)^(-3*x)/(3*x*(1-(1/2:ℝ)^4)) ≤ 16/45*N^2 := by
    apply (div_le_iff₀ (mul_pos (by positivity : 0< 3*x) (by norm_num))).mpr
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤ 2))
      hc (by positivity : 0≤ (3/2:ℝ)^(4*x)) (by positivity)) hneg
      (by positivity : 0≤ (3:ℝ)^(-3*x)) (by positivity)
    have hh : (16/45*N^2)*(3*x*(1-(1/2:ℝ)^4))=N := by
      calc
        _ = N*(N*x) := by ring
        _ = _ := by rw [hnx,mul_one]
    rw [hh]
    linarith
  change (4*_ + 2*_)*τ/(1/3-τ) ≤ (3*N^2+4*N)*τ
  apply (div_le_iff₀ (by linarith : 0 < 1/3-τ)).mpr
  have hsum := add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤ 4))
    (mul_le_mul_of_nonneg_left hB (by norm_num : (0:ℝ)≤ 2))
  have hs : 4*(N/4)+2*(16/45*N^2) ≤ (3*N^2+4*N)/4 := by nlinarith only [sq_nonneg N]
  have hfinal := mul_le_mul_of_nonneg_right (hsum.trans hs) hτ
  have hfac := mul_le_mul_of_nonneg_left (show 1/4≤ 1/3-τ by linarith)
    (show 0≤ (3*N^2+4*N)*τ by positivity)
  linarith only [hfinal,hfac]


end EHP


theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro τ E hτ ht hE0 hE
  have h := EHP.short_arc_straight_error 9 (by decide) τ E hτ.le (by linarith) hE0 (by norm_num; exact hE)
  norm_num at h ⊢
  linarith only [h,ht]
