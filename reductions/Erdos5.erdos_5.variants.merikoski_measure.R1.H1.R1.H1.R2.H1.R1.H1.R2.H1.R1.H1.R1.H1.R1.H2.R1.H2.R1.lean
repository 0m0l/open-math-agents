import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of the truncated explicit formula for non-real primitive characters
(ported by namespace rename from the twin non-real Siegel-Walfisz explicit-formula node):
- H1: the explicit formula with an explicit multiset of nontrivial zeros. Under the
  zero-free box hypothesis there is a multiset Z of zeros (multiplicity at most the
  analytic order, real part in (0,1), height at most T, real part at least η by the
  functional equation symmetry rho to 1 - conj rho) such that the twisted von Mangoldt sum
  plus the sum of y^rho / rho is at most A (y (log dy)^2 / T + y^(1/2) (log dy)^2 / η).
- H2: the classical zero-counting estimate: the sum of 1 / (1 + |Im rho|) over zeros
  of height at most T is at most A (log d(T+2))^2.
The main proof bounds each term by |y^rho / rho| <= 2 y^(1-η) / (η (1 + |Im rho|)).
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

open Filter Real Finset Function
open scoped Topology BigOperators ArithmeticFunction.vonMangoldt Classical

-- Truncated explicit formula with the nontrivial zeros up to height T.
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ y : ℝ, 2 ≤ y → ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ T : ℝ, 2 ≤ T → T ≤ y →
        (∀ s : ℂ, 1 - η < s.re → |s.im| ≤ T → χ.LFunction s ≠ 0) →
        ∃ Z : Multiset ℂ,
          (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) ∧
          (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) ∧
          (∀ ρ ∈ Z, η ≤ ρ.re) ∧
          ‖∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ) +
              (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum‖ ≤
            A * (y * (log ((d : ℝ) * y)) ^ 2 / T +
              y ^ (1 / 2 : ℝ) * (log ((d : ℝ) * y)) ^ 2 / η)

-- Zero counting: the harmonic sum over zeros up to height T.
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ (d : ℕ) [NeZero d], 2 < d →
    ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → ¬ χ ^ 2 = 1 →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Multiset ℂ,
        (∀ ρ ∈ Z, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∀ ρ : ℂ, (Z.count ρ : ℕ∞) ≤ analyticOrderAt χ.LFunction ρ) →
        (Z.map fun ρ => 1 / (1 + |ρ.im|)).sum ≤ A * (log ((d : ℝ) * (T + 2))) ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A₁, hA₁, hEF⟩ ⟨A₂, hA₂, hZD⟩
  refine ⟨A₁ + 8 * A₂, by positivity, ?_⟩
  intro d hNZ hd χ hprim hreal y hy η hη0 hη1 T hT2 hTy hbox
  obtain ⟨Z, hZ, hcnt, hre, hEFb⟩ := hEF d hd χ hprim hreal y hy η hη0 hη1 T hT2 hTy hbox
  have hsum := hZD d hd χ hprim hreal T hT2 Z hZ hcnt
  set S := ∑ n ∈ range (⌊y⌋₊ + 1), χ (n : ZMod d) * (Λ n : ℂ) with hS
  set Sz := (Z.map fun ρ => (y : ℂ) ^ ρ / ρ).sum with hSz
  set L := log ((d : ℝ) * y) with hL
  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdy : (6 : ℝ) ≤ d * y := by nlinarith
  have hL1 : 1 ≤ L := by
    have he : Real.exp 1 ≤ (d : ℝ) * y := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ L := by linarith
  -- bound on each zero term
  have hterm : ∀ ρ ∈ Z, ‖(y : ℂ) ^ ρ / ρ‖ ≤ (2 * y ^ (1 - η) / η) * (1 / (1 + |ρ.im|)) := by
    intro ρ hρ
    obtain ⟨hz, hre0, hre1, him⟩ := hZ ρ hρ
    have hreη := hre ρ hρ
    have hreub : ρ.re ≤ 1 - η := by
      by_contra h
      push_neg at h
      exact hbox ρ h him hz
    have hnρ : η * (1 + |ρ.im|) / 2 ≤ ‖ρ‖ := by
      have h1 := Complex.abs_re_le_norm ρ
      have h2 := Complex.abs_im_le_norm ρ
      have h3 : η ≤ |ρ.re| := le_trans hreη (le_abs_self _)
      have h4 : η * |ρ.im| ≤ 1 * |ρ.im| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg ρ.im)
      linarith
    have hpos : 0 < η * (1 + |ρ.im|) / 2 := by positivity
    have hnorm : ‖(y : ℂ) ^ ρ / ρ‖ = y ^ ρ.re / ‖ρ‖ := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    rw [hnorm]
    have hyr : y ^ ρ.re ≤ y ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hy1 hreub
    calc y ^ ρ.re / ‖ρ‖ ≤ y ^ (1 - η) / (η * (1 + |ρ.im|) / 2) :=
          div_le_div₀ (Real.rpow_nonneg hy0.le _) hyr hpos hnρ
      _ = (2 * y ^ (1 - η) / η) * (1 / (1 + |ρ.im|)) := by
          field_simp
  have hc0 : 0 ≤ 2 * y ^ (1 - η) / η := by positivity
  have hSzb : ‖Sz‖ ≤ (2 * y ^ (1 - η) / η) * (A₂ * (log ((d : ℝ) * (T + 2))) ^ 2) := by
    calc ‖Sz‖ ≤ (Z.map fun ρ => ‖(y : ℂ) ^ ρ / ρ‖).sum :=
          (norm_multiset_sum_le _).trans_eq (by rw [Multiset.map_map]; rfl)
      _ ≤ (Z.map fun ρ => (2 * y ^ (1 - η) / η) * (1 / (1 + |ρ.im|))).sum :=
          Multiset.sum_map_le_sum_map _ _ hterm
      _ = (2 * y ^ (1 - η) / η) * (Z.map fun ρ => 1 / (1 + |ρ.im|)).sum :=
          Multiset.sum_map_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hc0
  -- logarithm comparison
  have hlogT : log ((d : ℝ) * (T + 2)) ≤ 2 * L := by
    have k1 := mul_le_mul_of_nonneg_left (show T + 2 ≤ 2 * y by linarith) hd0.le
    have k2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ d * y by linarith)
      (show (0 : ℝ) ≤ d * y by linarith)
    have h1 : (d : ℝ) * (T + 2) ≤ ((d : ℝ) * y) ^ 2 := by nlinarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hlogT0 : 0 ≤ log ((d : ℝ) * (T + 2)) := Real.log_nonneg (by nlinarith)
  have hL23 : L ^ 2 ≤ L ^ 3 := by
    have := mul_le_mul_of_nonneg_left hL1 (sq_nonneg L)
    nlinarith
  have hsq : (log ((d : ℝ) * (T + 2))) ^ 2 ≤ 4 * L ^ 3 := by
    have := pow_le_pow_left₀ hlogT0 hlogT 2
    nlinarith
  set P : ℝ := y ^ (1 - η) * L ^ 3 / η with hPdef
  set Q : ℝ := y * L ^ 2 / T with hQdef
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 ≤ Q := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hy12 : y ^ (1 / 2 : ℝ) ≤ y ^ (1 - η) := Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
  have hPle : y ^ (1 / 2 : ℝ) * L ^ 2 / η ≤ P := by
    rw [hPdef]
    apply div_le_div_of_nonneg_right _ hη0.le
    exact mul_le_mul hy12 hL23 (sq_nonneg _) (Real.rpow_nonneg hy0.le _)
  have hE1 : ‖S + Sz‖ ≤ A₁ * (Q + P) :=
    le_trans hEFb (mul_le_mul_of_nonneg_left (by linarith) hA₁.le)
  have hE2 : ‖Sz‖ ≤ 8 * A₂ * P := by
    refine hSzb.trans ?_
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hA₂.le) hc0
    refine k.trans (le_of_eq ?_)
    rw [hPdef]
    field_simp
    ring
  have htri : ‖S‖ ≤ ‖S + Sz‖ + ‖Sz‖ := by
    calc ‖S‖ = ‖(S + Sz) - Sz‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hAQ := mul_nonneg hA₂.le hQ0
  nlinarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
