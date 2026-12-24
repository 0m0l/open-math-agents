import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2

private theorem coefficient_bound (n : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ‖∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X),
      (ArithmeticFunction.moebius d : ℂ)‖ ≤ X := by
  classical
  let D := n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X)
  have hD : D ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro d hd
    obtain ⟨hd, hdX⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor hdX⟩
  calc
    _ ≤ ∑ d ∈ D, ‖(ArithmeticFunction.moebius d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
    _ = (D.card : ℝ) := by simp
    _ ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast (Finset.card_le_card hD).trans_eq (by simp)
    _ ≤ X := Nat.floor_le hX

private theorem geometric_bound {Y : ℝ} (hY : 0 < Y) (c : ℝ) :
    ∃ g : ℕ → ℝ, HasSum g (c * (1 + 2 * Y)) ∧
      (0 ≤ c → ∀ n : ℕ, c * Real.exp (-(n : ℝ) / (2 * Y)) ≤ g n) := by
  let r : ℝ := (1 + (2 * Y)⁻¹)⁻¹
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    exact inv_lt_one_iff₀.mpr (Or.inr (lt_add_of_pos_right _ (by positivity)))
  have hinv : (1 - r)⁻¹ = 1 + 2 * Y := by
    dsimp [r]
    have hne : (1 + (2 * Y)⁻¹) ≠ 0 := ne_of_gt (by positivity)
    have hdiff : 1 - (1 + (2 * Y)⁻¹)⁻¹ ≠ 0 := by
      change 1 - r ≠ 0
      exact sub_ne_zero.mpr hr1.ne'
    field_simp [hY.ne', hne, hdiff]
    ring
  refine ⟨fun n => c * r ^ n, ?_, ?_⟩
  · rw [← hinv]
    exact (hasSum_geometric_of_lt_one hr0.le hr1).mul_left c
  · intro hc n
    have hexp : Real.exp (-(2 * Y)⁻¹) ≤ r := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity)
        (by simpa [add_comm] using Real.add_one_le_exp ((2 * Y)⁻¹))
    have heq : -(n : ℝ) / (2 * Y) = (n : ℝ) * (-(2 * Y)⁻¹) := by
      simp [div_eq_mul_inv, neg_mul, mul_neg]
    rw [heq, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp _) hc

theorem tail_bound (k : ℕ) (hk : 8 ≤ k) (z : ℂ) (hz : 0 ≤ z.re) :
    let T : ℝ := (2 : ℝ) ^ k
    let Y : ℝ := T ^ (1 / 2 : ℝ)
    let N : ℕ := 2 ^ (Nat.log 2 ⌊Y * (Real.log T) ^ 2⌋₊ + 1)
    let X : ℝ := 2 * T ^ (1 / 100 : ℝ)
    ‖∑' n : ℕ, if N < n then
      ((∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ X),
        (ArithmeticFunction.moebius d : ℂ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)) *
        (n : ℂ) ^ (-z)
      else 0‖ ≤ 1 / 30 := by
  intro T Y N X
  have hT256 : 256 ≤ T := by
    dsimp [T]
    calc (256 : ℝ) = 2 ^ (8 : ℕ) := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk
  have hT1 : 1 ≤ T := by linarith
  have hT : 0 < T := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hT1 (by norm_num)
  have hY : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hYsq : Y ^ 2 = T := by
    dsimp [Y]
    rw [← Real.rpow_mul_natCast hT.le]
    norm_num
  have hX : X ≤ 2 * Y := by
    dsimp [X, Y]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)) (by norm_num)
  have hX0 : 0 ≤ X := by dsimp [X]; positivity
  have hlog : 4 ≤ Real.log T := by
    have hkR : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    dsimp [T]
    rw [Real.log_pow]
    nlinarith [mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 8)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hN : Y * (Real.log T) ^ 2 < (N : ℝ) := by
    have hfloor : ⌊Y * (Real.log T) ^ 2⌋₊ < N :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hcast : (⌊Y * (Real.log T) ^ 2⌋₊ : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hfloor
    exact (Nat.lt_floor_add_one _).trans_le hcast
  have hsplit (n : ℕ) (hn : N < n) :
      Real.exp (-(n : ℝ) / Y) ≤ (T ^ 2)⁻¹ * Real.exp (-(n : ℝ) / (2 * Y)) := by
    have hnR : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlogSq : 4 * Real.log T ≤ (Real.log T) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ Real.log T by linarith)
        (show 0 ≤ Real.log T - 4 by linarith)]
    have hlarge : 2 * Real.log T ≤ (n : ℝ) / (2 * Y) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ = Y * (4 * Real.log T) := by ring
        _ ≤ Y * (Real.log T) ^ 2 := mul_le_mul_of_nonneg_left hlogSq hY.le
        _ ≤ (n : ℝ) := (hN.trans hnR).le
    have hE : Real.exp (-(n : ℝ) / (2 * Y)) ≤ (T ^ 2)⁻¹ := by
      rw [← Real.exp_log (show 0 < T ^ 2 by positivity), ← Real.exp_neg, Real.log_pow]
      exact Real.exp_le_exp.mpr (by simpa only [Nat.cast_ofNat, neg_div] using neg_le_neg hlarge)
    calc
      _ = Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
  let c : ℝ := (2 * Y) * (T ^ 2)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨g, hsum, hg⟩ := geometric_bound hY c
  refine (tsum_of_norm_bounded hsum ?_).trans ?_
  · intro n
    have hgn := hg hc n
    by_cases hn : N < n
    · rw [if_pos hn, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt ((Nat.zero_le N).trans_lt hn))
      have hnpow : ‖(n : ℂ) ^ (-z)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < (n : ℝ))]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by simpa using neg_nonpos.mpr hz)
      calc
        _ ≤ (2 * Y * Real.exp (-(n : ℝ) / Y)) * 1 := by
          gcongr
          exact (coefficient_bound n hX0).trans hX
        _ ≤ (2 * Y) * ((T ^ 2)⁻¹ * Real.exp (-(n : ℝ) / (2 * Y))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (hsplit n hn) (by positivity)
        _ = c * Real.exp (-(n : ℝ) / (2 * Y)) := by simp [c, mul_assoc]
        _ ≤ g n := hgn
    · rw [if_neg hn, norm_zero]
      exact (mul_nonneg hc (Real.exp_pos _).le).trans hgn
  · calc
      c * (1 + 2 * Y) ≤ c * (3 * Y) := mul_le_mul_of_nonneg_left (by linarith) hc
      _ = 6 / T := by
        dsimp [c]
        field_simp [hT.ne']
        nlinarith [hYsq]
      _ ≤ 1 / 30 := (div_le_iff₀ hT).mpr (by linarith)

end OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro q hq _
  have hqR : (1 / 2 : ℝ) < (q : ℝ) := by
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at hcast
    exact hcast
  refine ⟨8, ?_⟩
  intro k hk z hz _ _ _
  exact OMA.P_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1_H2.tail_bound
    k hk z (by linarith)
