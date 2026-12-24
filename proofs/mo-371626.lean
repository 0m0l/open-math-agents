import OMAStatements.S_mo_371626
import Mathlib

open Filter Topology Finset BigOperators
open OMA.S_mo_371626

private lemma trig_341 (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_371626.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Exponent 3 vs 2 and sharp Euler-product bound
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hl : 1 < Real.log x := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx
      nlinarith [sq_pos_of_pos (by linarith : 0 < Real.log x)]
    · have hinv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hne : Real.log x ≠ 0 := (Real.log_pos hx).ne'
      field_simp [hne]
    · intro S φ hS
      refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have h1mp_pos : 0 < 1 - 1 / (p : ℝ) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2; linarith
        have hcos_hi : Real.cos (φ p) ≤ 1 := Real.cos_le_one (φ p)
        have hq_lo : (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
          nlinarith [show (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 by field_simp; ring,
            show 2 * Real.cos (φ p) / (p : ℝ) ≤ 2 / (p : ℝ) by
              rw [div_le_div_iff_of_pos_right hp_pos]; linarith]
        have hq_pos : 0 < 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 :=
          lt_of_lt_of_le (sq_pos_of_pos h1mp_pos) hq_lo
        unfold sym2InvLocal; positivity
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have h1mp_pos : 0 < 1 - 1 / (p : ℝ) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2; linarith
        have hcos_hi : Real.cos (φ p) ≤ 1 := Real.cos_le_one (φ p)
        have hq_lo : (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
          nlinarith [show (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 by field_simp; ring,
            show 2 * Real.cos (φ p) / (p : ℝ) ≤ 2 / (p : ℝ) by
              rw [div_le_div_iff_of_pos_right hp_pos]; linarith]
        unfold sym2InvLocal
        rw [inv_pow]
        exact inv_anti₀ (pow_pos h1mp_pos 3) (by
          rw [pow_succ]; exact mul_le_mul_of_nonneg_right hq_lo h1mp_pos.le)
    · intro S hS
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      unfold sym2InvLocal
      rw [Real.cos_zero, mul_one, inv_pow]
      congr 1
      field_simp; ring
  · -- 2. Mertens 3-4-1 trigonometric inequality and exponential product bound
    refine ⟨fun θ ↦ ⟨trig_341 θ, by rw [trig_341]; positivity⟩, ?_⟩
    intro c σ t hc hsum
    have hnn : ∀ n : ℕ, 0 ≤ c n * (n : ℝ) ^ (-σ) := fun n ↦
      mul_nonneg (hc n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hsum1 : Summable (fun n : ℕ ↦ c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) := by
      refine Summable.of_norm_bounded hsum fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n)]
      exact mul_le_of_le_one_right (hnn n) (Real.abs_cos_le_one _)
    have hsum2 : Summable (fun n : ℕ ↦ c n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n)) := by
      refine Summable.of_norm_bounded hsum fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn n)]
      exact mul_le_of_le_one_right (hnn n) (Real.abs_cos_le_one _)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    push_cast
    rw [← tsum_mul_left, ← tsum_mul_left,
      ← (hsum.mul_left 3).tsum_add (hsum1.mul_left 4),
      ← ((hsum.mul_left 3).add (hsum1.mul_left 4)).tsum_add hsum2]
    refine tsum_nonneg fun n ↦ ?_
    have hfac : 3 * (c n * (n : ℝ) ^ (-σ)) + 4 * (c n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
          c n * (n : ℝ) ^ (-σ) * Real.cos (2 * t * Real.log n) =
        c n * (n : ℝ) ^ (-σ) * (3 + 4 * Real.cos (t * Real.log n) + Real.cos (2 * (t * Real.log n))) := by
      ring
    rw [hfac, trig_341]
    exact mul_nonneg (hnn n) (by positivity)
  · -- 3. Goldfeld-Hoffstein-Liemann degree-16 positivity identity
    intro α β m hαβ
    have hpow : α ^ m * β ^ m = 1 := by rw [← mul_pow, hαβ, one_pow]
    have hid : symTrace 4 (α ^ m) (β ^ m) + 3 * symTrace 2 (α ^ m) (β ^ m) + 2 =
        (α ^ m + β ^ m) ^ 4 := by
      unfold symTrace
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul]
      linear_combination -(3 * (α ^ m) ^ 2 + 5 * α ^ m * β ^ m + 3 * (β ^ m) ^ 2 + 2) * hpow
    refine ⟨hid, fun θ ↦ ?_⟩
    set u : ℂ := Complex.exp ((m : ℂ) * θ * Complex.I)
    set v : ℂ := Complex.exp (-(m : ℂ) * θ * Complex.I)
    have huv : u * v = 1 := by
      rw [← Complex.exp_add, show (m : ℂ) * θ * Complex.I + -(m : ℂ) * θ * Complex.I = 0 by ring,
        Complex.exp_zero]
    have hsum_real : u + v = ((2 * Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) := by
      dsimp only [u, v]
      rw [show (m : ℂ) * θ * Complex.I = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(m : ℂ) * θ * Complex.I = ((-((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp [Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have heq4 : symTrace 4 u v + 3 * symTrace 2 u v + 2 =
        (((2 * Real.cos ((m : ℝ) * θ)) ^ 4 : ℝ) : ℂ) := by
      have hid' : symTrace 4 u v + 3 * symTrace 2 u v + 2 = (u + v) ^ 4 := by
        unfold symTrace
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one, mul_one, one_mul]
        linear_combination -(3 * u ^ 2 + 5 * u * v + 3 * v ^ 2 + 2) * huv
      rw [hid', hsum_real, ← Complex.ofReal_pow]
    rw [heq4, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  · -- 4. Explicit Siegel-zero elimination: 3/(σ-β) ≤ 2/(σ-1) + M => 1/(10M) ≤ 1-β
    intro β M hβ0 hβ1 hM hineq
    have hσ_gt : 1 < 1 + 1 / (2 * M) := by linarith [show 0 < 1 / (2 * M) by positivity]
    have h := hineq (1 + 1 / (2 * M)) hσ_gt
    have hden1 : 0 < 1 + 1 / (2 * M) - β := by linarith
    have hden2 : 0 < 1 + 1 / (2 * M) - 1 := by positivity
    have heq : 2 / (1 + 1 / (2 * M) - 1) + M = 5 * M := by field_simp [hM.ne']; ring
    rw [heq, div_le_iff₀ hden1] at h
    have hmul : 3 ≤ 5 * M * (1 - β) + 5 / 2 := by
      have : 5 * M * (1 + 1 / (2 * M) - β) = 5 * M * (1 - β) + 5 / 2 := by
        field_simp [hM.ne']; ring
      linarith
    rw [div_le_iff₀ (by positivity : 0 < 10 * M)]
    linarith
