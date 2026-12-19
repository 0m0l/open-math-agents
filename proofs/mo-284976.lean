import OMAStatements.S_mo_284976
import Mathlib

/-!
Write s = sin x ^ 2 and Q n for the product of the 1 + s ^ (2 ^ k), k < n. Telescoping gives
(1 - s) Q n = 1 - s ^ (2 ^ n), so the inverse of Q n tends to 1 - s = cos x ^ 2 (when s = 1,
Q n = 2 ^ n). The product of inverse square roots is the square root of the inverse of Q n, so it
tends to |cos x|. With m the floor of (x + pi/2)/pi, cos x = (-1)^m cos (x - m pi) and
cos (x - m pi) is nonnegative, so (-1)^m |cos x| = cos x.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  have hQ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      Tendsto (fun n : ℕ => (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)))⁻¹) atTop (𝓝 (1 - s)) := by
    intro s h0 h1
    rcases h1.lt_or_eq with hlt | rfl
    · have tele : ∀ n : ℕ, (1 - s) * ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ))
          = 1 - s ^ (2 ^ n : ℕ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ (2 : ℕ) n, pow_mul s (2 ^ n) 2]
          ring
      have hinv : ∀ n : ℕ, (∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)))⁻¹
          = (1 - s) / (1 - s ^ (2 ^ n : ℕ)) := by
        intro n
        have hpos : 0 < ∏ k ∈ Finset.range n, (1 + s ^ (2 ^ k : ℕ)) :=
          Finset.prod_pos (fun k _ => by positivity)
        have hne : 1 - s ^ (2 ^ n : ℕ) ≠ 0 := by
          have := pow_lt_one₀ h0 hlt (pow_ne_zero n two_ne_zero)
          linarith
        rw [eq_div_iff hne, ← tele n, mul_comm (1 - s), ← mul_assoc, inv_mul_cancel₀ hpos.ne',
          one_mul]
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt).comp
        (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))
      have h3 : Tendsto (fun n : ℕ => (1 - s) / (1 - s ^ (2 ^ n : ℕ))) atTop
          (𝓝 ((1 - s) / (1 - 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.sub h2) (by norm_num)
      rw [sub_zero, div_one] at h3
      exact h3.congr (fun n => (hinv n).symm)
    · have hval : ∀ n : ℕ, (∏ k ∈ Finset.range n, (1 + (1 : ℝ) ^ (2 ^ k : ℕ)))⁻¹
          = (2⁻¹ : ℝ) ^ n := by
        intro n
        simp only [one_pow]
        rw [Finset.prod_const, Finset.card_range, one_add_one_eq_two, inv_pow]
      rw [sub_self]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).congr
        (fun n => (hval n).symm)
  have hP : ∀ n : ℕ, ∏ k ∈ Finset.range n, (Real.sqrt (1 + (Real.sin x ^ 2) ^ (2 ^ k : ℕ)))⁻¹
      = Real.sqrt ((∏ k ∈ Finset.range n, (1 + (Real.sin x ^ 2) ^ (2 ^ k : ℕ)))⁻¹) := by
    intro n
    have hnn : ∀ k ∈ Finset.range n, (0 : ℝ) ≤ 1 + (Real.sin x ^ 2) ^ (2 ^ k : ℕ) :=
      fun k _ => by positivity
    rw [Real.sqrt_inv, Real.sqrt_prod _ hnn, Finset.prod_inv_distrib]
  have hlim := (Real.continuous_sqrt.tendsto _).comp
    (hQ (Real.sin x ^ 2) (sq_nonneg _) (Real.sin_sq_le_one x))
  rw [← Real.cos_sq', Real.sqrt_sq_eq_abs] at hlim
  have hsign : (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ * |Real.cos x| = Real.cos x := by
    have hy : Real.cos x = (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ *
        Real.cos (x - (⌊(x + Real.pi / 2) / Real.pi⌋ : ℝ) * Real.pi) := by
      rw [← Real.cos_add_int_mul_pi, sub_add_cancel]
    have hl := Int.floor_le ((x + Real.pi / 2) / Real.pi)
    have hu := Int.lt_floor_add_one ((x + Real.pi / 2) / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at hl
    rw [div_lt_iff₀ Real.pi_pos] at hu
    have hc : 0 ≤ Real.cos (x - (⌊(x + Real.pi / 2) / Real.pi⌋ : ℝ) * Real.pi) := by
      apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      · linarith
      · linarith
    rw [hy, abs_mul, abs_neg_one_zpow, one_mul, abs_of_nonneg hc]
  have h := hlim.const_mul ((-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋)
  rw [hsign] at h
  exact h.congr (fun n => congrArg ((-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ * ·) (hP n).symm)
