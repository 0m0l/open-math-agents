import OMAReductions.R_OeisA115366_conjecture_R2
import Mathlib

/-!
# Proof of `OeisA115366.conjecture.R2.H1`

Bridge: with `x n = a n / π(10^n)`, the cross-multiplied bound gives
`|x m - x n| ≤ 1/k` for `m, n ≥ N`, so `x` is Cauchy and converges to some `L`; the window
`1.77 ≤ x n ≤ 1.78`, valid eventually, passes to the limit.
-/

open Filter in
theorem OMA.solution : OMA.R_OeisA115366_conjecture_R2.H1 := by
  intro h
  set x : ℕ → ℝ := fun n => (OeisA115366.a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ) with hx
  have hC : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h (k + 1) (Nat.succ_pos k)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hpN, -, -, hc⟩ := hN n hn N le_rfl
    obtain ⟨hpn, -, -, -⟩ := hN N le_rfl n hn
    have hpNR : (0 : ℝ) < Nat.primeCounting' (10 ^ N) := by exact_mod_cast hpN
    have hpnR : (0 : ℝ) < Nat.primeCounting' (10 ^ n) := by exact_mod_cast hpn
    have hcR := (Int.cast_le (R := ℝ)).mpr hc
    push_cast at hcR
    rw [Real.dist_eq, hx]
    simp only
    rw [div_sub_div _ _ hpnR.ne' hpNR.ne', abs_div, abs_of_pos (mul_pos hpnR hpNR),
      div_lt_iff₀ (mul_pos hpnR hpNR)]
    have hk' : 1 < ε * ((k : ℝ) + 1) := by
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith
    have hab := abs_nonneg ((OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ) -
      (Nat.primeCounting' (10 ^ n) : ℝ) * (OeisA115366.a N : ℝ))
    have hsw : |(OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ) -
        (Nat.primeCounting' (10 ^ n) : ℝ) * (OeisA115366.a N : ℝ)|
        = |(OeisA115366.a n : ℝ) * (Nat.primeCounting' (10 ^ N) : ℝ) -
        (OeisA115366.a N : ℝ) * (Nat.primeCounting' (10 ^ n) : ℝ)| := by ring_nf
    rw [hsw] at hab ⊢
    have hpp := mul_pos hpnR hpNR
    nlinarith [mul_le_mul_of_nonneg_left hcR hε.le, mul_nonneg (sub_nonneg.mpr hk'.le) hab]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨N, hN⟩ := h 1 one_pos
  have hev : ∀ᶠ n in atTop, (1.77 : ℝ) ≤ x n ∧ x n ≤ 1.78 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨hp, h1, h2, -⟩ := hN n hn n hn
    have hpR : (0 : ℝ) < Nat.primeCounting' (10 ^ n) := by exact_mod_cast hp
    have h1R : (177 : ℝ) * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n := by
      exact_mod_cast h1
    have h2R : (100 : ℝ) * OeisA115366.a n ≤ 178 * Nat.primeCounting' (10 ^ n) := by
      exact_mod_cast h2
    rw [hx]
    constructor
    · rw [le_div_iff₀ hpR]
      norm_num
      linarith
    · rw [div_le_iff₀ hpR]
      norm_num
      linarith
  exact ⟨L, hL, ge_of_tendsto hL (hev.mono fun n h => h.1),
    le_of_tendsto hL (hev.mono fun n h => h.2)⟩
