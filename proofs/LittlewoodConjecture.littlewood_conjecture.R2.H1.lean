import OMAReductions.R_LittlewoodConjecture_littlewood_conjecture_R2
import Mathlib

/-!
Write `u n = n ‖nα‖ ‖nβ‖ ≥ 0`. The hypothesis says that for every `m`, arbitrarily large `n` have
`(m + 1) u n ≤ 1`, i.e. `u n ≤ 1 / (m + 1)` frequently. Hence `liminf u ≤ 1 / (m + 1)` for every
`m`, so `liminf u ≤ 0`; and `u ≥ 0` gives `liminf u ≥ 0`. The boundedness side conditions of the
liminf come from `u ≥ 0` and from `u ≤ 1` holding frequently.
-/

open Filter

theorem littlewood_liminf_zero_of_freq (u : ℕ → ℝ) (h0 : ∀ n, 0 ≤ u n)
    (h : ∀ m N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧ ((m : ℝ) + 1) * u n ≤ 1) :
    atTop.liminf u = 0 := by
  have hfreq : ∀ m : ℕ, ∃ᶠ n in atTop, u n ≤ 1 / ((m : ℝ) + 1) := by
    intro m
    rw [Filter.frequently_atTop]
    intro N₀
    obtain ⟨n, hn, hle⟩ := h m N₀
    refine ⟨n, hn, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u := Filter.isBoundedUnder_of ⟨0, fun n => h0 n⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u := by
    refine ⟨1, fun a ha => ?_⟩
    obtain ⟨n, hn1, hn2⟩ := ((hfreq 0).and_eventually ha).exists
    simp only [Nat.cast_zero, zero_add, div_one] at hn1
    exact le_trans hn2 hn1
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : atTop.liminf u ≤ 1 / ((m : ℝ) + 1) :=
      Filter.liminf_le_of_frequently_le (hfreq m) hbdd
    have hks : 1 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hmpos]
      rw [div_lt_iff₀ hε] at hm
      linarith
    linarith
  · exact Filter.le_liminf_of_le hcobdd (Filter.Eventually.of_forall h0)

theorem OMA.solution : OMA.R_LittlewoodConjecture_littlewood_conjecture_R2.H1 := by
  intro h α β
  exact littlewood_liminf_zero_of_freq _
    (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (distToNearestInt_nonneg _))
      (distToNearestInt_nonneg _)) (h α β)
