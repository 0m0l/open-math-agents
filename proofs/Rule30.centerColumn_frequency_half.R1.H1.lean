import OMAReductions.R_Rule30_centerColumn_frequency_half_R1

/-!
# A vanishing signed discrepancy gives density one half

The argument works for every Boolean sequence. The separate hypothesis H2
in the parent reduction asks for the discrepancy estimate for Rule 30.
-/

namespace BooleanFrequency

def count (b : ℕ → Bool) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => b j).card

theorem discrepancy (b : ℕ → Bool) (n : ℕ) :
    (∑ j ∈ Finset.range n, if b j then (1 : ℤ) else -1) =
      2 * (count b n : ℤ) - n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : b n = true <;>
      simp [count, Finset.range_add_one, Finset.filter_insert, h] <;> omega

theorem partial_eq (b : ℕ → Bool) (n : ℕ) :
    ({j : ℕ | b j} : Set ℕ).partialDensity Set.univ n = (count b n : ℝ) / n := by
  have hs : ({j : ℕ | b j} ∩ Set.Iio n : Set ℕ) =
      ↑((Finset.range n).filter fun j => b j) := by
    ext x
    simp [and_comm]
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, hs, Set.ncard_coe_finset,
    Set.ncard_Iio_nat, count]

theorem density (b : ℕ → Bool)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (k : ℤ) * |∑ t ∈ Finset.range N, if b t then (1 : ℤ) else -1| ≤ N) :
    ({j : ℕ | b j} : Set ℕ).HasDensity (1 / 2) := by
  rw [Set.HasDensity, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (one_div_pos.mpr hε) hk
  have hk0 : 0 < k := by exact_mod_cast hkpos
  obtain ⟨A, hA⟩ := h k hk0
  refine ⟨max A 1, fun n hn => ?_⟩
  have hn0 : 0 < n := le_trans (le_max_right _ _) hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hi := hA n (le_trans (le_max_left _ _) hn)
  rw [discrepancy] at hi
  have hr : (k : ℝ) * |2 * (count b n : ℝ) - n| ≤ n := by exact_mod_cast hi
  have hbound : |2 * (count b n : ℝ) - n| ≤ n / (k : ℝ) :=
    (le_div_iff₀ hkpos).2 (by simpa [mul_comm] using hr)
  have hεk : 1 < ε * k := by simpa [mul_comm] using (div_lt_iff₀ hε).mp hk
  have hstrict : (n : ℝ) / k < ε * n := (div_lt_iff₀ hkpos).2 (by
    nlinarith [mul_lt_mul_of_pos_right hεk hnpos])
  rw [Real.dist_eq, partial_eq, show (count b n : ℝ) / n - 1 / 2 =
      (2 * (count b n : ℝ) - n) / (2 * n) by field_simp,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
  apply (div_lt_iff₀ (by positivity)).2
  exact (hbound.trans_lt hstrict).trans_le (by nlinarith [mul_pos hε hnpos])

end BooleanFrequency

theorem OMA.solution : OMA.R_Rule30_centerColumn_frequency_half_R1.H1 := by
  exact BooleanFrequency.density Rule30.centerColumn


