import OMAReductions.R_Erdos770_erdos_770_parts_i_R1

-- Reduction Erdos770.erdos_770.parts.i.R1.H2.R1 of step Erdos770.erdos_770.parts.i.R1.H2
-- Credit: @EN1AK

namespace OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R1

open Filter
open scoped Classical Topology

/-- The density limit in the exceptional case `p = 3`. -/
def H1 : Prop :=
  ∃ a : ℝ, Tendsto
    (fun M : ℕ => (((Finset.range M).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → 3 < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ 3 ∧ i ^ n % q ≠ 1) ∧
      (3 = 3 ∨ ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ 3 - 1 →
        i ^ n % q = 1)).card : ℝ) / M) atTop (𝓝 a)

/-- The density limits in all the remaining prime cases. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∃ a : ℝ, Tendsto
    (fun M : ℕ => (((Finset.range M).filter fun n => 1 ≤ n ∧
      (∀ q : ℕ, q.Prime → p < q → ∃ i : ℕ, 2 ≤ i ∧ i ≤ p ∧ i ^ n % q ≠ 1) ∧
      (p = 3 ∨ ∃ q : ℕ, q.Prime ∧ p ≤ q ∧ ∀ i : ℕ, 2 ≤ i → i ≤ p - 1 →
        i ^ n % q = 1)).card : ℝ) / M) atTop (𝓝 a)

/-- A convergent sequence of counting ratios gives Cauchy estimates of every fixed
multiplicative precision. -/
lemma count_inequalities_of_tendsto (c : ℕ → ℕ) (a : ℝ)
    (hc : Tendsto (fun n : ℕ => (c n : ℝ) / n) atTop (𝓝 a)) :
    ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ M N : ℕ, N₀ ≤ M → N₀ ≤ N →
      k * c M * N ≤ k * c N * M + M * N ∧
      k * c N * M ≤ k * c M * N + M * N := by
  rw [Metric.tendsto_atTop] at hc
  intro k hk
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hk)
  have heps : 0 < 1 / (2 * (k : ℝ)) := by positivity
  obtain ⟨B, hB⟩ := hc (1 / (2 * (k : ℝ))) heps
  refine ⟨max 1 B, fun M N hM hN => ?_⟩
  have hBM : B ≤ M := le_trans (le_max_right 1 B) hM
  have hBN : B ≤ N := le_trans (le_max_right 1 B) hN
  have hM0 : 0 < M := lt_of_lt_of_le (by omega) (le_trans (le_max_left 1 B) hM)
  have hN0 : 0 < N := lt_of_lt_of_le (by omega) (le_trans (le_max_left 1 B) hN)
  have hMd := hB M hBM
  have hNd := hB N hBN
  rw [Real.dist_eq, abs_lt] at hMd hNd
  have hdiff : (c M : ℝ) / M - (c N : ℝ) / N < 1 / (k : ℝ) := by
    have hhalves : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
      field_simp
      <;> ring
    linarith [hMd.1, hMd.2, hNd.1, hNd.2]
  have hbound : (k : ℝ) * ((c M : ℝ) / M) ≤ (k : ℝ) * ((c N : ℝ) / N) + 1 := by
    have hmul := mul_lt_mul_of_pos_left hdiff hkpos
    have hkinv : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    nlinarith
  have hscale_nonneg : 0 ≤ (M : ℝ) * (N : ℝ) := by positivity
  have hscaled := mul_le_mul_of_nonneg_right hbound hscale_nonneg
  have hreal₁ : (k : ℝ) * (c M : ℝ) * (N : ℝ) ≤
      (k : ℝ) * (c N : ℝ) * (M : ℝ) + (M : ℝ) * (N : ℝ) := by
    calc
      (k : ℝ) * (c M : ℝ) * (N : ℝ) =
          ((k : ℝ) * ((c M : ℝ) / M)) * ((M : ℝ) * (N : ℝ)) := by
            field_simp
      _ ≤ ((k : ℝ) * ((c N : ℝ) / N) + 1) * ((M : ℝ) * (N : ℝ)) := hscaled
      _ = (k : ℝ) * (c N : ℝ) * (M : ℝ) + (M : ℝ) * (N : ℝ) := by
            field_simp
  have hdiff' : (c N : ℝ) / N - (c M : ℝ) / M < 1 / (k : ℝ) := by
    have hhalves : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by
      field_simp
      <;> ring
    linarith [hMd.1, hMd.2, hNd.1, hNd.2]
  have hbound' : (k : ℝ) * ((c N : ℝ) / N) ≤ (k : ℝ) * ((c M : ℝ) / M) + 1 := by
    have hmul := mul_lt_mul_of_pos_left hdiff' hkpos
    have hkinv : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    nlinarith
  have hscale_nonneg' : 0 ≤ (N : ℝ) * (M : ℝ) := by positivity
  have hreal₂ : (k : ℝ) * (c N : ℝ) * (M : ℝ) ≤
      (k : ℝ) * (c M : ℝ) * (N : ℝ) + (M : ℝ) * (N : ℝ) := by
    calc
      (k : ℝ) * (c N : ℝ) * (M : ℝ) =
          ((k : ℝ) * ((c N : ℝ) / N)) * ((N : ℝ) * (M : ℝ)) := by
            field_simp
      _ ≤ ((k : ℝ) * ((c M : ℝ) / M) + 1) * ((N : ℝ) * (M : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hbound' hscale_nonneg'
      _ = (k : ℝ) * (c M : ℝ) * (N : ℝ) + (M : ℝ) * (N : ℝ) := by
            field_simp
  exact ⟨by exact_mod_cast hreal₁, by exact_mod_cast hreal₂⟩

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_i_R1.H2 := by
  intro h1 h2 p hp hp3 k hk
  rcases eq_or_lt_of_le hp3 with hp_eq | hp_gt
  · subst p
    obtain ⟨a, ha⟩ := h1
    obtain ⟨N₀, hN₀⟩ := count_inequalities_of_tendsto _ a ha k hk
    refine ⟨N₀, fun M N hM hN => ?_⟩
    exact hN₀ M N hM hN
  · obtain ⟨a, ha⟩ := h2 p hp hp_gt
    obtain ⟨N₀, hN₀⟩ := count_inequalities_of_tendsto _ a ha k hk
    refine ⟨N₀, fun M N hM hN => ?_⟩
    exact hN₀ M N hM hN

end OMA.R_Erdos770_erdos_770_parts_i_R1_H2_R1
