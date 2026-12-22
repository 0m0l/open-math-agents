import OMAReductions.R_Erdos120_erdos_120_R1_H2_R1

/-!
# Frequent Geometric-Drop Extraction and Summable vs. Non-Summable Split for Erdős Problem 120 (`R1.H2.R1.H1`)

Unconditionally proves that every strictly decreasing positive sequence `a : ℕ → ℝ` whose
consecutive ratio `a (n + 1) / a n` fails to converge to `1` admits a strict contraction factor
`r ∈ (0, 1)` realized infinitely often (`∃ᶠ n in atTop, a (n + 1) ≤ r * a n`).
Then splits `Erdos120.erdos_120.R1.H2.R1.H1` into:
- `H1`: summable sequences (`Summable a`) with frequent geometric drops;
- `H2`: non-summable sequences (`¬ Summable a`) with frequent geometric drops.
-/

namespace OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2

open Filter Topology Erdos120

private lemma exists_frequent_drop {a : ℕ → ℝ} (ha : StrictAnti a) (hpos : ∀ n, 0 < a n)
    (hratio : ¬ Tendsto (fun n => a (n + 1) / a n) atTop (𝓝 1)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, a (n + 1) ≤ r * a n := by
  rw [Metric.tendsto_atTop] at hratio
  push Not at hratio
  obtain ⟨ε, hε, hfreq⟩ := hratio
  have hdrop : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) ≤ (1 - ε) * a n := by
    intro N
    obtain ⟨n, hnN, hdist⟩ := hfreq N
    have hlt : a (n + 1) < a n := ha (Nat.lt_succ_self n)
    have hdiv_lt : a (n + 1) / a n < 1 := (div_lt_one (hpos n)).mpr hlt
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hdist
    have hle : a (n + 1) / a n ≤ 1 - ε := by linarith
    exact ⟨n, hnN, (div_le_iff₀ (hpos n)).mp hle⟩
  obtain ⟨n₀, _, hn₀⟩ := hdrop 0
  have hr_pos : 0 < 1 - ε := by
    by_contra hle
    push Not at hle
    have : (1 - ε) * a n₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (hpos n₀).le
    linarith [hpos (n₀ + 1)]
  refine ⟨1 - ε, hr_pos, by linarith, Filter.frequently_atTop.mpr hdrop⟩

/-- Summable strictly decreasing positive null sequences with frequent geometric drops. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, a (n + 1) ≤ r * a n) →
    Summable a →
    ∃ B : Set ℝ, B ⊆ Set.range a ∧ Erdos120For B

/-- Non-summable strictly decreasing positive null sequences with frequent geometric drops. -/
def H2 : Prop :=
  ∀ a : ℕ → ℝ, StrictAnti a → (∀ n, 0 < a n) → Tendsto a atTop (𝓝 0) →
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ᶠ n in atTop, a (n + 1) ≤ r * a n) →
    ¬ Summable a →
    ∃ B : Set ℝ, B ⊆ Set.range a ∧ Erdos120For B

theorem main :
    H1 → H2 → OMA.R_Erdos120_erdos_120_R1_H2_R1.H1 := by
  intro h1 h2 a ha hpos hlim hratio
  have hdrop := exists_frequent_drop ha hpos hratio
  by_cases hsum : Summable a
  · exact h1 a ha hpos hlim hdrop hsum
  · exact h2 a ha hpos hlim hdrop hsum

end OMA.R_Erdos120_erdos_120_R1_H2_R1_H1_R2
