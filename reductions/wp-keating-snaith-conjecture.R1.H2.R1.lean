import OMAReductions.R_wp_keating_snaith_conjecture_R1

/-!
Decomposes `wp-keating-snaith-conjecture.R1.H2` (`-(1/2) < k`, `k ≠ 0, 1, 2`) into three regimes:
- `H1`: sub-quadratic non-integer moments (`-(1/2) < k < 2`, `k ≠ 0, 1`).
- `H2`: higher integer moments (`k = m` for `m : ℕ` with `3 ≤ m`).
- `H3`: higher non-integer moments (`2 < k`, `∀ m : ℕ, (m : ℝ) ≠ k`).
-/

open Filter MeasureTheory OMA.S_wp_keating_snaith_conjecture
open scoped BigOperators ENNReal Topology

namespace OMA.R_wp_keating_snaith_conjecture_R1_H2_R1

/-- Sub-quadratic fractional Keating-Snaith moments (`-(1 / 2 : ℝ) < k < 2`, `k ≠ 0`, `k ≠ 1`). -/
def H1 : Prop :=
  ∀ k : ℝ, -(1 / 2 : ℝ) < k → k < 2 → k ≠ 0 → k ≠ 1 → 0 ≤ arithmeticFactor k →
    let C := arithmeticFactor k * Real.exp
      (2 * logBarnesOnePlus k - logBarnesOnePlus (2 * k))
    Tendsto (fun T : ℝ =>
      moment k T / ENNReal.ofReal (T * C * Real.log T ^ (k ^ 2))) atTop (𝓝 1)

/-- Higher integer Keating-Snaith moments (`k = m` with `m : ℕ`, `3 ≤ m`). -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → 0 ≤ arithmeticFactor (m : ℝ) →
    let k : ℝ := (m : ℝ)
    let C := arithmeticFactor k * Real.exp
      (2 * logBarnesOnePlus k - logBarnesOnePlus (2 * k))
    Tendsto (fun T : ℝ =>
      moment k T / ENNReal.ofReal (T * C * Real.log T ^ (k ^ 2))) atTop (𝓝 1)

/-- Higher non-integer Keating-Snaith moments (`2 < k` and `k ∉ ℕ`). -/
def H3 : Prop :=
  ∀ k : ℝ, 2 < k → (∀ m : ℕ, (m : ℝ) ≠ k) → 0 ≤ arithmeticFactor k →
    let C := arithmeticFactor k * Real.exp
      (2 * logBarnesOnePlus k - logBarnesOnePlus (2 * k))
    Tendsto (fun T : ℝ =>
      moment k T / ENNReal.ofReal (T * C * Real.log T ^ (k ^ 2))) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → OMA.R_wp_keating_snaith_conjecture_R1.H2 := by
  intro h1 h2 h3 k hgt hne0 hne1 hne2 hnonneg
  rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
  · exact h1 k hgt hlt2 hne0 hne1 hnonneg
  · by_cases hint : ∃ m : ℕ, (m : ℝ) = k
    · rcases hint with ⟨m, rfl⟩
      have hm3 : 3 ≤ m := by
        by_contra hlt
        push Not at hlt
        have hle2 : (m : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hlt
        linarith
      exact h2 m hm3 hnonneg
    · push Not at hint
      exact h3 k hgt2 hint hnonneg

end OMA.R_wp_keating_snaith_conjecture_R1_H2_R1
