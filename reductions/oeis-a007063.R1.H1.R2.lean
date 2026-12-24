import OMAReductions.R_oeis_a007063_R1

namespace OMA.R_oeis_a007063_R1_H1_R2

/-- Each right-edge trajectory has a fixed positive lag with sublinear column displacement. -/
def H1 : Prop :=
  ∀ i p : ℕ, 1 ≤ i → 1 ≤ p → p < 2 * i → 2 * i ≤ p + 3 →
    ∀ f : ℕ → ℕ, f 0 = p →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = i + t then 0
        else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
      ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T,
        m * ((f t - f (t + L)) + (f (t + L) - f t)) ≤ i + t

/-- For any active initial column, a sublinear fixed-lag displacement guarantees expulsion. -/
def H2 : Prop :=
  ∀ i p : ℕ, 1 ≤ i → 1 ≤ p → p < 2 * i →
    ∀ f : ℕ → ℕ, f 0 = p →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = i + t then 0
        else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
      (∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T,
        m * ((f t - f (t + L)) + (f (t + L) - f t)) ≤ i + t) → ∃ t, f t = i + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1.H1 := by
  intro regular rigid i p hi hp hlt edge f hf step
  exact rigid i p hi hp hlt f hf step (regular i p hi hp hlt edge f hf step)

end OMA.R_oeis_a007063_R1_H1_R2
