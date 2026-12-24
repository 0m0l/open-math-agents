import OMAReductions.R_oeis_a007063_R1_H1_R1

namespace OMA.R_oeis_a007063_R1_H1_R1_H2_R1

/-- Even case of `oeis-a007063.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ i : ℕ, Even i → 2 ≤ i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 2 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

/-- Odd case of `oeis-a007063.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ i : ℕ, Odd i → 2 ≤ i → ∀ f : ℕ → ℕ, f 0 = 2 * i - 2 →
    (∀ t, f (t + 1) =
      if f t = 0 ∨ f t = i + t then 0
      else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
    ∃ t, f t = i + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1.H2 := by
  intro h1 h2 i
  rcases Nat.even_or_odd i with he | ho
  · exact h1 i he
  · exact h2 i ho

end OMA.R_oeis_a007063_R1_H1_R1_H2_R1
