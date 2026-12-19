import OMAReductions.R_Green14_W_3_16_R2

/-!
A colouring avoiding both monochromatic progressions must have a red point
in the sixteen consecutive positions 111 through 126. Split according to the
first such point. Each search starts with that point marked red and the
earlier positions in the interval marked blue. The reflected-window witnesses
from the parent remain available in every slice.
-/

namespace OMA.R_Green14_W_3_16_R2_H3_R1

/-- The first red point in the central interval is 111. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 111 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 112 and 113. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 112 ≤ i → i ≤ 113 → c i = true →
    (∀ j, 111 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 114 and 116. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 114 ≤ i → i ≤ 116 → c i = true →
    (∀ j, 111 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

/-- The first red point in the central interval is between 117 and 126. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (i : ℕ), 117 ≤ i → i ≤ 126 → c i = true →
    (∀ j, 111 ≤ j → j < i → c j = false) →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t ≤ 15, c (a + t * d) = false) →
    (∀ n o : ℕ, n = 233 ∨ n = 238 → o + n ≤ 238 →
      (∃ a d : ℕ, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : ℕ, 0 < d ∧ a + 15 * d < n ∧ ∀ t ≤ 15,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_16_R2.H3 := by
  classical
  intro h1 h2 h3 h4 c windows
  by_contra noProgression
  have noRed (a d : ℕ) (hd : 0 < d) (ha : a + 2 * d < 238) :
      ¬ ∀ t ≤ 2, c (a + t * d) = true := by
    intro hr
    exact noProgression ⟨true, a, d, hd, ha, hr⟩
  have noBlue (a d : ℕ) (hd : 0 < d) (ha : a + 15 * d < 238) :
      ¬ ∀ t ≤ 15, c (a + t * d) = false := by
    intro hb
    exact noProgression ⟨false, a, d, hd, ha, hb⟩
  have central : ∃ i : ℕ, 111 ≤ i ∧ i ≤ 126 ∧ c i = true := by
    by_contra missing
    apply noBlue 111 1 (by decide) (by decide)
    intro t ht
    rw [Nat.mul_one]
    cases hc : c (111 + t) with
    | false => rfl
    | true => exact False.elim (missing ⟨111 + t, by omega, by omega, hc⟩)
  let i := Nat.find central
  have hi : 111 ≤ i ∧ i ≤ 126 ∧ c i = true := Nat.find_spec central
  have earlier (j : ℕ) (hj : 111 ≤ j) (hji : j < i) : c j = false := by
    cases hc : c j with
    | false => rfl
    | true => exact False.elim (Nat.find_min central hji ⟨hj, by omega, hc⟩)
  by_cases hFirst : i ≤ 111
  · have hIndex : i = 111 := by omega
    exact h1 c (hIndex ▸ hi.2.2) noRed noBlue windows
  by_cases hSecond : i ≤ 113
  · exact h2 c i (by omega) hSecond hi.2.2 earlier noRed noBlue windows
  by_cases hThird : i ≤ 116
  · exact h3 c i (by omega) hThird hi.2.2 earlier noRed noBlue windows
  exact h4 c i (by omega) hi.2.1 hi.2.2 earlier noRed noBlue windows

end OMA.R_Green14_W_3_16_R2_H3_R1
