import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H1_R1

-- Credit: @icypeppers
/-!
Delete positions 0 and 1. In the new numbering the fixed red points
are 100 and 113, exchanged by reflection about the centre of 0..213.
The step-three line from 84 to 126 needs a red point. The two points
87 and 126 would complete red triples with the fixed pair. For the
other points it suffices to check one member of each reflected pair.

The first three tests are ordered from the centre outwards. Each
successful test fixes two further blue cells for all subsequent tests.
The last four tests are grouped together because they have fewer
remaining branches in a search by unit propagation.
-/

namespace OMA.R_Green14_W_3_15_R2_H2_R2_H1_R1_H4_R1

def H1 : Prop :=
  ∀ c : ℕ → Bool, c 100 = true → c 113 = true →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 214 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 214 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    c 105 = false

def H2 : Prop :=
  ∀ c : ℕ → Bool, c 100 = true → c 113 = true →
    c 105 = false → c 108 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 214 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 214 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    c 102 = false

def H3 : Prop :=
  ∀ c : ℕ → Bool, c 100 = true → c 113 = true →
    c 105 = false → c 108 = false →
    c 102 = false → c 111 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 214 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 214 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    c 99 = false

def H4 : Prop :=
  ∀ c : ℕ → Bool, c 100 = true → c 113 = true →
    c 105 = false → c 108 = false →
    c 102 = false → c 111 = false →
    c 99 = false → c 114 = false →
    (∀ a d : ℕ, 0 < d → a + 2 * d < 214 → ¬ ∀ t ≤ 2, c (a + t * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 14 * d < 214 → ¬ ∀ t ≤ 14, c (a + t * d) = false) →
    c 96 = false ∧ c 93 = false ∧ c 90 = false ∧ c 84 = false

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R2_H2_R2_H1_R1.H4 := by
  intro h1 h2 h3 h4 c r102 r115 hr hb
  let f := fun x : ℕ => c (2 + x)
  let g := fun x : ℕ => c (2 + (214 - 1 - x))
  have hf := OMA.R_Green14_W_3_15_R2_H2_R2.noMono_shift hr (show 2 + 214 ≤ 216 by decide)
  have bf := OMA.R_Green14_W_3_15_R2_H2_R2.noMono_shift hb (show 2 + 214 ≤ 216 by decide)
  have hg := OMA.R_Green14_W_3_15_R2_H2_R2.noMono_refl hr (show 2 + 214 ≤ 216 by decide)
  have bg := OMA.R_Green14_W_3_15_R2_H2_R2.noMono_refl hb (show 2 + 214 ≤ 216 by decide)
  have b105 := h1 f r102 r115 hf bf
  have b108 := h1 g r115 r102 hg bg
  have b102 := h2 f r102 r115 b105 b108 hf bf
  have b111 := h2 g r115 r102 b108 b105 hg bg
  have b99 := h3 f r102 r115 b105 b108 b102 b111 hf bf
  have b114 := h3 g r115 r102 b108 b105 b111 b102 hg bg
  obtain ⟨b96, b93, b90, b84⟩ := h4 f r102 r115 b105 b108 b102 b111 b99 b114 hf bf
  obtain ⟨b117, b120, b123, _⟩ := h4 g r115 r102 b108 b105 b111 b102 b114 b99 hg bg
  have b87 : f 87 = false := by
    cases h : f 87 with
    | false => rfl
    | true =>
      exfalso
      apply hf 87 13 (by decide) (by decide)
      intro t ht
      interval_cases t
      · exact h
      · exact r102
      · exact r115
  have b126 : f 126 = false := by
    cases h : f 126 with
    | false => rfl
    | true =>
      exfalso
      apply hf 100 13 (by decide) (by decide)
      intro t ht
      interval_cases t
      · exact r102
      · exact r115
      · exact h
  apply bf 84 3 (by decide) (by decide)
  intro t ht
  interval_cases t
  · exact b84
  · exact b87
  · exact b90
  · exact b93
  · exact b96
  · exact b99
  · exact b102
  · exact b105
  · exact b108
  · exact b111
  · exact b114
  · exact b117
  · exact b120
  · exact b123
  · exact b126

end OMA.R_Green14_W_3_15_R2_H2_R2_H1_R1_H4_R1
