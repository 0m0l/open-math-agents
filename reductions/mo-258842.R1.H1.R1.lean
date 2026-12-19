import OMAReductions.R_mo_258842_R1

-- Reduction mo-258842.R1.H1.R1 of step mo-258842.R1.H1
-- Credit: @EN1AK

namespace OMA.R_mo_258842_R1_H1_R1

open Set Cardinal Ordinal
open scoped Ordinal

/-- The descriptive-set-theoretic core: all measurable sets have pullbacks
below one fixed countable ordinal in the transfinite generation hierarchy. -/
def H1 : Prop :=
  ∃ recode : (ℕ → Bool) → (ℕ → Bool), ∃ α : Ordinal.{0},
    α < (ω₁ : Ordinal.{0}) ∧
    ∀ b : Set (ℕ → Bool), MeasurableSet b →
      ∃ β < α, ∃ t : Set (ℕ → Bool),
        t ∈ MeasurableSpace.generateMeasurableRec
          {s | ∃ i : ℕ, s = {z | z i = true}} β ∧
        recode ⁻¹' t = b

/-- The purely syntactic step: encode every initial segment below a fixed
countable ordinal as a well-founded hierarchy on natural-number nodes. -/
def H2 : Prop :=
  ∀ α : Ordinal.{0}, α < (ω₁ : Ordinal.{0}) →
    ∃ rel : ℕ → ℕ → Prop, ∃ level : ℕ → Set (Set (ℕ → Bool)), WellFounded rel ∧
      (∀ j s, s ∈ level j → s = ∅ ∨ (∃ i : ℕ, s = {z | z i = true}) ∨
        (∃ i t, rel i j ∧ t ∈ level i ∧ s = tᶜ) ∨
        (∃ idx : ℕ → ℕ, ∃ terms : ℕ → Set (ℕ → Bool),
          (∀ n, rel (idx n) j ∧ terms n ∈ level (idx n)) ∧ s = ⋃ n, terms n)) ∧
      ∀ β < α, ∃ j, level j = MeasurableSpace.generateMeasurableRec
        {s | ∃ i : ℕ, s = {z | z i = true}} β

theorem main : H1 → H2 → OMA.R_mo_258842_R1.H1 := by
  intro bounded compile _
  obtain ⟨recode, α, hα, cover⟩ := bounded
  obtain ⟨rel, level, wellFounded, step, cofinal⟩ := compile α hα
  refine ⟨recode, rel, level, wellFounded, step, ?_⟩
  intro b hb
  obtain ⟨β, hβ, t, ht, preimage⟩ := cover b hb
  obtain ⟨j, hj⟩ := cofinal β hβ
  exact ⟨j, t, by rwa [hj], preimage⟩

end OMA.R_mo_258842_R1_H1_R1
