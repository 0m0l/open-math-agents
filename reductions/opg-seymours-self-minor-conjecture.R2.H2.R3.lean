import OMAReductions.R_opg_seymours_self_minor_conjecture_R2

-- Credit: @openai1226
-- Separate graphs with a countably infinite complete minor from the remaining ray case.
namespace OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R3

open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- A complete minor supplies a proper model even without connectedness or a ray. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] (G : SimpleGraph V),
    (∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

/-- Only the case excluding a countably infinite complete minor remains. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.Connected →
    (∃ r : ℕ ↪ V, ∀ i, G.Adj (r i) (r (i+1))) →
    ¬ (∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R2.H2 := by
  intro complete remaining V _ _ G connected ray
  by_cases h : (∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)
  · exact complete V G h
  · exact remaining V G connected ray h

end OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R3
