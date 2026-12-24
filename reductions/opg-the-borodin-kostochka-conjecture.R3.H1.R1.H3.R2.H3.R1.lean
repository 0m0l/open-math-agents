import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H3_R1

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2
open Finset

/-- The strengthened part of KY 2018 Lemma 37 at indices one and two.
    The sets E and T are the optional edge and triple. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (B : Finset V) (w : V → ℕ) (i : ℕ),
    3 ≤ B.card → (∀ x ∈ B, 1 ≤ w x) → 5 ≤ ∑ x ∈ B, w x → (i = 1 ∨ i = 2) →
    (∃ E T : Finset V, E ⊆ B ∧ T ⊆ B ∧ (E.card = 0 ∨ E.card = 2) ∧
      (T.card = 0 ∨ T.card = 3) ∧ (E.Nonempty → i = 2) ∧
      (∀ x ∈ E ∩ T, 2 ≤ w x) ∧
      ∀ C ⊆ B, 2 ≤ C.card → (E.Nonempty → ¬ E ⊆ C) → (T.Nonempty → ¬ T ⊆ C) →
        i ≤ ∑ x ∈ B \ C, w x) ∨
    (i = 2 ∧ B.card = 3 ∧ ∃ x ∈ B, 2 ≤ w x ∧ ∀ y ∈ B.erase x, w y = 1)

/-- Lemma 38 given the finite boundary augmentation certificate. -/
def H2 : Prop :=
  (∀ (V : Type) [DecidableEq V] (B : Finset V) (w : V → ℕ) (i : ℕ),
    3 ≤ B.card → (∀ x ∈ B, 1 ≤ w x) → 5 ≤ ∑ x ∈ B, w x → (i = 1 ∨ i = 2) →
    (∃ E T : Finset V, E ⊆ B ∧ T ⊆ B ∧ (E.card = 0 ∨ E.card = 2) ∧
      (T.card = 0 ∨ T.card = 3) ∧ (E.Nonempty → i = 2) ∧
      (∀ x ∈ E ∩ T, 2 ≤ w x) ∧
      ∀ C ⊆ B, 2 ≤ C.card → (E.Nonempty → ¬ E ⊆ C) → (T.Nonempty → ¬ T ⊆ C) →
        i ≤ ∑ x ∈ B \ C, w x) ∨
    (i = 2 ∧ B.card = 3 ∧ ∃ x ∈ B, 2 ≤ w x ∧ ∀ y ∈ B.erase x, w y = 1)) →
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  Classical.choose edgeColoringSpec → Classical.choose oreCliqueSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Classical.choose minimalSpec G → Classical.choose basicSpec G →
    ∀ R : Set V, Classical.choose sideSpec R →
      24 ≤ Classical.choose rhoSpec G R ∧
      (Classical.choose rhoSpec G R = 24 → R.ncard = 4 ∧ G.IsClique R)

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2.H3 := by
  intro hBoundary hPotential hDensity hBounds hEdge hClique V _ G hMinimum hBasic
  rw [Classical.choose_spec strongPotentialSpec]
  intro R hR
  obtain ⟨hLower, hEquality⟩ :=
    hPotential hBoundary hDensity hBounds hEdge hClique V G hMinimum hBasic R hR
  exact ⟨hLower, hEquality, by omega⟩

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H3_R1
