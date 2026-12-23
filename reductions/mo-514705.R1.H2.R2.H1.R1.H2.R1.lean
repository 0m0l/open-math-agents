import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H1.R1.H2.R1 of step mo-514705.R1.H2.R2.H1.R1.H2
-- Credit: @bigdegenenergy

/-!
# Frankl's conjecture: small ground sets and locally dense triples

The step is the separating sparse core of Frankl's union-closed sets conjecture. Three known
partial cases are split off.

* `H1`: three distinct three-element members inside five points give an abundant point. This is the
  known fact FC(3,5) = 3 for Frankl-complete families (Poonen, Vaughan, Morris).
* `H2`: four distinct three-element members inside six points, any three of which cover six points,
  give an abundant point. Together with `H1` this is the known fact FC(3,6) = 4 (Morris).
* `H3`: ground sets with seven, eight or nine points (Poonen; Gao and Yu).
* `H4`: the residual core. The ground set has at least ten points, any three triples of the family
  span at least six points, and any four span at least seven points.

`H4` is still equivalent to Frankl's conjecture, by the ancestor steps. This file adds structural
constraints on a counterexample; it is not progress on the full conjecture.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1

open Finset

/-- Three triples inside five points. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (A B C : Finset (Fin n)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → A.card = 3 → B.card = 3 → C.card = 3 →
    A ≠ B → A ≠ C → B ≠ C → (A ∪ B ∪ C).card ≤ 5 →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- Four triples inside six points, any three of which cover six points. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (A B C D : Finset (Fin n)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    6 ≤ (A ∪ B ∪ C).card → 6 ≤ (A ∪ B ∪ D).card →
    6 ≤ (A ∪ C ∪ D).card → 6 ≤ (B ∪ C ∪ D).card →
    (A ∪ B ∪ C ∪ D).card ≤ 6 →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- Ground sets with seven, eight or nine points. -/
def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    7 ≤ n → n ≤ 9 → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- The residual core: at least ten points and locally sparse triples. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    10 ≤ n → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 7 ≤ (A ∪ B ∪ C ∪ D).card) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 n F h7 h0 hU huc hmin hsep hav
  suffices h : ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card by
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    have := card_filter_add_card_filter_not (s := F) (fun A => k ∈ A)
    omega
  by_contra hno
  have h10 : 10 ≤ n := by
    by_contra hlt
    exact hno (h3 n F h7 (by omega) h0 hU huc hmin)
  have t3 : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card := by
    intro A hA B hB C hC a b c hAB hAC hBC
    by_contra hlt
    exact hno (h1 n F A B C huc hA hB hC a b c hAB hAC hBC (by omega))
  refine hno (h4 n F h10 h0 hU huc hmin hsep hav t3 ?_)
  intro A hA B hB C hC D hD a b c d hAB hAC hAD hBC hBD hCD
  by_contra hlt
  exact hno (h2 n F A B C D huc hA hB hC hD a b c d hAB hAC hAD hBC hBD hCD
    (t3 A hA B hB C hC a b c hAB hAC hBC) (t3 A hA B hB D hD a b d hAB hAD hBD)
    (t3 A hA C hC D hD a c d hAC hAD hCD) (t3 B hB C hC D hD b c d hBC hBD hCD) (by omega))

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1
