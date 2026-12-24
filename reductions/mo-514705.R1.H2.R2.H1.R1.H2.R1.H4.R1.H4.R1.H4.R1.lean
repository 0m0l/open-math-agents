import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1 of step mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4
-- Credit: @bigdegenenergy

/-!
# Frankl's conjecture: families with at least half of all subsets, and the rest

The step is a normal form of Frankl's union-closed sets conjecture.

* `H1`: a union-closed family on `n` points with at least `2 ^ (n - 1)` members, one of them the
  ground set, has an abundant point (Karpas, Two results on union-closed families, 2017).
* `H2`: the rest. The bound `2 * F.card < 2 ^ n` replaces two weaker hypotheses of the step, the bound
  `F.card + 2 ^ (n / 2 + 1) < 2 ^ n` and the threshold for missing sets. Both follow from it, since
  `C` with `2 ^ n ≤ F.card + 2 ^ C.card` must then be the ground set.

`H2` is still equivalent to Frankl's conjecture, by the ancestor steps, and it is open. This file
records a known partial result as a constraint on a counterexample; it is not progress on the
conjecture itself.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1

open Finset

/-- A union-closed family with at least half of all subsets has an abundant point. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → 2 ^ n ≤ 2 * F.card →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- The open core: fewer than half of all subsets are members. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    13 ≤ n → 51 ≤ F.card → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    2 * F.card < 2 ^ n →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 7 ≤ (A ∪ B ∪ C ∪ D).card) →
    (∀ U : Finset (Fin n), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F) →
    (∀ S ∈ F, ∀ U : Finset (Fin n),
      S.card = 3 → S ⊆ U → U.card = 5 → ∃ i ∈ S, U.erase i ∉ F) →
    (∀ A ∈ F, ∀ B ∈ F,
      A.card = 3 → B.card = 3 → (A ∩ B).card = 1 → (A \ B) ∪ (B \ A) ∉ F) →
    Function.Injective (fun i : Fin n => (F.filter (i ∉ ·)).biUnion id) →
    (∀ i : Fin n,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1)) →
    (∀ i j : Fin n, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
      (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∈ F ∧
      3 ≤ ((F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id).card) →
    (∀ G ⊆ F, G.Nonempty → G ≠ {∅} → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      ∃ k : Fin n, 38234 * G.card ≤ 100000 * (G.filter (k ∈ ·)).card) →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 n F h13 h51 h0 hU huc a1 a2 a3 _ _ a6 a7 a8 a9 a10 a11 a12 a13 a14
  by_cases hF : 2 ^ n ≤ 2 * F.card
  · exact h1 n F (by omega) hU huc hF
  exact h2 n F h13 h51 h0 hU huc a1 a2 a3 (not_le.mp hF) a6 a7 a8 a9 a10 a11 a12 a13 a14

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1
