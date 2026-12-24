import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Elimination of dense families for the union-closed core mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

* H1: a union-closed family on m ≥ 5 points that contains the full set and has more than
  (2 ^ m - m) / 2 members has an abundant coordinate. For at least 2 ^ (m - 1) members this is a
  theorem of Karpas (Two results on union-closed families, 2017), who also gets a density slightly
  below one half. The version here follows from the level-two spectral inequality on the cube.
* H2: the remaining core, now with 2 * F.card + m ≤ 2 ^ m. The parent only had
  F.card + 2 ^ (m / 2 + 1) < 2 ^ m. The parent hypothesis on sets C with
  2 ^ m ≤ F.card + 2 ^ C.card is dropped: under the new bound it only concerns the full set.

H2 is still open. The ancestor steps show that a counterexample to Frankl's conjecture produces a
counterexample to the parent, so H2 is equivalent to that conjecture. This file adds a density
constraint on a counterexample; it is not progress towards a full proof.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))), 5 ≤ m →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → Finset.univ ∈ F → 2 ^ m < 2 * F.card + m →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
  10 ≤ m → 2 * m - 1 ≤ r → 2 * F.card + m ≤ 2 ^ m →
  ∅ ∈ F → Finset.univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
  (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
  (m ≤ 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card) →
  Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
  Function.Injective (fun i : Fin m => (F.filter (i ∉ ·)).biUnion id) →
  F.card = 2 * r + 1 →
  (∀ S ∈ F, S.card = 3 →
    3 ≤ (F.filter (fun B => Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card ∧
    (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤ (F.filter (fun A => (A ∩ S).card = 1)).card) →
  (∀ S ∈ F, S.card = 4 →
    2 ≤ ((F ×ˢ S).filter (fun p => Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
  (∀ S ∈ F, (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
    (3 ≤ S.card → S.card ≤ (S.card - 2) * (F.filter (fun X =>
      1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card)) →
  (∀ i j : Fin m, i ≠ j →
    (F.filter (fun A => i ∈ A ∧ j ∈ A)).card < (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
    ∃ M ∈ F, M = (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∧ 3 ≤ M.card) →
  (∀ i : Fin m, ∃ M ∈ F, M = (F.filter (i ∉ ·)).biUnion id ∧
    F.card + 2 * M.card + 2 * M.card.choose 2 < 2 ^ (M.card + 1)) →
  (∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → (T.card = 3 → 6 ≤ (T.biUnion id).card) ∧
    (T.card = 4 → 8 ≤ (T.biUnion id).card) ∧ (T.card = 5 → 9 ≤ (T.biUnion id).card)) →
  (∀ U : Finset (Fin m), U.card = 5 → (∃ i ∈ U, U.erase i ∉ F) ∧
    (∀ S ∈ F, S.card = 3 → S ⊆ U → ∃ a ∈ S, U.erase a ∉ F) ∧
    (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U →
      ∀ x ∈ A ∩ B, U.erase x ∉ F)) →
  2 * (∑ A ∈ F, A.card) < m * F.card →
  ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 m r F hm hr hcap hupper hempty huniv huc
  by_cases hd : 2 ^ m < 2 * F.card + m
  · intros
    exact h1 m F (by omega) huc huniv hd
  · exact h2 m r F hm hr (by omega) hempty huniv huc

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R2
