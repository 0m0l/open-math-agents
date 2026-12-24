import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Two known global results split off from the union-closed core
mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

* H1: a union-closed family on m ≥ 5 points that contains the full set and has more than
  (2 ^ m - m) / 2 members has an abundant coordinate. For at least 2 ^ (m - 1) members this is a
  theorem of Karpas (Two results on union-closed families, 2017).
* H2: some coordinate lies in at least the fraction 0.38234 of the members (Yu, Dimension-Free
  Bounds for the Union-Closed Sets Conjecture, 2023). A proof is already in this repository, for
  UnionClosed.union_closed.variants.yu.
* H3: the remaining core, now with 2 * F.card + m ≤ 2 ^ m and with the bound of H2 for every
  union-closed subfamily. The density bound replaces the weaker bound
  F.card + 2 ^ (m / 2 + 1) < 2 ^ m. It also makes the parent hypothesis on sets C with
  2 ^ m ≤ F.card + 2 ^ C.card redundant, because such a C is the full set. The
  parent clause on five triples is dropped: it follows from the clause on four triples.

H3 is still open. The ancestor steps show that a counterexample to Frankl's conjecture produces a
counterexample to the parent, so H3 is equivalent to that conjecture. This file records known
partial results as constraints on a counterexample; it is not progress towards a full proof.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))), 5 ≤ m →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → Finset.univ ∈ F → 2 ^ m < 2 * F.card + m →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → F ≠ {∅} → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ k : Fin n, 38234 * F.card ≤ 100000 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
  13 ≤ m → 2 * m - 1 ≤ r → 2 * F.card + m ≤ 2 ^ m →
  ∅ ∈ F → Finset.univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
  (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
  (m = 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card) →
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
  (T.card = 4 → 8 ≤ (T.biUnion id).card)) →
  (∀ U : Finset (Fin m), U.card = 5 → (∃ i ∈ U, U.erase i ∉ F) ∧
  (∀ S ∈ F, S.card = 3 → S ⊆ U → ∃ a ∈ S, U.erase a ∉ F) ∧
  (∀ A ∈ F, ∀ B ∈ F, A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U →
  ∀ x ∈ A ∩ B, U.erase x ∉ F)) →
  2 * (∑ A ∈ F, A.card) < m * F.card →
  (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
  (∀ G ⊆ F, G.Nonempty → G ≠ {∅} → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
  ∃ k : Fin m, 38234 * G.card ≤ 100000 * (G.filter (k ∈ ·)).card) →
  ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 m r F hm hr _ _ hempty huniv huc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  by_cases hd : 2 ^ m < 2 * F.card + m
  · exact h1 m F (by omega) huc huniv hd
  · exact h3 m r F hm hr (by omega) hempty huniv huc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      (fun T hT h => ⟨(a12 T hT h).1, (a12 T hT h).2.1⟩) a13 a14 a15 (fun G _ _ hG hGuc => h2 m G (by omega) hG hGuc)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
