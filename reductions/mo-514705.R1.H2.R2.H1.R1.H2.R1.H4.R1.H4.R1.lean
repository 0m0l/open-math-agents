import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1 of step mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4
-- Credit: @bigdegenenergy

/-!
# Frankl's conjecture: the three known global results, and the rest

The step is a normal form of Frankl's union-closed sets conjecture. Three published theorems about
arbitrary union-closed families are split off.

* `H1`: ground sets with at most twelve points (Vuckovic and Zivkovic, 2017).
* `H2`: the twelve-point theorem implies the conjecture for families with at most fifty members (Roberts and Simpson,
  2010: a smallest counterexample on `m` points has at least `4 * m - 1` members).
* `H3`: some point lies in at least the fraction 0.38234 of the members (Yu, 2023, by the entropy
  method of Gilmer).
* `H4`: the rest. The ground set has at least thirteen points, the family has at least fifty-one
  members, and the bound of `H3` is available for every union-closed subfamily. The local
  dominance and reflection estimates at a member `S` are dropped: they follow from the others
  when no point is abundant, so they give nothing new.

`H4` is still equivalent to Frankl's conjecture, by the ancestor steps, and it is open. This file
records known partial results as constraints on a counterexample; it is not progress on the
conjecture itself. Proofs of the three results are already in this repository, for the tree
`UnionClosed.union_closed`.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1

open Finset

/-- Frankl's conjecture on at most twelve points. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 12 → ∀ F : Finset (Finset (Fin m)),
    F ≠ {∅} → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- Frankl's conjecture for at most fifty members, given the case of at most twelve points. -/
def H2 : Prop :=
  (∀ m : ℕ, 0 < m → m ≤ 12 → ∀ F : Finset (Finset (Fin m)),
    F ≠ {∅} → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card) →
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → F ≠ {∅} → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → F.card ≤ 50 →
    ∃ k : Fin n, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- Some point lies in at least the fraction 0.38234 of the members. -/
def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → F ≠ {∅} → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ k : Fin n, 38234 * F.card ≤ 100000 * (F.filter (k ∈ ·)).card

/-- The open core. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    13 ≤ n → 51 ≤ F.card → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    F.card + 2 ^ (n / 2 + 1) < 2 ^ n →
    (∀ C : Finset (Fin n), C.Nonempty → 2 ^ n ≤ F.card + 2 ^ C.card → C ∈ F) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 n F h10 h0 hU huc
  have hpos : 0 < n := by omega
  have hne : F ≠ {∅} := by
    intro h
    have hu := mem_singleton.mp (h ▸ hU)
    have hc := congrArg Finset.card hu
    simp at hc
    omega
  by_cases hn : n ≤ 12
  · intros
    exact h1 n hpos hn F hne huc
  by_cases hF : F.card ≤ 50
  · intros
    exact h2 h1 n F hpos hne huc hF
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  exact h4 n F (by omega) (by omega) h0 hU huc a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    (fun G _ _ hG hGuc => h3 n G hpos hG hGuc)

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1
