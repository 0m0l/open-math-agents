import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4.R1 of step mo-514705.R1.H2.R2.H1.R1.H2.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H4
-- Credit: @bigdegenenergy

/-!
# Frankl's conjecture: avoidant envelopes have at least eight points

The step is a normal form of Frankl's union-closed sets conjecture. The avoidant envelope of a point
`i` is the largest member `M` that avoids `i`. If no point is abundant, then more than half of the
members lie inside `M`. The first three hypotheses use this for a small member `M`, together
with the known local bounds: at most three triples and at most sixteen five-element members lie in
seven points, at most six four-element members lie in six points, at most four in five points.

* `H1`: no such member has seven points when the family has at least 51 members.
* `H2`: no such member has eight points when the family has at least 165 members.
* `H3`: no such member has nine points when the family has at least 479 members.
* `H4`: the rest. Every envelope has at least eight points. An envelope with eight points forces
  at most 164 members, and one with nine points forces at most 478 members.

The parent allowed envelopes with seven points and at most 83 members. Its bounds for eight and
nine points were 439 and 933 members.

`H4` is still equivalent to Frankl's conjecture, by the ancestor steps, and it is open. This file
adds constraints on a counterexample; it is not progress on the conjecture itself.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1

open Finset

/-- A member with seven points cannot contain more than half of at least 51 members. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : Finset (Fin n)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → M ∈ F → M.card = 7 →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 3)).card ≤ 3) →
    (∀ U : Finset (Fin n), U.card = 5 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 4) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 5)).card ≤ 16) →
    F.card < 2 * (F.filter (· ⊆ M)).card → 51 ≤ F.card →
    ∃ k, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- A member with eight points cannot contain more than half of at least 165 members. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : Finset (Fin n)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → M ∈ F → M.card = 8 →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 3)).card ≤ 3) →
    (∀ U : Finset (Fin n), U.card = 5 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 4) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 5)).card ≤ 16) →
    F.card < 2 * (F.filter (· ⊆ M)).card → 165 ≤ F.card →
    ∃ k, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- A member with nine points cannot contain more than half of at least 479 members. -/
def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (M : Finset (Fin n)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → M ∈ F → M.card = 9 →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 3)).card ≤ 3) →
    (∀ U : Finset (Fin n), U.card = 5 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 4) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 7 → (F.filter (fun A => A ⊆ U ∧ A.card = 5)).card ≤ 16) →
    F.card < 2 * (F.filter (· ⊆ M)).card → 479 ≤ F.card →
    ∃ k, F.card ≤ 2 * (F.filter (k ∈ ·)).card

/-- The open core, with larger avoidant envelopes. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    let f (i : Fin n) := (F.filter (i ∈ ·)).card
    let M (i : Fin n) := (F.filter (i ∉ ·)).biUnion id
    let m (i : Fin n) := (M i).card
    let E (i j : Fin n) := (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id
    let T := F.filter (fun A => A.card = 3)
    13 ≤ n → 51 ≤ F.card → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    2 * F.card + n ≤ 2 ^ n →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    (∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T,
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card ∧
        ((A ∪ B ∪ C).card = 6 → Disjoint A B ∨ Disjoint A C ∨ Disjoint B C)) →
    (∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ D ∈ T,
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 8 ≤ (A ∪ B ∪ C ∪ D).card) →
    (∀ U : Finset (Fin n), U.card = 6 → (F.filter (fun A => A.card = 4 ∧ A ⊆ U)).card ≤ 6) →
    (∀ U : Finset (Fin n), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F) →
    (∀ S ∈ T, ∀ U : Finset (Fin n), S ⊆ U → U.card = 5 → ∃ i ∈ S, U.erase i ∉ F) →
    (∀ A ∈ T, ∀ B ∈ T, (A ∩ B).card = 1 → (A \ B) ∪ (B \ A) ∉ F) →
    Function.Injective M →
    (∀ i, M i ∈ F ∧ 8 ≤ m i ∧ (m i = 8 → F.card ≤ 164) ∧ (m i = 9 → F.card ≤ 478) ∧
      F.card + 2 * m i +
        2 * Nat.choose (m i) 2 <
        2 ^ (m i + 1)) →
    (∀ i j, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card ∧
      E i j ∈ F ∧
      3 ≤ (E i j).card) →
    (∀ G ⊆ F, G.Nonempty → G ≠ {∅} → (∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) →
      ∃ k, 38234 * G.card ≤ 100000 * (G.filter (k ∈ ·)).card) →
    (∀ M : Finset (Fin n), M.card = 7 → 5 ≤ (M.powersetCard 5 \ F).card) →
    2 * n + 1 ≤ F.card →
    (∀ S,
      (univ.filter (fun j => j ∉ S ∧
        ∀ i ∈ S, f j ≤ f i)).card + 1 ≤
        (F.filter (fun A => S ⊆ A)).card) →
    2 * (n + (∑ i, m i) +
      3 * (F.card - (n + 2))) < n * F.card →
    ∃ k, F.card ≤ 2 * f k

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 n F f M m E T hn h51 h0 hU huc hmin hsep havg hdense hinter ht3 ht4 h46 h45
    ht5 hsd hinj henv hpair hsmall h57 hcard hjoint hvol
  by_contra! hno
  have c3 : ∀ U : Finset (Fin n), U.card = 7 →
      (F.filter (fun A => A ⊆ U ∧ A.card = 3)).card ≤ 3 := by
    intro U hU7
    by_contra! hgt
    obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hgt
    have proper (A) (hA : A ∈ S) : A ∈ T ∧ A ⊆ U := by
      obtain ⟨hAF, hAU, hAc⟩ := mem_filter.mp (hSsub hA)
      exact ⟨mem_filter.mpr ⟨hAF, hAc⟩, hAU⟩
    obtain ⟨A, B, C, D, ab, ac, ad, bc, bd, cd, rfl⟩ := card_eq_four.mp hScard
    obtain ⟨aT, aU⟩ := proper A (by simp)
    obtain ⟨bT, bU⟩ := proper B (by simp)
    obtain ⟨cT, cU⟩ := proper C (by simp)
    obtain ⟨dT, dU⟩ := proper D (by simp)
    have h8 := ht4 A aT B bT C cT D dT ab ac ad bc bd cd
    have := card_le_card (union_subset (union_subset (union_subset aU bU) cU) dU)
    omega
  have c45 : ∀ U : Finset (Fin n), U.card = 5 →
      (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 4 := by
    intro U hU5
    obtain ⟨i, hi, hiF⟩ := h45 U hU5
    have hs : F.filter (fun A => A ⊆ U ∧ A.card = 4) ⊆ (U.powersetCard 4).erase (U.erase i) := by
      intro A hA
      obtain ⟨hAF, hAU, hAc⟩ := mem_filter.mp hA
      refine mem_erase.mpr ⟨?_, mem_powersetCard.mpr ⟨hAU, hAc⟩⟩
      rintro rfl
      exact hiF hAF
    have hm : U.erase i ∈ U.powersetCard 4 :=
      mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem hi, hU5]⟩
    have := card_le_card hs
    rw [card_erase_of_mem hm, card_powersetCard, hU5] at this
    simpa [Nat.choose] using this
  have c46 : ∀ U : Finset (Fin n), U.card = 6 →
      (F.filter (fun A => A ⊆ U ∧ A.card = 4)).card ≤ 6 := by
    intro U hU6
    have := h46 U hU6
    simpa only [and_comm] using this
  have c57 : ∀ U : Finset (Fin n), U.card = 7 →
      (F.filter (fun A => A ⊆ U ∧ A.card = 5)).card ≤ 16 := by
    intro U hU7
    have hs : F.filter (fun A => A ⊆ U ∧ A.card = 5) ⊆ U.powersetCard 5 ∩ F := by
      intro A hA
      obtain ⟨hAF, hAU, hAc⟩ := mem_filter.mp hA
      exact mem_inter.mpr ⟨mem_powersetCard.mpr ⟨hAU, hAc⟩, hAF⟩
    have a1 := card_le_card hs
    have a2 := card_sdiff_add_card_inter (U.powersetCard 5) F
    have a3 := h57 U hU7
    have a4 : (U.powersetCard 5).card = 21 := by
      rw [card_powersetCard, hU7]
      decide
    omega
  have half : ∀ i, F.card < 2 * (F.filter (· ⊆ M i)).card := by
    intro i
    have a1 := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    have a2 := hno i
    have a3 : (F.filter (i ∉ ·)).card ≤ (F.filter (· ⊆ M i)).card := by
      refine card_le_card fun A hA => mem_filter.mpr ⟨(mem_filter.mp hA).1, ?_⟩
      exact subset_biUnion_of_mem id hA
    change 2 * (F.filter (i ∈ ·)).card < F.card at a2
    omega
  have henv' : ∀ i, M i ∈ F ∧ 8 ≤ m i ∧ (m i = 8 → F.card ≤ 164) ∧ (m i = 9 → F.card ≤ 478) ∧
      F.card + 2 * m i + 2 * Nat.choose (m i) 2 < 2 ^ (m i + 1) := by
    intro i
    obtain ⟨hM, h7, -, hpow⟩ := henv i
    refine ⟨hM, ?_, ?_, ?_, hpow⟩
    · by_contra! hlt
      obtain ⟨k, hk⟩ := h1 n F (M i) huc hM (by change m i = 7; omega) hmin c3 c45 c46 c57
        (half i) h51
      exact absurd hk (not_le.mpr (hno k))
    · intro h8
      by_contra! hlt
      obtain ⟨k, hk⟩ := h2 n F (M i) huc hM h8 hmin c3 c45 c46 c57 (half i) hlt
      exact absurd hk (not_le.mpr (hno k))
    · intro h9
      by_contra! hlt
      obtain ⟨k, hk⟩ := h3 n F (M i) huc hM h9 hmin c3 c45 c46 c57 (half i) hlt
      exact absurd hk (not_le.mpr (hno k))
  obtain ⟨k, hk⟩ := h4 n F hn h51 h0 hU huc hmin hsep havg hdense hinter ht3 ht4 h46 h45 ht5 hsd
    hinj henv' hpair hsmall h57 hcard hjoint hvol
  exact absurd hk (not_le.mpr (hno k))

end OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1
