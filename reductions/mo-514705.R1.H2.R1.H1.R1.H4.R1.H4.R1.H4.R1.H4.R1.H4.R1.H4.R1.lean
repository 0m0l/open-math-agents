import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Completion of the five-point local configurations and the seven-point triple configurations for the
union-closed core mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

* H1: a five-point set U containing a three-element member S, such that U.erase a is a member for
  every a in S, forces an abundant coordinate.
* H2: two distinct three-element members A, B inside a five-point set U, with a common point x such
  that U.erase x is a member, force an abundant coordinate.
* H3: four distinct three-element members inside seven points force an abundant coordinate
  (the known fact FC(3,7) = 4), given the bounds already available for six points.
* H4: the remaining core. Any four triples of F now span at least eight points, any five span at
  least nine (by counting incidences), and the configurations of H1 and H2 do not occur.

H4 is still open. The ancestor steps show that a counterexample to Frankl's conjecture produces a
counterexample to H4, so H4 is equivalent to that conjecture. This file adds structural
constraints on a counterexample; it is not progress towards a full proof.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (U S : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    U.card = 5 → S ∈ F → S.card = 3 → S ⊆ U → (∀ a ∈ S, U.erase a ∈ F) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (U A B : Finset (Fin m)) (x : Fin m),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    U.card = 5 → A ∈ F → B ∈ F → A.card = 3 → B.card = 3 → A ≠ B → A ⊆ U → B ⊆ U →
    x ∈ A → x ∈ B → U.erase x ∈ F →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C D : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    6 ≤ (A ∪ B ∪ C).card → 6 ≤ (A ∪ B ∪ D).card →
    6 ≤ (A ∪ C ∪ D).card → 6 ≤ (B ∪ C ∪ D).card →
    (A ∪ B ∪ C ∪ D).card = 7 →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
  10 ≤ m → 2 * m - 1 ≤ r → F.card + 2 ^ (m / 2 + 1) < 2 ^ m →
  (∀ C : Finset (Fin m), C.Nonempty → 2 ^ m ≤ F.card + 2 ^ C.card → C ∈ F) →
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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf hsup13 hsep hinjM hodd
    htriples hquads hrefl hpair henv t3 t4 hfc45 avg
  by_contra hno
  have t4' : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      D.card = 3 → A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
      8 ≤ (A ∪ B ∪ C ∪ D).card := by
    intro A hA B hB C hC D hD a b c d ab ac ad bc bd cd
    have h7 := t4 A hA B hB C hC D hD a b c d ab ac ad bc bd cd
    by_contra hlt
    exact hno (h3 m F A B C D huc hA hB hC hD a b c d ab ac ad bc bd cd
      (t3 A hA B hB C hC a b c ab ac bc) (t3 A hA B hB D hD a b d ab ad bd)
      (t3 A hA C hC D hD a c d ac ad cd) (t3 B hB C hC D hD b c d bc bd cd) (by omega))
  have t4s : ∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → T.card = 4 → 8 ≤ (T.biUnion id).card := by
    intro T hT h hc
    obtain ⟨A, B, C, D, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.mp hc
    have := t4' A (hT (by simp)) B (hT (by simp)) C (hT (by simp)) D (hT (by simp))
      (h A (by simp)) (h B (by simp)) (h C (by simp)) (h D (by simp)) ab ac ad bc bd cd
    simpa [Finset.biUnion_insert, Finset.union_assoc] using this
  have t3s : ∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → T.card = 3 → 6 ≤ (T.biUnion id).card := by
    intro T hT h hc
    obtain ⟨A, B, C, ab, ac, bc, rfl⟩ := Finset.card_eq_three.mp hc
    have := t3 A (hT (by simp)) B (hT (by simp)) C (hT (by simp))
      (h A (by simp)) (h B (by simp)) (h C (by simp)) ab ac bc
    simpa [Finset.biUnion_insert, Finset.union_assoc] using this
  have t5 : ∀ T ⊆ F, (∀ A ∈ T, A.card = 3) → T.card = 5 → 9 ≤ (T.biUnion id).card := by
    intro T hT h hc
    by_contra! hlt
    -- Every covered point lies in at least two of the five triples, so 2 * 8 ≤ 5 * 3.
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    have h8 (A) (hA : A ∈ T) : 8 ≤ ((T.erase A).biUnion id).card :=
      t4s (T.erase A) ((Finset.erase_subset _ _).trans hT)
        (fun B hB => h B (Finset.mem_of_mem_erase hB)) (by rw [Finset.card_erase_of_mem hA, hc])
    have sub (A) (hA : A ∈ T) : (T.erase A).biUnion id = T.biUnion id :=
      Finset.eq_of_subset_of_card_le
        (Finset.biUnion_subset_biUnion_of_subset_left id (Finset.erase_subset A T))
        (by have := h8 A hA; omega)
    have h9 : 8 ≤ (T.biUnion id).card := by
      obtain ⟨A, hA⟩ := hne
      rw [← sub A hA]
      exact h8 A hA
    have deg : ∀ x ∈ T.biUnion id, 2 ≤ (T.filter (x ∈ ·)).card := by
      intro x hx
      obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp hx
      rw [← sub A hA] at hx
      obtain ⟨B, hB, hxB⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hBA, hB⟩ := Finset.mem_erase.mp hB
      exact Finset.one_lt_card.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩, B,
        Finset.mem_filter.mpr ⟨hB, hxB⟩, hBA.symm⟩
    have s1 := Finset.card_nsmul_le_sum (T.biUnion id) (fun x => (T.filter (x ∈ ·)).card) 2 deg
    have s2 : ∑ x ∈ T.biUnion id, (T.filter (x ∈ ·)).card = ∑ A ∈ T, A.card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A hA
      have hsub : A ⊆ T.biUnion id := Finset.subset_biUnion_of_mem id hA
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
      simp
    rw [s2, Finset.sum_congr rfl h, Finset.sum_const, hc] at s1
    simp only [smul_eq_mul] at s1
    omega
  refine hno (h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf hsup13 hsep hinjM hodd
    htriples hquads hrefl hpair henv
    (fun T hT h => ⟨t3s T hT h, t4s T hT h, t5 T hT h⟩) (fun U hU => ⟨hfc45 U hU, ?_, ?_⟩) avg)
  · intro S hS cS hSU
    by_contra! hall
    exact hno (h1 m F U S huc hU hS cS hSU hall)
  · intro A hA B hB cA cB hAB hAU hBU x hx hxF
    obtain ⟨xA, xB⟩ := Finset.mem_inter.mp hx
    exact hno (h2 m F U A B x huc hU hA hB cA cB hAB hAU hBU xA xB hxF)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
