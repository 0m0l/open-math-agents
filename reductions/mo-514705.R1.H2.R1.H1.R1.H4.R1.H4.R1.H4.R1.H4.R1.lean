import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Local density of three-element members, and averaging, for the union-closed core
mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.

* H1: three distinct three-element members inside five points force an abundant coordinate.
  This is the known fact FC(3,5) = 3 for Frankl-complete families (Poonen, Vaughan, Morris).
* H2: four distinct three-element members inside six points, any three of which cover six points,
  force an abundant coordinate. Together with H1 this is the known fact FC(3,6) = 4 (Morris).
* H3: averaging. If the members have mean size at least m / 2, some coordinate is abundant.
* H4: the remaining core. Now any three triples of F span at least six points, any four span at
  least seven, and the mean member size is below m / 2.

H4 is still open. The ancestor steps show that a counterexample to Frankl's conjecture produces a
counterexample to H4, so H4 is equivalent to that conjecture. This file adds structural
constraints on a counterexample; it is not progress towards a full proof.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → A.card = 3 → B.card = 3 → C.card = 3 →
    A ≠ B → A ≠ C → B ≠ C → (A ∪ B ∪ C).card ≤ 5 →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (A B C D : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    A ∈ F → B ∈ F → C ∈ F → D ∈ F →
    A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D →
    6 ≤ (A ∪ B ∪ C).card → 6 ≤ (A ∪ B ∪ D).card →
    6 ≤ (A ∪ C ∪ D).card → 6 ≤ (B ∪ C ∪ D).card →
    (A ∪ B ∪ C ∪ D).card ≤ 6 →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    0 < m → m * F.card ≤ 2 * (∑ A ∈ F, A.card) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m → 2 * m - 1 ≤ r →
    F.card + 2 ^ (m / 2 + 1) < 2 ^ m →
    (∀ C : Finset (Fin m), C.Nonempty → 2 ^ m ≤ F.card + 2 ^ C.card → C ∈ F) →
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
    (m = 10 → 6 ≤ ((F.filter (fun A => A.card = 3)).biUnion id).card) →
    (m = 11 → 6 ≤ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card) →
    (m = 12 → 5 ≤ ((F.filter (fun A =>
      A.card = 3 ∨ A.card = 4 ∨ A.card = 5)).biUnion id).card) →
    Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
    F.card = 2 * r + 1 →
    (∀ S ∈ F, S.card = 3 →
      3 ≤ (F.filter (fun B =>
        Disjoint B S ∧ (∃ a ∈ S, insert a B ∈ F) ∧ (∃ c ∈ S, insert c B ∉ F))).card) →
    (∀ S ∈ F, S.card = 4 →
      2 ≤ ((F ×ˢ S).filter (fun p =>
        Disjoint p.1 S ∧ insert p.2 p.1 ∈ F ∧ (∃ c ∈ S, insert c p.1 ∉ F))).card) →
    (∀ S ∈ F, 3 ≤ S.card →
      S.card ≤ (S.card - 2) * (F.filter (fun X =>
        1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card) →
    (∀ i j : Fin m, i ≠ j →
      (F.filter (fun A => i ∈ A ∧ j ∈ A)).card <
        (F.filter (fun A => i ∉ A ∧ j ∉ A)).card) →
    (∀ i : Fin m,
      (F.filter (i ∉ ·)).biUnion id ∈ F ∧
      F.card + 2 * ((F.filter (i ∉ ·)).biUnion id).card +
        2 * Nat.choose ((F.filter (i ∉ ·)).biUnion id).card 2 <
        2 ^ (((F.filter (i ∉ ·)).biUnion id).card + 1)) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 7 ≤ (A ∪ B ∪ C ∪ D).card) →
    2 * (∑ A ∈ F, A.card) < m * F.card →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf h10 h11 h12
    hsep hodd htriples hquads hrefl hpair henv
  by_contra hno
  have t3 : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
      A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card := by
    intro A hA B hB C hC a b c hAB hAC hBC
    by_contra hlt
    exact hno (h1 m F A B C huc hA hB hC a b c hAB hAC hBC (by omega))
  have t4 : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F,
      A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
      A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 7 ≤ (A ∪ B ∪ C ∪ D).card := by
    intro A hA B hB C hC D hD a b c d hAB hAC hAD hBC hBD hCD
    by_contra hlt
    exact hno (h2 m F A B C D huc hA hB hC hD a b c d hAB hAC hAD hBC hBD hCD
      (t3 A hA B hB C hC a b c hAB hAC hBC) (t3 A hA B hB D hD a b d hAB hAD hBD)
      (t3 A hA C hC D hD a c d hAC hAD hCD) (t3 B hB C hC D hD b c d hBC hBD hCD) (by omega))
  have avg : 2 * (∑ A ∈ F, A.card) < m * F.card := by
    by_contra hge
    exact hno (h3 m F (by omega) (by omega))
  exact hno (h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf h10 h11 h12
    hsep hodd htriples hquads hrefl hpair henv t3 t4 avg)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
