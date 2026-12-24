import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
High-density cube-complement and missing-coatom elimination, ten/eleven-element small-generator
support advancing, and universal local reflection obstruction for the union-closed core
mo-514705.R1.H2.R1.H1.R1.H4.R1.H4:

* H1 establishes the general Czedli exponential upper bound F.card + 2 ^ (m / 2) <= 2 ^ m for all
  m >= 10 together with the half-cube missing-coatom bound: any union-closed family with
  2 ^ (m - 1) <= F.card missing at least one coatom univ.erase i admits an abundant coordinate.
* H2 eliminates all ten-element families whose three-element members span at most four vertices
  and all eleven-element families whose three- and four-element members span at most four vertices,
  advancing the small-generator union support lower bound to at least five on m = 10 and m = 11.
* H3 establishes the universal symmetric-difference reflection obstruction for every member S in F
  of size at least three: if no element of S is abundant, at least ceil(S.card / (S.card - 2))
  members X in F strictly below half of S inside S have (X \ S) union (S \ X) outside F.
* H4 is the remaining open core under the exponential upper cap, forced upper-half coatoms,
  five-vertex small-generator supports on m = 10 and m = 11, and universal reflection obstruction.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (2 ^ m < F.card + 2 ^ (m / 2) ∨
      (2 ^ (m - 1) ≤ F.card ∧ ∃ i : Fin m, Finset.univ.erase i ∉ F)) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    ((m = 10 ∧ (∃ S ∈ F, S.card = 3) ∧
        ((F.filter (fun A => A.card = 3)).biUnion id).card ≤ 4) ∨
     (m = 11 ∧ (∃ S ∈ F, S.card = 3 ∨ S.card = 4) ∧
        ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card ≤ 4)) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (S : Finset (Fin m)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    S ∈ F → 3 ≤ S.card →
    (∀ i ∈ S, 2 * (F.filter (i ∈ ·)).card < F.card) →
    S.card ≤ (S.card - 2) * (F.filter (fun X =>
      1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card

def H4 : Prop :=
  ∀ (m r : ℕ) (F : Finset (Finset (Fin m))),
    10 ≤ m → 2 * m - 1 ≤ r →
    F.card + 2 ^ (m / 2) ≤ 2 ^ m →
    (2 ^ (m - 1) ≤ F.card → ∀ i : Fin m, Finset.univ.erase i ∈ F) →
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card < m) →
    (m = 10 → 5 ≤ ((F.filter (fun A => A.card = 3)).biUnion id).card) →
    (m = 11 → 5 ≤ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card) →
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
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 m r F hm10 hr hempty huniv huc hmin3 hsubhalf hm10_3 hm11_34 hsep hodd
    htriples hquads
  by_cases hcap : 2 ^ m < F.card + 2 ^ (m / 2)
  · exact h1 m F hm10 huc (Or.inl hcap)
  have hczedli : F.card + 2 ^ (m / 2) ≤ 2 ^ m := by omega
  by_cases hcoat_miss : 2 ^ (m - 1) ≤ F.card ∧ ∃ i : Fin m, Finset.univ.erase i ∉ F
  · exact h1 m F hm10 huc (Or.inr hcoat_miss)
  have hcoat : 2 ^ (m - 1) ≤ F.card → ∀ i : Fin m, Finset.univ.erase i ∈ F := by
    intro hge i
    by_contra hni
    exact hcoat_miss ⟨hge, i, hni⟩
  by_cases hm10_sup : m = 10 ∧ ((F.filter (fun A => A.card = 3)).biUnion id).card ≤ 4
  · exact h2 m F hempty huniv huc hmin3 (Or.inl ⟨hm10_sup.1, hm10_3 hm10_sup.1, hm10_sup.2⟩)
  have hm10_5 : m = 10 → 5 ≤ ((F.filter (fun A => A.card = 3)).biUnion id).card := by
    intro hm
    by_contra hlt
    exact hm10_sup ⟨hm, by omega⟩
  by_cases hm11_sup : m = 11 ∧ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card ≤ 4
  · exact h2 m F hempty huniv huc hmin3 (Or.inr ⟨hm11_sup.1, hm11_34 hm11_sup.1, hm11_sup.2⟩)
  have hm11_5 : m = 11 → 5 ≤ ((F.filter (fun A => A.card = 3 ∨ A.card = 4)).biUnion id).card := by
    intro hm
    by_contra hlt
    exact hm11_sup ⟨hm, by omega⟩
  by_contra hcounter
  have hstrict : ∀ i : Fin m, 2 * (F.filter (i ∈ ·)).card < F.card :=
    fun i => lt_of_not_ge (fun hle => hcounter ⟨i, hle⟩)
  have hrefl : ∀ S ∈ F, 3 ≤ S.card →
      S.card ≤ (S.card - 2) * (F.filter (fun X =>
        1 ≤ (X ∩ S).card ∧ 2 * (X ∩ S).card < S.card ∧ (X \ S) ∪ (S \ X) ∉ F)).card :=
    fun S hSF hS3 => h3 m F S huc hSF hS3 (fun i _ => hstrict i)
  exact hcounter (h4 m r F hm10 hr hczedli hcoat hempty huniv huc hmin3 hsubhalf hm10_5 hm11_5
    hsep hodd htriples hquads hrefl)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1
