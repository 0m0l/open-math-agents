import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Five-point four-uniform completeness, twelve- and thirteen-element small-generator union-support
advancing, and avoidant-envelope plus triple-intersection structural obstructions for the
union-closed core mo-514705.R1.H2.R1.H1.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.

* H1 establishes FC(4, 5) = 5 (Vaughan, Morris): if a five-element set U has all five of its
  four-element subsets in F, some coordinate is abundant. Thus every five-element subset of Fin m
  omits at least one four-element coatom from F.
* H2 eliminates five-vertex {3,4,5}-set union supports on m = 12 and at-most-five-vertex
  {3,4,5,6}-set union supports on m = 13, unifying the six-vertex small-generator union-support
  lower bound across all ground sets 10 <= m <= 13.
* H3 establishes injectivity of the avoidant-envelope map i -> M_i, existence of non-trivial
  joint-avoidant envelopes M_{i,j} in F of size at least three for every distinct pair i != j,
  universal disjoint-to-superset dominance for every member S in F, and strict 1-intersection
  dominance over 2-intersections by at least three on every three-element member S in F.
* H4 is the remaining open core incorporating all three tightened structural constraints.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

private lemma biUnion_small_eq {m k : ℕ} (F : Finset (Finset (Fin m)))
    (hmin3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) (hkm : k + 7 = m) :
    (F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ k)).biUnion id =
      (F.filter (fun A => A.card + 7 ≤ m)).biUnion id := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
  constructor
  · rintro ⟨A, ⟨hAF, _, hAk⟩, hxA⟩
    exact ⟨A, ⟨hAF, by omega⟩, hxA⟩
  · rintro ⟨A, ⟨hAF, hAm⟩, hxA⟩
    have h3 : 3 ≤ A.card := hmin3 A hAF ⟨x, hxA⟩
    exact ⟨A, ⟨hAF, h3, by omega⟩, hxA⟩

def H1 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))) (U : Finset (Fin m)),
    (∀ X ∈ F, ∀ Y ∈ F, X ∪ Y ∈ F) →
    U.card = 5 → (∀ i ∈ U, U.erase i ∈ F) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H2 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    ∅ ∈ F → Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    ((m = 12 ∧ ((F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 5)).biUnion id).card = 5) ∨
     (m = 13 ∧ (∃ S ∈ F, 3 ≤ S.card ∧ S.card ≤ 6) ∧
       ((F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 6)).biUnion id).card ≤ 5)) →
    ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

def H3 : Prop :=
  ∀ (m : ℕ) (F : Finset (Finset (Fin m))),
    Finset.univ ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    Function.Injective (fun i : Fin m => F.filter (i ∈ ·)) →
    (∀ k : Fin m, 2 * (F.filter (k ∈ ·)).card < F.card) →
    Function.Injective (fun i : Fin m => (F.filter (i ∉ ·)).biUnion id) ∧
    (∀ i j : Fin m, i ≠ j →
      (F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id ∈ F ∧
      3 ≤ ((F.filter (fun A => i ∉ A ∧ j ∉ A)).biUnion id).card) ∧
    (∀ S ∈ F,
      (F.filter (Disjoint · S)).card ≤ (F.filter (S ⊆ ·)).card ∧
      (S.card = 3 →
        (F.filter (fun A => (A ∩ S).card = 2)).card + 3 ≤
          (F.filter (fun A => (A ∩ S).card = 1)).card))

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
  (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A.card = 3 → B.card = 3 → C.card = 3 →
    A ≠ B → A ≠ C → B ≠ C → 6 ≤ (A ∪ B ∪ C).card) →
  (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ∀ D ∈ F, A.card = 3 → B.card = 3 → C.card = 3 → D.card = 3 →
    A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → 7 ≤ (A ∪ B ∪ C ∪ D).card) →
  (∀ U : Finset (Fin m), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F) →
  2 * (∑ A ∈ F, A.card) < m * F.card →
  ∃ k : Fin m, F.card ≤ 2 * (F.filter (k ∈ ·)).card

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  classical
  intro h1 h2 h3 h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf h10 h11 h12
    hsep hodd htriples hquads hrefl hpair henv t3 t4 avg
  have h12_eq : F.filter (fun A => A.card = 3 ∨ A.card = 4 ∨ A.card = 5) =
      F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 5) := by
    apply Finset.filter_congr
    intro A _
    omega
  by_cases hm12_eq5 : m = 12 ∧
      ((F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 5)).biUnion id).card = 5
  · exact h2 m F hempty huniv huc hmin3 (Or.inl hm12_eq5)
  by_cases hm13_le5 : m = 13 ∧
      ((F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 6)).biUnion id).card ≤ 5
  · obtain ⟨A₀, hA₀F, hA₀ne, hA₀lt⟩ := hsubhalf
    have hA₀3 := hmin3 A₀ hA₀F hA₀ne
    have hA₀6 : A₀.card ≤ 6 := by
      have hm13 := hm13_le5.1
      omega
    exact h2 m F hempty huniv huc hmin3
      (Or.inr ⟨hm13_le5.1, ⟨A₀, hA₀F, hA₀3, hA₀6⟩, hm13_le5.2⟩)
  have hsup13 : m ≤ 13 → 6 ≤ ((F.filter (fun A => A.card + 7 ≤ m)).biUnion id).card := by
    intro hmle13
    rcases (show m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 by omega) with rfl | rfl | rfl | rfl
    · rw [← biUnion_small_eq F hmin3 (k := 3) rfl]
      have heq : F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 3) =
          F.filter (fun A => A.card = 3) := by
        apply Finset.filter_congr
        intro A _
        omega
      rw [heq]
      exact h10 rfl
    · rw [← biUnion_small_eq F hmin3 (k := 4) rfl]
      have heq : F.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 4) =
          F.filter (fun A => A.card = 3 ∨ A.card = 4) := by
        apply Finset.filter_congr
        intro A _
        omega
      rw [heq]
      exact h11 rfl
    · rw [← biUnion_small_eq F hmin3 (k := 5) rfl]
      have h5 := h12 rfl
      rw [h12_eq] at h5
      by_contra hlt
      exact hm12_eq5 ⟨rfl, by omega⟩
    · rw [← biUnion_small_eq F hmin3 (k := 6) rfl]
      by_contra hlt
      exact hm13_le5 ⟨rfl, by omega⟩
  by_contra hno
  have hstrict : ∀ k : Fin m, 2 * (F.filter (k ∈ ·)).card < F.card :=
    fun k => lt_of_not_ge (fun hle => hno ⟨k, hle⟩)
  have hfc45 : ∀ U : Finset (Fin m), U.card = 5 → ∃ i ∈ U, U.erase i ∉ F := by
    intro U hU5
    by_contra! hall
    exact hno (h1 m F U huc hU5 hall)
  obtain ⟨hinjM, hpairM, hdomS⟩ := h3 m F huniv huc hmin3 hsep hstrict
  exact hno (h4 m r F hm10 hr hcap hupper hempty huniv huc hmin3 hsubhalf hsup13 hsep hinjM hodd
    (fun S hSF hS3 => ⟨htriples S hSF hS3, (hdomS S hSF).2 hS3⟩)
    hquads
    (fun S hSF => ⟨(hdomS S hSF).1, hrefl S hSF⟩)
    (fun i j hij => ⟨hpair i j hij, _, (hpairM i j hij).1, rfl, (hpairM i j hij).2⟩)
    (fun i => ⟨_, (henv i).1, rfl, (henv i).2⟩)
    t3 t4 hfc45 avg)

end OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
