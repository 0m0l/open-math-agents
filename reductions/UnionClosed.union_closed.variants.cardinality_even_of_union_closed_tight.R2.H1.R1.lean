import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2

/-!
A nonempty union-closed family with a two-element transversal has an element
belonging to strictly more than half of its members. The incidence families
of the two points cover the whole family. Each incidence family must be
nonempty if both frequencies are at most half, and union closure gives a
member in their intersection.
-/

namespace OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H1_R1

private theorem noTwoPointCover (A : Finset (Finset ℕ)) (hA : A.Nonempty)
    (hUnion : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A)
    (hFreq : ∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card)
    (i j : ℕ) (hCover : ∀ X ∈ A, i ∈ X ∨ j ∈ X) : False := by
  let Fi := A.filter (fun X => i ∈ X)
  let Fj := A.filter (fun X => j ∈ X)
  have hCoverUnion : Fi ∪ Fj = A := by
    ext X
    constructor
    · intro hX
      rcases Finset.mem_union.mp hX with hi | hj
      · exact (Finset.mem_filter.mp hi).1
      · exact (Finset.mem_filter.mp hj).1
    · intro hX
      apply Finset.mem_union.mpr
      rcases hCover X hX with hi | hj
      · exact Or.inl (Finset.mem_filter.mpr ⟨hX, hi⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hX, hj⟩)
  have hcount := Finset.card_union_add_card_inter Fi Fj
  rw [hCoverUnion] at hcount
  have hpos := hA.card_pos
  have hFi : 2 * Fi.card ≤ A.card := hFreq i
  have hFj : 2 * Fj.card ≤ A.card := hFreq j
  obtain ⟨X, hX⟩ := Finset.card_pos.mp (show 0 < Fi.card by omega)
  obtain ⟨Y, hY⟩ := Finset.card_pos.mp (show 0 < Fj.card by omega)
  obtain ⟨hXA, hi⟩ := Finset.mem_filter.mp hX
  obtain ⟨hYA, hj⟩ := Finset.mem_filter.mp hY
  have hXY := hUnion X hXA Y hYA
  have hBoth : 0 < (Fi ∩ Fj).card := by
    apply Finset.card_pos.mpr
    refine ⟨X ∪ Y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨hXY, Finset.mem_union.mpr (Or.inl hi)⟩
    · exact Finset.mem_filter.mpr ⟨hXY, Finset.mem_union.mpr (Or.inr hj)⟩
  omega

/-- Families with no two-element transversal and a disjoint pair of members. -/
def H1 : Prop := ∀ A : Finset (Finset ℕ), A.Nonempty →
  (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
  (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) →
  (∃ i, 2 * (A.filter (fun X => i ∈ X)).card = A.card) →
  (∀ i j : ℕ, ∃ X ∈ A, i ∉ X ∧ j ∉ X) →
  (∃ X ∈ A, ∃ Y ∈ A, Disjoint X Y) → ∅ ∈ A

/-- Intersecting families with no two-element transversal. -/
def H2 : Prop := ∀ A : Finset (Finset ℕ), A.Nonempty →
  (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
  (∀ i, 2 * (A.filter (fun X => i ∈ X)).card ≤ A.card) →
  (∃ i, 2 * (A.filter (fun X => i ∈ X)).card = A.card) →
  (∀ i j : ℕ, ∃ X ∈ A, i ∉ X ∧ j ∉ X) →
  (∀ X ∈ A, ∀ Y ∈ A, ¬ Disjoint X Y) → ∅ ∈ A

theorem main : H1 → H2 →
    OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2.H1 := by
  classical
  intro withDisjoint intersecting A hA hUnion hFreq hTight
  have hAvoid (i j : ℕ) : ∃ X ∈ A, i ∉ X ∧ j ∉ X := by
    by_contra h
    apply noTwoPointCover A hA hUnion hFreq i j
    intro X hX
    by_cases hi : i ∈ X
    · exact Or.inl hi
    · by_cases hj : j ∈ X
      · exact Or.inr hj
      · exact (h ⟨X, hX, hi, hj⟩).elim
  by_cases hd : ∃ X ∈ A, ∃ Y ∈ A, Disjoint X Y
  · exact withDisjoint A hA hUnion hFreq hTight hAvoid hd
  · apply intersecting A hA hUnion hFreq hTight hAvoid
    intro X hX Y hY h
    exact hd ⟨X, hX, Y, hY, h⟩

end OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H1_R1
