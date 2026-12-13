import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2

/-!
Count the distinct nonempty incidence patterns of the support. A pattern is the
subfamily of members containing a given element. For a pattern `P`, take the
union of the members outside `P`. These unions are distinct for distinct patterns:
a member in one pattern and outside the other puts the first pattern's element
in one union and leaves it out of the other.

If the element `i` has maximum frequency, the union associated to each other
pattern contains `i`. The full union is one further member containing `i`. Thus
the number of distinct patterns is at most the maximum frequency. This uses the
separating-family construction of Victor Falgas-Ravry, *Minimal Weight in Union-Closed
Families*, Lemmas 1–2, directly on incidence patterns.
https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p95

Under the half-frequency cap, the family therefore has at least twice as many
members as distinct support patterns. The residual cases distinguish equality
and at least two extra members, since the exact half-frequency witness forces
the order to be even.
-/

namespace OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1

private theorem union_member (A : Finset (Finset ℕ)) (hEmpty : ∅ ∈ A)
    (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (B : Finset (Finset ℕ)) (hB : B ⊆ A) :
    B.biUnion id ∈ A := by
  classical
  induction B using Finset.induction_on with
  | empty => simpa using hEmpty
  | @insert X B _ ih =>
    rw [Finset.biUnion_insert]
    exact hClosed X (hB (Finset.mem_insert_self _ _)) _
      (ih (fun _ hY => hB (Finset.mem_insert_of_mem hY)))

private theorem pattern_count (A : Finset (Finset ℕ)) (hEmpty : ∅ ∈ A)
    (hClosed : ∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) (i : ℕ)
    (hi : 0 < (A.filter (fun X => i ∈ X)).card)
    (hMax : ∀ j, (A.filter (fun X => j ∈ X)).card ≤ (A.filter (fun X => i ∈ X)).card) :
    ((A.biUnion id).image (fun j => A.filter (fun X => j ∈ X))).card ≤
      (A.filter (fun X => i ∈ X)).card := by
  classical
  let U := A.biUnion id
  let pattern (j : ℕ) := A.filter (fun X => j ∈ X)
  let patterns := U.image pattern
  let omitted (P : Finset (Finset ℕ)) := (A \ P).biUnion id
  have hU : U ∈ A := union_member A hEmpty hClosed A (fun _ h => h)
  have hiU : i ∈ U := by
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hi
    exact Finset.mem_biUnion.mpr ⟨X, (Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hX).2⟩
  have hPi : pattern i ∈ patterns := Finset.mem_image_of_mem _ hiU
  have hPatternPos : 0 < patterns.card := Finset.card_pos.mpr ⟨_, hPi⟩
  have hOmit {P : Finset (Finset ℕ)} {j : ℕ} :
      j ∈ omitted P ↔ ∃ X ∈ pattern j, X ∉ P := by
    constructor
    · intro hj
      obtain ⟨X, hX, hjX⟩ := Finset.mem_biUnion.mp hj
      have h := Finset.mem_sdiff.mp hX
      exact ⟨X, Finset.mem_filter.mpr ⟨h.1, hjX⟩, h.2⟩
    · rintro ⟨X, hX, hn⟩
      have h := Finset.mem_filter.mp hX
      exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_sdiff.mpr ⟨h.1, hn⟩, h.2⟩
  have hAvoid (j : ℕ) : j ∉ omitted (pattern j) := by
    intro hj
    obtain ⟨X, hX, hn⟩ := hOmit.mp hj
    exact hn hX
  have hSubset {P Q : Finset (Finset ℕ)} (hP : P ∈ patterns) (hEq : omitted P = omitted Q) :
      P ⊆ Q := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hP
    intro X hX
    by_contra hXQ
    have hj : j ∈ omitted Q := hOmit.mpr ⟨X, hX, hXQ⟩
    exact hAvoid j (hEq.symm ▸ hj)
  let otherPatterns := patterns.erase (pattern i)
  let setsWithI := otherPatterns.image omitted
  have hInj : Set.InjOn omitted (otherPatterns : Set (Finset (Finset ℕ))) := by
    intro P hP Q hQ he
    have hmP : P ∈ patterns := (Finset.mem_erase.mp (show P ∈ otherPatterns from hP)).2
    have hmQ : Q ∈ patterns := (Finset.mem_erase.mp (show Q ∈ otherPatterns from hQ)).2
    exact Finset.Subset.antisymm (hSubset hmP he) (hSubset hmQ he.symm)
  have hCount : setsWithI.card = patterns.card - 1 := by
    change (otherPatterns.image omitted).card = patterns.card - 1
    rw [Finset.card_image_of_injOn hInj, otherPatterns, Finset.card_erase_of_mem hPi]
  have hUFresh : U ∉ setsWithI := by
    intro h
    obtain ⟨P, hP, hEq⟩ := Finset.mem_image.mp h
    obtain ⟨j, hj, hjP⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
    exact hAvoid j (by rw [hjP, hEq]; exact hj)
  have hInsert : insert U setsWithI ⊆ pattern i := by
    intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact Finset.mem_filter.mpr ⟨hU, hiU⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hX
      have hne : P ≠ pattern i := (Finset.mem_erase.mp hP).1
      have hCard : P.card ≤ (pattern i).card := by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hP).2
        exact hMax j
      have hNot : ¬ pattern i ⊆ P := fun hs => hne (Finset.eq_of_subset_of_card_le hs hCard).symm
      have hExists : ∃ S ∈ pattern i, S ∉ P := by
        by_contra hNone
        apply hNot
        intro S hS
        by_contra hs
        exact hNone ⟨S, hS, hs⟩
      exact Finset.mem_filter.mpr
        ⟨union_member A hEmpty hClosed _ (fun S hS => (Finset.mem_sdiff.mp hS).1), hOmit.mpr hExists⟩
  have hle := Finset.card_le_card hInsert
  rw [Finset.card_insert_of_notMem hUFresh, hCount] at hle
  change patterns.card ≤ (pattern i).card
  omega

/-- Equality in the separating-family frequency bound. -/
def H1 : Prop := ∀ A : Finset (Finset ℕ), ∅ ∈ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∃ i, 2 * (A.filter (fun X => i ∈ X)).card = A.card) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    A.card = 2 * ((A.biUnion id).image (fun j => A.filter (fun X => j ∈ X))).card →
    ∃ i, A.card < 2 * (A.filter (fun X => i ∈ X)).card

/-- Positive slack in the separating-family frequency bound. -/
def H2 : Prop := ∀ A : Finset (Finset ℕ), ∅ ∈ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∃ i, 2 * (A.filter (fun X => i ∈ X)).card = A.card) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    2 * (((A.biUnion id).image (fun j => A.filter (fun X => j ∈ X))).card + 1) ≤ A.card →
    ∃ i, A.card < 2 * (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 →
    OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2.H2 := by
  intro equal more A hEmpty hClosed hHalf hMissing
  by_contra! hCap
  obtain ⟨i, hi⟩ := hHalf
  have hPos : 0 < A.card := Finset.card_pos.mpr ⟨∅, hEmpty⟩
  have hPatterns := pattern_count A hEmpty hClosed i (by omega) (fun j => by
    have := hCap j
    omega)
  by_cases hEq : A.card = 2 * ((A.biUnion id).image (fun j => A.filter (fun X => j ∈ X))).card
  · obtain ⟨j, hj⟩ := equal A hEmpty hClosed ⟨i, hi⟩ hMissing hEq
    exact (not_lt_of_ge (hCap j)) hj
  · obtain ⟨j, hj⟩ := more A hEmpty hClosed ⟨i, hi⟩ hMissing (by omega)
    exact (not_lt_of_ge (hCap j)) hj

end OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R2_H2_R1
