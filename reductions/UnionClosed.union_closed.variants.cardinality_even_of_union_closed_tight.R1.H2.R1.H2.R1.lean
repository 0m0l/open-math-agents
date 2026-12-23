import OMAReductions.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-! Delete the union of the two-element members. The residual support has at
least seven coordinates, and a violation on a paired coordinate forces two
incomparable exterior traces with opposite one-coordinate extensions. -/
namespace OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1_H2_R1

/-- Structural certificate for a hypothetical violation. -/
def H1 : Prop := ∀ (A : Finset (Finset ℕ)) (i j : ℕ), ∅ ∈ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∀ k : ℕ, 2 * (A.filter (fun X => k ∈ X)).card ≤ A.card) →
    2 * (A.filter (fun X => i ∈ X)).card = A.card →
    (∀ k : ℕ, 2 * (A.filter (fun X => k ∈ X)).card = A.card →
      ∀ S ∈ A, k ∈ S → ∃ T ∈ A, k ∈ T ∧ ¬ S ⊆ T) →
    let B := A.filter (fun X => i ∉ X)
    let pairs := A.filter (fun P => P.card = 2)
    let K := pairs.biUnion id
    B.card < 2 * (B.filter (fun X => j ∈ X)).card →
    (7 ≤ (A.biUnion id \ K).card ∧
      (∀ P ∈ pairs, ∀ Q ∈ pairs, P ≠ Q → Disjoint P Q) ∧
      (∀ P ∈ pairs, ∀ X ∈ A, X \ P ∈ A)) ∧
    ∀ k : ℕ, i ≠ k → ({i, k} : Finset ℕ) ∈ A → j ≠ i ∧ j ≠ k ∧ ∃ X ∈ A, ∃ Y ∈ A,
        i ∉ X ∧ k ∉ X ∧ i ∉ Y ∧ k ∉ Y ∧ j ∉ X ∧ j ∈ Y ∧
        insert i X ∈ A ∧ insert k X ∉ A ∧ insert k Y ∈ A ∧ insert i Y ∉ A ∧
        ¬ X ⊆ Y ∧ ¬ Y ⊆ X

/-- The conditioned coordinate lies outside the matching of two-element rows. -/
def H2 : Prop := ∀ (A : Finset (Finset ℕ)) (i j : ℕ), ∅ ∈ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∀ k : ℕ, 2 * (A.filter (fun X => k ∈ X)).card ≤ A.card) →
    2 * (A.filter (fun X => i ∈ X)).card = A.card →
    (∀ k : ℕ, 2 * (A.filter (fun X => k ∈ X)).card = A.card →
      ∀ S ∈ A, k ∈ S → ∃ T ∈ A, k ∈ T ∧ ¬ S ⊆ T) →
    let B := A.filter (fun X => i ∉ X)
    let pairs := A.filter (fun P => P.card = 2)
    let K := pairs.biUnion id
    (7 ≤ (A.biUnion id \ K).card ∧
      (∀ P ∈ pairs, ∀ Q ∈ pairs, P ≠ Q → Disjoint P Q) ∧
      (∀ P ∈ pairs, ∀ X ∈ A, X \ P ∈ A)) → i ∉ K → 2 * (B.filter (fun X => j ∈ X)).card ≤ B.card

/-- The conditioned coordinate belongs to a matched pair whose exterior
admits the indicated two incomparable extensions. -/
def H3 : Prop := ∀ (A : Finset (Finset ℕ)) (i j : ℕ), ∅ ∈ A →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    (∀ k : ℕ, 2 * (A.filter (fun X => k ∈ X)).card ≤ A.card) →
    2 * (A.filter (fun X => i ∈ X)).card = A.card →
    (∀ k : ℕ, 2 * (A.filter (fun X => k ∈ X)).card = A.card →
      ∀ S ∈ A, k ∈ S → ∃ T ∈ A, k ∈ T ∧ ¬ S ⊆ T) →
    let B := A.filter (fun X => i ∉ X)
    let pairs := A.filter (fun P => P.card = 2)
    let K := pairs.biUnion id
    (7 ≤ (A.biUnion id \ K).card ∧
      (∀ P ∈ pairs, ∀ Q ∈ pairs, P ≠ Q → Disjoint P Q) ∧
      (∀ P ∈ pairs, ∀ X ∈ A, X \ P ∈ A)) →
    ∀ k : ℕ, i ≠ k → ({i, k} : Finset ℕ) ∈ A → (j ≠ i ∧ j ≠ k ∧ ∃ X ∈ A, ∃ Y ∈ A,
        i ∉ X ∧ k ∉ X ∧ i ∉ Y ∧ k ∉ Y ∧ j ∉ X ∧ j ∈ Y ∧
        insert i X ∈ A ∧ insert k X ∉ A ∧ insert k Y ∈ A ∧ insert i Y ∉ A ∧
        ¬ X ⊆ Y ∧ ¬ Y ⊆ X) → 2 * (B.filter (fun X => j ∈ X)).card ≤ B.card

theorem main : H1 → H2 → H3 → OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1.H2 := by
  intro h1 h2 h3 A i h0 hu hc hi hl j
  by_contra! hb
  obtain ⟨hstruct, hpat⟩ := h1 A i j h0 hu hc hi hl hb
  let pairs := A.filter (fun P => P.card = 2)
  by_cases hk : i ∈ pairs.biUnion id
  · obtain ⟨P,hP,hiP⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨hPA,hPc⟩ := Finset.mem_filter.mp hP
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hPc
    simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hiP
    rcases hiP with rfl | rfl
    · exact (Nat.not_le_of_gt hb) (h3 A i j h0 hu hc hi hl hstruct v huv hPA (hpat v huv hPA))
    · rw [Finset.pair_comm] at hPA
      exact (Nat.not_le_of_gt hb) (h3 A i j h0 hu hc hi hl hstruct u huv.symm hPA (hpat u huv.symm hPA))
  · exact (Nat.not_le_of_gt hb) (h2 A i j h0 hu hc hi hl hstruct hk)
end OMA.R_UnionClosed_union_closed_variants_cardinality_even_of_union_closed_tight_R1_H2_R1_H2_R1
