import OMAReductions.R_mo_466455_R1

-- Reduction mo-466455.R1.H2.R1 of step mo-466455.R1.H2
-- Credit: @EverNicW

/-!
# Simplicial versus non-simplicial polyhedra in rigidity from edge lengths and angular defects

Splits step `OMA.R_mo_466455_R1.H2` (polyhedra with at least `5` vertices) by the shape of the
facets. A facet always has at least `3` vertices, so a polyhedron all of whose facets have at most
`3` vertices is simplicial.

* `H1`: both polyhedra are simplicial. Equal edge lengths make every triangular face congruent to
  its partner, and Cauchy's rigidity theorem (1813) gives the isometry; the angular defects are not
  needed here.
* `H2`: at least one of the two polyhedra has a facet with `4` or more vertices. This is where edge
  lengths alone allow flexing (a cube shears into parallelepipeds), and it is the open core of the
  question.
-/

namespace OMA.R_mo_466455_R1_H2_R1

open OMA.S_mo_466455

/-- Two simplicial convex polyhedra in `ℝ^3` with at least `5` vertices, the same edge graph, the
same edge lengths and the same angular defects are congruent (Cauchy's rigidity theorem). -/
def H1 : Prop :=
  ∀ (n : ℕ) (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∀ F : Finset (Fin n), Facet v F → F.card ≤ 3) →
    (∀ F : Finset (Fin n), Facet w F → F.card ≤ 3) →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

/-- Two convex polyhedra in `ℝ^3` with at least `5` vertices, one of which has a facet with at
least `4` vertices, and with the same edge graph, the same edge lengths and the same angular
defects, are congruent. -/
def H2 : Prop :=
  ∀ (n : ℕ) (v w : Fin n → Space), 5 ≤ n → HasVertices v → HasVertices w →
    (∃ F : Finset (Fin n), (Facet v F ∧ 4 ≤ F.card) ∨ (Facet w F ∧ 4 ≤ F.card)) →
    (∀ i j, Edge v i j ↔ Edge w i j) →
    (∀ i j, Edge v i j → dist (v i) (v j) = dist (w i) (w j)) →
    (∀ i, angularDefect v i = angularDefect w i) →
    ∃ e : Space ≃ᵢ Space, e '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range w)

theorem main : H1 → H2 → OMA.R_mo_466455_R1.H2 := by
  intro h1 h2 n v w hn hv hw hedge hdist hang
  by_cases hs : (∀ F : Finset (Fin n), Facet v F → F.card ≤ 3) ∧
      (∀ F : Finset (Fin n), Facet w F → F.card ≤ 3)
  · exact h1 n v w hn hv hw hs.1 hs.2 hedge hdist hang
  · refine h2 n v w hn hv hw ?_ hedge hdist hang
    rw [not_and_or] at hs
    rcases hs with hs | hs
    · push Not at hs
      obtain ⟨F, hF, hc⟩ := hs
      exact ⟨F, Or.inl ⟨hF, by omega⟩⟩
    · push Not at hs
      obtain ⟨F, hF, hc⟩ := hs
      exact ⟨F, Or.inr ⟨hF, by omega⟩⟩

end OMA.R_mo_466455_R1_H2_R1
