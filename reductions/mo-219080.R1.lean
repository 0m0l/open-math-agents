import OMAStatements.S_mo_219080

-- Reduction mo-219080.R1 of Geometric argument for "easy" part of Jordan-Brouwer separation theorem without local flatness
-- Credit: @cenyejinxi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_219080_R1

-- H1, the easy half of Jordan-Brouwer (the half the source question asks about): the complement
-- of a compact connected topological n-manifold embedded in R^(n+1) has finitely many, and at most
-- two, connected components. The Finite conjunct is part of the claim because Nat.card of an
-- infinite type is 0, so the bound alone would say less.
def H1 : Prop :=
  ∀ (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 0 M]
    [CompactSpace M] [ConnectedSpace M] (D : OMA.S_mo_219080.JordanData n M),
    Finite (ConnectedComponents (↥(Set.univ \ Set.range D.e))) ∧
      Nat.card (ConnectedComponents (↥(Set.univ \ Set.range D.e))) ≤ 2

-- H2, the hard half of Jordan-Brouwer: for the same data the complement is not connected, that is,
-- two of its points lie in different connected components.
def H2 : Prop :=
  ∀ (n : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) 0 M]
    [CompactSpace M] [ConnectedSpace M] (D : OMA.S_mo_219080.JordanData n M),
    ∃ x y : ↥(Set.univ \ Set.range D.e), ConnectedComponents.mk x ≠ ConnectedComponents.mk y

-- Two distinct components make the finite component type nontrivial, so its card is at least 2;
-- together with the bound from H1 the card is exactly 2.
theorem main : H1 → H2 → type_of% @OMA.S_mo_219080.main := by
  intro h1 h2 n M _ _ _ _ _ D
  obtain ⟨hfin, hle⟩ := h1 n D
  obtain ⟨x, y, hxy⟩ := h2 n D
  have hnt : Nontrivial (ConnectedComponents (↥(Set.univ \ Set.range D.e))) := ⟨⟨_, _, hxy⟩⟩
  have hgt : 1 < Nat.card (ConnectedComponents (↥(Set.univ \ Set.range D.e))) :=
    Finite.one_lt_card_iff_nontrivial.mpr hnt
  omega

end OMA.R_mo_219080_R1
