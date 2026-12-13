import OMAStatements.S_mo_427107
import Mathlib
open OMA.S_mo_427107
lemma triangleSpan_le_cycles {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : triangleSpan G ≤ cycles G := by
  classical
  refine Submodule.span_le.2 ?_
  rintro z ⟨a,b,c,hab,hbc,hca,rfl⟩
  constructor
  · intro i j hij
    simp only [triangleBoundary, signedEdge, vertexDelta]
    by_cases hia : i=a <;> by_cases hib : i=b <;> by_cases hic : i=c <;> by_cases hja : j=a <;> by_cases hjb : j=b <;> by_cases hjc : j=c <;> simp_all [SimpleGraph.adj_comm] <;> ring
  · constructor
    · intro i j
      simp only [triangleBoundary, signedEdge]
      unfold vertexDelta
      ring
    · intro i
      simp [triangleBoundary, signedEdge, vertexDelta, Finset.sum_add_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_427107.main := by
  intro V _ _ G
  constructor
  · intro h
    dsimp [cliqueH1]
    apply (Submodule.Quotient.subsingleton_iff).2
    rw [Submodule.comap_subtype_eq_top]
    exact h.ge
  · intro hs
    apply le_antisymm
    · exact triangleSpan_le_cycles G
    · dsimp [cliqueH1] at hs
      have hp := (Submodule.Quotient.subsingleton_iff).1 hs
      rw [Submodule.comap_subtype_eq_top] at hp
      exact hp
