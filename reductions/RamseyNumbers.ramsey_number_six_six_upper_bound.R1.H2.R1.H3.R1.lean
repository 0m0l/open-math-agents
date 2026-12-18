import OMAReductions.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1

/-!
# Reduction of the extremal `41`-vertex exclusion

For a vertex `v`, count ordered edges both of whose endpoints are nonneighbors of `v` (and are
 distinct from `v`).  The first hypothesis is the global double-counting and averaging step.  The
second is the remaining local extremal exclusion: every vertex must have strictly more such ordered
edges than the corresponding averaging bound.  Their conjunction is contradictory.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1_H3_R1

/-- **Global counting and averaging.**  Double-count ordered edges separated by the neighborhood
of each vertex.  The common-neighborhood hypothesis bounds the neighborhood contribution, producing
a vertex whose antineighborhood has at most `224` ordered edges in degree `16`, or `204` in degree
`17`. -/
-- uses note #1223304
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj],
    (∀ v, 16 ≤ G.degree v ∧ G.degree v ≤ 17) →
    (∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 5) →
    ∃ v : Fin 41,
      (∑ x : Fin 41, ∑ y : Fin 41,
        if G.Adj x y ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then (1 : ℤ) else 0) ≤
        if G.degree v = 16 then 224 else 204

/-- **Local extremal exclusion.**  Under the original clique hypotheses, the sparse
antineighborhood alternative produced by `H1` cannot occur at any vertex. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 41)) [DecidableRel G.Adj],
    (∀ v, 16 ≤ G.degree v ∧ G.degree v ≤ 17) →
    (∃ v, G.degree v = 16) →
    (∀ u v, G.Adj u v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 5) →
    G.CliqueFree 4 → Gᶜ.CliqueFree 6 →
    ∀ v : Fin 41,
      (if G.degree v = 16 then 224 else 204) <
        ∑ x : Fin 41, ∑ y : Fin 41,
          if G.Adj x y ∧ ¬ G.Adj v x ∧ ¬ G.Adj v y ∧ x ≠ v ∧ y ≠ v then (1 : ℤ) else 0

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1.H3 := by
  intro h1 h2 G inst hdeg hex16 hcn hG hGc
  obtain ⟨v, hv⟩ := h1 G hdeg hcn
  have hlt := h2 G hdeg hex16 hcn hG hGc v
  omega

end OMA.R_RamseyNumbers_ramsey_number_six_six_upper_bound_R1_H2_R1_H3_R1
