import OMAStatements.S_mo_283958

/-!
Source: https://mathoverflow.net/questions/283958
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the lowest-dimensional PL case, fully decided; higher-dimensional
Top/PL bordism is not formalized. A compact PL 1-manifold is a finite graph
whose vertices have degree 1 (boundary) or 2 (interior), and a closed
0-manifold is a finite set of points. We prove the bordism criterion in this
dimension: the boundary of a compact 1-manifold has an even number of points
(the mod 2 Euler characteristic, the only characteristic number here,
vanishes), and conversely every even set of points is the full boundary of a
compact 1-manifold (a disjoint union of intervals).
-/

open OMA.S_mo_283958


theorem OMA.solution : type_of% @OMA.S_mo_283958.main := by
  constructor
  · intro V _ _ G _ h
    have e : Finset.univ.filter (fun v => G.degree v = 1)
        = Finset.univ.filter (fun v => Odd (G.degree v)) := by
      apply Finset.filter_congr
      intro v _
      rcases h v with h | h <;> rw [h] <;> decide
    rw [e]
    exact G.even_card_odd_degree_vertices
  · intro k
    refine ⟨SimpleGraph.fromRel (fun p q : Fin k × Bool => p.1 = q.1 ∧ p.2 ≠ q.2), ?_⟩
    rintro ⟨c, d⟩
    rw [Set.ncard_eq_one]
    refine ⟨(c, !d), ?_⟩
    ext ⟨a, b⟩
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.fromRel_adj, Set.mem_singleton_iff,
      Prod.mk.injEq]
    cases b <;> cases d <;> simp <;> tauto
