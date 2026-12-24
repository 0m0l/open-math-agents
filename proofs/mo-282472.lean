import OMAStatements.S_mo_282472
/-!
Source: https://mathoverflow.net/questions/282472
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Language-class model for bounded adaptive queries followed by existential projection. Define the oracle predicates by closure of classical predicates under branching on quantum tests. If P is closed under Boolean branching, BQP has classical existential certificates, and P = NP, the projected oracle class equals BQP. This is conditional on BQP ⊆ NP and treats finite decision trees, without a uniform polynomial-time machine simulation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282472.main := by
  intro X pair P Q proj branch oracle closed pq qn collapse
  have qp : Q ⊆ P := qn.trans (le_of_eq collapse)
  have eq : oracle = P := by
    apply Set.Subset.antisymm
    · intro A h
      exact h P (Set.Subset.refl P) (fun T ht => closed T (qp ht))
    · intro A ha C hc _
      exact hc ha
  rw [eq, collapse]
  exact Set.Subset.antisymm pq qp
