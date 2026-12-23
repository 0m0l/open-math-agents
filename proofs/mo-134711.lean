import OMAStatements.S_mo_134711

open OMA.S_mo_134711

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134711.main) := by
  classical
  intro h
  let G : SimpleGraph Empty := ⊥
  have hp : IsPlanar G := by
    refine ⟨Empty.elim, ?_, ?_, ?_⟩
    · intro a
      exact a.elim
    · intro a
      exact a.elim
    · intro a
      exact a.elim
  have hd : ∀ v : Empty, G.degree v = 3 := by
    intro v
    exact v.elim
  have hb : G.IsBipartite := by
    apply SimpleGraph.IsBipartiteWith.isBipartite (s := ∅) (t := ∅)
    constructor
    · simp
    · intro v
      exact v.elim
  have hc : IsKVertexConnected G 3 := by
    intro S hS
    left
    intro u
    exact u.val.elim
  obtain ⟨a, _, _, _⟩ := h Empty G hp hd hb hc
  exact a.elim
