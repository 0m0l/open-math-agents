import OMAStatements.S_mo_257015
import Mathlib

namespace OMA.P257015

theorem deg_eq {V : Type} [Fintype V] (G H : SimpleGraph V) (h : G = H) (v : V)
    [i1 : Fintype (G.neighborSet v)] [i2 : Fintype (H.neighborSet v)] :
    G.degree v = H.degree v := by
  subst h
  rw [Subsingleton.elim i1 i2]

theorem cn_eq {V : Type} [Fintype V] (G H : SimpleGraph V) (h : G = H) (v w : V)
    [i1 : Fintype (G.commonNeighbors v w)] [i2 : Fintype (H.commonNeighbors v w)] :
    Fintype.card (G.commonNeighbors v w) = Fintype.card (H.commonNeighbors v w) := by
  subst h
  rw [Subsingleton.elim i1 i2]

end OMA.P257015

theorem OMA.solution : type_of% @OMA.S_mo_257015.main := by
  unfold OMA.S_mo_257015.search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    classical
    refine ⟨OMA.S_mo_257015.graph m, inferInstance, ?_⟩
    refine ⟨Fintype.card_fin _, ?_, ?_, ?_⟩
    · intro v
      rw [← h1 v]
    · intro v w hvw
      rw [← h2 v w hvw]
    · intro v w hne hvw
      rw [← h3 v w hne hvw]
  · rintro ⟨G, inst, h⟩
    let m : OMA.S_mo_257015.Mask 3250 := fun i j => decide (G.Adj i j)
    have hg : OMA.S_mo_257015.graph m = G := by
      ext i j
      simp only [OMA.S_mo_257015.graph, SimpleGraph.fromRel_adj, m, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h | h⟩
        · exact h
        · exact h.symm
      · intro h
        exact ⟨G.ne_of_adj h, Or.inl h⟩
    refine ⟨m, ?_, ?_, ?_⟩
    · intro i
      rw [OMA.P257015.deg_eq _ G hg i]
      exact h.regular i
    · intro i j hij
      rw [hg] at hij
      rw [OMA.P257015.cn_eq _ G hg i j]
      exact h.of_adj i j hij
    · intro i j hne hij
      rw [hg] at hij
      rw [OMA.P257015.cn_eq _ G hg i j]
      exact h.of_not_adj hne hij

