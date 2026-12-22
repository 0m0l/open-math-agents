import FormalConjectures.ErdosProblems.«23»

/-! The blow-up of the 5-cycle, pulled back from `cycleGraph 5` along the layer map.
Each pentagon has a monochromatic side missing from the bipartite subgraph,
and that side recovers its pentagon. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5_tight := by
  classical
  let e : Fin 5 × Fin 5 ≃ Fin 25 := finProdFinEquiv
  let v (p : Fin 5 × Fin 5) (i : Fin 5) := e (i, ![p.1, p.2, p.1, p.2, p.1 + p.2] i)
  refine ⟨(cycleGraph 5).comap fun x => (e.symm x).1,
    fun t h => (by
    obtain ⟨a, b, c, x, y, z, -⟩ := is3Clique_iff.1 h
    exact (by decide +kernel : ∀ a b c : Fin 5, (cycleGraph 5).Adj a b →
      (cycleGraph 5).Adj a c → ¬(cycleGraph 5).Adj b c) _ _ _ x y z),
    fun H _ ⟨c⟩ => ?_⟩
  refine (le_of_eq (by simp : 25 = (univ : Finset (Fin 5 × Fin 5)).card)).trans ?_
  apply card_le_card_of_forall_subsingleton fun p e => ∃ i, e = s(v p i, v p (i + 1))
  · intro p _
    obtain ⟨i, h⟩ := (by decide : ∀ f : Fin 5 → Fin 2, ∃ i, f i = f (i + 1)) (c ∘ v p)
    refine ⟨_, ?_, i, rfl⟩
    simp only [mem_sdiff, mem_edgeFinset]
    refine ⟨?_, fun a => c.valid a h⟩
    fin_cases i <;> simp [v, cycleGraph_adj] <;> decide
  · rintro _ _ p ⟨_, i, rfl⟩ q ⟨_, j, h⟩
    fin_cases i <;> fin_cases j <;> simp_all [v, Prod.ext_iff] <;> first
      | exact (by decide : ∀ a b c d : Fin 5, b = d → a + b = c + d → a = c) _ _ _ _ h.1 h.2
      | exact (by decide : ∀ a b c d : Fin 5, a + b = c + d → a = c → b = d) _ _ _ _ h.1 h.2
