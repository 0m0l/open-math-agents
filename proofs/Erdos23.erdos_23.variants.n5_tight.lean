import FormalConjectures.ErdosProblems.«23»

/-
Erdős 23, sharpness at 25 vertices.
The affine functions i ↦ a + i * b over Fin 5 give 25 pentagons.
Two consecutive values determine b by subtraction, then a. Thus no edge
is counted twice, and each pentagon loses an edge in a bipartite subgraph.

This uses the edge-counting argument from the earlier Left to Solve proof.
Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/proofs/Erdos23.erdos_23.variants.n5_tight.lean (via LTS Wiki)
-/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5_tight := by
  classical
  let e := @finProdFinEquiv 5 5
  let v (p : Fin 5 × Fin 5) (i : Fin 5) := e (i, p.1 + i * p.2)
  refine ⟨(cycleGraph 5).comap (fun x => (e.symm x).1), ?_, fun H _ ⟨c⟩ => ?_⟩
  · intro t ht
    obtain ⟨a, b, d, h, k, l, _⟩ := is3Clique_iff.mp ht
    simp only [comap_adj, cycleGraph_adj] at h k l
    grind
  · change #(univ : Finset (Fin 5 × Fin 5)) ≤ _
    apply card_le_card_of_forall_subsingleton fun p x => ∃ i, x = s(v p i, v p (i + 1))
    · intro p _
      obtain ⟨i, h⟩ := (by decide : ∀ f : Fin 5 → Fin 2, ∃ i, f i = f (i + 1)) (c ∘ v p)
      refine ⟨_, ?_, i, rfl⟩
      simp only [mem_sdiff, mem_edgeFinset]
      exact ⟨by simp [v, cycleGraph_adj], fun a => c.valid a h⟩
    · rintro _ _ p ⟨_, i, rfl⟩ q ⟨_, j, h⟩
      simp [v] at h
      grind
