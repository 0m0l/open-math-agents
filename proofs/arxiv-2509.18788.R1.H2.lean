import OMAReductions.R_arxiv_2509_18788_R1

-- Step arxiv-2509.18788.R1.H2
-- Credit: @zianyan233

open OMA.S_arxiv_2509_18788

namespace BunkbedSymmetry

variable {V : Type}

private def flipLevel : Equiv.Perm (V × Fin 2) :=
  (Equiv.refl V).prodCongr (Equiv.swap 0 1)

private theorem flipEdge_twice (e : Sym2 (V × Fin 2)) :
    Sym2.map flipLevel (Sym2.map flipLevel e) = e := by
  refine Sym2.inductionOn e fun a b => ?_
  rcases a with ⟨x, i⟩
  rcases b with ⟨y, j⟩
  simp [flipLevel, Equiv.swap_apply_self]

private def flipEdge : Equiv.Perm (Sym2 (V × Fin 2)) where
  toFun := Sym2.map flipLevel
  invFun := Sym2.map flipLevel
  left_inv := flipEdge_twice
  right_inv := flipEdge_twice

private theorem flipEdge_mem (G : SimpleGraph V) (e : Sym2 (V × Fin 2)) :
    flipEdge e ∈ (bunkbed G).edgeSet ↔ e ∈ (bunkbed G).edgeSet := by
  refine Sym2.inductionOn e fun a b => ?_
  change (bunkbed G).Adj (flipLevel a) (flipLevel b) ↔ (bunkbed G).Adj a b
  simp only [bunkbed, SimpleGraph.fromRel_adj, ne_eq, Equiv.apply_eq_iff_eq]
  simp [flipLevel]

-- Swapping both endpoints of every edge gives an isomorphism of the two spanning graphs.
private def forestIso (F : Finset (Sym2 (V × Fin 2))) :
    SimpleGraph.fromEdgeSet (F : Set (Sym2 (V × Fin 2))) ≃g
      SimpleGraph.fromEdgeSet (F.map flipEdge.toEmbedding : Set (Sym2 (V × Fin 2))) where
  toEquiv := flipLevel
  map_rel_iff' := by
    intro a b
    change (s(flipLevel a, flipLevel b) ∈ F.map flipEdge.toEmbedding ∧ flipLevel a ≠ flipLevel b) ↔
      s(a, b) ∈ F ∧ a ≠ b
    exact and_congr (Finset.mem_map' flipEdge.toEmbedding (a := s(a, b)) (s := F))
      (not_congr flipLevel.injective.eq_iff)

-- The swap reverses the endpoints of each post, fixing it as an unordered edge.
private theorem post_mem (F : Finset (Sym2 (V × Fin 2))) (x : V) :
    s((x, 0), (x, 1)) ∈ F.map flipEdge.toEmbedding ↔ s((x, 0), (x, 1)) ∈ F := by
  rw [Finset.mem_map_equiv]
  change Sym2.map flipLevel s((x, 0), (x, 1)) ∈ F ↔ _
  simp only [Sym2.map_mk, flipLevel, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [Sym2.eq_swap (a := (x, (1 : Fin 2))) (b := (x, (0 : Fin 2)))]

end BunkbedSymmetry

open BunkbedSymmetry

theorem OMA.solution : OMA.R_arxiv_2509_18788_R1.H2 := by
  classical
  intro V _ _ G lam _ T u v
  unfold forestWeight
  refine Finset.sum_equiv flipEdge.finsetCongr ?_ ?_
  · intro F
    simp only [Finset.mem_powerset, Equiv.finsetCongr_apply]
    change (∀ e ∈ F, e ∈ _) ↔ (∀ e ∈ F.map flipEdge.toEmbedding, e ∈ _)
    simp only [Finset.forall_mem_map, Equiv.coe_toEmbedding, SimpleGraph.mem_edgeFinset,
      flipEdge_mem]
  · intro F _
    have hConn := SimpleGraph.Iso.reachable_iff (φ := forestIso F) (u := (u, 1)) (v := (v, 1))
    change Conn (F.map flipEdge.toEmbedding) (flipLevel (u, 1)) (flipLevel (v, 1)) ↔
      Conn F (u, 1) (v, 1) at hConn
    simp only [flipLevel, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      Equiv.swap_apply_right] at hConn
    simp only [Equiv.finsetCongr_apply, Finset.card_map, ← (forestIso F).isAcyclic_iff,
      post_mem, hConn]
    split_ifs <;> rfl
