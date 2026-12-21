-- Uses the complete multipartite coloring theorem in reductions/arxiv-1810.06660.R2.lean
-- from open-math-agents (Apache-2.0).
import OMAReductions.R_arxiv_1810_06660_R2_H1_R1_H2_R2

theorem OMA.solution : OMA.R_arxiv_1810_06660_R2_H1_R1_H2_R2.H1 := by
  intro k hk he G inst hreg
  have hdeg : Gᶜ.IsRegularOfDegree 1 := by
    simpa using hreg.compl
  have hcommon (u v : Fin (k + 2)) (hne : u ≠ v) :
      Fintype.card (Gᶜ.commonNeighbors u v) = 0 := by
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun w ↦ hne ?_⟩
    have hs : Fintype.card (Gᶜ.neighborSet w.val) ≤ 1 := by
      rw [Gᶜ.card_neighborSet_eq_degree, hdeg.degree_eq]
    exact congrArg Subtype.val (Fintype.card_le_one_iff.mp hs
      (⟨u, Gᶜ.adj_symm w.property.1⟩ : Gᶜ.neighborSet w.val) ⟨v, Gᶜ.adj_symm w.property.2⟩)
  have hmatching : Gᶜ.IsSRGWith (k + 2) 1 0 0 :=
    ⟨Fintype.card_fin _, hdeg, fun u v huv ↦ hcommon u v huv.ne,
      fun u v huv _ ↦ hcommon u v huv⟩
  have hsrg : G.IsSRGWith (k + 2) k (k - 2) k := by
    simpa using hmatching.compl
  exact OMA.R_arxiv_1810_06660_R2.srg_multipartite_colorable G hsrg hk (by omega)
    (he.add (by decide : Even 2)) rfl
