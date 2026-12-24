import OMAReductions.R_arxiv_2110_10294_R1_H3_R1
import Mathlib

open Filter Finset
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2110_10294_R1_H3_R1.H2 := by
  intro u s v h
  obtain ⟨U,S,hU,hS,he⟩ := h
  apply le_of_tendsto (hU.add hS)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨F,f,m,b,hp,hF,hm,hf,hb,hl⟩ := he n
  apply le_sub_iff_add_le.mp
  refine hl.trans ?_
  have hsum : Tendsto (fun J : Finset ℕ => ∑ j ∈ J, f j) atTop (𝓝 b) := hb
  apply le_of_tendsto hsum
  refine Eventually.of_forall fun J => ?_
  have hJ : Tendsto (fun i => ∑ j ∈ J, F i j) atTop (𝓝 (∑ j ∈ J, f j)) :=
    tendsto_finsetSum J fun j _ => hf j
  exact le_of_tendsto_of_tendsto hJ hm
    (Eventually.of_forall fun i => sum_le_hasSum J (fun j _ => hp i j) (hF i))
