import OMAStatements.S_mo_275240
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275240.main := by
  intro V G
  refine ⟨fun v p => by simp, fun hc v p => ?_⟩
  obtain ⟨c⟩ := hc
  let c' := G.recolorOfEquiv finTwoEquiv c
  have he : Even p.length := (c'.even_length_iff_congr p).2 Iff.rfl
  simp only [List.map_const', List.prod_replicate, SimpleGraph.Walk.length_edges]
  exact he.neg_one_pow
