import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3_H2_R1

-- Step opg-do-any-three-longest-paths-in-a-connected-graph-have-a-vertex-in-common.R3.H2.R1.H2:
-- hypothesis H2 of the reduction R3.H2.R1.
-- Credit: @nunukim
-- The reduction file already proves this statement as `finite_exchange_bridge`
-- (from `all_exchanges_stable`); this file only cites it.

theorem OMA.solution :
    OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3_H2_R1.H2 :=
  OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3_H2_R1.finite_exchange_bridge
