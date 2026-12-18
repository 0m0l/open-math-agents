import OMAStatements.S_mo_426113
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_426113.main := by
  intro M P _ _ _ _ E _ X hX good
  have hg : good = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p u hu
    obtain ⟨x, -, s, hs, hlim⟩ := (isCompact_univ (X := M)).tendsto_subseq (x := u) (fun n => Set.mem_univ _)
    refine ⟨x, ?_, s, hs, hlim⟩
    have h1 : Tendsto (fun n => ‖X p (u (s n))‖) atTop (𝓝 ‖X p x‖) :=
      ((hX p).tendsto x).comp hlim
    have h2 : Tendsto (fun n => ‖X p (u (s n))‖) atTop (𝓝 0) := hu.comp hs.tendsto_atTop
    have := tendsto_nhds_unique h1 h2
    exact norm_eq_zero.mp this
  refine ⟨hg, ?_⟩
  rw [hg]
  exact Filter.univ_mem
