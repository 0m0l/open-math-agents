import OMAStatements.S_mo_162919
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162919.main) := by
  intro h
  obtain ⟨a, v, _, hv, _, _, _, hvs, hv0⟩ := h (-1) (Or.inr rfl)
  set q := OMA.S_mo_162919.shift (-1) 0 with hq
  have e : v q = - v 0 := by have := hvs 0; linarith
  have h0 := hv0 0
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hmem : (0:ℝ) ∈ Set.Icc (v 0) (v q) := ⟨hneg.le, by linarith⟩
    obtain ⟨p, _, hp⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ 0) (Set.mem_univ q)
      hv.continuousOn hmem
    exact hv0 p hp
  · have hmem : (0:ℝ) ∈ Set.Icc (v q) (v 0) := ⟨by linarith, hpos.le⟩
    obtain ⟨p, _, hp⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ q) (Set.mem_univ 0)
      hv.continuousOn hmem
    exact hv0 p hp
