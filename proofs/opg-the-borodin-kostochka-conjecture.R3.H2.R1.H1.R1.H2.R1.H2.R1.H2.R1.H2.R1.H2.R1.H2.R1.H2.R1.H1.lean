import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro T _ M s hs w
  obtain ⟨u, hu, top⟩ := exists_max_image
    (univ.filter (M s)) w ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  exact ⟨u, (mem_filter.mp hu).2, fun t ht => top t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩
