import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro S _ c A R step path a ha
  have preserve {x y : S} (reach : Relation.ReflTransGen R x y) (opposite : c xᶜ) : c yᶜ := by
    induction reach with
    | refl => exact opposite
    | tail _ edge ih => exact step _ _ edge ih
  obtain ⟨b, hb, reach, color⟩ := path a ha
  exact ⟨b, hb, color, preserve reach⟩
