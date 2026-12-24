import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Averaging: if the mean member size is at least m / 2, some coordinate is abundant.
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

open Finset

lemma prove : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro m F hm hsum
  by_contra! h
  have inc : ∑ A ∈ F, A.card = ∑ i : Fin m, (F.filter (i ∈ ·)).card := by
    calc
      _ = ∑ A ∈ F, ∑ i : Fin m, if i ∈ A then 1 else 0 := by simp
      _ = ∑ i : Fin m, ∑ A ∈ F, if i ∈ A then 1 else 0 := sum_comm
      _ = _ := by simp
  have up : ∑ i : Fin m, (2 * (F.filter (i ∈ ·)).card + 1) ≤ ∑ _i : Fin m, F.card :=
    sum_le_sum fun i _ => h i
  rw [sum_add_distrib, ← mul_sum, ← inc] at up
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at up
  omega

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3.prove
