import OMAReductions.R_mo_200605_R1_H1_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_200605_R1_H1_R1_H2_R1.H1 := by
  intro u hu _
  subst hu
  refine ⟨1, 1, 1, 1, by omega, by omega, by omega, by omega,
    Nat.coprime_one_left 1, Nat.coprime_one_left 1, ?_⟩
  intro p _
  simp only [Nat.factorization_one, Finsupp.zero_apply, zero_add]
  exact Nat.ModEq.refl _
