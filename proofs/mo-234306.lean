import OMAStatements.S_mo_234306
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234306.main) := by
  intro h
  have hdeg : ∀ (R : Type) [CommRing R] (c : R),
      (((1 : R[X]) - C c * X) ^ 2).natDegree ≤ 2 := by
    intro R _ c
    compute_degree
  apply h (-1) 0 (by norm_num)
  convert Set.finite_empty
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp, hd⟩
  have := hdeg (ZMod p)
    (@OMA.S_mo_234306.trace (-1) 0 p ⟨hp.1.ne_zero⟩ : ZMod p)
  omega
