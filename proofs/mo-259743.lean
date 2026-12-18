import OMAStatements.S_mo_259743
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259743.main) := by
  rintro ⟨I, hI, hf⟩
  have hinj : Function.Injective (Ideal.Quotient.mkₐ ℝ I) := by
    apply (injective_iff_map_eq_zero _).2
    intro p hp
    have hm : p ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hp
    ext n
    simpa using (mul_eq_zero.mp ((hI p).1 hm n)).resolve_left (by positivity)
  letI := hf
  have li := (Polynomial.basisMonomials ℝ).linearIndependent.map' (Ideal.Quotient.mkₐ ℝ I).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  haveI : Finite ℕ := li.finite
  exact _root_.not_finite ℕ
