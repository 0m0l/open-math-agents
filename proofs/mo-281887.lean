import OMAStatements.S_mo_281887
import Mathlib
open OMA.S_mo_281887
theorem OMA.solution : type_of% @OMA.S_mo_281887.main := by
  intro R _ _ _ _ f hf u
  have hir : IsUnit f ∨ Irreducible f := by
    refine or_iff_not_imp_left.2 fun h => ⟨h, fun a b hab => by_contra fun hn => hf.resolve_left h ?_⟩
    push Not at hn
    rw [hab, pow_two]
    exact Ideal.mul_mem_mul hn.1 hn.2
  have hr : Ideal.span {f} = red f := by
    rcases hir with h | h
    · simp [red, Ideal.span_singleton_eq_top.mpr h, Ideal.radical_top]
    · exact (Ideal.radical_eq_iff.mpr (Ideal.isPrime_span_singleton_of_prime h.prime).isRadical).symm
  exact ⟨(LinearEquiv.smulOfUnit u).trans ((LinearEquiv.toSpanNonzeroSingleton R R f (hir.elim IsUnit.ne_zero Irreducible.ne_zero)).trans (LinearEquiv.ofEq _ _ hr)), fun b => by simp [LinearEquiv.smulOfUnit, Units.smul_def, mul_comm]⟩
