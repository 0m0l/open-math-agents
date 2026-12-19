import OMAStatements.S_mo_506274
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_506274.main := by
  intro k _ P₁ P₂ n h1 h2 hn ⟨e⟩
  have hle : Ideal.span {P₂ ^ n} ≤ Ideal.span {P₂} := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_pow_self _ (by omega)
  have hprime : (Ideal.span {P₂} : Ideal k[X]).IsPrime :=
    (Ideal.span_singleton_prime h2.ne_zero).2 h2.prime
  let ψ : k[X] →+* (k[X] ⧸ Ideal.span {P₂}) :=
    ((Ideal.Quotient.factor hle).comp (e : (k[X] ⧸ Ideal.span {P₁ ^ n}) →+*
      (k[X] ⧸ Ideal.span {P₂ ^ n}))).comp (Ideal.Quotient.mk (Ideal.span {P₁ ^ n}))
  have hsurj : Function.Surjective ψ := by
    refine ((Ideal.Quotient.factor_surjective hle).comp e.surjective).comp ?_
    exact Ideal.Quotient.mk_surjective
  have hP : ψ P₁ = 0 := by
    have : ψ P₁ ^ n = 0 := by
      rw [← map_pow]
      show (Ideal.Quotient.factor hle) (e (Ideal.Quotient.mk (Ideal.span {P₁ ^ n}) (P₁ ^ n))) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      simp
    exact pow_eq_zero_iff (by omega) |>.1 this
  have hmax : (Ideal.span {P₁} : Ideal k[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible h1
  have hker : RingHom.ker ψ = Ideal.span {P₁} := by
    have hle' : Ideal.span {P₁} ≤ RingHom.ker ψ := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact hP
    have hne : RingHom.ker ψ ≠ ⊤ := RingHom.ker_ne_top ψ
    exact ((hmax.eq_of_le hne hle').symm)
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩
