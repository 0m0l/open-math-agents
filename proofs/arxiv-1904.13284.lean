import OMAStatements.S_arxiv_1904_13284
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_13284.main := by
  intro A _
  let I : Ideal A[X] := Ideal.span {(X : A[X]) ^ 2}
  let Q := A[X] ⧸ I
  have hker : ∀ p ∈ I, (aeval (DualNumber.eps : DualNumber A)) p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    simp
  let g : Q →ₐ[A] DualNumber A :=
    Ideal.Quotient.liftₐ I (aeval (DualNumber.eps : DualNumber A)) hker
  let f : DualNumber A →ₐ[A] Q :=
    DualNumber.lift ⟨(Algebra.ofId A Q, Ideal.Quotient.mk I X), by
      have : (X : A[X]) ^ 2 ∈ I := Ideal.subset_span (by simp)
      refine ⟨?_, fun a => (Algebra.commutes a _).symm⟩
      rw [← map_mul, ← pow_two]
      exact Ideal.Quotient.eq_zero_iff_mem.2 this⟩
  have hg : g (Ideal.Quotient.mk I X) = DualNumber.eps := by
    show aeval (DualNumber.eps : DualNumber A) X = _
    simp
  have hf : f DualNumber.eps = Ideal.Quotient.mk I X := DualNumber.lift_apply_eps _
  have h1 : f.comp g = AlgHom.id A Q := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp [hf, hg]
    rfl
  have h2 : g.comp f = AlgHom.id A (DualNumber A) := by
    apply DualNumber.algHom_ext
    simp [hf, hg]
  exact ⟨(AlgEquiv.ofAlgHom f g h1 h2).toRingEquiv⟩
