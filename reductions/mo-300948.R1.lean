import OMAStatements.S_mo_300948
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Complex.Basic

open OMA.S_mo_300948

namespace OMA.R_mo_300948_R1

/-- Realize the corner using the five-vertex hybrid algebra: the two distinguished
triangles meet at vertex zero. Its simple has period four; the other four simples
are at hybrid vertices. The strict selection by periodic socles is part of W. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : Module.Finite ℂ A) (e : Fin 5 → A),
    symmetric ℂ A ∧ representatives e ∧
    Nonempty (Module.End Aᵐᵒᵖ (W e) ≃ₐ[ℂ] DualNumber (DualNumber ℂ))

/-- Tensoring the two dual-number resolutions gives a minimal resolution of
the residue field with ranks n+1. Periodicity of the diagonal would instead
supply a bounded-rank projective resolution after tensoring with the simple. -/
def H2 : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B], Nonempty (B ≃ₐ[ℂ] DualNumber (DualNumber ℂ)) →
    ¬periodicAlgebra ℂ B

theorem main : H1 → H2 → type_of% @OMA.S_mo_300948.main := by
  intro hA hB
  obtain ⟨A, _, _, _, e, hs, hr, he⟩ := hA
  exact ⟨ℂ, A, inferInstance, inferInstance, inferInstance, inferInstance, 5, e, hs, hr, hB _ he⟩

end OMA.R_mo_300948_R1
