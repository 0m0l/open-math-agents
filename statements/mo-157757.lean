import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Ideal.Basic

/-!
Source: https://mathoverflow.net/questions/157757
Credit: @Kay0k1

Local embedding dimension of an analytic chart of the Stein target.
R models ambient function germs at a point, e evaluation, I the ideal
of the subspace, and d the first derivative in ambient coordinates E.
We assume the ambient cotangent presentation explicitly: d is onto,
satisfies Leibniz, and germs killed by d differ from constants by sums
of products of two vanishing germs (the second order Taylor remainder).

For the subspace the cotangent space is the quotient of E by derivatives
of the equations. We prove the exact kernel description on vanishing
germs, surjectivity even there, and the finite embedding dimension formula
edim + rank of linear parts = ambient dimension. There is no finiteness
assumption on the list of equations. This is pointwise, not a uniform
bound over the Remmert reduction or a construction of the reduction.
-/
namespace OMA.S_mo_157757

open Submodule Module

theorem main :
    ∀ (K R E : Type) [Field K] [CommRing R] [Algebra K R]
      [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      (e : R →ₐ[K] K) (I : Ideal R) (d : R →ₗ[K] E)
      (Q : Submodule K R),
      (∀ x ∈ I, e x = 0) →
      Q = span K {x | ∃ u v, e u = 0 ∧ e v = 0 ∧ x = u*v} →
      Function.Surjective d →
      (∀ x y, d (x*y) = e x • d y + e y • d x) →
      (∀ x, e x = 0 → d x = 0 → x ∈ Q) →
      let J := (I.restrictScalars K).map d
      (∀ x, e x = 0 → (J.mkQ (d x) = 0 ↔ ∃ y ∈ I, x - y ∈ Q)) ∧
      (∀ z : E ⧸ J, ∃ x, e x = 0 ∧ J.mkQ (d x) = z) ∧
      FiniteDimensional K (E ⧸ J) ∧ finrank K (E ⧸ J) + finrank K J = finrank K E := by
  sorry

end OMA.S_mo_157757
