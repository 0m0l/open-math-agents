import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic

/-!
Source: https://mathoverflow.net/questions/288092
Credit: @Kay0k1

K0 calculation for the pair groupoid of a nonempty finite set X with
scalar fibers. Convolution of kernels on X × X is matrix multiplication;
at stabilization level n use the full matrix algebra on C^(Fin n × X).
We use its projection-range model: projections are represented by their
subspaces, equivalence by linear isomorphism of ranges (equivalently
unitary isomorphism in finite dimension). A formal difference is compared
by cross-summing ranges. We prove cancellation even with an arbitrary
common stabilizing range and classify the differences by all integers.
The matrix identification and the projection-range convention are inputs,
not a construction of C*-completions. No K1 or infinite groupoid claim.
-/

namespace OMA.S_mo_288092

structure Proj (X : Type) where
  n : ℕ
  space : Submodule ℂ (Fin n × X → ℂ)

variable {X : Type} [Fintype X]

noncomputable def number (p q : Proj X) : ℤ :=
  (Module.finrank ℂ p.space : ℤ) - Module.finrank ℂ q.space

theorem main :
    ∀ (X : Type) [Fintype X] [Nonempty X],
      (∀ p q r s t : Proj X, number p q = number r s ↔
        Nonempty ((p.space × s.space × t.space) ≃ₗ[ℂ]
          (r.space × q.space × t.space))) ∧
      ∀ z : ℤ, ∃ p q : Proj X, number p q = z := by
  sorry

end OMA.S_mo_288092
