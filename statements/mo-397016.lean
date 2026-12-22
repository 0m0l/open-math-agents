import Mathlib

/-!
# The approximation property for C(closure Omega) and L^p(Omega), Omega a bounded open subset of R^d
Source: https://mathoverflow.net/questions/397016

The asker defines the approximation property (AP) of a Banach space X: for every compact K in X
there are finite rank operators U_n : X -> X with sup over f in K of ||f - U_n f|| tending to 0.
They ask how much is known for standard function spaces on a bounded open set Omega in R^d
(Lebesgue spaces L^p, Sobolev spaces, the uniformly continuous functions C^k(closure Omega)),
and what is known for general domains.

Claim formalized: for every d and every bounded open Omega in R^d (no regularity whatsoever of
the boundary), with real scalars,
1. the Banach space of bounded continuous functions on the closure of Omega with the sup norm
   (equivalently the uniformly continuous functions on Omega: the case k = 0 of C^k) has AP;
2. the Lebesgue space L^p(Omega) (Lebesgue measure restricted to Omega) has AP for every
   exponent 1 <= p < infinity.
AP is stated exactly in the asker's sense.
-/

namespace OMA.S_mo_397016

/-- The approximation property of a real Banach space, in the asker's formulation. -/
def HasAP (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ K : Set X, IsCompact K → ∃ U : ℕ → (X →L[ℝ] X),
    (∀ n, Module.Finite ℝ (LinearMap.range (U n : X →ₗ[ℝ] X))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ f ∈ K, ‖f - U n f‖ ≤ ε

theorem main : ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen Ω → Bornology.IsBounded Ω →
    HasAP (BoundedContinuousFunction (closure Ω) ℝ) ∧
    ∀ (p : ENNReal) [Fact (1 ≤ p)], p ≠ ⊤ →
      HasAP (MeasureTheory.Lp ℝ p (MeasureTheory.volume.restrict Ω)) := by
  sorry

end OMA.S_mo_397016
