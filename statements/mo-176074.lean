import Mathlib

/-!
Statement for MathOverflow 176074 ("Density of rational functions in open Stein").
Source: https://mathoverflow.net/questions/176074

The source asks whether for every open Stein subset `U ⊆ ℂⁿ`, the algebra `R(U)` of
rational functions on `ℂⁿ` whose restriction to `U` is holomorphic is dense in the space
`H(U)` of holomorphic functions on `U` with the topology of uniform convergence on
compact subsets.

By the Cartan-Thullen theorem, an open subset `U ⊆ ℂⁿ` is Stein if and only if it is
holomorphically convex: for every compact `K ⊆ U`, its `O(U)`-convex hull is compact.
The answer is negative for `n ≥ 2` (for instance `U = {(z, w) ∈ ℂ² | w ≠ exp z}`):
we formalize the refutation of the universal claim.
-/

namespace OMA.S_mo_176074

/-- Disproof target for MathOverflow 176074: it is false that for every positive `n` and
every holomorphically convex open set `U ⊆ ℂⁿ`, every holomorphic function on `U` can be
uniformly approximated on compact subsets of `U` by rational functions that extend
holomorphically to `U`. -/
theorem main :
    ¬ (∀ (n : ℕ), 0 < n → ∀ (U : Set (Fin n → ℂ)),
      IsOpen U →
      (∀ (K : Set (Fin n → ℂ)), IsCompact K → K ⊆ U →
        IsCompact {x ∈ U | ∀ (f : (Fin n → ℂ) → ℂ), DifferentiableOn ℂ f U →
          ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M}) →
      ∀ (f : (Fin n → ℂ) → ℂ), DifferentiableOn ℂ f U →
      ∀ (K : Set (Fin n → ℂ)), IsCompact K → K ⊆ U →
      ∀ ε : ℝ, 0 < ε →
        ∃ (P Q : MvPolynomial (Fin n) ℂ) (g : (Fin n → ℂ) → ℂ),
          Q ≠ 0 ∧ DifferentiableOn ℂ g U ∧
          (∀ x ∈ U, MvPolynomial.eval x Q * g x = MvPolynomial.eval x P) ∧
          ∀ x ∈ K, ‖g x - f x‖ < ε) := by
  sorry

end OMA.S_mo_176074
