import Mathlib

/-!
Source: https://mathoverflow.net/questions/16813/obstructions-to-existence-of-finitely-summable-spectral-triples

The source asks whether Connes' tracial-state obstruction to finite summability extends
to nonunital spectral triples with locally compact resolvents. For the direct analogue,
the answer is negative: a nonunital C*-algebra can have a locally finitely summable
spectral triple and have no tracial state. The question also asks more broadly about
other obstructions.

We formalize a counterexample on the complex Hilbert space ℓ²(ℕ). The C*-algebra is
represented by inclusion as a norm-closed star subalgebra of the bounded operators.
The dense star subalgebra acts nondegenerately. The Dirac operator is bounded
and self-adjoint, so its domain is the entire Hilbert space and its commutators
with all bounded operators are bounded. The resolvents at every nonreal scalar,
localized by the C*-algebra, are compact. On the dense star subalgebra they are
even finite rank, which implies local 1-summability. Every continuous complex
linear functional that is tracial on the C*-algebra vanishes, in particular
excluding positive norm-one tracial functionals.
-/

namespace OMA.S_mo_16813

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

noncomputable abbrev Operator := H →L[ℂ] H

/-- Finite linear combinations of rank-one operators. -/
noncomputable def finiteRank : Submodule ℂ Operator :=
  Submodule.span ℂ {T | ∃ x y : H, T = InnerProductSpace.rankOne ℂ x y}

theorem main :
    ∃ (smooth A : NonUnitalStarSubalgebra ℂ Operator) (D : Operator),
      A = smooth.topologicalClosure ∧
      (∀ x : H, ∃ a ∈ smooth, ∃ y : H, a y = x) ∧
      (¬ ∃ e ∈ A, ∀ a ∈ A, e * a = a) ∧
      IsSelfAdjoint D ∧
      (∀ z : ℂ, z.im ≠ 0 → ∃ R : Operator,
        (D - z • 1) * R = 1 ∧ R * (D - z • 1) = 1 ∧
        (∀ a ∈ A, IsCompactOperator (⇑(a * R))) ∧
        (∀ a ∈ smooth, a * R ∈ finiteRank)) ∧
      (∀ τ : A →L[ℂ] ℂ, (∀ a b : A, τ (a * b) = τ (b * a)) → τ = 0) := by
  sorry

end OMA.S_mo_16813
