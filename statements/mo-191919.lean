import Mathlib

/-!
# The approximation property for the operator-norm closure of Schur matrices

Source: https://mathoverflow.net/questions/191919 (CC BY-SA 3.0)
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Question 3 asks about the approximation property of the algebra obtained by
taking the operator-norm closure in B(ℓ²) of matrices with finite support
in each column and uniformly bounded absolute row and column sums. We
state the metric version, with finite-rank contractions approximating the
identity uniformly on each norm-compact set.
-/

namespace OMA.S_mo_191919

noncomputable abbrev HilbertSequence := lp (fun _ : ℕ => ℂ) 2

/-- Entry in row i and column j with respect to the standard basis of ℓ². -/
noncomputable def entry (T : HilbertSequence →L[ℂ] HilbertSequence) (i j : ℕ) : ℂ :=
  T (lp.single 2 j 1) i

/-- B₀₀ consists of finite-support-preserving operators with bounded absolute row and column sums.
Finite partial sums express the bounds without any summability convention. -/
def schurOperators : Set (HilbertSequence →L[ℂ] HilbertSequence) :=
  {T | (∀ j, (Function.support (fun i => entry T i j)).Finite) ∧
    ∃ C : ℝ, ∀ (s : Finset ℕ) (k : ℕ),
      (∑ i ∈ s, ‖entry T i k‖) ≤ C ∧ (∑ j ∈ s, ‖entry T k j‖) ≤ C}

/-- The operator-norm closure B₂, as a complex subspace. The generating
operators already form a linear subspace, so taking their span preserves the closure. -/
noncomputable def schurClosure : Submodule ℂ (HilbertSequence →L[ℂ] HilbertSequence) :=
  (Submodule.span ℂ schurOperators).topologicalClosure

/-- Finite-rank contractions on B₂ approximate its identity uniformly on norm-compact sets. -/
theorem main :
    ∀ K : Set schurClosure, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ F : schurClosure →L[ℂ] schurClosure,
        (∀ T, ‖F T‖ ≤ ‖T‖) ∧ FiniteDimensional ℂ F.toLinearMap.range ∧
        ∀ T ∈ K, ‖F T - T‖ < ε := by
  sorry

end OMA.S_mo_191919
