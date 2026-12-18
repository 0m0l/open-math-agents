import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Complex.Basic

/-!
# Splitting rank-two algebraic vector bundles on complex projective space

Source: https://mathoverflow.net/questions/288955
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The discussion identifies the existence of indecomposable rank-two bundles on projective
space of dimension at least five as an open problem. The statement says that in these
dimensions every rank-two algebraic vector bundle over complex projective space splits
as a sum of two algebraic line bundles. The ranks are checked on a Zariski open cover.
-/

namespace OMA.S_mo_288955

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Complex projective n-space with its Zariski structure sheaf. -/
noncomputable def projectiveSpace (n : ℕ) : Scheme :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

/-- On every member of some open cover, the sheaf has a basis of the specified size. -/
def IsLocallyFreeOfRank {X : Scheme} (M : X.Modules) (r : ℕ) : Prop :=
  let M' : SheafOfModules X.ringCatSheaf := M
  ∃ q : SheafOfModules.LocalGeneratorsData.{0, 0, 0, 0} M',
    q.IsLocallyFreeData ∧ ∀ i : q.I, Nonempty ((q.generators i).I ≃ Fin r)

theorem main :
    ∀ (n : ℕ), 5 ≤ n →
      ∀ M : (projectiveSpace n).Modules, IsLocallyFreeOfRank M 2 →
        ∃ L₁ L₂ : (projectiveSpace n).Modules,
          IsLocallyFreeOfRank L₁ 1 ∧ IsLocallyFreeOfRank L₂ 1 ∧
            Nonempty (M ≅ Limits.prod L₁ L₂) := by
  sorry

end OMA.S_mo_288955
