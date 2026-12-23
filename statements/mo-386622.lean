import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Basic

open Filter
open scoped Topology

namespace OMA.S_mo_386622

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real-linear contraction group with a prescribed infinitesimal generator on an
invariant subspace. Complex Hilbert-space unitary groups can be viewed over the reals. -/
def IsInvariantGenerator (D : Submodule ℝ E) (U : ℝ → E →L[ℝ] E)
    (A : D →ₗ[ℝ] D) : Prop :=
  U 0 = ContinuousLinearMap.id ℝ E ∧
  (∀ s t, U (s + t) = (U s).comp (U t)) ∧
  (∀ t x, ‖U t x‖ ≤ ‖x‖) ∧
  ∀ x : D, HasDerivAt (fun t => U t (x : E)) (A x : E) 0

/-- A converse for the locally observed commutativity question. Each observation
may use its own neighborhood of the origin. The observation spaces are allowed
to vary with the index, and their combined kernels must be trivial. -/
theorem main :
    ∀ {ι : Type} {F : ι → Type}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (D : Submodule ℝ E) (U V : ℝ → E →L[ℝ] E) (A B : D →ₗ[ℝ] D)
    (π : ∀ i, E →L[ℝ] F i)
    (_hU : IsInvariantGenerator D U A) (_hV : IsInvariantGenerator D V B)
    (_hsep : ∀ y, (∀ i, π i y = 0) → y = 0)
    (_hlocal : ∀ i, ∃ ε > (0 : ℝ), ∀ s t, |s| < ε → |t| < ε →
      ∀ y, π i (U s (V t y)) = π i (V t (U s y))),
    A.comp B = B.comp A := by
  sorry

end OMA.S_mo_386622
