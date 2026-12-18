import Mathlib

/-!
# Spectrum of a linear elliptic operator

Source: https://mathoverflow.net/questions/332716 (asv, 28 May 2019)
Credit: @sobrien032

Question: “As far as I understand, Gribov claims that $L$ has no negative discrete spectrum
provided $A_\mu$ are very small (in some sense). Why??”

`main` states the affirmative answer for the closed L² realization and smallness in L⁴.

Conventions:
* `G` is a compact smooth real Lie group with a finite-dimensional model space `V`.
  At the identity Mathlib's `GroupLieAlgebra` has underlying type `V`. The bracket is
  the bracket of that Lie algebra. The inner product is chosen invariant under the adjoint
  action at the Lie algebra level. Compactness permits this choice by averaging over the group.
* `Space` is Euclidean ℝ⁴ with Lebesgue measure. The indices in `Fin 4` correspond in order
  to μ = 1, 2, 3, 4. `partialDeriv` is the coordinate derivative in the standard orthonormal
  basis. Each coefficient is C∞ and compactly supported. Its summed divergence vanishes
  pointwise. `differential` uses the componentwise Laplacian with the minus sign and the
  summed Lie bracket term as in the question.
* Smallness means that the sum of the four L⁴ norms is less than a positive threshold
  depending on the Lie algebra and its inner product. This is equivalent to taking all
  four L⁴ norms sufficiently small, as in Willie Wong's comments. Smooth compact support
  makes these norms finite, with no common support or bound on its size imposed.
* `operatorGraph` is the closure in L² × L² of the graph on smooth compactly supported
  functions. This is the standard realization on ℝ⁴, with domain H². The graph on test
  functions is read using almost-everywhere equivalence classes. The test function and
  its image under the differential expression lie in L² by continuity and compact support.
* The spectrum is read at real parameters, as for the self-adjoint realization. The real
  resolvent is given by a bounded inverse defined on all of L². A discrete spectral point
  is an isolated eigenvalue of finite multiplicity. Containment of its eigenspace in the span
  of a finite set expresses finite multiplicity.
* The request for an explanation and the historical attribution provide context for the
  assertion. They are left to the documentation and proof.
-/

open MeasureTheory Laplacian
open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace

namespace OMA.S_mo_332716

abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Field (V : Type*) := Fin 4 → Space → V

noncomputable def partialDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin 4) (u : Space → V) (x : Space) : V :=
  fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i)

noncomputable def differential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Bracket V V] (A : Field V) (u : Space → V) (x : Space) : V :=
  -(Δ u) x + ∑ i, ⁅A i x, partialDeriv i u x⁆

noncomputable def coefficientSize {V : Type*} [NormedAddCommGroup V] (A : Field V) : ℝ :=
  ∑ i, lpNorm (A i) 4 volume

noncomputable abbrev Hilbert (V : Type*) [NormedAddCommGroup V] := Lp V 2 (volume : Measure Space)

/-- The graph on smooth compactly supported test functions in the two L² factors. -/
def coreGraph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Bracket V V]
    (A : Field V) : Set (Hilbert V × Hilbert V) :=
  {p | ∃ (u : Space → V) (_ : ContDiff ℝ ∞ u) (_ : HasCompactSupport u)
      (hu : MemLp u 2 volume) (hLu : MemLp (differential A u) 2 volume),
    p = (hu.toLp u, hLu.toLp (differential A u))}

/-- The graph of the closed L² realization. -/
def operatorGraph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Bracket V V]
    (A : Field V) : Set (Hilbert V × Hilbert V) :=
  closure (coreGraph A)

/-- The real parameters at which the shifted operator has no bounded inverse on L². -/
def realSpectrum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (graph : Set (Hilbert V × Hilbert V)) : Set ℝ :=
  {lam | ¬ ∃ R : Hilbert V →L[ℝ] Hilbert V, ∀ u v,
    (u, v + lam • u) ∈ graph ↔ u = R v}

/-- The isolated real spectral points with a nonzero finite-dimensional eigenspace. -/
def discreteSpectrum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (graph : Set (Hilbert V × Hilbert V)) : Set ℝ :=
  {lam | (∃ u : Hilbert V, u ≠ 0 ∧ (u, lam • u) ∈ graph) ∧
    (∃ r : ℝ, 0 < r ∧ ∀ μ ∈ realSpectrum graph, |μ - lam| < r → μ = lam) ∧
    (∃ s : Finset (Hilbert V), {u | (u, lam • u) ∈ graph} ⊆ Submodule.span ℝ (s : Set (Hilbert V)))}

/-- Sufficiently small coefficients exclude negative discrete spectrum. -/
theorem main : ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace V G]
    [LieGroup (modelWithCornersSelf ℝ V) ∞ G],
    letI : LieGroup (modelWithCornersSelf ℝ V) (minSmoothness ℝ 3) G :=
      LieGroup.of_le (show minSmoothness ℝ 3 ≤ (∞ : WithTop ℕ∞) by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr le_top)
    letI : Bracket V V :=
      (inferInstance : Bracket (GroupLieAlgebra (modelWithCornersSelf ℝ V) G)
        (GroupLieAlgebra (modelWithCornersSelf ℝ V) G))
    (∀ a b c : V, ⟪⁅a, b⁆, c⟫_ℝ + ⟪b, ⁅a, c⁆⟫_ℝ = 0) →
    ∃ ε : ℝ, 0 < ε ∧
      ∀ A : Field V, (∀ i, ContDiff ℝ ∞ (A i)) → (∀ i, HasCompactSupport (A i)) →
        (∀ x, ∑ i, partialDeriv i (A i) x = 0) → coefficientSize A < ε →
        ∀ lam : ℝ, lam < 0 → lam ∉ discreteSpectrum (operatorGraph A) := by
  sorry

end OMA.S_mo_332716
