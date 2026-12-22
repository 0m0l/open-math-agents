import Mathlib

/-!
# Complex but not Symplectic

Source: https://mathoverflow.net/questions/196195 (user66943, 10 February 2015)
Credit: @sobrien032

Question (MathOverflow 196195, user66943, 10 February 2015):
"For every even integer $n>2$, does there exist a smooth $n$ dimensional manifold $M$ that admits
a complex structure but not a symplectic one?"

`main` states the affirmative answer.

Conventions and definitions:
* An even integer `n > 2` is a natural number `n : ℕ` with `Even n` and `2 < n`.
* A smooth `n`-dimensional manifold `M` is a Hausdorff (`T2Space`), second-countable
  (`SecondCountableTopology`) topological space modeled on `EuclideanSpace ℝ (Fin n)` with
  boundaryless model `𝓡 n` and `C^∞` atlas (`IsManifold (𝓡 n) ∞ M`).
* `ComplexStructure n M` represents a complex structure compatible with the given smooth structure
  on `M`: a holomorphic (`C^∞` over `ℂ`) atlas modeled on `EuclideanSpace ℂ (Fin m)` with
  `2 * m = n` on the same topological space `M`, such that `id : M → M` is a `C^∞` real
  diffeomorphism between the underlying smooth real manifold of the complex atlas and the given
  smooth manifold structure on `M`.
* `pullbackTwoForm f form` pulls back a differential 2-form `form` on `M` (a section
  `∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ`) along `f : EuclideanSpace ℝ (Fin n) → M` via
  `mfderiv (𝓡 n) (𝓡 n) f`.
* `SymplecticForm n M` represents a symplectic structure on `M`: a differential 2-form on `M`
  whose local pullback `(chartAt _ x).symm^* form` is `C^∞` (`smooth`) and has vanishing exterior
  derivative `extDeriv` (`closed`) on every chart target, and which is pointwise nondegenerate on
  every tangent space `T_x M` (`nondegenerate`).
* Nothing from the question was dropped.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_196195

/-- The pullback of a differential 2-form `form` on a smooth `n`-manifold `M` along a map
`f : EuclideanSpace ℝ (Fin n) → M`. -/
noncomputable def pullbackTwoForm {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (f : EuclideanSpace ℝ (Fin n) → M)
    (form : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
  fun y ↦ (form (f y)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) f y)

/-- A symplectic form on a smooth `n`-manifold `M`: a smooth, closed, pointwise nondegenerate
differential 2-form on `M`. -/
structure SymplecticForm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  /-- The alternating bilinear form on each tangent space `T_x M`. -/
  toFun : ∀ x : M, TangentSpace (𝓡 n) x [⋀^Fin 2]→L[ℝ] ℝ
  /-- In every chart, the pulled-back 2-form is `C^∞`. -/
  smooth : ∀ x : M,
    ContDiffOn ℝ ∞ (pullbackTwoForm (chartAt (EuclideanSpace ℝ (Fin n)) x).symm toFun)
      (chartAt (EuclideanSpace ℝ (Fin n)) x).target
  /-- In every chart, the exterior derivative of the pulled-back 2-form vanishes. -/
  closed : ∀ x : M, ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).target,
    extDeriv (pullbackTwoForm (chartAt (EuclideanSpace ℝ (Fin n)) x).symm toFun) y = 0
  /-- At every point `x : M`, the 2-form is nondegenerate on `T_x M`. -/
  nondegenerate : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
    (∀ w : TangentSpace (𝓡 n) x, toFun x ![v, w] = 0) → v = 0

/-- A complex structure on a smooth `n`-manifold `M`: a holomorphic atlas modeled on `ℂ^m`
(with `2 * m = n`) on the same topological space `M` whose smooth real structure coincides with
the given smooth structure on `M`. -/
structure ComplexStructure (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  /-- The complex dimension `m`. -/
  complexDim : ℕ
  /-- Twice the complex dimension equals the real dimension `n`. -/
  dim_eq : 2 * complexDim = n
  /-- The complex charted space structure on `M`. -/
  chartedSpace : ChartedSpace (EuclideanSpace ℂ (Fin complexDim)) M
  /-- The complex atlas makes `M` a complex manifold (holomorphic transition maps). -/
  isComplexManifold :
    letI := chartedSpace
    IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin complexDim)) ∞ M
  /-- The identity map from the complex atlas (as a real manifold) to the smooth atlas is `C^∞`. -/
  smooth_to_real :
    letI := chartedSpace
    ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin complexDim)) (𝓡 n) ∞ (id : M → M)
  /-- The identity map from the smooth atlas to the complex atlas (as a real manifold) is `C^∞`. -/
  smooth_from_real :
    letI := chartedSpace
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℂ (Fin complexDim)) ∞ (id : M → M)

/-- For every even integer `n > 2`, there exists a smooth `n`-dimensional manifold `M` that admits
a complex structure but no symplectic structure. -/
theorem main :
    ∀ n : ℕ, Even n → 2 < n →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M),
        Nonempty (ComplexStructure n M) ∧ IsEmpty (SymplecticForm n M) := by
  sorry

end OMA.S_mo_196195
