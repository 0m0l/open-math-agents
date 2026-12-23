import Mathlib

/-!
# Geometric interpretation of trace of a linear operator

Source: https://mathoverflow.net/questions/473747
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

Q. Does anyone have a derivation for a matrix trace (or any other linear operator formalism)
that goes from Doran's definition (in the Clifford algebra) to the other formalism?

Doran's definition (thesis p. 135, Eq. (5.13); in the asker's words it is 'in terms of a
directional derivative') is the geometric calculus trace of a linear function `f`,

  `Tr(f) = ∂_a · f(a)`,

where `∂_a = ∑ᵢ eⁱ (eᵢ · ∂_a)` is the vector derivative: `eᵢ · ∂_a` is the directional derivative
along the frame vector `eᵢ`, `{eⁱ}` is the reciprocal frame (`eⁱ · eⱼ = δⁱⱼ`), and `u · v = (u v + v u)/2`
is the inner product of two vectors in the geometric (Clifford) algebra. Thus
`∂_a · f(a) = ∑ᵢ eⁱ · ((eᵢ · ∂_a) f(a))`, a scalar of the Clifford algebra.

## Formalisation

* `V` is any finite-dimensional real vector space (a norm is only used to differentiate; in finite
  dimension the derivative does not depend on it), `Q` a quadratic form on `V` of any signature whose
  associated bilinear form (the inner product `u · v` of vectors, since `u v + v u = 2 (u · v)` in
  `CliffordAlgebra Q`) is nondegenerate, so that reciprocal frames exist (Euclidean space, spacetime, …).
* the geometric algebra is Mathlib's `CliffordAlgebra Q`, with vectors embedded by `CliffordAlgebra.ι Q`.
* the directional derivative of the vector-valued function `F` at `a` along `v` is Mathlib's
  `lineDeriv ℝ F a v`, i.e. `d/dt F (a + t v)` at `t = 0`; it is a vector, embedded by `ι` (as `ι` is
  linear, this is the directional derivative of the multivector-valued function `a ↦ ι (F a)`).
* the frame `e` is an arbitrary basis of `V` (indexed by an arbitrary finite type), not necessarily
  orthonormal; the claim holds for every frame and every point `a`, which also shows that Doran's
  trace does not depend on the frame used to write `∂_a`.

`main` says that Doran's trace equals the trace of `f` as a linear operator (`LinearMap.trace`) and
the trace of the matrix of `f` in the frame `e`, both viewed as scalars in the Clifford algebra.
-/

namespace OMA.S_mo_473747

section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : QuadraticForm ℝ V)

/-- The inner product `u · v = (u v + v u) / 2` of two vectors of the geometric algebra
(used here only for vectors, i.e. elements `ι Q x`). -/
noncomputable def dot (u v : CliffordAlgebra Q) : CliffordAlgebra Q :=
  (2⁻¹ : ℝ) • (u * v + v * u)

/-- The reciprocal frame `eⁱ` of a frame `eᵢ`: `eⁱ · eⱼ = δⁱⱼ` for the inner product
`QuadraticMap.associated Q` (Mathlib's dual basis for this bilinear form). -/
noncomputable def reciprocalFrame [FiniteDimensional ℝ V]
    (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated Q))
    {I : Type} [Fintype I] [DecidableEq I] (e : Module.Basis I ℝ V) : Module.Basis I ℝ V :=
  LinearMap.BilinForm.dualBasis (QuadraticMap.associated Q) hQ e

/-- Doran's divergence `∂_a · F(a) = ∑ᵢ eⁱ · ((eᵢ · ∂_a) F(a))` of a vector-valued function `F`
at the point `a`, computed in the frame `e`, where `(eᵢ · ∂_a) F(a)` is the directional derivative
of `F` at `a` along `eᵢ`. -/
noncomputable def divergence [FiniteDimensional ℝ V]
    (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated Q))
    {I : Type} [Fintype I] [DecidableEq I] (e : Module.Basis I ℝ V)
    (F : V → V) (a : V) : CliffordAlgebra Q :=
  ∑ i, dot Q (CliffordAlgebra.ι Q (reciprocalFrame Q hQ e i))
    (CliffordAlgebra.ι Q (lineDeriv ℝ F a (e i)))

/-- Doran's trace of the linear function `f`: `Tr(f) = ∂_a · f(a)`. -/
noncomputable def doranTrace [FiniteDimensional ℝ V]
    (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated Q))
    {I : Type} [Fintype I] [DecidableEq I] (e : Module.Basis I ℝ V)
    (f : V →ₗ[ℝ] V) (a : V) : CliffordAlgebra Q :=
  divergence Q hQ e (⇑f) a

end

/-- Doran's Clifford-algebra trace `∂_a · f(a)` equals the operator trace of `f` and the trace of
the matrix of `f` in the frame, for every metric signature, every frame and every point `a`. -/
theorem main : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (hQ : LinearMap.BilinForm.Nondegenerate (QuadraticMap.associated Q))
    (I : Type) [Fintype I] [DecidableEq I] (e : Module.Basis I ℝ V)
    (f : V →ₗ[ℝ] V) (a : V),
    doranTrace Q hQ e f a = algebraMap ℝ (CliffordAlgebra Q) (LinearMap.trace ℝ V f) ∧
    doranTrace Q hQ e f a =
      algebraMap ℝ (CliffordAlgebra Q) (Matrix.trace (LinearMap.toMatrix e e f)) := by
  sorry

end OMA.S_mo_473747
