import Mathlib

/-!
# Complex curves covered by smooth plane curves

Source: https://mathoverflow.net/questions/118224 (aglearner, 2013-01-06; CC BY-SA).
Credit: @Toolbloxindex

Is it true that for every smooth compact complex curve $C$ there exists a smooth curve $C'$ in $\mathbb CP^2$ that admits a non-trivial morphism (i.e. holomorphic map) $C'\to C$?

Conventions: A smooth compact complex curve is a connected, compact, Hausdorff, second-countable complex analytic manifold modeled on $\mathbb C$. The projective plane is Mathlib's `Projectivization ℂ (Fin 3 → ℂ)`. A smooth plane curve is presented by an injective holomorphic immersion of a smooth compact complex curve into this plane, so its image is a closed complex submanifold. Holomorphy and immersion into the plane are checked in the three standard affine charts by using local homogeneous representatives with one coordinate equal to one. Mathlib's `ContMDiffAt` and `ContMDiff` at regularity `ω` express complex analyticity. A nonzero `mfderiv` expresses immersion from a one-dimensional source. Non-trivial means nonconstant.

Not stated here: The motivation concerning Polizzi's question, the exercise on birational models of $C\times\mathbb CP^1$, and the comments on hyperelliptic examples and moduli.
-/

namespace OMA.S_mo_118224

open scoped Manifold ContDiff Topology
open Filter

universe u

/-- A compact Riemann surface with its complex analytic atlas. -/
structure CompactComplexCurve where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [connected : ConnectedSpace carrier]
  [compact : CompactSpace carrier]
  [charts : ChartedSpace ℂ carrier]
  [analytic : IsManifold (𝓘(ℂ, ℂ)) ω carrier]

/-- An injective parametrization of a smooth plane curve, locally an analytic immersion
in a standard affine chart of the complex projective plane. -/
def IsSmoothPlaneEmbedding (C : CompactComplexCurve)
    (e : C.carrier → Projectivization ℂ (Fin 3 → ℂ)) : Prop :=
  letI := C.topology
  letI := C.charts
  Function.Injective e ∧
    ∀ x : C.carrier, ∃ (i : Fin 3) (g : C.carrier → Fin 3 → ℂ),
      ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin 3 → ℂ)) ω g x ∧
      mfderiv (𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin 3 → ℂ)) g x ≠ 0 ∧
      (∀ᶠ y in 𝓝 x, g y i = 1 ∧
        ∃ hy : g y ≠ 0, e y = Projectivization.mk ℂ (g y) hy)

theorem main : ∀ C : CompactComplexCurve.{u},
    ∃ (C' : CompactComplexCurve.{u}) (e : C'.carrier → Projectivization ℂ (Fin 3 → ℂ)),
      IsSmoothPlaneEmbedding C' e ∧
      ∃ f : C'.carrier → C.carrier,
        letI := C.topology
        letI := C.charts
        letI := C'.topology
        letI := C'.charts
        ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) ω f ∧
        ∃ x y : C'.carrier, f x ≠ f y := by
  sorry

end OMA.S_mo_118224
