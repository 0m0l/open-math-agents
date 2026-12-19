import Mathlib

/-!
# All Kähler threefolds embed into a common complex manifold

Source: https://mathoverflow.net/questions/372851
Credit: @para1lel

The question asks whether one closed complex manifold admits holomorphic embeddings
of every closed complex threefold carrying a Kähler structure. We use compact,
Hausdorff, second-countable complex manifolds without boundary and allow disconnected
manifolds. A Kähler structure is witnessed by a smooth closed positive real 2-form
of type `(1, 1)` on the given complex manifold. A holomorphic embedding is a complex
analytic immersion that is also a topological embedding.
-/

namespace OMA.S_mo_372851

open scoped ContDiff Manifold

universe u

abbrev ComplexCoordinates (n : ℕ) := Fin n → ℂ

/-- A compact complex manifold modeled on `ℂⁿ`. -/
structure ClosedComplexManifold (n : ℕ) where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace (ComplexCoordinates n) carrier]
  [analytic : IsManifold 𝓘(ℂ, ComplexCoordinates n) ω carrier]
  [compact : CompactSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]

instance {n : ℕ} (M : ClosedComplexManifold n) : TopologicalSpace M.carrier := M.topology
instance {n : ℕ} (M : ClosedComplexManifold n) : ChartedSpace (ComplexCoordinates n) M.carrier := M.charted
instance {n : ℕ} (M : ClosedComplexManifold n) : IsManifold 𝓘(ℂ, ComplexCoordinates n) ω M.carrier := M.analytic
instance {n : ℕ} (M : ClosedComplexManifold n) : CompactSpace M.carrier := M.compact
instance {n : ℕ} (M : ClosedComplexManifold n) : T2Space M.carrier := M.hausdorff
instance {n : ℕ} (M : ClosedComplexManifold n) : SecondCountableTopology M.carrier := M.secondCountable

abbrev ComplexChart {n : ℕ} (M : ClosedComplexManifold n) :=
  {e // e ∈ atlas (ComplexCoordinates n) M.carrier}

/-- The chart representations of a Kähler form, identified on overlaps by pullback. -/
structure KahlerForm {n : ℕ} (M : ClosedComplexManifold n) where
  form : ComplexChart M → ComplexCoordinates n → ComplexCoordinates n [⋀^Fin 2]→L[ℝ] ℝ
  smooth : ∀ e, ContDiffOn ℝ ∞ (form e) e.val.target
  compatible : ∀ (e e' : ComplexChart M) (z : ComplexCoordinates n),
    z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
    let transition := fun w : ComplexCoordinates n => e'.val (e.val.symm w)
    (form e' (transition z)).compContinuousLinearMap (fderiv ℝ transition z) = form e z
  closed : ∀ e z, z ∈ e.val.target → extDerivWithin (form e) e.val.target z = 0
  type_one_one : ∀ e z, z ∈ e.val.target → ∀ v w : ComplexCoordinates n,
    form e z ![Complex.I • v, Complex.I • w] = form e z ![v, w]
  positive : ∀ e z, z ∈ e.val.target → ∀ v : ComplexCoordinates n, v ≠ 0 →
    0 < form e z ![v, Complex.I • v]

theorem main : ∃ (n : ℕ) (Y : ClosedComplexManifold.{u} n),
    ∀ (X : ClosedComplexManifold.{u} 3), Nonempty (KahlerForm X) →
      ∃ f : X.carrier → Y.carrier,
        Manifold.IsSmoothEmbedding 𝓘(ℂ, ComplexCoordinates 3) 𝓘(ℂ, ComplexCoordinates n) ω f := by
  sorry

end OMA.S_mo_372851

