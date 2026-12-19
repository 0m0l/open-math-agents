import Mathlib

/-!
# Minimal sum of Betti numbers of Kähler manifold with trivial canonical bundle

Source: https://mathoverflow.net/questions/373540
Credit: @para1lel

For a closed connected Kähler manifold of complex dimension `n` with holomorphically
trivial canonical bundle, the question asks whether the sum of the Betti numbers in
degrees `0` through `2n` can equal `n + 3` only when `n = 1`. Canonical triviality is
expressed by a nowhere-vanishing holomorphic `n`-form, and Betti numbers are computed
using rational singular homology.
-/

namespace OMA.S_mo_373540

open AlgebraicTopology
open scoped BigOperators ContDiff Manifold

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
instance {n : ℕ} (M : ClosedComplexManifold n) :
    ChartedSpace (ComplexCoordinates n) M.carrier := M.charted
instance {n : ℕ} (M : ClosedComplexManifold n) :
    IsManifold 𝓘(ℂ, ComplexCoordinates n) ω M.carrier := M.analytic
instance {n : ℕ} (M : ClosedComplexManifold n) : CompactSpace M.carrier := M.compact
instance {n : ℕ} (M : ClosedComplexManifold n) : T2Space M.carrier := M.hausdorff
instance {n : ℕ} (M : ClosedComplexManifold n) :
    SecondCountableTopology M.carrier := M.secondCountable

abbrev ComplexChart {n : ℕ} (M : ClosedComplexManifold n) :=
  {e // e ∈ atlas (ComplexCoordinates n) M.carrier}

/-- A smooth, closed, positive real `(1, 1)`-form, represented in charts. -/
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

/-- A nowhere-vanishing holomorphic section of the canonical bundle, represented in charts. -/
structure HolomorphicVolumeForm {n : ℕ} (M : ClosedComplexManifold n) where
  form : ComplexChart M → ComplexCoordinates n → ComplexCoordinates n [⋀^Fin n]→L[ℂ] ℂ
  holomorphic : ∀ e, AnalyticOnNhd ℂ (form e) e.val.target
  compatible : ∀ (e e' : ComplexChart M) (z : ComplexCoordinates n),
    z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
    let transition := fun w : ComplexCoordinates n => e'.val (e.val.symm w)
    (form e' (transition z)).compContinuousLinearMap (fderiv ℂ transition z) = form e z
  nowhere_zero : ∀ e z, z ∈ e.val.target → form e z ≠ 0

/-- The dimension of rational singular homology in degree `i`. -/
noncomputable def bettiNumber {n : ℕ} (M : ClosedComplexManifold.{u} n) (i : ℕ) : ℕ :=
  let H := ((singularHomologyFunctor (ModuleCat.{u} ℚ) i).obj
    (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of M.carrier)
  Module.finrank ℚ H

theorem main : ∀ (n : ℕ) (M : ClosedComplexManifold.{u} n) [ConnectedSpace M.carrier],
    Nonempty (KahlerForm M) → Nonempty (HolomorphicVolumeForm M) →
      (∑ i ∈ Finset.range (2 * n + 1), bettiNumber M i) = n + 3 → n = 1 := by
  sorry

end OMA.S_mo_373540

