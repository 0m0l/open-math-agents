import Mathlib

/-!
# Exotic smooth structures on Calabi-Yau manifolds

Source: https://mathoverflow.net/questions/373281
Credit: @para1lel

The source specifies simply connected compact Kähler manifolds with holomorphically trivial
canonical bundle and vanishing `h^(2, 0)`. Diffeomorphisms are taken over the real numbers.
-/

namespace OMA.S_mo_373281

open scoped ContDiff Manifold

universe u v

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
instance {n : ℕ} (M : ClosedComplexManifold n) : ChartedSpace (ComplexCoordinates n) M.carrier :=
  M.charted
instance {n : ℕ} (M : ClosedComplexManifold n) : IsManifold 𝓘(ℂ, ComplexCoordinates n) ω M.carrier :=
  M.analytic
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

/-- A global holomorphic form of degree `p` given by its compatible chart representatives. -/
structure HolomorphicForm {n : ℕ} (M : ClosedComplexManifold n) (p : ℕ) where
  form : ComplexChart M → ComplexCoordinates n → ComplexCoordinates n [⋀^Fin p]→L[ℂ] ℂ
  holomorphic : ∀ e, AnalyticOnNhd ℂ (form e) e.val.target
  zero_outside_target : ∀ e z, z ∉ e.val.target → form e z = 0
  compatible : ∀ (e e' : ComplexChart M) (z : ComplexCoordinates n),
    z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
    let transition := fun w : ComplexCoordinates n => e'.val (e.val.symm w)
    (form e' (transition z)).compContinuousLinearMap (fderiv ℂ transition z) = form e z

/-- A simply connected Kähler manifold with trivial canonical bundle and vanishing `h^{2,0}`. -/
def IsCalabiYau {n : ℕ} (M : ClosedComplexManifold n) : Prop :=
  SimplyConnectedSpace M.carrier ∧ Nonempty (KahlerForm M) ∧
    (∃ vol : HolomorphicForm M n, ∀ e z, z ∈ e.val.target → vol.form e z ≠ 0) ∧
    ∀ η : HolomorphicForm M 2, ∀ e z, z ∈ e.val.target → η.form e z = 0

theorem main : ∀ {n m : ℕ} (X : ClosedComplexManifold.{u} n) (Y : ClosedComplexManifold.{v} m),
    IsCalabiYau X → IsCalabiYau Y → Nonempty (X.carrier ≃ₜ Y.carrier) →
      Nonempty (X.carrier ≃ₘ⟮𝓘(ℝ, ComplexCoordinates n), 𝓘(ℝ, ComplexCoordinates m)⟯ Y.carrier) := by
  sorry

end OMA.S_mo_373281

