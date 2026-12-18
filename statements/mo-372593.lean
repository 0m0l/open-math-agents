import Mathlib

/-!
# A non-Kähler compact complex manifold with negative sectional curvature

Source: https://mathoverflow.net/questions/372593
Credit: @para1lel

The real Riemannian metric has strictly negative sectional curvature on every real
tangent two-plane. The given complex structure admits no Kähler form.
-/

namespace OMA.S_mo_372593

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

/-- Index the real and imaginary coordinate directions in a holomorphic chart. -/
abbrev RealIndex (n : ℕ) := Fin n ⊕ Fin n

def basisVector {n : ℕ} : RealIndex n → ComplexCoordinates n
  | .inl i => Pi.single i 1
  | .inr i => Pi.single i Complex.I

def component {n : ℕ} (v : ComplexCoordinates n) : RealIndex n → ℝ
  | .inl i => (v i).re
  | .inr i => (v i).im

/-- A smooth real Riemannian metric in the given atlas. -/
structure RealMetric {n : ℕ} (M : ClosedComplexManifold n) where
  inner : ComplexChart M → ComplexCoordinates n →
    ComplexCoordinates n →L[ℝ] ComplexCoordinates n →L[ℝ] ℝ
  smooth : ∀ e, ContDiffOn ℝ ∞ (inner e) e.val.target
  symmetric : ∀ e z, z ∈ e.val.target → ∀ u v, inner e z u v = inner e z v u
  positive : ∀ e z, z ∈ e.val.target → ∀ v, v ≠ 0 → 0 < inner e z v v
  compatible : ∀ (e e' : ComplexChart M) z, z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
    let f := fun w : ComplexCoordinates n => e'.val (e.val.symm w)
    ∀ u v, inner e' (f z) (fderiv ℝ f z u) (fderiv ℝ f z v) = inner e z u v

noncomputable def coordinateDerivative {n : ℕ} (i : RealIndex n)
    (f : ComplexCoordinates n → ℝ) (x : ComplexCoordinates n) : ℝ :=
  fderiv ℝ f x (basisVector i)

/-- Christoffel symbols of the Levi-Civita connection in the chart. -/
noncomputable def christoffel {n : ℕ} (g : ComplexCoordinates n → Matrix (RealIndex n) (RealIndex n) ℝ)
    (x : ComplexCoordinates n) (a i j : RealIndex n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g x)⁻¹) a b *
    (coordinateDerivative i (fun y => g y j b) x +
      coordinateDerivative j (fun y => g y i b) x -
      coordinateDerivative b (fun y => g y i j) x)

/-- The upper component a of the curvature of the coordinate triple i, j, k. -/
noncomputable def curvature {n : ℕ} (g : ComplexCoordinates n → Matrix (RealIndex n) (RealIndex n) ℝ)
    (x : ComplexCoordinates n) (a i j k : RealIndex n) : ℝ :=
  coordinateDerivative i (fun y => christoffel g y a j k) x -
    coordinateDerivative j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k -
      christoffel g x a j b * christoffel g x b i k)

noncomputable def sectionalNumerator {n : ℕ}
    (g : ComplexCoordinates n → Matrix (RealIndex n) (RealIndex n) ℝ) (x u v : ComplexCoordinates n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, component u i * component v j * component v k * component u b * g x a b * curvature g x a i j k

/-- Strict negativity on every real tangent two-plane for the Levi-Civita connection. -/
def NegativeSectional {n : ℕ} {M : ClosedComplexManifold n} (g : RealMetric M) : Prop :=
  ∀ (e : ComplexChart M) x, x ∈ e.val.target → ∀ u v : ComplexCoordinates n,
    LinearIndependent ℝ (![u, v] : Fin 2 → ComplexCoordinates n) →
    sectionalNumerator (fun z i j => g.inner e z (basisVector i) (basisVector j)) x u v < 0

theorem main : ∃ (n : ℕ) (M : ClosedComplexManifold.{u} n),
    (∃ g : RealMetric M, NegativeSectional g) ∧ ¬ Nonempty (KahlerForm M) := by
  sorry

end OMA.S_mo_372593

