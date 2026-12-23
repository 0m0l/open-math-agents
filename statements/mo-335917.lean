import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Faithfulness of degree-two monodromy for K3 Hilbert schemes

Source: https://mathoverflow.net/questions/335917
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states Markman's conjecture on the kernel of the restriction of integral
cohomological monodromy to degree two. We take the Hilbert scheme of points on
the Fermat quartic as a reference fiber. Parallel transport conjugates the
monodromy groups at deformation-equivalent fibers and preserves the grading.
The Hilbert scheme is specified using its saturated homogeneous ideals and
the local coordinates of its embedding in a Grassmannian of quotients.

See Conjecture 2.1 of https://arxiv.org/abs/math/0305042 and Conjecture 1.3 of
https://arxiv.org/abs/math/0601304. Integral cohomology is torsion-free for these
Hilbert schemes by https://arxiv.org/abs/1912.13218.
-/

namespace OMA.S_mo_335917

open scoped BigOperators ContDiff Manifold

abbrev ComplexModel (d : ℕ) := Fin d → ℂ

structure ComplexManifold (d : ℕ) where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]
  [charts : ChartedSpace (ComplexModel d) Carrier]
  [holomorphicCharts : IsManifold (𝓘(ℂ, ComplexModel d)) ω Carrier]

instance {d : ℕ} (X : ComplexManifold d) : TopologicalSpace X.Carrier := X.topology

instance {d : ℕ} (X : ComplexManifold d) : ChartedSpace (ComplexModel d) X.Carrier := X.charts

abbrev CoordinateRing := MvPolynomial (Fin 4) ℂ

abbrev MonomialIndex (d : ℕ) :=
  {e : Fin 4 → Fin (d + 1) // ∑ i, (e i).val = d}

noncomputable def monomial {d : ℕ} (e : MonomialIndex d) : CoordinateRing :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (e.val i).val) 1

noncomputable def fermatEquation : CoordinateRing := ∑ i : Fin 4, MvPolynomial.X i ^ 4

/-- The monomial basis identifies degree `d` homogeneous polynomials with their coefficients. -/
noncomputable def polynomialOfCoeffs (d : ℕ) : (MonomialIndex d → ℂ) →ₗ[ℂ] CoordinateRing :=
  ∑ e, (LinearMap.proj e).smulRight (monomial e)

noncomputable def degreePiece (A : Ideal CoordinateRing) (d : ℕ) :
    Submodule ℂ (MonomialIndex d → ℂ) :=
  (A.restrictScalars ℂ).comap (polynomialOfCoeffs d)

/-- Points of the Hilbert scheme of length `n` subschemes of the Fermat quartic. -/
def HilbertIdeals (n : ℕ) :=
  {A : Ideal CoordinateRing // fermatEquation ∈ A ∧
    (∀ p ∈ A, ∀ d : ℕ, MvPolynomial.homogeneousComponent d p ∈ A) ∧
    (∀ p : CoordinateRing, (∃ d : ℕ, ∀ e : MonomialIndex d, monomial e * p ∈ A) → p ∈ A) ∧
    (∃ d₀ : ℕ, ∀ d ≥ d₀, Module.finrank ℂ ((MonomialIndex d → ℂ) ⧸ degreePiece A d) = n)}

/-- The degree `d` Hilbert embedding in the Grassmannian is expressed in charts
by quotient matrices whose columns at the chosen pivots form the identity. -/
def IsHilbertModel (n : ℕ) (X : ComplexManifold (2 * n)) : Prop :=
  CompactSpace X.Carrier ∧
  ∃ (ideals : X.Carrier ≃ HilbertIdeals n) (d : ℕ), n ≤ d ∧
    ∀ x : X.Carrier,
      ∃ (U : Set X.Carrier) (pivot : Fin n ↪ MonomialIndex d)
        (Q : X.Carrier → Fin n → MonomialIndex d → ℂ),
        IsOpen U ∧ x ∈ U ∧
        MDifferentiableOn (𝓘(ℂ, ComplexModel (2 * n)))
          (𝓘(ℂ, Fin n → MonomialIndex d → ℂ)) Q U ∧
        Function.Injective (mfderiv (𝓘(ℂ, ComplexModel (2 * n)))
          (𝓘(ℂ, Fin n → MonomialIndex d → ℂ)) Q x) ∧
        ∀ y ∈ U,
          (∀ i j : Fin n, Q y i (pivot j) = if i = j then 1 else 0) ∧
          ∀ c : MonomialIndex d → ℂ,
            polynomialOfCoeffs d c ∈ (ideals y).val ↔ (Matrix.of (Q y)).mulVec c = 0

abbrev Interval := unitInterval

/-- The derivative of the inverse chart, used to express tensors in chart coordinates. -/
noncomputable def chartFrame {d : ℕ} (X : ComplexManifold d) (x : X.Carrier)
    (z : ComplexModel d) : ComplexModel d →L[ℂ] ComplexModel d :=
  let e := extChartAt (𝓘(ℂ, ComplexModel d)) x
  mfderiv (𝓘(ℂ, ComplexModel d)) (𝓘(ℂ, ComplexModel d)) e.symm z

abbrev BilinearField {d : ℕ} (X : ComplexManifold d) :=
  X.Carrier → (ComplexModel d →L[ℂ] ComplexModel d →L[ℂ] ℂ)

/-- A holomorphic two-form has alternating, complex-bilinear values and holomorphic
coefficients when pulled back along the inverse of each chart. -/
def IsHolomorphicTwoForm {d : ℕ} (X : ComplexManifold d) (form : BilinearField X) : Prop :=
  (∀ x u, form x u u = 0) ∧ ∀ x u v,
    let e := extChartAt (𝓘(ℂ, ComplexModel d)) x
    DifferentiableOn ℂ (fun z => form (e.symm z) (chartFrame X x z u) (chartFrame X x z v))
      e.target

/-- A positive Hermitian metric is Kähler exactly when it has local potentials.
The real Hessian formula uses one fixed normalization for all charts. -/
def AdmitsKaehlerMetric {d : ℕ} (X : ComplexManifold d) : Prop :=
  ∃ g : X.Carrier → ComplexModel d → ComplexModel d → ℝ,
    (∀ x u, u ≠ 0 → 0 < g x u u) ∧ ∀ x,
      let e := extChartAt (𝓘(ℂ, ComplexModel d)) x
      ∃ (U : Set (ComplexModel d)) (φ : ComplexModel d → ℝ),
        IsOpen U ∧ e x ∈ U ∧ U ⊆ e.target ∧ ContDiffOn ℝ ⊤ φ U ∧
        ∀ z ∈ U, ∀ u v,
          let hessian := fderivWithin ℝ (fun w => fderivWithin ℝ φ U w) U z
          g (e.symm z) (chartFrame X x z u) (chartFrame X x z v) =
            hessian u v + hessian (Complex.I • u) (Complex.I • v)

def IsIrreducibleHolomorphicSymplectic {d : ℕ} (X : ComplexManifold d) : Prop :=
  CompactSpace X.Carrier ∧ SimplyConnectedSpace X.Carrier ∧ AdmitsKaehlerMetric X ∧
  ∃ form : BilinearField X, IsHolomorphicTwoForm X form ∧
    (∀ x u, (∀ v, form x u v = 0) → u = 0) ∧
    ∀ other : BilinearField X, IsHolomorphicTwoForm X other → ∃ c : ℂ, other = c • form

/-- A proper holomorphic submersion with irreducible holomorphic symplectic fibers,
its initial fiber identified with `X`, and a trivialization over a loop. -/
structure TransportFamily {d : ℕ} (X : ComplexManifold d) where
  baseDim : ℕ
  base : ComplexManifold baseDim
  total : ComplexManifold (d + baseDim)
  projection : total.Carrier → base.Carrier
  proper : IsProperMap projection
  holomorphic : MDifferentiable (𝓘(ℂ, ComplexModel (d + baseDim)))
    (𝓘(ℂ, ComplexModel baseDim)) projection
  submersion : ∀ y, Function.Surjective (mfderiv (𝓘(ℂ, ComplexModel (d + baseDim)))
    (𝓘(ℂ, ComplexModel baseDim)) projection y)
  symplecticFibers : ∀ b : base.Carrier,
    ∃ (Y : ComplexManifold d) (i : Y.Carrier → total.Carrier),
      IsIrreducibleHolomorphicSymplectic Y ∧ Function.Injective i ∧
      MDifferentiable (𝓘(ℂ, ComplexModel d)) (𝓘(ℂ, ComplexModel (d + baseDim))) i ∧
      (∀ y, Function.Injective (mfderiv (𝓘(ℂ, ComplexModel d))
        (𝓘(ℂ, ComplexModel (d + baseDim))) i y)) ∧ Set.range i = projection ⁻¹' {b}
  path : C(Interval, base.Carrier)
  loop : path 0 = path 1
  trivialization : C(Interval × X.Carrier, total.Carrier)
  fiber : ∀ t, Set.range (fun x => trivialization (t, x)) = projection ⁻¹' {path t}
  injective : ∀ t, Function.Injective (fun x => trivialization (t, x))
  initialHolomorphic : MDifferentiable (𝓘(ℂ, ComplexModel d))
    (𝓘(ℂ, ComplexModel (d + baseDim))) (fun x => trivialization (0, x))
  initialImmersion : ∀ x, Function.Injective (mfderiv (𝓘(ℂ, ComplexModel d))
    (𝓘(ℂ, ComplexModel (d + baseDim))) (fun x => trivialization (0, x)) x)

def monodromy {d : ℕ} (X : ComplexManifold d) : Subgroup (X.Carrier ≃ₜ X.Carrier) :=
  Subgroup.closure {g | ∃ F : TransportFamily X,
    ∀ x, F.trivialization (1, x) = F.trivialization (0, g x)}

abbrev Simplex (k : ℕ) := stdSimplex ℝ (Fin (k + 1))

abbrev Cochain (X : Type) [TopologicalSpace X] (k : ℕ) := C(Simplex k, X) → ℤ

noncomputable def face {k : ℕ} (i : Fin (k + 2)) : C(Simplex k, Simplex (k + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

noncomputable def coboundary {X : Type} [TopologicalSpace X] {k : ℕ}
    (a : Cochain X k) : Cochain X (k + 1) :=
  fun s => ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val * a (s.comp (face i))

def IsCoboundary {X : Type} [TopologicalSpace X] : (k : ℕ) → Cochain X k → Prop
  | 0, a => a = 0
  | k + 1, a => ∃ b : Cochain X k, a = coboundary b

/-- The action is the identity when the pullback of each cocycle differs from
that cocycle by a coboundary. This uses ordinary integral singular cohomology. -/
def ActsTrivially {X : Type} [TopologicalSpace X] (g : X ≃ₜ X) (k : ℕ) : Prop :=
  ∀ a : Cochain X k, coboundary a = 0 →
    IsCoboundary k (fun s => a ((⟨g, g.continuous⟩ : C(X, X)).comp s) - a s)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ X : ComplexManifold (2 * n), IsHilbertModel n X →
      ∀ g ∈ monodromy X, ActsTrivially g 2 → ∀ k : ℕ, ActsTrivially g k := by
  sorry

end OMA.S_mo_335917
