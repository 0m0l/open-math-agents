import Mathlib

/-!
# Freeness and the polytopes of a symplectic cut

Source: https://mathoverflow.net/questions/172158

For a compact symplectic manifold with a Hamiltonian torus action, fix a primitive lattice
vector defining a circle subgroup. At generic regular levels of the corresponding moment
map component, the claim is that the circle acts freely on the level if and only if both
closed half-space cuts of the moment polytope are smooth in the integral lattice.

The torus is represented by its periodic action of real time in each coordinate, with
period lattice `ℤ^k`. As in the question, there is no effectiveness assumption.
Generic means on a dense open set of cut levels. A facet is an exposed face of relative
codimension one. Its outward integral normal is oriented by maximizing the corresponding
linear functional. At each point of a smooth polytope, a single integral basis must
provide a normal for every facet containing that point.
-/

namespace OMA.S_mo_172158

open scoped Manifold ContDiff
open Set

abbrev Coord (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev Model (d : ℕ) := 𝓘(ℝ, Coord d)

structure SymplecticManifold (d : ℕ) where
  Point : Type
  [topology : TopologicalSpace Point]
  [hausdorff : T2Space Point]
  [secondCountable : SecondCountableTopology Point]
  [charts : ChartedSpace (Coord d) Point]
  [smoothCharts : IsManifold (Model d) ∞ Point]
  form : (x : Point) → TangentSpace (Model d) x [⋀^Fin 2]→L[ℝ] ℝ
  nondegenerate : ∀ (x : Point) (v : TangentSpace (Model d) x),
    (∀ w, form x ![v, w] = 0) → v = 0
  smoothClosed : ∀ x : Point,
    let chart := chartAt (Coord d) x
    let localForm : Coord d → Coord d [⋀^Fin 2]→L[ℝ] ℝ :=
      fun y => (form (chart.symm y)).compContinuousLinearMap
        ((mfderiv (Model d) (Model d) chart.symm y).comp
          (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap)
    ContDiffOn ℝ ∞ localForm chart.target ∧
      ∀ y ∈ chart.target, extDerivWithin localForm chart.target y = 0

variable {d k : ℕ}

instance (M : SymplecticManifold d) : TopologicalSpace M.Point := M.topology
instance (M : SymplecticManifold d) : T2Space M.Point := M.hausdorff
instance (M : SymplecticManifold d) : SecondCountableTopology M.Point := M.secondCountable
instance (M : SymplecticManifold d) : ChartedSpace (Coord d) M.Point := M.charts
instance (M : SymplecticManifold d) : IsManifold (Model d) ∞ M.Point := M.smoothCharts

abbrev Lie (k : ℕ) := Fin k → ℝ
abbrev Lattice (k : ℕ) := Fin k → ℤ

def toLie (z : Lattice k) : Lie k := fun i => z i

def pairing (p ξ : Lie k) : ℝ := ∑ i, p i * ξ i

structure HamiltonianAction (M : SymplecticManifold d) (k : ℕ) where
  act : Lie k → M.Point → M.Point
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ s t x, act (s + t) x = act s (act t x)
  period : ∀ (z : Lattice k) x, act (toLie z) x = x
  smoothAct : ContMDiff (𝓘(ℝ, Lie k).prod (Model d)) (Model d) ∞
    (fun p : Lie k × M.Point => act p.1 p.2)
  preservesForm : ∀ t x,
    (M.form (act t x)).compContinuousLinearMap
      (mfderiv (Model d) (Model d) (act t) x) = M.form x
  moment : M.Point → Lie k
  smoothMoment : ContMDiff (Model d) 𝓘(ℝ, Lie k) ∞ moment
  invariantMoment : ∀ t x, moment (act t x) = moment x
  generates : ∀ (ξ : Lie k) (x : M.Point) (v : TangentSpace (Model d) x),
    M.form x ![mfderiv 𝓘(ℝ) (Model d) (fun t : ℝ => act (t • ξ) x) 0
      ((NormedSpace.fromTangentSpace (0 : ℝ)).symm 1), v] =
    NormedSpace.fromTangentSpace (pairing (moment x) ξ)
      (mfderiv (Model d) 𝓘(ℝ) (fun y => pairing (moment y) ξ) x v)

def Primitive (ξ : Lattice k) : Prop :=
  ξ ≠ 0 ∧ ∀ (m : ℤ) (η : Lattice k), 1 < m → ξ ≠ m • η

def IsRegular (M : SymplecticManifold d) (h : M.Point → ℝ) (ε : ℝ) : Prop :=
  ∀ x, h x = ε → Function.Surjective (mfderiv (Model d) 𝓘(ℝ) h x)

def FreeOnLevel {M : SymplecticManifold d} (A : HamiltonianAction M k)
    (ξ : Lattice k) (ε : ℝ) : Prop :=
  ∀ x, pairing (A.moment x) (toLie ξ) = ε →
    ∀ t : ℝ, A.act (t • toLie ξ) x = x → ∃ m : ℤ, (m : ℝ) = t

noncomputable def affineDim (P : Set (Lie k)) : ℕ :=
  Module.finrank ℝ (affineSpan ℝ P).direction

def SmoothPolytope (P : Set (Lie k)) : Prop :=
  ∀ p ∈ P, ∃ b : Module.Basis (Fin k) ℤ (Lattice k),
    ∀ F : Set (Lie k), IsExposed ℝ P F → F.Nonempty →
      affineDim F + 1 = affineDim P → p ∈ F →
      ∃ i : Fin k,
        F = {q ∈ P | ∀ r ∈ P, pairing r (toLie (b i)) ≤ pairing q (toLie (b i))}

def upperCut (P : Set (Lie k)) (ξ : Lattice k) (ε : ℝ) : Set (Lie k) :=
  {p ∈ P | ε ≤ pairing p (toLie ξ)}

def lowerCut (P : Set (Lie k)) (ξ : Lattice k) (ε : ℝ) : Set (Lie k) :=
  {p ∈ P | pairing p (toLie ξ) ≤ ε}

theorem main : ∀ (n k : ℕ) (M : SymplecticManifold (2 * n))
    (compact : CompactSpace M.Point) (A : HamiltonianAction M k) (ξ : Lattice k)
    (hξ : Primitive ξ)
    (polytope : ∃ s : Finset (Lie k), Set.range A.moment = convexHull ℝ (s : Set (Lie k))),
    ∃ U : Set ℝ, IsOpen U ∧ Dense U ∧
      ∀ ε ∈ U, IsRegular M (fun x => pairing (A.moment x) (toLie ξ)) ε →
        (FreeOnLevel A ξ ε ↔
          SmoothPolytope (upperCut (Set.range A.moment) ξ ε) ∧
          SmoothPolytope (lowerCut (Set.range A.moment) ξ ε)) := by
  sorry

end OMA.S_mo_172158
