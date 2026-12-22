import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Homotopy.Basic

/-!
# Harmonic representatives for negatively bisectionally curved Kähler targets

Source: https://mathoverflow.net/questions/434888/representing-homotopy-classes-of-k%C3%A4hler-manifolds-by-harmonic-maps
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The compact manifolds are without boundary, as in the cited Eells–Sampson
theorem. Harmonicity means vanishing tension, computed in real coordinates
by the formula in Eells–Sampson, §2.A:
https://math.jhu.edu/~js/Math646/eells-sampson.pdf#page=4.
-/

namespace OMA.S_mo_434888

open Bundle Manifold
open scoped BigOperators ContDiff Manifold

universe u v

noncomputable section

abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev realModel (n : ℕ) := modelWithCornersSelf ℝ (Coordinates n)
abbrev complexModel (n : ℕ) := modelWithCornersSelf ℂ (Coordinates n)

abbrev Coefficients (n : ℕ) := Coordinates n → Matrix (Fin n) (Fin n) ℂ

def holomorphicDerivative {n : ℕ} (i : Fin n) (f : Coordinates n → ℂ)
    (z : Coordinates n) : ℂ :=
  let D := fderiv ℝ f z
  (D (EuclideanSpace.single i 1) - Complex.I * D (EuclideanSpace.single i Complex.I)) / 2

def antiholomorphicDerivative {n : ℕ} (i : Fin n) (f : Coordinates n → ℂ)
    (z : Coordinates n) : ℂ :=
  let D := fderiv ℝ f z
  (D (EuclideanSpace.single i 1) + Complex.I * D (EuclideanSpace.single i Complex.I)) / 2

/-- The Chern curvature component with holomorphic indices i, k and antiholomorphic indices j, l. -/
def chernCurvature {n : ℕ} (G : Coefficients n) (z : Coordinates n)
    (i j k l : Fin n) : ℂ :=
  -antiholomorphicDerivative j (holomorphicDerivative i (fun y => G y k l)) z +
    ∑ q : Fin n, ∑ p : Fin n,
      holomorphicDerivative i (fun y => G y k q) z * ((G z)⁻¹) q p *
        antiholomorphicDerivative j (fun y => G y p l) z

section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
  [IsManifold (realModel n) ∞ X]

abbrev SmoothTargetMetric :=
  ContMDiffRiemannianMetric (realModel n) ∞ (Coordinates n)
    (TangentSpace (realModel n) (M := X))

def metricInChart (g : SmoothTargetMetric (n := n) (X := X)) (p : X)
    (z a b : Coordinates n) : ℝ :=
  let inv := (chartAt (Coordinates n) p).symm
  let D := mfderiv (realModel n) (realModel n) inv z
  g.inner (inv z) (D a) (D b)

def IsHermitian (g : SmoothTargetMetric (n := n) (X := X)) : Prop :=
  ∀ (p : X) (z : Coordinates n), z ∈ (chartAt (Coordinates n) p).target →
    ∀ a b : Coordinates n,
      metricInChart g p z (Complex.I • a) (Complex.I • b) = metricInChart g p z a b

/-- The Hermitian coefficients, complex-linear in the first vector. -/
def hermitianCoefficients (g : SmoothTargetMetric (n := n) (X := X)) (p : X) :
    Coefficients n :=
  fun z i j =>
    let a := EuclideanSpace.single i (1 : ℂ)
    let b := EuclideanSpace.single j (1 : ℂ)
    (metricInChart g p z a b : ℂ) -
      Complex.I * (metricInChart g p z (Complex.I • a) b : ℂ)

def IsKahler (g : SmoothTargetMetric (n := n) (X := X)) : Prop :=
  IsHermitian g ∧ ∀ (p : X) (z : Coordinates n),
    z ∈ (chartAt (Coordinates n) p).target →
    ∀ i j k : Fin n,
      holomorphicDerivative i (fun y => hermitianCoefficients g p y j k) z =
        holomorphicDerivative j (fun y => hermitianCoefficients g p y i k) z

def HasNegativeBisectionalCurvature (g : SmoothTargetMetric (n := n) (X := X)) : Prop :=
  ∀ (p : X) (z : Coordinates n), z ∈ (chartAt (Coordinates n) p).target →
    ∀ a b : Coordinates n, a ≠ 0 → b ≠ 0 →
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        chernCurvature (hermitianCoefficients g p) z i j k l *
          a i * star (a j) * b k * star (b l)).re < 0

end

abbrev DomainCoordinates (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev domainModel (m : ℕ) := modelWithCornersSelf ℝ (DomainCoordinates m)

def domainBasis {m : ℕ} (i : Fin m) : DomainCoordinates m := EuclideanSpace.single i 1

def targetBasis {n : ℕ} (i : Fin n ⊕ Fin n) : Coordinates n :=
  i.elim (fun k => EuclideanSpace.single k 1) (fun k => EuclideanSpace.single k Complex.I)

def targetComponent {n : ℕ} (a : Coordinates n) (i : Fin n ⊕ Fin n) : ℝ :=
  i.elim (fun k => (a k).re) (fun k => (a k).im)

def christoffel {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] (basis : ι → E) (G : E → Matrix ι ι ℝ)
    (z : E) (a i j : ι) : ℝ :=
  let coordinateDeriv := fun k f => fderiv ℝ f z (basis k)
  (1 / 2 : ℝ) * ∑ b, ((G z)⁻¹) a b *
     (coordinateDeriv i (fun y => G y j b) + coordinateDeriv j (fun y => G y i b) -
       coordinateDeriv b (fun y => G y i j))

section

variable {m n : ℕ} {S : Type u} {X : Type v}
  [TopologicalSpace S] [ChartedSpace (DomainCoordinates m) S]
  [IsManifold (domainModel m) ∞ S]
  [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
  [IsManifold (realModel n) ∞ X]

abbrev SmoothDomainMetric :=
  ContMDiffRiemannianMetric (domainModel m) ∞ (DomainCoordinates m)
    (TangentSpace (domainModel m) (M := S))

def domainCoefficients (g : SmoothDomainMetric (m := m) (S := S)) (p : S) :
    DomainCoordinates m → Matrix (Fin m) (Fin m) ℝ :=
  fun z i j =>
    let inv := (chartAt (DomainCoordinates m) p).symm
    let D := mfderiv (domainModel m) (domainModel m) inv z
    g.inner (inv z) (D (domainBasis i)) (D (domainBasis j))

def IsHarmonic (g : SmoothDomainMetric (m := m) (S := S))
    (h : SmoothTargetMetric (n := n) (X := X)) (f : S → X) : Prop :=
  ContMDiff (domainModel m) (realModel n) ∞ f ∧
  ∀ p : S,
    let xChart := chartAt (DomainCoordinates m) p
    let yChart := chartAt (Coordinates n) (f p)
    let F := fun z => yChart (f (xChart.symm z))
    let x := xChart p
    let y := yChart (f p)
    let G := domainCoefficients g p
    let H := fun w a b => metricInChart h (f p) w (targetBasis a) (targetBasis b)
    let dF := fun i z => fderiv ℝ F z (domainBasis i)
    ∀ a : Fin n ⊕ Fin n,
      (∑ i : Fin m, ∑ j : Fin m, ((G x)⁻¹) i j *
        (targetComponent (fderiv ℝ (dF j) x (domainBasis i)) a -
          (∑ k : Fin m, christoffel domainBasis G x k i j * targetComponent (dF k x) a) +
          ∑ b : Fin n ⊕ Fin n, ∑ c : Fin n ⊕ Fin n,
            christoffel targetBasis H y a b c *
              targetComponent (dF i x) b * targetComponent (dF j x) c)) = 0

end

theorem main :
    ∀ (m n : ℕ)
      (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
      [ChartedSpace (DomainCoordinates m) S] [IsManifold (domainModel m) ∞ S]
      (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X]
      [IsManifold (realModel n) ∞ X]
      (g : SmoothDomainMetric (m := m) (S := S)) (h : SmoothTargetMetric (n := n) (X := X)),
      IsKahler h → HasNegativeBisectionalCurvature h →
      ∀ α : ContinuousMap S X, ∃ f : ContinuousMap S X, α.Homotopic f ∧ IsHarmonic g h f := by
  sorry

end

end OMA.S_mo_434888
