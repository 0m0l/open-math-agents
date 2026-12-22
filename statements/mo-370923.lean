import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Kähler isomorphisms under separate equivalences and a conjugation exclusion

Source: https://mathoverflow.net/questions/370923/non-isomorphic-compact-k%C3%A4hler-manifolds-not-containing-submanifolds-biholomorphi
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

Complex submanifolds in the exclusion are closed embedded submanifolds,
as indicated by the question's very general compact complex torus example.
In a compact ambient manifold these submanifolds are compact. Being
biholomorphic to the conjugate means admitting an antiholomorphic
diffeomorphism to itself.
-/

namespace OMA.S_mo_370923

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

section

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
  [IsManifold (realModel n) ∞ X]

abbrev SmoothMetric :=
  ContMDiffRiemannianMetric (realModel n) ∞ (Coordinates n)
    (TangentSpace (realModel n) (M := X))

def metricInChart (g : SmoothMetric (n := n) (X := X)) (p : X)
    (z a b : Coordinates n) : ℝ :=
  let inv := (chartAt (Coordinates n) p).symm
  let D := mfderiv (realModel n) (realModel n) inv z
  g.inner (inv z) (D a) (D b)

def IsHermitian (g : SmoothMetric (n := n) (X := X)) : Prop :=
  ∀ (p : X) (z : Coordinates n), z ∈ (chartAt (Coordinates n) p).target →
    ∀ a b : Coordinates n,
      metricInChart g p z (Complex.I • a) (Complex.I • b) = metricInChart g p z a b

/-- The Hermitian coefficients, complex-linear in the first vector. -/
def hermitianCoefficients (g : SmoothMetric (n := n) (X := X)) (p : X) :
    Coefficients n :=
  fun z i j =>
    let a := EuclideanSpace.single i (1 : ℂ)
    let b := EuclideanSpace.single j (1 : ℂ)
    (metricInChart g p z a b : ℂ) -
      Complex.I * (metricInChart g p z (Complex.I • a) b : ℂ)

def IsKahler (g : SmoothMetric (n := n) (X := X)) : Prop :=
  IsHermitian g ∧ ∀ (p : X) (z : Coordinates n),
    z ∈ (chartAt (Coordinates n) p).target →
    ∀ i j k : Fin n,
      holomorphicDerivative i (fun y => hermitianCoefficients g p y j k) z =
        holomorphicDerivative j (fun y => hermitianCoefficients g p y i k) z

end

/-- The complex structure on the real tangent bundle induced by the holomorphic charts. -/
def complexStructure {n : ℕ} {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (realModel n) ∞ X]
    (x : X) (a : TangentSpace (realModel n) x) : TangentSpace (realModel n) x :=
  let c := chartAt (Coordinates n) x
  let D : TangentSpace (realModel n) x →L[ℝ] Coordinates n :=
    mfderiv (realModel n) (realModel n) c x
  let invD : Coordinates n →L[ℝ] TangentSpace (realModel n) x :=
    mfderiv (realModel n) (realModel n) c.symm (c x)
  invD (Complex.I • D a)

section

variable {n m : ℕ} {X : Type u} {Y : Type v}
  [TopologicalSpace X] [ChartedSpace (Coordinates n) X] [IsManifold (realModel n) ∞ X]
  [TopologicalSpace Y] [ChartedSpace (Coordinates m) Y] [IsManifold (realModel m) ∞ Y]

def CommutesWithComplexStructure (e : X ≃ₘ⟮realModel n, realModel m⟯ Y) : Prop :=
  ∀ (x : X) (a : TangentSpace (realModel n) x),
    let D := mfderiv (realModel n) (realModel m) e x
    D (complexStructure x a) = complexStructure (e x) (D a)

def AnticommutesWithComplexStructure (e : X ≃ₘ⟮realModel n, realModel m⟯ Y) : Prop :=
  ∀ (x : X) (a : TangentSpace (realModel n) x),
    let D := mfderiv (realModel n) (realModel m) e x
    D (complexStructure x a) = -complexStructure (e x) (D a)

def PreservesMetric (g : SmoothMetric (n := n) (X := X))
    (h : SmoothMetric (n := m) (X := Y)) (e : X ≃ₘ⟮realModel n, realModel m⟯ Y) : Prop :=
  ∀ (x : X) (a b : TangentSpace (realModel n) x),
    let D := mfderiv (realModel n) (realModel m) e x
    h.inner (e x) (D a) (D b) = g.inner x a b

def PreservesKahlerForm (g : SmoothMetric (n := n) (X := X))
    (h : SmoothMetric (n := m) (X := Y)) (e : X ≃ₘ⟮realModel n, realModel m⟯ Y) : Prop :=
  ∀ (x : X) (a b : TangentSpace (realModel n) x),
    let D := mfderiv (realModel n) (realModel m) e x
    h.inner (e x) (complexStructure (e x) (D a)) (D b) =
      g.inner x (complexStructure x a) b

end

def realBasis {n : ℕ} (i : Fin n ⊕ Fin n) : Coordinates n :=
  i.elim (fun k => EuclideanSpace.single k 1) (fun k => EuclideanSpace.single k Complex.I)

def realComponent {n : ℕ} (a : Coordinates n) (i : Fin n ⊕ Fin n) : ℝ :=
  i.elim (fun k => (a k).re) (fun k => (a k).im)

def PreservesComplexOrientation {n : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    [TopologicalSpace Y] [ChartedSpace (Coordinates n) Y]
    (e : X ≃ₘ⟮realModel n, realModel n⟯ Y) : Prop :=
  ∀ x : X,
    let c := chartAt (Coordinates n) x
    let d := chartAt (Coordinates n) (e x)
    let D := fderiv ℝ (fun z => d (e (c.symm z))) (c x)
    let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fun i j => realComponent (D (realBasis j)) i
    0 < A.det

def HasConjugateSubmanifold {n : ℕ} (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates n) X] [IsManifold (complexModel n) ω X] : Prop :=
  ∃ d : ℕ, 0 < d ∧
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : Nonempty W) (_ : T2Space W)
      (_ : CompactSpace W) (_ : SecondCountableTopology W)
      (_ : ChartedSpace (Coordinates d) W) (_ : IsManifold (complexModel d) ω W)
      (_ : IsManifold (realModel d) ∞ W)
      (j : W → X) (e : W ≃ₘ⟮realModel d, realModel d⟯ W),
      Topology.IsEmbedding j ∧ ContMDiff (complexModel d) (complexModel n) ω j ∧
      (∀ x : W, Function.Injective (mfderiv (complexModel d) (complexModel n) j x)) ∧
      AnticommutesWithComplexStructure e

theorem main :
    ∀ (n : ℕ)
      (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [SecondCountableTopology X] [ChartedSpace (Coordinates n) X]
      [IsManifold (complexModel n) ω X] [IsManifold (realModel n) ∞ X]
      (Y : Type v) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
      [SecondCountableTopology Y] [ChartedSpace (Coordinates n) Y]
      [IsManifold (complexModel n) ω Y] [IsManifold (realModel n) ∞ Y]
      (g : SmoothMetric (n := n) (X := X)) (h : SmoothMetric (n := n) (X := Y)),
      IsKahler g → IsKahler h → ¬ HasConjugateSubmanifold (n := n) X →
      (∃ e, PreservesKahlerForm g h e) →
      (∃ e : X ≃ₘ⟮realModel n, realModel n⟯ Y, CommutesWithComplexStructure e) →
      (∃ e, PreservesComplexOrientation e ∧ PreservesMetric g h e) →
      ∃ e, PreservesKahlerForm g h e ∧ CommutesWithComplexStructure e := by
  sorry

end

end OMA.S_mo_370923
