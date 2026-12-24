import Mathlib

/-!
# On $\pi_1$ of surface of general type

Source: https://mathoverflow.net/questions/100874
Credit: @qadmium
Conventions: smooth complex projective surface with a Kähler form, connected
closed symplectic surface, inclusion on based fundamental groups. General type
is detected by two independent pluricanonical ratios (arXiv:0705.1522 §1.2).
A compact Kähler surface of maximal Kodaira dimension is projective.
Use charts small enough to trivialize an auxiliary smooth complex line L.
The first section cuts out S transversely with the symplectic orientation.
Thus c₁(L) is the integral dual of S and L|S is its normal bundle
(M. Görg, Euler Class and Intersection Theory, Theorem 3.2 and (3.1)).
The canonical multiple is an isomorphism of topological lines L^m ≃ K_X.
The second section has only positive simple zeros on S, possibly none.
This tests nonnegative normal degree in both directions: degree classifies
complex lines over S, one can realize any nonnegative degree by a divisor
of distinct points, and a smooth section on S extends to X.
-/

namespace OMA.S_mo_100874

open scoped ContDiff Manifold

abbrev Plane := Fin 2 → ℂ
abbrev TwoForm := ContinuousAlternatingMap ℝ Plane ℝ (Fin 2)

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]

noncomputable def transition (i j : X) (z : Plane) : Plane :=
  chartAt Plane j ((chartAt Plane i).symm z)

def Pluricanonical (m : ℕ) (s : X → Plane → ℂ) : Prop :=
  (∀ i, DifferentiableOn ℂ (s i) (chartAt Plane i).target) ∧
  ∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
    s i (chartAt Plane i x) = s j (chartAt Plane j x) *
      LinearMap.det (fderiv ℂ (transition i j) (chartAt Plane i x)).toLinearMap ^ m

def GeneralType (X : Type) [TopologicalSpace X] [ChartedSpace Plane X] : Prop :=
  ∃ (m : ℕ) (s : X → Plane → ℂ) (t : Fin 2 → X → Plane → ℂ),
    0 < m ∧ Pluricanonical m s ∧ (∀ j, Pluricanonical m (t j)) ∧
    ∃ (i : X) (z : Plane), z ∈ (chartAt Plane i).target ∧ s i z ≠ 0 ∧
      LinearMap.det (fderiv ℂ (fun w : Plane => fun j : Fin 2 => t j i w / s i w) z).toLinearMap ≠ 0

def Kahler (W : X → Plane → TwoForm) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (W i) (chartAt Plane i).target) ∧
  (∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
    W i (chartAt Plane i x) = (W j (chartAt Plane j x)).compContinuousLinearMap
      (fderiv ℝ (transition i j) (chartAt Plane i x))) ∧
  ∀ i, ∀ z ∈ (chartAt Plane i).target,
    extDeriv (W i) z = 0 ∧
    (∀ v w, W i z ![Complex.I • v, Complex.I • w] = W i z ![v, w]) ∧
    ∀ v, v ≠ 0 → 0 < W i z ![v, Complex.I • v]

abbrev Gluing (X : Type) := X → X → X → ℂ

def LineAtlas (g : Gluing X) : Prop :=
  (∀ i j, ContDiffOn ℝ ∞ (fun z => g i j ((chartAt Plane i).symm z))
    ((chartAt Plane i).target ∩ (chartAt Plane i).symm ⁻¹' (chartAt Plane j).source)) ∧
  ∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
    g i j x ≠ 0 ∧ ∀ k : X, x ∈ (chartAt Plane k).source →
      g i j x * g j k x = g i k x

def SmoothSection (g : Gluing X) (s : X → Plane → ℂ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (s i) (chartAt Plane i).target) ∧
  ∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
    s i (chartAt Plane i x) = g i j x * s j (chartAt Plane j x)

def CanonicalMultiple (g : Gluing X) : Prop :=
  ∃ (m : ℤ) (a : X → X → ℂ),
    (∀ i, ContinuousOn (a i) (chartAt Plane i).source ∧
      ∀ x ∈ (chartAt Plane i).source, a i x ≠ 0) ∧
    ∀ i j x : X, x ∈ (chartAt Plane i).source → x ∈ (chartAt Plane j).source →
      a i x * g i j x ^ m =
        LinearMap.det (fderiv ℂ (transition i j) (chartAt Plane i x)).toLinearMap * a j x

noncomputable def realCoords (v : Plane) : Fin 4 → ℝ :=
  ![(v 0).re, (v 0).im, (v 1).re, (v 1).im]

def PositiveFrame (v w a b : Plane) : Prop :=
  0 < Matrix.det (Matrix.of fun i j : Fin 4 => realCoords (![v, w, a, b] j) i)

def Represents (W : X → Plane → TwoForm) (g : Gluing X) (S : Set X) : Prop :=
  ∃ s t : X → Plane → ℂ, SmoothSection g s ∧ SmoothSection g t ∧
    ∀ i x : X, x ∈ (chartAt Plane i).source →
      let z := chartAt Plane i x
      let D := fderiv ℝ (s i) z
      let E := fderiv ℝ (t i) z
      (x ∈ S ↔ s i z = 0) ∧
        (x ∈ S → ∃ v w a b : Plane,
          D v = 0 ∧ D w = 0 ∧ D a = 1 ∧ D b = Complex.I ∧
          PositiveFrame v w a b ∧ 0 < W i z ![v, w] ∧
          (t i z = 0 → 0 < (E v).re * (E w).im - (E v).im * (E w).re))

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      [ChartedSpace Plane X] [IsManifold 𝓘(ℂ, Plane) ∞ X],
      GeneralType X → ∀ (W : X → Plane → TwoForm) (g : Gluing X) (S : Set X),
        Kahler W → LineAtlas g → CanonicalMultiple g → IsPathConnected S →
        Represents W g S → ∀ (x : S) (γ : Path (x : X) (x : X)),
          ∃ δ : Path x x, γ.Homotopic (δ.map continuous_subtype_val) := by
  sorry

end OMA.S_mo_100874
