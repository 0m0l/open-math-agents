import Mathlib

/-!
# Currents with mean curvature

Source: https://mathoverflow.net/questions/239440
Credit: @bufoproover

Let T = τ(M, θ, ξ) be an n-dimensional rectifiable current in an open set
U ⊆ ℝ^(n+k). Write μ_T for its mass measure and interpret U \ ∂T as
U minus the relative support of the boundary current. Suppose that, for
every X ∈ C¹_c(U \ ∂T, ℝ^(n+k)), the first variation satisfies

  |∫ div_M X dμ_T| ≤ λ ∫ |X ∧ ξ| dμ_T.

Does there exist a vector field H with |H(x)| ≤ λ and H(x) ∈ (T_x M)ᗮ
such that, for every such X,

  ∫ div_M X dμ_T = ∫ X · H dμ_T?

Here n and k are natural numbers, λ is a nonnegative real constant, and
rectifiable currents use positive integer multiplicity and locally finite
mass in U. The mass is θ times normalized n-dimensional Hausdorff measure
restricted to M. A unit simple orientation ξ is represented by a sign and
an orthonormal frame indexed from 0 through n − 1 in the approximate
tangent plane. The plane is specified by the weak limit of rescaled
Hausdorff measure on M. Tangential divergence is the trace along this
frame, and the wedge norm is the Gram volume of X followed by the frame,
multiplied by the absolute value of the orientation sign.

The boundary acts on a smooth compactly supported form by applying T to
its exterior derivative; a zero-dimensional current has zero boundary.
Test vector fields are represented by their zero extensions to the
ambient space, with compact support contained in U \ ∂T. A solution is a
μ_T-measurable field, with the bound and normality required μ_T-almost
everywhere and the displayed equality required for every test field.
-/

namespace OMA.S_mo_239440

open MeasureTheory
open scoped BigOperators

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Form (d j : ℕ) :=
  E d → ContinuousAlternatingMap ℝ (E d) ℝ (Fin j)

noncomputable def hausdorff (n d : ℕ) : Measure (E d) :=
  Measure.euclideanHausdorffMeasure n

def tangentPlane {n d : ℕ} (e : Fin n → E d) : Submodule ℝ (E d) :=
  Submodule.span ℝ (Set.range e)

def ApproxTangent {d : ℕ} (n : ℕ) (M : Set (E d)) (x : E d)
    (P : Submodule ℝ (E d)) : Prop :=
  ∀ φ : E d → ℝ, Continuous φ → HasCompactSupport φ →
    Filter.Tendsto
      (fun r : ℝ =>
        (r ^ n)⁻¹ * (∫ y, φ (r⁻¹ • (y - x)) ∂((hausdorff n d).restrict M)))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (∫ y, φ y ∂((hausdorff n d).restrict (P : Set (E d)))))

noncomputable def massMeasure {d : ℕ} (n : ℕ) (M : Set (E d))
    (θ : E d → ℕ) : Measure (E d) :=
  ((hausdorff n d).restrict M).withDensity (fun x => (θ x : ENNReal))

def RectifiableData {n d : ℕ} (U M : Set (E d)) (θ : E d → ℕ)
    (σ : E d → ℝ) (e : E d → Fin n → E d) : Prop :=
  let ν := (hausdorff n d).restrict M
  M ⊆ U ∧ NullMeasurableSet M (hausdorff n d) ∧
    (∃ (f : ℕ → E n → E d) (L : ℕ → NNReal),
      (∀ i, LipschitzWith (L i) (f i)) ∧
        hausdorff n d (M \ ⋃ i, Set.range (f i)) = 0) ∧
    AEMeasurable θ ν ∧ AEMeasurable σ ν ∧ AEMeasurable e ν ∧
    (∀ᵐ x ∂ν, 0 < θ x ∧ |σ x| = 1 ∧ Orthonormal ℝ (e x) ∧
      ApproxTangent n M x (tangentPlane (e x))) ∧
    (∀ K : Set (E d), IsCompact K → K ⊆ U → massMeasure n M θ K < ⊤)

def boundarySupport {n d : ℕ} (U : Set (E d)) (μ : Measure (E d))
    (σ : E d → ℝ) (e : E d → Fin n → E d) : Set (E d) :=
  {x | x ∈ U ∧
    ¬ (∃ V : Set (E d), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ (j : ℕ) (h : j + 1 = n) (ω : Form d j),
        (∀ m : ℕ, ContDiff ℝ m ω) → HasCompactSupport ω → tsupport ω ⊆ V →
        (∫ y, σ y * extDeriv ω y (fun i => e y (Fin.cast h i)) ∂μ) = 0)}

def TestField {d : ℕ} (V : Set (E d)) (X : E d → E d) : Prop :=
  ContDiff ℝ 1 X ∧ HasCompactSupport X ∧ tsupport X ⊆ V

noncomputable def tangentialDiv {n d : ℕ} (e : E d → Fin n → E d)
    (X : E d → E d) (x : E d) : ℝ :=
  ∑ i : Fin n, inner ℝ (fderiv ℝ X x (e x i)) (e x i)

noncomputable def wedgeNorm {n d : ℕ} (σ : ℝ) (e : Fin n → E d)
    (v : E d) : ℝ :=
  let w : Fin (n + 1) → E d := Fin.cons v e
  |σ| * Real.sqrt (Matrix.det (Matrix.of (fun i j => inner ℝ (w i) (w j))))

theorem main :
    ∀ (n k : ℕ) (U M : Set (E (n + k)))
      (θ : E (n + k) → ℕ) (σ : E (n + k) → ℝ)
      (e : E (n + k) → Fin n → E (n + k)) (lam : ℝ),
      IsOpen U → RectifiableData U M θ σ e → 0 ≤ lam →
      let μ := massMeasure n M θ
      let V := U \ boundarySupport U μ σ e
      (∀ X : E (n + k) → E (n + k), TestField V X →
        |∫ x, tangentialDiv e X x ∂μ| ≤
          lam * (∫ x, wedgeNorm (σ x) (e x) (X x) ∂μ)) →
      ∃ H : E (n + k) → E (n + k),
        AEMeasurable H μ ∧
        (∀ᵐ x ∂μ, ‖H x‖ ≤ lam ∧ H x ∈ (tangentPlane (e x)).orthogonal) ∧
        ∀ X : E (n + k) → E (n + k), TestField V X →
          (∫ x, tangentialDiv e X x ∂μ) = (∫ x, inner ℝ (X x) (H x) ∂μ) := by
  sorry

end OMA.S_mo_239440
