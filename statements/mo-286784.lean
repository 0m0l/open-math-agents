import Mathlib

/-!
# Weak isometric completion of a Sobolev immersion

Source: https://mathoverflow.net/questions/286784 (Asaf Shachar, 2017-11-23; CC BY-SA).
Credit: @Toolbloxindex

Given a smooth Riemannian metric on real ambient space and a $W^{2,2}$ isometric immersion
of a lower-dimensional closed unit disk, the question asks for a $W^{1,2}$ section on the
metric normal bundle that completes the weak differential to an orientation-preserving
isometry almost everywhere.
Does there exist $q\in W^{1,2}(D;ND^*\otimes\mathbb{R}^d)$ such that
 $$
dF \oplus q \in \text{SO}(g,e) \, \,?
$$

Conventions: Dimensions are natural numbers and the disk occupies the first k coordinate
directions. Coordinates, matrices and their entries are real. Smoothness uses Mathlib's
ContDiff, and the metric is a field of Mathlib positive definite matrices. Sobolev spaces on the
closed disk are defined on its interior, with no boundary condition, using the restricted
Lebesgue measure, MemLp and the weak derivative identity against compactly supported smooth
tests. Functions on the disk are represented by ambient functions whose exterior values are
arbitrary. The induced Riemannian volume has a smooth, strictly positive density on the
closed disk, and gives the same Sobolev regularity and almost-everywhere conditions.
The weak Jacobian is given entry by entry in the disk coordinates. A section on the metric
normal bundle is represented by its ambient linear map extended by zero on the fixed tangent
space. This represents section regularity since the metric tangent-normal splitting is smooth.
Matrix transpose and multiplication express the Euclidean pullback metrics. Positive
determinant uses the standard orientations of both copies of the ambient real vector space.

Not stated here: The codimension-one positive answer and uniqueness, the observation about
choices in higher codimension, and the motivation from the energy scaling of thin elastic sheets.
-/

namespace OMA.S_mo_286784

open MeasureTheory
open scoped BigOperators ContDiff Matrix

/-- The disk in its intrinsic coordinates. -/
def closedDisk (k : ℕ) : Set (Fin k → ℝ) :=
  {x | (∑ i, (x i) ^ 2) ≤ 1}

/-- Lebesgue measure on the interior of the disk, viewed as a measure on the coordinate space. -/
noncomputable def diskMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  volume.restrict (interior (closedDisk k))

/-- The coordinate unit vector for the given disk direction in the ambient space. -/
noncomputable def tangentVector {k d : ℕ} (h : k ≤ d) (i : Fin k) : Fin d → ℝ :=
  Pi.single (Fin.castLE h i) 1

/-- The standard inclusion of the disk coordinate space into the ambient coordinate space. -/
noncomputable def diskEmbedding {k d : ℕ} (h : k ≤ d) (x : Fin k → ℝ) : Fin d → ℝ :=
  ∑ i, x i • tangentVector h i

/-- The scalar distributional derivative identity in disk coordinate i. -/
def IsWeakPartial {k : ℕ} (i : Fin k) (f df : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ φ : (Fin k → ℝ) → ℝ,
    ((ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ interior (closedDisk k)) →
      (∫ x, df x * φ x ∂(diskMeasure k)) =
        -(∫ x, f x * fderiv ℝ φ x (Pi.single i 1) ∂(diskMeasure k)))

/-- Scalar square integrability together with square integrability of every weak first partial. -/
def InW12 {k : ℕ} (f : (Fin k → ℝ) → ℝ) : Prop :=
  MemLp f 2 (diskMeasure k) ∧
    ∀ i : Fin k, ∃ df, MemLp df 2 (diskMeasure k) ∧ IsWeakPartial i f df

/-- The entries of J are the first weak partials of F, with one more square integrable derivative. -/
def HasW22Jacobian {k d : ℕ} (F : (Fin k → ℝ) → Fin d → ℝ)
    (J : (Fin k → ℝ) → Matrix (Fin d) (Fin k) ℝ) : Prop :=
  (∀ a, MemLp (fun x => F x a) 2 (diskMeasure k)) ∧
    ∀ a i, InW12 (fun x => J x a i) ∧ IsWeakPartial i (fun x => F x a) (fun x => J x a i)

/-- The g-orthogonal complement of the coordinate tangent space. -/
def IsNormal {k d : ℕ} (h : k ≤ d) (G : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    Prop :=
  ∀ i : Fin k, G.mulVec v (Fin.castLE h i) = 0

/-- Entrywise Sobolev regularity of an ambient linear map that vanishes on the disk tangent
space almost everywhere, representing a map defined on the normal bundle. -/
def IsW12NormalSection {k d : ℕ} (h : k ≤ d)
    (Q : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ a b, InW12 (fun x => Q x a b)) ∧
    ∀ᵐ x ∂(diskMeasure k), ∀ i : Fin k, (Q x).mulVec (tangentVector h i) = 0

/-- The direct sum of the tangent Jacobian and the given normal map preserves the metric and
orientation. Its ambient matrix is specified by its action on the two summands. -/
def IsPositiveIsometricSum {k d : ℕ} (h : k ≤ d) (G : Matrix (Fin d) (Fin d) ℝ)
    (J : Matrix (Fin d) (Fin k) ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ A : Matrix (Fin d) (Fin d) ℝ,
    (∀ i : Fin k, A.mulVec (tangentVector h i) = fun a => J a i) ∧
    (∀ v, (IsNormal h G v → A.mulVec v = Q.mulVec v)) ∧
    Aᵀ * A = G ∧ 0 < A.det

theorem main :
    ∀ (d : ℕ)
      (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
      (_ : ∀ a b, ContDiff ℝ ∞ (fun p => g p a b))
      (_ : ∀ p, (g p).PosDef)
      (k : ℕ) (hk : k < d)
      (F : (Fin k → ℝ) → Fin d → ℝ)
      (J : (Fin k → ℝ) → Matrix (Fin d) (Fin k) ℝ)
      (_ : HasW22Jacobian F J)
      (_ : ∀ᵐ x ∂(diskMeasure k),
        (J x)ᵀ * J x =
          (g (diskEmbedding hk.le x)).submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)),
      ∃ Q : (Fin k → ℝ) → Matrix (Fin d) (Fin d) ℝ,
        IsW12NormalSection hk.le Q ∧
          ∀ᵐ x ∂(diskMeasure k),
            IsPositiveIsometricSum hk.le (g (diskEmbedding hk.le x)) (J x) (Q x) := by sorry

end OMA.S_mo_286784
