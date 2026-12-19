import Mathlib

/-!
# Transformation of Morse function in $\mathbb{CP}^n$ trough symplectomorphism

Source: https://mathoverflow.net/questions/438485
Credit: @bufoproover

Let n be a nonnegative integer, and equip complex projective n-space with the
standard Fubini–Study symplectic form. A function h on this space is height-like
if there is a differentiable function G from ℝ^(n+1) to ℝ whose only critical
point is the origin and such that h([z₀:…:zₙ]) = G(‖z₀‖,…,‖zₙ‖) for every
nonzero homogeneous coordinate vector z. The coordinates are indexed from 0
through n, and the defining equality is read literally for all representatives,
without a unit-length normalization.

Given a smooth Morse function f on complex projective n-space with exactly n+1
critical points, does there exist a symplectomorphism Φ of that space to itself
such that f ∘ Φ is height-like? The statement gives the conjectured affirmative
answer. Critical points are counted as points, not as critical values.

Smoothness, the vanishing differential, and the nondegeneracy of the Hessian at
critical points are expressed in the usual affine charts, where the selected
nonzero coordinate is set to 1. This choice is used only for the differential
geometry, not for the height-like condition. A solution Φ must be a smooth
bijection with smooth inverse and must pull back the Fubini–Study form to itself.
The form is expressed in affine coordinates using the standard Hermitian inner
product, with the normalization in which a projective line has area π.
-/

namespace OMA.S_mo_438485

open scoped ContDiff

abbrev CP (n : ℕ) := Projectivization ℂ (Fin (n + 1) → ℂ)

abbrev Affine {n : ℕ} (i : Fin (n + 1)) :=
  EuclideanSpace ℂ {j : Fin (n + 1) // j ≠ i}

noncomputable def affinePoint {n : ℕ} (i : Fin (n + 1)) (x : Affine i) : CP n := by
  let z : Fin (n + 1) → ℂ := fun j => if h : j = i then 1 else x.ofLp ⟨j, h⟩
  refine Projectivization.mk ℂ z ?_
  intro hz
  have hi := congrFun hz i
  change z i = (0 : ℂ) at hi
  simpa [z] using hi

noncomputable def fubiniStudy {n : ℕ} (i : Fin (n + 1)) (x u v : Affine i) : ℝ :=
  let a : ℂ := 1 + inner ℂ x x
  Complex.im ((a * inner ℂ u v - inner ℂ u x * inner ℂ x v) / (a * a))

def SmoothLocalExpression {n : ℕ} (φ : CP n → CP n) {i j : Fin (n + 1)}
    (x : Affine i) (F : Affine i → Affine j) : Prop :=
  ∃ U : Set (Affine i),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
      ∀ y ∈ U, φ (affinePoint i y) = affinePoint j (F y)

def IsSymplectomorphism {n : ℕ} (Φ : CP n ≃ CP n) : Prop :=
  (∀ (i : Fin (n + 1)) (x : Affine i),
    ∃ (j : Fin (n + 1)) (F : Affine i → Affine j),
      SmoothLocalExpression (fun p => Φ p) x F ∧
        ∀ u v : Affine i,
          fubiniStudy j (F x) (fderiv ℝ F x u) (fderiv ℝ F x v) =
            fubiniStudy i x u v) ∧
  (∀ (i : Fin (n + 1)) (x : Affine i),
    ∃ (j : Fin (n + 1)) (F : Affine i → Affine j),
      SmoothLocalExpression (fun p => Φ.symm p) x F)

def criticalPoints {n : ℕ} (f : CP n → ℝ) : Set (CP n) :=
  {p | ∃ (i : Fin (n + 1)) (x : Affine i),
    affinePoint i x = p ∧ fderiv ℝ (f ∘ affinePoint i) x = 0}

def IsMorse {n : ℕ} (f : CP n → ℝ) : Prop :=
  ∀ i : Fin (n + 1),
    ContDiff ℝ ∞ (f ∘ affinePoint i) ∧
      ∀ x : Affine i, fderiv ℝ (f ∘ affinePoint i) x = 0 →
        Function.Injective
          (fun v : Affine i => fderiv ℝ (fderiv ℝ (f ∘ affinePoint i)) x v)

def HeightLike {n : ℕ} (h : CP n → ℝ) : Prop :=
  ∃ G : (Fin (n + 1) → ℝ) → ℝ,
    Differentiable ℝ G ∧
      (∀ x, fderiv ℝ G x = 0 ↔ x = 0) ∧
      ∀ (z : Fin (n + 1) → ℂ) (hz : z ≠ 0),
        h (Projectivization.mk ℂ z hz) = G (fun j => ‖z j‖)

theorem main :
    ∀ (n : ℕ) (f : CP n → ℝ), IsMorse f →
      Nat.card ↥(criticalPoints f) = n + 1 →
      ∃ Φ : CP n ≃ CP n, IsSymplectomorphism Φ ∧ HeightLike (fun p => f (Φ p)) := by
  sorry

end OMA.S_mo_438485
