import Mathlib

/-!
# Closure of an embedded $C^1$ surface with continuously extending normal

Source: https://mathoverflow.net/questions/464331

We formalize the question asking whether, for an oriented embedded $C^1$ surface
`S ⊆ ℝ³` whose closure `closure S` is an embedded $C^0$ surface with boundary and
whose unit normal field `ν : S → ℝ³` extends continuously to `closure S`, it follows
that `closure S` is an embedded $C^1$ manifold with boundary.

Formalization notes:
- Ambient space is `EuclideanSpace ℝ (Fin 3)`.
- An embedded $C^1$ surface `S ⊆ ℝ³` is modeled by local $C^1$ coordinate charts
  `φ : U → ℝ³` from open sets `U ⊆ ℝ × ℝ` giving homeomorphisms `U ≃ₜ (W ∩ S)`
  with injective differential `fderiv ℝ φ x` everywhere on `U`.
- Orientation via `ν : S → ℝ³` requires `ν` to be continuous, unit-length, and
  orthogonal to `fderiv ℝ φ x v` for every tangent vector `v` and chart `φ`.
- Embedded $C^0$ (resp. $C^1$) manifolds with boundary in `ℝ³` are modeled by local
  homeomorphisms `U ∩ halfPlane ≃ₜ (W ∩ M)` where `halfPlane = ℝ × [0, ∞)` (and,
  in the $C^1$ case, `ContDiffWithinAt ℝ 1 φ (U ∩ halfPlane) x` with injective
  `fderivWithin ℝ φ (U ∩ halfPlane) x` at every point of `U ∩ halfPlane`).

The statement `main` captures the affirmative claim, which will be refuted in the
accompanying proof file (`OMA.disproof`).
-/

namespace OMA.S_mo_464331

/-- The closed upper half-plane `ℝ × [0, ∞)` serving as the local model with boundary. -/
def halfPlane : Set (ℝ × ℝ) := {q | 0 ≤ q.2}

/-- An embedded $C^1$ surface in `ℝ³` (without boundary): locally parameterized by
$C^1$ homeomorphisms onto open neighborhoods with injective differential. -/
def IsEmbeddedC1Surface (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ S, ∃ (U : Set (ℝ × ℝ)) (W : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (e : U ≃ₜ ↥(W ∩ S)),
    IsOpen U ∧ IsOpen W ∧ p ∈ W ∧
    (∀ x : U, (e x : EuclideanSpace ℝ (Fin 3)) = φ x.1) ∧
    ContDiffOn ℝ 1 φ U ∧
    ∀ x ∈ U, Function.Injective (fderiv ℝ φ x)

/-- An orientation of an embedded $C^1$ surface `S ⊆ ℝ³` by a continuous unit normal
vector field orthogonal to every local tangent plane. -/
def IsOrientedC1Surface (S : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : S → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsEmbeddedC1Surface S ∧
  Continuous ν ∧
  (∀ p : S, ‖ν p‖ = 1) ∧
  ∀ p : S, ∀ (U : Set (ℝ × ℝ)) (W : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
    IsOpen U → IsOpen W →
    (∃ e : U ≃ₜ ↥(W ∩ S), ∀ x : U, (e x : EuclideanSpace ℝ (Fin 3)) = φ x.1) →
    ContDiffOn ℝ 1 φ U →
    ∀ x ∈ U, φ x = p.1 → ∀ v : ℝ × ℝ, inner ℝ (ν p) (fderiv ℝ φ x v) = 0

/-- An embedded $C^0$ surface with boundary in `ℝ³`: every point has a relative
open neighborhood homeomorphic to an open neighborhood in `ℝ × [0, ∞)`. -/
def IsEmbeddedC0SurfaceWithBoundary (M : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ M, ∃ (U : Set (ℝ × ℝ)) (W : Set (EuclideanSpace ℝ (Fin 3)))
    (_ : ↥(U ∩ halfPlane) ≃ₜ ↥(W ∩ M)),
    IsOpen U ∧ IsOpen W ∧ p ∈ W

/-- An embedded $C^1$ manifold (surface) with boundary in `ℝ³`: every point admits
a local homeomorphism from an open neighborhood in `ℝ × [0, ∞)` that is $C^1$
within that neighborhood and has injective differential at every point. -/
def IsEmbeddedC1SurfaceWithBoundary (M : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ p ∈ M, ∃ (U : Set (ℝ × ℝ)) (W : Set (EuclideanSpace ℝ (Fin 3)))
    (φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (e : ↥(U ∩ halfPlane) ≃ₜ ↥(W ∩ M)),
    IsOpen U ∧ IsOpen W ∧ p ∈ W ∧
    (∀ x : ↥(U ∩ halfPlane), (e x : EuclideanSpace ℝ (Fin 3)) = φ x.1) ∧
    (∀ x ∈ U ∩ halfPlane,
      ContDiffWithinAt ℝ 1 φ (U ∩ halfPlane) x ∧
      Function.Injective (fderivWithin ℝ φ (U ∩ halfPlane) x))

/-- Candidate affirmative answer to the MathOverflow question: if `S ⊆ ℝ³` is a
connected oriented embedded $C^1$ surface whose closure is a $C^0$ surface with
boundary and whose unit normal extends continuously to `closure S`, then `closure S`
is an embedded $C^1$ surface with boundary. -/
theorem main :
    ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (ν : S → EuclideanSpace ℝ (Fin 3)),
      S.Nonempty →
      IsConnected S →
      IsOrientedC1Surface S ν →
      IsEmbeddedC0SurfaceWithBoundary (closure S) →
      (∃ νExt : closure S → EuclideanSpace ℝ (Fin 3),
        Continuous νExt ∧ ∀ p : S, νExt ⟨p.1, subset_closure p.2⟩ = ν p) →
      IsEmbeddedC1SurfaceWithBoundary (closure S) := by sorry

end OMA.S_mo_464331
