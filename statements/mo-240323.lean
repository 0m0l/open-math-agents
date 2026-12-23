import Mathlib

/-!
# An explicit diffeomorphism of a Hilbert sphere with its square

Source https://mathoverflow.net/questions/240323 by Xiaoyang Chen.

Work in an arbitrary infinite-dimensional real Hilbert space. Give an
orthonormal sequence e and a continuous linear splitting of the hyperplane
normal to e₀ into two copies of itself, for example by interleaving a
Hilbert basis. We also prove that these input data exist.

On step n rotate in the plane spanned by e₂ₙ − e₂ₙ₊₂ and √2 e₂ₙ₊₁.
The angle is a smooth function of two invariants of the rotation. It
vanishes when the frozen projection is large or the signed sum of the
two even coordinates is small. The pole e₀ moves along the even sequence.
Away from the pole the forward products stabilize, and the reverse products
stabilize everywhere on the sphere. Thus the limits in the formulas are
locally finite computations. Follow the reverse product by stereographic
projection, split into two vectors, and invert this procedure separately
on each.

We give smooth ambient extensions at every relevant point in both
directions, which in particular give a diffeomorphism of the spheres.
-/

namespace OMA.S_mo_240323
open Filter
open scoped RealInnerProductSpace ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] (e : ℕ → E)

/-- At stage n every vector in frozen e (2*n) is fixed. -/
abbrev frozen (k : ℕ) := (Submodule.span ℝ (e '' Set.Ici k))ᗮ

def angle (n : ℕ) (x : E) :=
  Real.pi * Real.smoothTransition (4 * ⟪e (2*n) + e (2*n+2), x⟫ - 2) *
    Real.smoothTransition (1 - (n+1 : ℝ) * ‖(frozen e (2*n)).starProjection x‖^2)

def rotate (u v : E) (t : ℝ) (x : E) : E :=
  let p := ⟪u,x⟫
  let q := ⟪v,x⟫
  x + (((Real.cos t - 1)*p - Real.sin t*q)/2) • u +
    ((Real.sin t*p + (Real.cos t - 1)*q)/2) • v

def move (n : ℕ) (s : ℝ) (x : E) : E :=
  rotate (e (2*n) - e (2*n+2)) (Real.sqrt 2 • e (2*n+1)) (s * angle e n x) x

def run : ℕ → E → E
  | 0 => id
  | n+1 => move e n 1 ∘ run n

def undo : ℕ → E → E
  | 0 => id
  | n+1 => undo n ∘ move e n (-1)

def fill (x : E) := limUnder atTop (fun n => run e n x)
def delete (x : E) := limUnder atTop (fun n => undo e n x)

abbrev Plane := (ℝ ∙ e 0)ᗮ
abbrev Split := Plane e ≃L[ℝ] (Plane e × Plane e)

def flatten (x : E) : Plane e := stereoToFun (e 0) (delete e x)
def lift (w : Plane e) : E := fill e (stereoInvFunAux (e 0) w)

def separate (A : Split e) (x : E) : E × E :=
  (lift e (A (flatten e x)).1,lift e (A (flatten e x)).2)

def combine (A : Split e) (y : E × E) : E :=
  lift e (A.symm (flatten e y.1,flatten e y.2))

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E], ¬ FiniteDimensional ℝ E →
    (∃ e : ℕ → E, Orthonormal ℝ e ∧ Nonempty (Split e)) ∧
    ∀ e : ℕ → E, Orthonormal ℝ e → ∀ A : Split e,
      (∀ x, ‖x‖ = 1 →
        (∃ N, ∀ n ≥ N, undo e n x = delete e x) ∧
        (x ≠ e 0 → ∃ N, ∀ n ≥ N, run e n x = fill e x) ∧
        ‖(separate e A x).1‖ = 1 ∧ ‖(separate e A x).2‖ = 1 ∧
        combine e A (separate e A x) = x ∧ ContDiffAt ℝ ∞ (separate e A) x) ∧
      (∀ y : E × E, ‖y.1‖ = 1 → ‖y.2‖ = 1 → ‖combine e A y‖ = 1 ∧
        separate e A (combine e A y) = y ∧ ContDiffAt ℝ ∞ (combine e A) y) := by
  sorry

end
end OMA.S_mo_240323
