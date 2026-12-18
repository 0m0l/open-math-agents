import Mathlib

/-!
Source: https://mathoverflow.net/questions/423060

The central question asks how the weight-`k` operator
`-y² (∂ₓ² + ∂ᵧ²) + iky ∂ₓ` comes from the Casimir on `GL₂⁺(ℝ)`.
The same central element works for all positive integral weights. For the unitary
weight convention and trivial positive scalar character, the lift is
`F(g) = (|ci+d|/(ci+d))^k f(g·i)`. It is left invariant for the given modular
group, has right `SO₂` type `e^(ikθ)`, and has the same absolute value as
the classical function at `g·i`. On the whole group the Casimir applied to
the lift is the lift of the weight-`k` Laplacian. In particular, the same
complex eigenvalue works on both sides. For the orthogonality question, the
product of a weight-`k` lift and the conjugate of a weight-zero lift has zero
average over every right rotation orbit. This is the fiberwise cancellation
in the invariant inner product on the square-integrable quotient space.

Real matrices of positive determinant are represented as an open subset of
the space of all real matrices. A function of the upper half-plane is represented
by an extension to `ℝ × ℝ`. All smoothness and all classical evaluations in
the claim concern only the open upper half-plane. Matrices with integer entries and determinant one
represent `SL₂(ℤ)`. Positive scalar matrices act trivially on the lift.
-/

namespace OMA.S_mo_423060

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise ContDiff

noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev CMat := Matrix (Fin 2) (Fin 2) ℂ
local instance : LieRing CMat := LieRing.ofAssociativeRing

abbrev U := UniversalEnvelopingAlgebra ℂ CMat
local instance : LieRing U := LieRing.ofAssociativeRing

def eMat {R : Type} [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]
def hMat {R : Type} [Ring R] : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]
def tMat {R : Type} [Ring R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

def gen : CMat →ₗ⁅ℂ⁆ U := UniversalEnvelopingAlgebra.ι ℂ

def casimir : U :=
  (-1 / 4 : ℂ) • (gen hMat * gen hMat) - gen eMat * gen eMat +
    gen eMat * gen tMat + (1 / 2 : ℂ) • gen hMat

def groupDomain : Set Mat := {g | 0 < g.det}
def planeDomain : Set (ℝ × ℝ) := {p | 0 < p.2}

def sectionMat (x y : ℝ) : Mat := !![y, x; 0, 1]
def rotation (θ : ℝ) : Mat := !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

def lower (g : Mat) (z : ℂ) : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)
def upper (g : Mat) (z : ℂ) : ℂ := (g 0 0 : ℂ) * z + (g 0 1 : ℂ)
def mobius (g : Mat) (z : ℂ) : ℂ := upper g z / lower g z
def pair (z : ℂ) : ℝ × ℝ := (z.re, z.im)
def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

def lift (k : ℕ) (f : (ℝ × ℝ) → ℂ) (g : Mat) : ℂ :=
  (phase (lower g Complex.I))⁻¹ ^ k * f (pair (mobius g Complex.I))

def integerModular (γ : Mat) : Prop :=
  γ.det = 1 ∧ ∀ i j, ∃ n : ℤ, γ i j = n

def weightLaw (k : ℕ) (f : (ℝ × ℝ) → ℂ) : Prop :=
  ∀ γ : Mat, integerModular γ → ∀ z : ℂ, 0 < z.im →
    f (pair (mobius γ z)) = phase (lower γ z) ^ k * f (pair z)

def dx (f : (ℝ × ℝ) → ℂ) (x y : ℝ) : ℂ := deriv (fun u => f (u, y)) x
def dy (f : (ℝ × ℝ) → ℂ) (x y : ℝ) : ℂ := deriv (fun v => f (x, v)) y

def laplacian (k : ℕ) (f : (ℝ × ℝ) → ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ)^2 * (deriv (fun u => dx f u y) x + deriv (fun v => dy f x v) y) +
    Complex.I * (k : ℂ) * (y : ℂ) * dx f x y

/-- The infinitesimal right translation along the tangent vector `g X`. -/
def rightDiff (X : Mat) (F : Mat → ℂ) (g : Mat) : ℂ :=
  fderiv ℝ F g (g * X)

/-- The differential action of the displayed polynomial in the Lie generators. -/
def casimirAction (F : Mat → ℂ) (g : Mat) : ℂ :=
  (-1 / 4 : ℝ) • rightDiff hMat (rightDiff hMat F) g -
    rightDiff eMat (rightDiff eMat F) g + rightDiff eMat (rightDiff tMat F) g +
    (1 / 2 : ℝ) • rightDiff hMat F g

theorem main :
    (∀ u : U, Commute casimir u) ∧
    ∀ (k : ℕ), 0 < k → ∀ (f : (ℝ × ℝ) → ℂ), ContDiffOn ℝ ∞ f planeDomain →
      ContDiffOn ℝ ∞ (lift k f) groupDomain ∧
      (∀ g : Mat, g ∈ groupDomain →
        ‖lift k f g‖ = ‖f (pair (mobius g Complex.I))‖) ∧
      (∀ g : Mat, g ∈ groupDomain → ∀ θ : ℝ,
        lift k f (g * rotation θ) =
          Complex.exp ((k : ℂ) * Complex.I * (θ : ℂ)) * lift k f g) ∧
      (∀ g : Mat, g ∈ groupDomain → ∀ r : ℝ, 0 < r →
        lift k f (r • g) = lift k f g) ∧
      (weightLaw k f ↔ ∀ γ : Mat, integerModular γ → ∀ g : Mat, g ∈ groupDomain →
        lift k f (γ * g) = lift k f g) ∧
      (∀ x y : ℝ, 0 < y →
        lift k f (sectionMat x y) = f (x, y) ∧
        casimirAction (lift k f) (sectionMat x y) = laplacian k f x y) ∧
      (∀ g : Mat, g ∈ groupDomain →
        casimirAction (lift k f) g = lift k (fun p => laplacian k f p.1 p.2) g) ∧
      (∀ eig : ℂ, (∀ x y : ℝ, 0 < y → laplacian k f x y = eig * f (x, y)) ↔
        ∀ g : Mat, g ∈ groupDomain → casimirAction (lift k f) g = eig * lift k f g) ∧
      (∀ (f₀ : (ℝ × ℝ) → ℂ) (g : Mat), g ∈ groupDomain →
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          lift k f (g * rotation θ) * star (lift 0 f₀ (g * rotation θ))) = 0) := by
  sorry

end

end OMA.S_mo_423060
