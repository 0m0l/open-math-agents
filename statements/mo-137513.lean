import Mathlib

/-!
# Orbit Fourier transform for a principal étale groupoid

Source: https://mathoverflow.net/questions/137513

A principal groupoid has at most one arrow between two units. Its arrows can
therefore be labeled by pairs of related units, with composition given by
`(x, y) (y, z) = (x, z)`. The arrow topology can be finer than the subspace
topology on pairs. The open bisection hypothesis below is the part of étaleness
needed for the construction.

The Fourier transform is the integrated orbit representation on finitely
supported vectors. It is block diagonal by orbit. Its matrix coefficients
recover the input function, its operator product represents convolution, and
arrow reversal with conjugation gives the adjoint for the usual inner product
on these vectors. The uniform squared-norm estimate yields a unique bounded
extension to the Hilbert completion and applies to infinite orbits as well.
-/

open Set

namespace OMA.S_mo_137513

noncomputable section

/-- Arrows, with range the first coordinate and source the second coordinate. -/
abbrev Arrow {X : Type*} (R : Setoid X) := {p : X × X // R.r p.1 p.2}

/-- Extend an arrow function by zero on pairs from distinct orbits. -/
def kernel {X : Type*} {R : Setoid X} (f : Arrow R → ℂ) (x y : X) : ℂ := by
  classical
  exact if h : R.r x y then f ⟨(x, y), h⟩ else 0

/-- Counting convolution on composable arrows. -/
def convolution {X : Type*} {R : Setoid X} (f g : Arrow R → ℂ) : Arrow R → ℂ :=
  fun a => ∑' y, kernel f a.val.1 y * kernel g y a.val.2

/-- The involution of the groupoid convolution algebra. -/
def involution {X : Type*} {R : Setoid X} (f : Arrow R → ℂ) : Arrow R → ℂ :=
  fun a => star (f ⟨(a.val.2, a.val.1), R.symm a.property⟩)

/-- The usual inner product, conjugate linear in the first variable. -/
def pairing {X : Type*} (v w : X →₀ ℂ) : ℂ :=
  v.sum (fun x c => star c * w x)

/-- Squared Hilbert norm on the finitely supported orbit vectors. -/
def energy {X : Type*} (v : X →₀ ℂ) : ℝ :=
  v.sum (fun _ c => ‖c‖ ^ 2)

/-- The operator has the prescribed matrix coefficients on the orbit basis. -/
def Represents {X : Type*} {R : Setoid X} (f : Arrow R → ℂ)
    (A : Module.End ℂ (X →₀ ℂ)) : Prop :=
  ∀ x y, A (Finsupp.single y 1) x = kernel f x y

theorem main :
    ∀ {X : Type} (R : Setoid X) [TopologicalSpace (Arrow R)],
      (∀ a : Arrow R, ∃ U : Set (Arrow R), IsOpen U ∧ a ∈ U ∧
        InjOn (fun b => b.val.1) U ∧ InjOn (fun b => b.val.2) U) →
      (∀ f : Arrow R → ℂ, Continuous f → HasCompactSupport f →
        (∃! A, Represents f A) ∧
        (∃! B, Represents (involution f) B) ∧
        (∃ C : ℝ, 0 ≤ C ∧ ∀ A : Module.End ℂ (X →₀ ℂ), Represents f A →
          ∀ v, energy (A v) ≤ C ^ 2 * energy v)) ∧
      (∀ f g : Arrow R → ℂ, ∀ A B : Module.End ℂ (X →₀ ℂ),
        Represents f A → Represents g B → Represents (convolution f g) (A.comp B)) ∧
      (∀ f : Arrow R → ℂ, ∀ A B : Module.End ℂ (X →₀ ℂ),
        Represents f A → Represents (involution f) B →
        ∀ v w, pairing v (A w) = pairing (B v) w) ∧
      (∀ f g : Arrow R → ℂ, ∀ A : Module.End ℂ (X →₀ ℂ),
        Represents f A → Represents g A → f = g) := by sorry

end

end OMA.S_mo_137513
