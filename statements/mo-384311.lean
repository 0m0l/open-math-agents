import Mathlib

/-!
Source: https://mathoverflow.net/questions/384311

For a circle embedded in a spin manifold, the induced class in `Ω₁^Spin` can change
when the normal framing changes in dimension at least three, including every
dimension at least four. In dimension two the oriented normal line has a
unique orthonormal framing. Reversing the circle orientation preserves the class
when the normal framing is transported by a fixed reflection. The reflection
keeps the combined tangent and normal frame positively oriented.

We use the cut-circle description of the restriction to the embedded circle.
Choose a reference unit tangent and an orthonormal normal framing. This
trivializes the oriented ambient frame bundle on the circle. Over the cut
interval the spin lift of this reference frame trivializes the spin bundle.
Its gluing at the cut is one of the two central signs. Every spin structure
along the circle has this description. Normal trivializations can be
orthonormalized without changing their induced spin class.

In these coordinates a change of full frame is a loop in SO(n), described by
any interval lift in Spin(n). Lifts of the same frame agree up to pointwise
sign, by the identification of SO(n) with Spin(n) modulo its central signs.
The frame is adapted to the chosen circle orientation if it sends the first
unit basis vector to itself or its negative as required. For the Euclidean
Clifford algebra, continuity can be tested by real linear functionals.

The induced spin structure on the circle is the double cover of the circle
obtained by pulling back the ambient spin cover along the adapted frame.
Its class in `Ω₁^Spin ≃ ℤ/2` is 1 if its lift closes after ambient gluing
(the disconnected, nonbounding spin cover), and 0 otherwise (the connected,
bounding spin cover). The first conjunct verifies independence of the lift.
-/

namespace OMA.S_mo_384311

/-- Negative Euclidean quadratic form, so unit coordinate vectors square to -1. -/
noncomputable def euclideanForm (d : ℕ) : QuadraticForm ℝ (Fin d → ℝ) :=
  -∑ i : Fin d, QuadraticMap.proj i i

abbrev Cl (d : ℕ) := CliffordAlgebra (euclideanForm d)

noncomputable def axis {d : ℕ} (i : Fin d) : Cl d :=
  CliffordAlgebra.ι (euclideanForm d) (Pi.single i 1)

/-- A lift of a loop of full frames to the spin group over the cut interval. -/
structure FrameLoop (d : ℕ) where
  lift : unitInterval → Cl d
  spin : ∀ t, lift t ∈ spinGroup (euclideanForm d)
  continuous : ∀ L : Cl d →ₗ[ℝ] ℝ, Continuous (fun t => L (lift t))
  closes : lift 1 = lift 0 ∨ lift 1 = -lift 0

/-- Equality of the frame loops projected to SO(d). -/
def SameFrames {d : ℕ} (f g : FrameLoop d) : Prop :=
  ∀ t, g.lift t = f.lift t ∨ g.lift t = -f.lift t

/-- Conjugation by the lift sends the reference tangent to the specified direction. -/
def Adapted {n : ℕ} (reverse : Bool) (f : FrameLoop (n + 2)) : Prop :=
  ∀ t, f.lift t * axis 0 = (if reverse then -axis 0 else axis 0) * f.lift t

/-- Spin bordism class of the induced spin cover, in the two-element group. -/
noncomputable def inducedClass {d : ℕ} (ambientNegative : Bool) (f : FrameLoop d) :
    ZMod 2 := by
  classical
  exact if f.lift 1 = (if ambientNegative then -f.lift 0 else f.lift 0) then 1 else 0

/-- A spin lift of simultaneous reflection of the tangent and the first normal. -/
noncomputable def tangentReflection (n : ℕ) : Cl (n + 2) :=
  axis 0 * axis 1

theorem main :
    ∀ (n : ℕ) (ambientNegative : Bool),
      (∀ f g : FrameLoop (n + 2), SameFrames f g →
        inducedClass ambientNegative f = inducedClass ambientNegative g) ∧
      (∀ (reverse : Bool) (f : FrameLoop (n + 2)), Adapted reverse f →
        ∃ g : FrameLoop (n + 2),
          (∀ t, g.lift t = f.lift t * tangentReflection n) ∧
          Adapted (!reverse) g ∧ inducedClass ambientNegative g = inducedClass ambientNegative f) ∧
      (0 < n → ∀ (reverse : Bool) (f : FrameLoop (n + 2)), Adapted reverse f →
        ∃ g : FrameLoop (n + 2), Adapted reverse g ∧
          inducedClass ambientNegative g ≠ inducedClass ambientNegative f) ∧
      (n = 0 → ∀ (reverse : Bool) (f g : FrameLoop (n + 2)),
        Adapted reverse f → Adapted reverse g →
        inducedClass ambientNegative f = inducedClass ambientNegative g) := by
  sorry

end OMA.S_mo_384311
