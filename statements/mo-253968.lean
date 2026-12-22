import Mathlib

/-!
# Trivializing degree-three cocycles on the circle by a Lie group extension

Source: https://mathoverflow.net/questions/253968

We use pointwise Borel inhomogeneous cochains with trivial coefficients in the
additive circle. The post supplies the computation that its third cohomology
is infinite cyclic. `CyclicThird` states the cyclicity part of that premise
directly in terms of cochains and coboundaries.
-/

namespace OMA.S_mo_253968

noncomputable section

abbrev Circle := AddCircle (1 : ℝ)

def BorelTwo {G : Type*} [MeasurableSpace G] (v : G → G → Circle) : Prop :=
  Measurable (fun p : G × G => v p.1 p.2)

def BorelThree {G : Type*} [MeasurableSpace G] (w : G → G → G → Circle) : Prop :=
  Measurable (fun p : G × G × G => w p.1 p.2.1 p.2.2)

def deltaTwo {G : Type*} [Add G] (v : G → G → Circle) (x y z : G) : Circle :=
  v y z - v (x + y) z + v x (y + z) - v x y

def IsThreeCocycle {G : Type*} [Add G] (w : G → G → G → Circle) : Prop :=
  ∀ x y z t, w y z t - w (x + y) z t + w x (y + z) t - w x y (z + t) +
    w x y z = 0

def CyclicThird : Prop :=
  ∃ g : Circle → Circle → Circle → Circle, BorelThree g ∧ IsThreeCocycle g ∧
    ∀ w : Circle → Circle → Circle → Circle, BorelThree w → IsThreeCocycle w →
      ∃ (k : ℤ) (v : Circle → Circle → Circle), BorelTwo v ∧
        ∀ x y z, w x y z = k • g x y z + deltaTwo v x y z

def project : ℝ →+ Circle := QuotientAddGroup.mk' _

/-- The circle has a nonzero class, and its real covering group kills every class
using the cyclicity supplied in the source. -/
theorem main :
    IsCoveringMap project ∧ Function.Surjective project ∧
    (∀ x : ℝ, project x = 0 ↔ ∃ m : ℤ, x = (m : ℝ)) ∧
    (∃ w : Circle → Circle → Circle → Circle, BorelThree w ∧ IsThreeCocycle w ∧
      ¬ ∃ v : Circle → Circle → Circle, BorelTwo v ∧
        ∀ x y z, w x y z = deltaTwo v x y z) ∧
    (CyclicThird → ∀ w : Circle → Circle → Circle → Circle, BorelThree w → IsThreeCocycle w →
      ∃ v : ℝ → ℝ → Circle, BorelTwo v ∧
        ∀ x y z, w (project x) (project y) (project z) = deltaTwo v x y z) := by
  sorry

end

end OMA.S_mo_253968
