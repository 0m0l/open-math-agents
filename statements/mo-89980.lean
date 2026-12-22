import Mathlib

/-!
# Smooth convex domains with vanishing mean curvature variance and no ball limit

Source: https://mathoverflow.net/questions/89980
Credit: @Cameron-Lyons

We answer negatively in dimension four. We work in coordinates (z,x)
on ℝ × ℝ³. For an undilated body of revolution write |x|² ≤ Q(z),
with Q smooth, positive on (-a,a), simple zeros at the poles and
negative outside. The boundary is a smooth level surface even at the
poles. We dilate the whole body by a factor s.

For the parametrization (z, √Q(z) ω), ω on the unit two-sphere,
put W² = 4Q + (Q')². The surface density after integrating over
ω is 2π √Q W. The outward principal curvatures are 2/W (twice)
and (2(Q')² - 4QQ'')/W³. We use the sum convention. Dividing
by three changes the variance integral by a fixed factor only.
Under dilation area scales by s³ and curvature by 1/s, so the
integrated squared deviation from the surface mean scales by s.

The quantifiers let one take tolerance 1/n and slab radius n. Even
after arbitrary translations every fixed-radius ball then captures
asymptotically zero volume. In particular there is no limit ball.
-/

namespace OMA.S_mo_89980

open Set MeasureTheory
open scoped ContDiff Real Pointwise

noncomputable section

abbrev Space := ℝ × EuclideanSpace ℝ (Fin 3)

def solid (Q : ℝ → ℝ) : Set Space := {p | ‖p.2‖^2 ≤ Q p.1}

def smoothProfile (Q : ℝ → ℝ) (a : ℝ) : Prop :=
  0 < a ∧ ContDiff ℝ ∞ Q ∧
  (∀ z, 0 < Q z ↔ |z| < a) ∧ (∀ z, Q z = 0 ↔ |z| = a) ∧
  ∀ z, |z| = a → deriv Q z ≠ 0

def W (Q : ℝ → ℝ) (z : ℝ) := Real.sqrt (4 * Q z + (deriv Q z)^2)

def density (Q : ℝ → ℝ) (z : ℝ) := 2 * π * Real.sqrt (Q z) * W Q z

def curvature (Q : ℝ → ℝ) (z : ℝ) :=
  4 / W Q z + (2*(deriv Q z)^2 - 4*Q z*deriv (deriv Q) z) / (W Q z)^3

def mean (Q : ℝ → ℝ) (a : ℝ) :=
  (∫ z in (-a)..a, curvature Q z * density Q z) / (∫ z in (-a)..a, density Q z)

def deficit (Q : ℝ → ℝ) (a s : ℝ) :=
  s * ∫ z in (-a)..a, (curvature Q z - mean Q a)^2 * density Q z

theorem main : ∀ R ε : ℝ, 0 < R → 0 < ε →
    ∃ (Q : ℝ → ℝ) (a s : ℝ), smoothProfile Q a ∧ 0 < s ∧
      let Ω := s • solid Q
      IsCompact Ω ∧ Convex ℝ Ω ∧ SimplyConnectedSpace Ω ∧
      volume.real Ω = 1 ∧ deficit Q a s < ε ∧
      ∀ c : ℝ, volume.real (Ω ∩ {p | |p.1 - c| ≤ R}) < ε := by
  sorry

end

end OMA.S_mo_89980
