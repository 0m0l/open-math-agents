import Mathlib

/-!
# Critical elliptic equation and the dilation mode

MathOverflow question by Craig
https://mathoverflow.net/questions/137095

For the positive radial solution of the critical equation on Euclidean space
with maximum at the origin and value one there, the dilation derivative at
scale one does not belong to the real span of the coordinate derivatives.
Craig explicitly asks whether this derivative is a linear combination of the
others and clarifies in a comment that the family is obtained by dilating w.

The critical exponent in the opening sentence is used in dimensions N ≥ 3.
The equation in that sentence is read pointwise for a twice continuously
differentiable solution. Coordinates are indexed by Fin N, and radiality
means equality of values at points with equal squared Euclidean radius, as
in the assumption that the solution is radial about the origin. The scale
convention is wλ(x) = λ^((N−2)/2) w(λ x), from the scale invariance and the
clarification that wλ is a dilated version of w with w₁ = w.

Numerical controls used the normalized radial profile in dimensions 3, 4,
and 5. Central differences with step 10⁻⁵ at the origin agreed with zero
for the coordinate derivatives and with (N−2)/2 to within 10⁻⁹ for the
scale derivative.

Not stated here: the full kernel description, for which the operator domain
is unspecified, and the later uniform estimate on projected bubbles, for
which the spaces and complements are left unspecified.
-/

namespace OMA.S_mo_137095

noncomputable section

open scoped BigOperators

abbrev Point (N : ℕ) := Fin N → ℝ

def radial {N : ℕ} (w : Point N → ℝ) : Prop :=
  ∀ x y, (∑ i, (x i) ^ 2) = (∑ i, (y i) ^ 2) → w x = w y

def coordinateDeriv {N : ℕ} (i : Fin N) (w : Point N → ℝ) (x : Point N) : ℝ :=
  deriv (fun t : ℝ => w (x + t • Pi.single i (1 : ℝ))) 0

def laplacian {N : ℕ} (w : Point N → ℝ) (x : Point N) : ℝ :=
  ∑ i, coordinateDeriv i (coordinateDeriv i w) x

def criticalExponent (N : ℕ) : ℝ :=
  ((N : ℝ) + 2) / ((N : ℝ) - 2)

def dilated {N : ℕ} (w : Point N → ℝ) (scale : ℝ) (x : Point N) : ℝ :=
  Real.rpow scale (((N : ℝ) - 2) / 2) * w (scale • x)

def dilationMode {N : ℕ} (w : Point N → ℝ) (x : Point N) : ℝ :=
  deriv (fun scale : ℝ => dilated w scale x) 1

theorem main :
    ∀ (N : ℕ) (w : Point N → ℝ),
      3 ≤ N →
      ContDiff ℝ 2 w →
      (∀ x, 0 < w x) →
      radial w →
      (∀ x, w x ≤ w 0) →
      w 0 = 1 →
      (∀ x, -laplacian w x = Real.rpow (w x) (criticalExponent N)) →
      dilationMode w ∉ Submodule.span ℝ (Set.range (fun i : Fin N => coordinateDeriv i w)) := by
  sorry

end

end OMA.S_mo_137095
