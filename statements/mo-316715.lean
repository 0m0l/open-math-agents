import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MO 316715. The fibres need not be homotopy equivalent

In P² take seven fixed lines Y = iX + i²Z, 0 ≤ i < 7,
and X = (2t-1) Z. Form the double plane by adjoining the square
root of the product of these eight equations, a section of O(8).
Restrict the parameter to the unit disk. This relative Spec has
algebra O ⊕ O(-4), finite locally free over P² × disk, hence is
projective and flat over the disk. Each branch divisor is reduced,
so the cover is integral. All slopes are distinct, including the
vertical direction. We show below that no three fixed lines meet.
Thus each branch point has at most three distinct transverse lines:
the local cover is smooth, A₁ or D₄ (remove a unit by an analytic
square root). In particular singularities are canonical. The double
cover formula gives K = pullback of O(4-3), ample.

Use the usual constructible Euler characteristic on the plane,
whose points we write in the affine chart plus directions at infinity.
Only additivity, χ(P¹)=2, χ(P²)=3 and the value on finite sets are
needed. The final input expresses Euler characteristic of the compact
double plane by stratification: one copy over the branch and an
unramified two-sheeted cover of its complement. These standard laws
are uniform in t. We calculate the actual intersection sets and the
change in the alternating sum of rational Betti numbers.
-/

namespace OMA.S_mo_316715

noncomputable section

abbrev Plane := (ℂ × ℂ) ⊕ Option ℂ

def fixedLine (i : ℕ) : Set Plane
  | .inl (x, y) => y = i * x + (i : ℂ)^2
  | .inr d => d = some (i : ℂ)

def fixed : Set Plane := {p | ∃ i : ℕ, i < 7 ∧ p ∈ fixedLine i}

def moving (t : ℂ) : Set Plane
  | .inl (x, _) => x = 2*t-1
  | .inr d => d = none

def branch (t : ℂ) := fixed ∪ moving t

def euler (b : ℂ → ℕ → ℤ) (t : ℂ) :=
  b t 0 - b t 1 + b t 2 - b t 3 + b t 4

theorem main :
    (∀ (p : Plane) (i j k : ℕ), p ∈ fixedLine i → p ∈ fixedLine j →
      p ∈ fixedLine k → i = j ∨ i = k ∨ j = k) ∧
    ‖(0 : ℂ)‖ < 1 ∧ ‖(1 : ℂ) / 2‖ < 1 ∧
    ∀ (χ : Set Plane → ℤ) (b : ℂ → ℕ → ℤ),
    (∀ s : Finset Plane, χ (s : Set Plane) = s.card) →
    (∀ t, χ (moving t) = 2) →
    (∀ t, χ (branch t) + χ (fixed ∩ moving t) = χ fixed + χ (moving t)) →
    (∀ t, χ (branch t) + χ (branch t)ᶜ = 3) →
    (∀ t, euler b t = χ (branch t) + 2 * χ (branch t)ᶜ) →
    euler b (1/2) = euler b 0 + 1 ∧ ¬ ∀ i, b (1/2) i = b 0 i := by
  sorry

end

end OMA.S_mo_316715
