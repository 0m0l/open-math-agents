import Mathlib

/-!
# An unsigned contour integral for transverse double points

Source: https://mathoverflow.net/questions/98575

For a regular closed plane curve with transverse double points and no triple
points, the number of distinct crossings equals a normalized integral over
ordered pairs of contour parameters. The cut and the diagonal are separated
from the crossing pairs by a positive margin. The normalized integral gives
the exact count for every sufficiently small Euclidean disk around the zero
chord.
-/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace OMA.S_mo_98575

abbrev Plane := ℝ × ℝ

def disk (r : ℝ) : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 < r ^ 2}

abbrev ParameterCircle := AddCircle (1 : ℝ)

def lift (γ : ParameterCircle → Plane) (t : ℝ) : Plane := γ (t : ParameterCircle)

def chord (γ : ParameterCircle → Plane) (p : Plane) : Plane := lift γ p.1 - lift γ p.2

def cross (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def doublePoints (γ : ParameterCircle → Plane) : Set Plane :=
  {x | ∃ s t : ParameterCircle, s ≠ t ∧ γ s = x ∧ γ t = x}

def window (a ε : ℝ) : Set Plane :=
  {p | a + ε ≤ p.1 ∧ p.2 ≤ a + 1 - ε ∧ p.1 + ε ≤ p.2}

def NoTriple (γ : ParameterCircle → Plane) : Prop :=
  ∀ s t u : ParameterCircle, s ≠ t → γ s = γ t → γ s = γ u → u = s ∨ u = t

def Transverse (γ : ParameterCircle → Plane) : Prop :=
  ∀ s t : ℝ, (s : ParameterCircle) ≠ (t : ParameterCircle) → lift γ s = lift γ t →
    cross (deriv (lift γ) s) (deriv (lift γ) t) ≠ 0


theorem main :
    ∀ γ : ParameterCircle → Plane, ContDiff ℝ 1 (lift γ) →
      (∀ t, deriv (lift γ) t ≠ 0) → Transverse γ → NoTriple γ →
        (doublePoints γ).Finite ∧
        ∃ a ε R : ℝ, 0 < ε ∧ 0 < R ∧
          ∀ r : ℝ, 0 < r → r ≤ R →
            (∫⁻ p in window a ε ∩ chord γ ⁻¹' disk r,
              ENNReal.ofReal |cross (deriv (lift γ) p.1) (deriv (lift γ) p.2)|) /
              volume (disk r) = ((doublePoints γ).ncard : ℝ≥0∞) := by
  sorry

end OMA.S_mo_98575
