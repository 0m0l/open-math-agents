import Mathlib

/-!
# MathOverflow 326846: Sharp area at fixed volume and bounded axial width

Source: https://mathoverflow.net/questions/326846/what-to-do-when-euler-lagrange-equation-is-highly-nonlinear-ode

An absolutely continuous nonnegative profile has endpoints zero on
([-a,a]). The normalized volume (v) and area (S) are the quantities
displayed in the question divided by (pi) and (2pi), respectively.
For volumes up to that of the largest sphere that fits, a sphere attains
the infimum. For larger volumes the infimum is given by one scalar
equation and quadratures, and is approached by admissible profiles.
-/

namespace OMA.S_mo_326846

open MeasureTheory Set
open scoped Interval

def Admissible (a v : ℝ) (y : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval y (-a) a ∧ y (-a) = 0 ∧ y a = 0 ∧
    (∀ x ∈ Icc (-a) a, 0 ≤ y x) ∧ (∫ x in -a..a, y x ^ 2) = v

noncomputable def area (a : ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ x in -a..a, y x * Real.sqrt (1 + deriv y x ^ 2)

def IsAreaInfimum (a v B : ℝ) : Prop :=
  (∀ y, Admissible a v y → B ≤ area a y) ∧
    ∀ ε > 0, ∃ y, Admissible a v y ∧ area a y < B + ε

noncomputable def p (l u : ℝ) : ℝ := max (1 - l + l * u ^ 2) 0

noncomputable def J (l : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, Real.sqrt (u ^ 2 - p l u ^ 2)

noncomputable def K (l z : ℝ) : ℝ :=
  (1 - z ^ 2) / (l * (Real.sqrt (1 - z ^ 2 / l) * Real.sqrt (2 - 1 / l - z ^ 2)))

noncomputable def L (l : ℝ) : ℝ := ∫ z in (0 : ℝ)..1, K l z

noncomputable def M (l : ℝ) : ℝ := ∫ z in (0 : ℝ)..1, (1 - z ^ 2 / l) * K l z

noncomputable def B (a v l r : ℝ) : ℝ :=
  l * v / r + (2 * a) * r * (1 - l) + 2 * r ^ 2 * J l

theorem main : ∀ a v : ℝ, 0 < a →
    (v = 0 → IsAreaInfimum a v 0 ∧ ∃ y, Admissible a v y ∧ area a y = 0) ∧
    (0 < v → v ≤ 4 * a ^ 3 / 3 →
      ∃ r > 0, r ≤ a ∧ v = 4 * r ^ 3 / 3 ∧ IsAreaInfimum a v (2 * r ^ 2) ∧
        ∃ y, Admissible a v y ∧ area a y = 2 * r ^ 2) ∧
    (4 * a ^ 3 / 3 < v →
      ∃ l r, 1 < l ∧ 0 < r ∧ a = r * L l ∧ v = 2 * r ^ 3 * M l ∧
        IsAreaInfimum a v (B a v l r) ∧ ∀ y, Admissible a v y → B a v l r < area a y) := by
  sorry

end OMA.S_mo_326846
