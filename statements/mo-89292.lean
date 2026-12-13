import Mathlib

/-!
# A uniformly elliptic Dirac problem without a logarithmic leading coefficient

Source: https://mathoverflow.net/questions/89292/

The first question has a negative answer for a constant logarithmic leading
coefficient. On the two-dimensional unit disk, the coefficient depends only
on the solution value. The weak gradient is specified by its two Cartesian
partial derivatives, and the divergence equation has mass −2π at the origin.
For every constant multiple of the Laplace fundamental solution, the
difference is unbounded on every punctured disk about the origin.
-/

open MeasureTheory Set
open scoped ContDiff Topology

namespace OMA.S_mo_89292

noncomputable def logProfile (r : ℝ) : ℝ := -Real.log r

noncomputable def radius (x : ℝ × ℝ) : ℝ := Real.sqrt (x.1 ^ 2 + x.2 ^ 2)

def disk : Set (ℝ × ℝ) := {x | radius x < 1}

def axis (b : Bool) : ℝ × ℝ := if b then (0, 1) else (1, 0)

def component (b : Bool) (v : ℝ × ℝ) : ℝ := if b then v.2 else v.1

theorem main :
    ∃ (a : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ × ℝ),
      ContDiff ℝ ∞ a ∧
      (∀ k : ℕ, ∃ C : ℝ, ∀ t : ℝ, |iteratedDeriv k a t| ≤ C) ∧
      (∀ t : ℝ, 1 ≤ a t ∧ a t ≤ 5) ∧
      IntegrableOn u disk ∧ IntegrableOn g disk ∧
      (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ disk →
        ∀ b : Bool,
          (∫ x in disk, u x * fderiv ℝ φ x (axis b) + component b (g x) * φ x) = 0) ∧
      (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ disk →
        (∫ x in disk, -a (u x) * fderiv ℝ φ x (g x)) = (-2 * Real.pi) * φ (0, 0)) ∧
      (∀ (c M ε : ℝ), 0 < ε → ∃ x : ℝ × ℝ,
        0 < radius x ∧ radius x < min ε 1 ∧
        logProfile (radius x) / 8 ≤ |u x - c * logProfile (radius x)| ∧
        M < |u x - c * logProfile (radius x)|) := by
  sorry

end OMA.S_mo_89292
