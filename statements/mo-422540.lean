import Mathlib

/-!
# Continuity of the Radon transform with respect to the angle

Source: https://mathoverflow.net/questions/422540
Compact-support answer: https://mathoverflow.net/a/422648

For a real function on ℝⁿ, the Radon transform at a unit normal w and a real offset b
integrates the function over the hyperplane ⟨w,x⟩ = b with its Euclidean area measure.
Translation by b • w identifies this hyperplane isometrically with wᗮ. The volume on
wᗮ is normalized by an orthonormal basis and thus gives the stated area measure.

A continuous compactly supported function has an integrable restriction to every
hyperplane and its Radon transform is jointly continuous in (w,b), as in the answer.
For a continuous nonnegative function with integrable slices, there is also an exact
condition at each fixed b: the integral outside the ball of radius r centered at b • w
tends to zero as r grows, locally uniformly in the unit normal w. The tail is written
as the full integral minus its truncation. This criterion applies in particular to
continuous probability densities with integrable slices.
-/

namespace OMA.S_mo_422540

open MeasureTheory Metric

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev UnitNormal (n : ℕ) := {w : Euc n // ‖w‖ = 1}

/-- The linear hyperplane through the origin with normal w. -/
noncomputable abbrev NormalSpace {n : ℕ} (w : UnitNormal n) : Submodule ℝ (Euc n) :=
  (ℝ ∙ (w : Euc n))ᗮ

/-- Isometric parametrization of the hyperplane with unit normal w and offset b. -/
noncomputable def slice {n : ℕ} (w : UnitNormal n) (b : ℝ) (x : NormalSpace w) : Euc n :=
  b • (w : Euc n) + (x : Euc n)

/-- Integral with respect to Euclidean area on the hyperplane. -/
noncomputable def radon {n : ℕ} (f : Euc n → ℝ) (w : UnitNormal n) (b : ℝ) : ℝ :=
  ∫ x : NormalSpace w, f (slice w b x)

/-- Integral over the part of the hyperplane within distance r of b • w. -/
noncomputable def radonWithin {n : ℕ} (f : Euc n → ℝ) (w : UnitNormal n) (b : ℝ)
    (r : ℕ) : ℝ :=
  ∫ x in closedBall (0 : NormalSpace w) (r : ℝ), f (slice w b x)

/-- The slice tails vanish locally uniformly in the unit normal at offset b. -/
def LocallyUniformTails {n : ℕ} (f : Euc n → ℝ) (b : ℝ) : Prop :=
  ∀ w₀ : UnitNormal n, ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∃ U : Set (UnitNormal n), U ∈ nhds w₀ ∧
      ∀ w ∈ U, ∀ r : ℕ, N ≤ r → |radon f w b - radonWithin f w b r| < ε

theorem main :
    (∀ (n : ℕ) (f : Euc n → ℝ), Continuous f → HasCompactSupport f →
      (∀ (w : UnitNormal n) (b : ℝ), Integrable (fun x => f (slice w b x))) ∧
      Continuous (fun p : UnitNormal n × ℝ => radon f p.1 p.2)) ∧
    (∀ (n : ℕ) (f : Euc n → ℝ), Continuous f → (∀ x, 0 ≤ f x) → ∀ b : ℝ,
      (∀ w : UnitNormal n, Integrable (fun x => f (slice w b x))) →
      (Continuous (fun w : UnitNormal n => radon f w b) ↔ LocallyUniformTails f b)) := by
  sorry

end OMA.S_mo_422540
