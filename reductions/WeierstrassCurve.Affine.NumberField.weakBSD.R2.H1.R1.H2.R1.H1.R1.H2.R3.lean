import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2
-- Credit: @AaronChapman

/-!
# Abel / partial-sum square-weight split of small-argument theta integrability

The triangle/Hasse majorant of `∑ a_n W(n x)` is not integrable on `(0, 1]`.
Abel summation against the log-gamma kernel upgrades a square-weight bound on the
coefficient partial sums `S_n = ∑_{k ≤ n} a_k` into that integrability: the kernel
has unit mass, so the integrated dilation differences scale like `1/n²`.

* `H1` is the arithmetic cancellation input (partial sums of `E.LFunction`).
* `H2` packages the Abel / kernel analysis for an arbitrary coefficient sequence.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3

open MeasureTheory Set

/-- Weighted `ℓ¹` bound on partial sums of the elliptic L-coefficients. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Summable (fun n : ℕ ↦
      ‖∑ k ∈ Finset.range (n + 1), (E.LFunction k : ℂ)‖ / ((n + 1 : ℝ) ^ 2))

/-- Abel / kernel analysis: a square-weight partial-sum bound implies small-`x`
integrability of the log-gamma theta profile, with no further elliptic input. -/
def H2 : Prop :=
  ∀ (m : ℕ) (a : ℕ → ℂ), a 0 = 0 →
    Summable (fun n : ℕ ↦
      ‖∑ k ∈ Finset.range (n + 1), a k‖ / ((n + 1 : ℝ) ^ 2)) →
    let W := fun x : ℝ ↦ ∫ u : Fin m → ℝ,
      Real.exp (-(x * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (W (n * x) : ℂ)) (Ioc 0 1)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro hPS hAbel K _ _ _ E _
  exact hAbel (Module.finrank ℚ K - 1) (fun n ↦ (E.LFunction n : ℂ)) (by simp) (hPS K E)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3
