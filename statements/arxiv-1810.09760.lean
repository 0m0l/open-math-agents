import Mathlib

/-!
# Local curvature estimates for the Ricci-harmonic flow: the constant C(n,r)

Source: https://arxiv.org/abs/1810.09760
Credit: @pankajarm

Yi Li, Local curvature estimates for the Ricci-harmonic flow, Section 2, the constant
C(n,r) in the volume comparison step and the bound (2.21).

What is stated: with K' = D/((n-1) r^2), the ratio C(n,r) of the integrals of
sinh(sqrt(K') t)/sqrt(K') over [0,r] and [0,r/2] equals e^y + 2 + e^(-y) with
y = sqrt(K') r/2, and C(n,r) is at most 3 + exp(sqrt(D/(4(n-1)))), for n at least 2,
D and r positive.

Asks left out: the curvature estimates themselves (geometric content of the paper).
-/

namespace OMA.S_arxiv_1810_09760

/-- The constant K' = D / ((n - 1) r^2) of the paper. -/
noncomputable def Kp (n : ℕ) (D r : ℝ) : ℝ := D / (((n : ℝ) - 1) * r ^ 2)

/-- The quantity C(n, r) of the paper: a ratio of two integrals of sinh(√K' t)/√K'. -/
noncomputable def Cnr (n : ℕ) (D r : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..r, Real.sinh (Real.sqrt (Kp n D r) * t) / Real.sqrt (Kp n D r)) /
    (∫ t in (0 : ℝ)..(r / 2), Real.sinh (Real.sqrt (Kp n D r) * t) / Real.sqrt (Kp n D r))

theorem main : ∀ (n : ℕ) (D r : ℝ), 2 ≤ n → 0 < D → 0 < r →
    Cnr n D r = Real.exp (Real.sqrt (Kp n D r) * r / 2) + 2
      + Real.exp (-(Real.sqrt (Kp n D r) * r / 2)) ∧
    Cnr n D r ≤ 3 + Real.exp (Real.sqrt (D / (4 * ((n : ℝ) - 1)))) := by sorry

end OMA.S_arxiv_1810_09760
