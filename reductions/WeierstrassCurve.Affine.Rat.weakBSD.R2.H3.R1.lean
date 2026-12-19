import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R2.H3
-- Credit: @perturbedmuffin

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2 MeasureTheory Set

/-- The rank upper bound in the Gross–Zagier–Kolyvagin theorem
for analytic rank zero or one. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → ∀ j : ℕ, j ≤ 1 →
    analyticOrderAt L 1 = j → Module.finrank ℤ E.Point ≤ j

/-- For higher finite analytic rank j, the parity of the tested moment
allows an upper bound of j + 1 on the Mordell–Weil rank. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasAnalyticContinuation E L → ∀ j : ℕ, 2 ≤ j →
    analyticOrderAt L 1 = j → Module.finrank ℤ E.Point ≤ j + 1

lemma two_le_gap_of_sign_eq {n r : ℕ} (hnr : n < r)
    (hs : (-1 : ℂ) ^ n = (-1 : ℂ) ^ r) : n + 2 ≤ r := by
  have hne : r ≠ n + 1 := by
    intro hr
    rw [hr, pow_succ, mul_neg_one] at hs
    exact (pow_ne_zero n (show (-1 : ℂ) ≠ 0 by norm_num))
      (by linear_combination (1 / 2 : ℂ) * hs)
  omega

lemma nonzero_deriv_of_compatible_nonzero_tail {P : WeakFEPair ℂ}
    (hP : IsStrongFEPair P) (hk : P.k = 2) (hSelf : P.g = P.f)
    (n : ℕ) (hs : P.ε = (-1 : ℂ) ^ n)
    (htail : (∫ t in Ioi (1 : ℝ), Real.log t ^ n • P.f t) ≠ 0) :
    iteratedDeriv n P.Λ 1 ≠ 0 := by
  have hc : P.ε * (-1 : ℂ) ^ n = 1 := by
    rw [hs, ← mul_pow]
    norm_num
  rw [central_derivative_eq_tail_logMoment hP hk hSelf, hc]
  exact mul_ne_zero (by norm_num) htail

lemma order_bounded_by_completed_derivative {C L : ℂ → ℂ} {n : ℕ}
    (hC : AnalyticAt ℂ C 1) (hC1 : C 1 ≠ 0) (hL : AnalyticAt ℂ L 1)
    (hn : iteratedDeriv n (C * L) 1 ≠ 0) :
    ∃ j : ℕ, analyticOrderAt L 1 = j ∧ j ≤ n := by
  classical
  have hex : ∃ j : ℕ, iteratedDeriv j (C * L) 1 ≠ 0 := ⟨n, hn⟩
  refine ⟨Nat.find hex, ?_, Nat.find_min' hex hn⟩
  have hOrder := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hC.mul hL)).mpr
    (And.intro (fun k hk ↦ not_ne_iff.mp (Nat.find_min hex hk)) (Nat.find_spec hex))
  rwa [analyticOrderAt_mul hC hL, hC.analyticOrderAt_eq_zero.mpr hC1, zero_add] at hOrder

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H3 := by
  intro hLow hHigh E hE N L P _ hL hP hk hSelf hComplete hSign n hn hParity
  by_contra hTail
  have hDeriv := nonzero_deriv_of_compatible_nonzero_tail hP hk hSelf n
    (hSign.trans hParity.symm) hTail
  rw [hComplete] at hDeriv
  obtain ⟨j, hj, hjn⟩ := order_bounded_by_completed_derivative
    (ellipticCompletionFactor_analyticAt_one N) (ellipticCompletionFactor_one_ne_zero N)
    (hL.1 1) hDeriv
  have hGap := two_le_gap_of_sign_eq hn hParity
  by_cases hjSmall : j ≤ 1
  · have hr := hLow E L hL j hjSmall hj
    omega
  · have hr := hHigh E L hL j (by omega) hj
    omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1
