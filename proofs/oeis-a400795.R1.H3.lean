import OMAReductions.R_oeis_a400795_R1

open OMA.S_oeis_a400795

theorem OMA.solution : OMA.R_oeis_a400795_R1.H3 := by
  intro n q hq hq2 hqn hdvd hcop
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by nlinarith
  have hdiv : (n + 1) / q = k := by
    rw [hk, Nat.mul_div_cancel_left k hq.pos]
  rw [hdiv]
  refine ⟨by omega, by omega, ?_⟩
  unfold triangleCount
  have hq1 : 1 ≤ q := by omega
  have hk1 : 1 ≤ 2 * k := by omega
  have hgcd : Nat.gcd (q - 1) (2 * k - 1) = 1 := by
    have h2n : 2 * n + 1 = (q - 1) * (2 * k) + (2 * k - 1) := by
      zify [hq1, hk1] at hk ⊢
      linarith
    have h1 : Nat.gcd (q - 1) (2 * n + 1) = Nat.gcd (q - 1) (2 * k - 1) := by
      rw [h2n, Nat.gcd_mul_left_add_right]
    rw [← h1]
    exact hcop
  rw [hgcd]
  have h1 : 1 ≤ (q - 1) * (2 * k - 1) + (q - 1) + (2 * k - 1) := by omega
  have hprod : (q - 1) * (2 * k - 1) + (q - 1) + (2 * k - 1) - 1 = 2 * n := by
    zify [hq1, hk1, h1] at hk ⊢
    linarith
  rw [hprod]
  omega
