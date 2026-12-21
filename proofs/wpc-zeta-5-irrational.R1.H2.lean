import OMAReductions.R_wpc_zeta_5_irrational_R1

-- Step wpc-zeta-5-irrational.R1.H2: hypothesis H2 of reduction wpc-zeta-5-irrational.R1
-- Credit: @semyonfox
-- H2 := Transcendental ℚ (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5) →     Irrational (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5)

/-!
# A transcendental value of zeta(5) is irrational

A rational number `q` is a root of the nonzero polynomial `X - C q` over `ℚ`, so it is
algebraic. Hence a real number that is transcendental over `ℚ` is irrational. Mathlib records
this as `Transcendental.irrational`, and the reduction wpc-zeta-5-irrational.R1
already proves the step the same way in its lemma `transfer_is_proved`.
-/

theorem OMA.solution : OMA.R_wpc_zeta_5_irrational_R1.H2 := by
  intro ht
  exact ht.irrational
