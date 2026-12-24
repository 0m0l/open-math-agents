import OMAStatements.S_arxiv_2611_01260

open OMA.S_arxiv_2611_01260

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01260.main := by
  intro n hn
  constructor
  · intro q ε δ L h hden₁ hden₂
    let s : ℂ := (-1 : ℂ) ^ n
    have hn' : n - 1 + 1 = n := by omega
    have hsign : (-1 : ℂ) ^ (n - 1) = -s := by
      dsimp [s]
      conv_rhs => rw [← hn', pow_succ]
      ring
    have hs : s ^ 2 = 1 := by
      change ((-1 : ℂ) ^ n) ^ 2 = 1
      rw [pow_two, ← mul_pow]
      simp
    rw [hsign] at h
    change 1 - s * q ≠ 0 at hden₁
    change ε ^ n - s * δ ^ n ≠ 0 at hden₂
    change (s * q) / (1 - s * q) = (s * L ^ n - ε ^ n) / (ε ^ n - s * δ ^ n)
    apply (div_eq_div_iff hden₁ hden₂).2
    have hm : (1 - s * q) * (s * L ^ n) = ε ^ n - q * δ ^ n := by
      linear_combination s * h + (ε ^ n - q * δ ^ n) * hs
    linear_combination -hm - (q * δ ^ n) * hs
  · intro k
    apply PowerSeries.ext
    intro d
    cases d with
    | zero =>
      simp [PowerSeries.coeff_zero_X_mul, signedPolylog]
    | succ d =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [signedPolylog, PowerSeries.coeff_mk, Nat.succ_ne_zero, if_false, pow_succ]
      push_cast
      ring
