import OMAReductions.R_Andrica_andrica_conjecture_R3

/-!
# Bridge from integer gap bound `(p_{n+1} - p_n - 1)^2 < 4 p_n` to Andrica's inequality

Proves `H1` of `Andrica.andrica_conjecture.R3`.
-/

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_R3.H1 := by
  intro h n
  set p := n.nth Nat.Prime
  set q := (n + 1).nth Nat.Prime
  have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self n)
  have hgap : (q - p - 1) ^ 2 < 4 * p := h n
  have hq_eq : (q : ℝ) = (p : ℝ) + 1 + ((q - p - 1 : ℕ) : ℝ) := by
    have : q = p + 1 + (q - p - 1) := by omega
    exact_mod_cast this
  have hgapR : (((q - p - 1 : ℕ) : ℝ)) ^ 2 < 4 * (p : ℝ) := by
    exact_mod_cast hgap
  have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have hsp : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hlt : ((q - p - 1 : ℕ) : ℝ) < 2 * Real.sqrt (p : ℝ) := by
    nlinarith [sq_nonneg (((q - p - 1 : ℕ) : ℝ) - 2 * Real.sqrt (p : ℝ))]
  have hq_lt : (q : ℝ) < (1 + Real.sqrt (p : ℝ)) ^ 2 := by
    nlinarith
  have hsqrt_lt : Real.sqrt (q : ℝ) < 1 + Real.sqrt (p : ℝ) :=
    (Real.sqrt_lt' (by linarith)).mpr hq_lt
  linarith
