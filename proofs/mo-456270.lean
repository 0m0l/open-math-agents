import OMAStatements.S_mo_456270

/-!
Proof of `mo-456270`: derivative of `1 + t^2` and local dominance `K * |-2x| < |1 + x^2|`
on `|x| < 1 / (2 * (K + 1))`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456270.main := by
  constructor
  · intro x
    simpa using (hasDerivAt_pow 2 x)
  · intro K _hK
    refine ⟨1 / (2 * (K + 1)), by positivity, fun x hx => ?_⟩
    have h1 : 2 * (K + 1) * |x| < 1 := by
      rw [← lt_div_iff₀' (by positivity)]
      exact hx
    have h2 : K * |-2 * x| ≤ 2 * (K + 1) * |x| := by
      rw [abs_mul, abs_neg, abs_two]
      nlinarith [abs_nonneg x]
    have h3 : (1 : ℝ) ≤ |1 + x ^ 2| := by
      rw [abs_of_pos (by positivity)]
      nlinarith [sq_nonneg x]
    linarith
