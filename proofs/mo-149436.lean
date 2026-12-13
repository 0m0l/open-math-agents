import OMAStatements.S_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  dsimp only
  have hf0 : (3 : ℝ) * Real.exp (-(0 : ℝ) ^ 2) = 3 := by simp
  have hle : ∀ x : ℝ, (3 : ℝ) * Real.exp (-x ^ 2) ≤ 3 := by
    intro x
    have hexp : Real.exp (-x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    linarith
  have hderiv : deriv (fun x : ℝ => (3 : ℝ) * Real.exp (-x ^ 2)) =
      fun x : ℝ => -6 * x * Real.exp (-x ^ 2) := by
    ext x
    have h1d := (((hasDerivAt_pow 2 x).neg.exp).const_mul (3 : ℝ)).deriv
    have hfn : (fun y : ℝ => (3 : ℝ) * Real.exp (-y ^ 2)) =
        (fun y : ℝ => (3 : ℝ) * Real.exp ((-fun x : ℝ => x ^ 2) y)) := rfl
    rw [hfn, h1d]
    simp only [Pi.neg_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hderiv0 : deriv (fun x : ℝ => (3 : ℝ) * Real.exp (-x ^ 2)) 0 = 0 := by
    rw [hderiv]
    simp
  have hdderiv0 : deriv (deriv (fun x : ℝ => (3 : ℝ) * Real.exp (-x ^ 2))) 0 = -6 := by
    rw [hderiv]
    have h1d := (((hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)).mul
      ((hasDerivAt_pow 2 (0 : ℝ)).neg.exp)).deriv
    have hfn : (fun y : ℝ => -6 * y * Real.exp (-y ^ 2)) =
        ((fun y : ℝ => -6 * id y) * (fun x : ℝ => Real.exp ((-fun x : ℝ => x ^ 2) x))) := rfl
    rw [hfn, h1d]
    simp
  refine ⟨hf0, hle, ?_⟩
  rw [hf0, hderiv0, hdderiv0]
  norm_num
