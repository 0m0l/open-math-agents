import OMAStatements.S_mse_1414857

-- davidlowryduda's counterexample, crediting r.e.s., was formalized by xor2k.
-- The preceding shortest proof was by adamwoodland-personal.
-- Tripling the first displacement changes its fractional part to that of
-- three times the original fractional part. Both possible values give zero.
theorem OMA.solution : type_of% @OMA.S_mse_1414857.main := by
  rintro ⟨t, h, -, g⟩
  unfold OMA.S_mse_1414857.circDist at h g
  set a := Int.fract (1 * t - 2 * t)
  have E : 1 * t - 4 * t = ((3 * ⌊1 * t - 2 * t⌋ : ℤ) : ℝ) + 3 * a := by
    push_cast
    dsimp only [a, Int.fract]
    ring
  rw [E, Int.fract_intCast_add] at g
  rcases min_eq_iff.mp h with ⟨e, -⟩ | ⟨e, -⟩
  · norm_num [e] at g
  · norm_num [show a = 2/3 by linarith] at g
