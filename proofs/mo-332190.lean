import OMAStatements.S_mo_332190

-- Problem: Optimal Roth-type result in diophantine approximation (MathOverflow 332190)
-- Upstream: formal-conjectures statements/mo-332190.lean (declaration OMA.S_mo_332190.main)
-- Credit: @yhay81
-- Disproof: for N ≥ 2 the number α = 1/(N + √2) is a root of the primitive polynomial
-- (N² - 2) x² - 2N x + 1, whose discriminant is 8 for every N. Since α < 1/N, the fraction 0/1
-- gives |α - 0/1| < 1/N, so no positive constant c(8) works.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332190.main) := by
  rintro ⟨C, hpos, h⟩
  have hε := hpos 8
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / C 8 + 2)
  have hN2 : (2 : ℝ) < N := by
    have : 0 < 1 / C 8 := by positivity
    linarith
  have hs : 0 < Real.sqrt 2 := by positivity
  have hss : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos' : (0 : ℝ) < N + Real.sqrt 2 := by linarith
  set α : ℝ := 1 / ((N : ℝ) + Real.sqrt 2) with hα
  have hirr : Irrational α := by
    rw [hα, one_div]
    exact (irrational_sqrt_two.natCast_add N).inv
  have hNz : ((N : ℤ) ^ 2 - 2) ≠ 0 := by
    have : (2 : ℤ) < N := by exact_mod_cast hN2
    nlinarith
  have heq : (((N : ℤ) ^ 2 - 2 : ℤ) : ℝ) * α ^ 2 + ((-2 * (N : ℤ) : ℤ) : ℝ) * α
      + ((1 : ℤ) : ℝ) = 0 := by
    rw [hα]
    push_cast
    field_simp
    nlinarith [hss]
  have key := h α ((N : ℤ) ^ 2 - 2) (-2 * (N : ℤ)) 1 hNz (by simp) hirr heq 0 1 one_pos
    (by simp)
  have hD : (-2 * (N : ℤ)) ^ 2 - 4 * ((N : ℤ) ^ 2 - 2) * 1 = 8 := by ring
  rw [hD] at key
  simp only [Int.cast_zero, Int.cast_one, zero_div, sub_zero, one_pow, div_one] at key
  rw [abs_of_pos (by rw [hα]; positivity)] at key
  have hlt : α < C 8 := by
    rw [hα, div_lt_iff₀ hpos']
    have h1 : 1 / C 8 < N := by linarith
    rw [div_lt_iff₀ hε] at h1
    nlinarith
  linarith
