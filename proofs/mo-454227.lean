import OMAStatements.S_mo_454227

-- Counterexample n = 3 (two nodes). With s = x₀ + x₁, t = x₀ x₁, each node satisfies
-- x² - s x + t = 0, so the moments obey m₂ - s m₁ + t m₀ = 0 and m₃ - s m₂ + t m₁ = 0, i.e.
-- 2/3 + 2t = 0 and -2s/3 = 0. Then x₀² = 1/3, impossible for rational x₀ since √3 is irrational.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454227.main) := by
  intro h
  obtain ⟨x, w, hm⟩ := h 3 (by norm_num)
  have hm' : ∀ k : ℕ, k ≤ 3 → (∑ i : Fin 2, w i * (x i) ^ k) =
      if Even k then (2 : ℚ) / (k + 1) else 0 := hm
  have h0 := hm' 0 (by norm_num)
  have h1 := hm' 1 (by norm_num)
  have h2 := hm' 2 (by norm_num)
  have h3 := hm' 3 (by norm_num)
  simp only [Fin.sum_univ_two] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  -- moment relations
  have e1 : (2 : ℚ) / 3 + x 0 * x 1 * 2 = 0 := by
    linear_combination -(h2 - (x 0 + x 1) * h1 + (x 0 * x 1) * h0)
  have e2 : -(x 0 + x 1) * (2 / 3) = 0 := by
    linear_combination -(h3 - (x 0 + x 1) * h2 + (x 0 * x 1) * h1)
  have hs : x 0 + x 1 = 0 := by linarith
  have hsq : (3 * x 0) ^ 2 = 3 := by
    have : x 1 = -x 0 := by linarith
    rw [this] at e1
    nlinarith
  have hirr : Irrational (Real.sqrt 3) := Nat.Prime.irrational_sqrt (p := 3) Nat.prime_three
  apply hirr.ne_rat |3 * x 0|
  have hR : ((3 * x 0 : ℚ) : ℝ) ^ 2 = 3 := by exact_mod_cast hsq
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hR]
