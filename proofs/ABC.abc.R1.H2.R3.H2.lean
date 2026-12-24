import OMAReductions.R_ABC_abc_R1_H2_R3

-- Reused by lts-wiki: OMA.R_ABC_abc_R1_H2_R3.H2 states the same proposition as OMA.R_ABC_abc_variants_lt_constant_mul_R1_H2_R2.H2,
-- solved in proofs/ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2.lean (LTS c808956). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c808956a075f7791e1748f4bafeb57b167fd0934/proofs/ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2.lean (via LTS Wiki)

-- Step ABC.abc.variants.lt_constant_mul.R1.H2.R2.H2: hypothesis H2 of reduction ABC.abc.variants.lt_constant_mul.R1.H2.R2
-- Credit: @granaria

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R3.H2 := by
  intro ε _ _
  refine ⟨0, fun X z Y _ _ hz _ _ _ heq hcube => ?_⟩
  rcases hcube with ⟨r, s, t, hsum, _, hprod⟩
  rcases hz with ⟨k, rfl⟩
  have heven : 2 ∣ Y := by
    rw [← hprod]
    have hpar : 2 ∣ r ∨ 2 ∣ s ∨ 2 ∣ t := by omega
    rcases hpar with hr | hs | ht
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr s) t
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs r) t
    · exact dvd_mul_of_dvd_right ht (r * s)
  rcases heven with ⟨m, rfl⟩
  exfalso
  have hmod : ((2 * m) ^ 2 + 27 * ((2 * k + 1 : ℕ) : ℤ) ^ 2) % 2 = (4 * (X : ℤ) ^ 3) % 2 :=
    congrArg (· % 2) heq
  push_cast at hmod
  have h1 : ((2 * m) ^ 2 + 27 * (2 * (k : ℤ) + 1) ^ 2) % 2 = 1 := by
    have : (2 * m) ^ 2 + 27 * (2 * (k : ℤ) + 1) ^ 2 =
        2 * (2 * m ^ 2 + 54 * (k : ℤ) ^ 2 + 54 * (k : ℤ) + 13) + 1 := by ring
    rw [this]
    omega
  have h2 : (4 * (X : ℤ) ^ 3) % 2 = 0 := by
    have : 4 * (X : ℤ) ^ 3 = 2 * (2 * (X : ℤ) ^ 3) := by ring
    rw [this]
    omega
  omega
