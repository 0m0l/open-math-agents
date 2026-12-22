import OMAReductions.R_oeis_a269657_R1

-- Credit: @eltociear
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/70459e3ad481f061590ff338c1d2e8a40ebc2066/proofs/oeis-a269657.lean
-- Adapt the counting and coefficient argument of the parent proof to this reduction.
open OMA.S_oeis_a269657 PowerSeries Finset

theorem OMA.solution : OMA.R_oeis_a269657_R1.H1 := by
  have A n : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - n := by
    have h := card_filter_add_card_filter_not (s := univ) fun v : Fin 4 → Fin (n + 1) => repeated fun i => (v i : ℕ)
    rw [show filter _ univ = univ.image fun x : Fin n => ![x.castSucc, x.succ, x.castSucc, x.succ] by
      ext v; simp [Fin.exists_fin_succ]; constructor
      · exact fun h => ⟨⟨v 0, by omega⟩, by ext i; fin_cases i <;> simp <;> omega⟩
      · rintro ⟨x, rfl⟩; simp,
      card_image_of_injective _ fun x y h => by simpa using congrFun h 0] at h
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin] at h
    rw [a]
    zify at h
    linarith
  ext n
  rw [show (1 - X : PowerSeries ℤ) ^ 5 = 1 - 5 • X ^ 1 - 10 • X ^ 3 - X ^ 5 + 10 • X ^ 2 + 5 • X ^ 4 by ring,
    show (1 + 10 * X + 14 * X ^ 2 - 2 * X ^ 3 + X ^ 4 : PowerSeries ℤ) = 1 + 10 • X ^ 1 + 14 • X ^ 2 - 2 • X ^ 3 + X ^ 4 by ring]
  simp only [mul_sub, mul_add, mul_one, mul_smul_comm, map_sub, map_add, map_nsmul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_one]
  rcases n with _|_|_|_|_|n <;> simp [A] <;> ring
