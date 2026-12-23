import OMAStatements.S_oeis_a262959

private def disc (x y : ℕ) : ℕ :=
  8 * (9052 - x ^ 4 - y ^ 2) + 1

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262959.main) := fun h => by
  have := h 9052 (by decide) ?_
  · norm_num at this
  rintro ⟨x, y, z, -, hrep⟩
  have hsum : x ^ 4 + y ^ 2 ≤ 9052 := by omega
  have hx : x < 10 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 4
    norm_num at this
    omega
  have hy : y < 96 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    norm_num at this
    omega
  have hd := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self z))
  have : disc x y = (2 * z + 1) ^ 2 := by
    unfold disc
    rw [show 9052 - x ^ 4 - y ^ 2 = z * (z + 1) / 2 by omega]
    nlinarith only [hd]
  have := (by decide +kernel : ∀ (x : Fin 10) (y : Fin 96), x.val ^ 4 + y.val ^ 2 ≤ 9052 →
    (Nat.sqrt (disc x.val y.val)) ^ 2 ≠ disc x.val y.val) ⟨x, hx⟩ ⟨y, hy⟩ hsum
  aesop
