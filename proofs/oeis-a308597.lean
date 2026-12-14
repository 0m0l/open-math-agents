import OMAStatements.S_oeis_a308597

def cs : List ℕ := [3, 7, 11, 19, 23, 31, 43, 47, 67, 79, 107, 211, 251, 311, 419, 619, 743, 1091, 1231, 1303, 8779, 12739, 16879]

def f (c d : ℕ) := 4 * (1217712376 - 2 ^ c * 5 ^ d) + 1

theorem pr : ∀ p ∈ cs, p.Prime ∧ jacobiSym (-1) p = -1 := fun p h => by
  fin_cases h <;> norm_num

theorem tb : ∀ (c : Fin 31) (d : Fin 2), 2 ^ (c : ℕ) * 5 ^ (d : ℕ) ≤ 1217712376 →
    ∃ p ∈ cs, p ∣ f c d ∧ ¬ p ^ 2 ∣ f c d := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308597.main) := fun h => by
  obtain ⟨a, b, c, d, hab, hd, e⟩ := h 1217712376 (by norm_num)
  have ha := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  have hb := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
  unfold OMA.S_oeis_a308597.triangular at e
  have hc : c < 31 := by
    by_contra! h'
    have := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h') (Nat.one_le_pow d 5 (by norm_num))
    omega
  have hf : f c d = 2 * (a * (a + 1)) + 2 * (b * (b + 1)) + 1 := by unfold f; omega
  have key : ((f c d : ℕ) : ℤ) = (a + b + 1) ^ 2 + (b - a) ^ 2 := by rw [hf]; push_cast; ring
  obtain ⟨p, hp, h1, h2⟩ := tb ⟨c, hc⟩ ⟨d, by omega⟩ (by show 2 ^ c * 5 ^ d ≤ _; omega)
  have := Fact.mk (pr p hp).1
  obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one (pr p hp).2 (x := a + b + 1) (y := b - a)
    (by simpa [← key] using Int.natCast_dvd_natCast.2 h1)
  exact h2 (Int.natCast_dvd_natCast.1 (by
    rw [key]; exact_mod_cast dvd_add (pow_dvd_pow_of_dvd hx 2) (pow_dvd_pow_of_dvd hy 2)))
