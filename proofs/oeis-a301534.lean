import OMAStatements.S_oeis_a301534

def cs : List ℕ := [11, 17, 23, 29, 47, 71, 89, 101, 113, 149, 167, 233, 383, 389, 467, 641, 911, 1637, 1823, 51839, 67409, 104549, 150779]

theorem p0 : Nat.Prime 28662666283 :=
  lucas_primality _ 5 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := [2, 3, 3, 113, 151, 93323]) hq.prime).1 hd
    fin_cases hr <;> rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqr] <;>
      reduce_mod_char <;> decide

theorem pr : ∀ p ∈ cs, p.Prime ∧ jacobiSym (-3) p = -1 := fun p h => by
  fin_cases h <;> norm_num

theorem tb : ∀ z : Fin 31, ∃ p ∈ cs, p ∣ 28662666283 - 15 * 2 ^ (z : ℕ) ∧
    ¬ p ^ 2 ∣ 28662666283 - 15 * 2 ^ (z : ℕ) := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301534.main) := fun h => by
  obtain ⟨x, y, z, e⟩ := h _ p0 (by norm_num) (by norm_num)
  have hz : z < 31 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h'
    omega
  obtain ⟨p, hp, h1, h2⟩ := tb ⟨z, hz⟩
  rw [show 28662666283 - 15 * 2 ^ z = x ^ 2 + 3 * y ^ 2 by omega] at h1 h2
  have := Fact.mk (pr p hp).1
  obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one (pr p hp).2 (x := x) (y := y)
    (by simpa using Int.natCast_dvd_natCast.2 h1)
  exact h2 (dvd_add (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hx) 2)
    ((pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.1 hy) 2).mul_left 3))
