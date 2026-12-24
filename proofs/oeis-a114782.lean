import OMAStatements.S_oeis_a114782

open OMA.S_oeis_a114782

-- 11111111 = 11 * 73 * 101 * 137 divides 10 ^ 8 - 1, and `58905109 + 10 ^ k` shares a factor with it.
private theorem a114782_composite (k : ℕ) : ¬ Nat.Prime (58905109 + 10 ^ k) := by
  intro hp
  have h := (hp.coprime_iff_not_dvd (n := 11111111)).2 fun h =>
    (Nat.le_of_dvd (by norm_num) h).not_gt (Nat.lt_add_right _ (by norm_num))
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, ← Nat.div_add_mod k 8, pow_add, pow_mul, Nat.add_mod,
    Nat.mul_mod, Nat.pow_mod] at h
  have : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases k % 8 <;> norm_num at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a114782.main) := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n, Nat.nth Nat.Prime n = 58905109 := ⟨_, Nat.nth_count (by norm_num)⟩
  have := h (n + 1) (by omega)
  simp [a114782, hn, goodExp, a114782_composite, Nat.ModEq] at this
