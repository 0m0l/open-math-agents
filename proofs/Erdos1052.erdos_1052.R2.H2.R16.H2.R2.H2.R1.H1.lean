import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1

/-!
Suppose `r ≤ n`. Take `i = r - 1`. By Fermat, `2 ^ (r - 1) ≡ 1 (mod r)`, and `r - 1 ≡ -1`,
so `r ∣ 2 ^ (r - 1) * (r - 1) + 1`. That number is prime, so it equals `r`. But it is at least
`2 * (r - 1) + 1 > r`, a contradiction.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R2_H2_R1.H1 := by
  intro r n hr h2 h
  by_contra hn
  have hq := h (r - 1) (by omega)
  have : Fact r.Prime := ⟨hr⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (CharP.cast_eq_zero_iff (ZMod r) r 2).mp (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have hf : (2 : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hdvd : r ∣ 2 ^ (r - 1) * (r - 1) + 1 := by
    apply (CharP.cast_eq_zero_iff (ZMod r) r _).mp
    push_cast [Nat.cast_sub hr.one_le]
    rw [hf]
    simp
  have heq := (Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd
  have hpow : 2 ≤ 2 ^ (r - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul := Nat.mul_le_mul hpow (le_refl (r - 1))
  omega
