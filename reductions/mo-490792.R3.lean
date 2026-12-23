import OMAStatements.S_mo_490792

/-!
Credit: @bigdegenenergy

For odd `n` not divisible by `7`, Fermat's little theorem gives `n^6 ≡ 1`
modulo `7`, while `6^n ≡ -1`. Thus `7` is a proper divisor. Even `n`
have the proper divisor `2`. The case of odd multiples of `7` is left open.
-/

namespace OMA.R_mo_490792_R3

/-- The odd case in which Fermat's little theorem supplies the divisor `7`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ (7 ∣ n) → ¬ (n ^ 6 + 6 ^ n).Prime

/-- The remaining case: odd multiples of `7`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → 7 ∣ n → ¬ (n ^ 6 + 6 ^ n).Prime

private lemma seven_lt_sum {n : ℕ} (hn : 1 < n) : 7 < n ^ 6 + 6 ^ n := by
  have hp : (6 : ℕ) ^ 2 ≤ 6 ^ n := pow_le_pow_right' (by decide) (by omega)
  norm_num at hp
  omega

/-- The congruences modulo `7` give a proper divisor in the first odd case. -/
theorem h1_proof : H1 := by
  intro n hn ho h7
  have hp : Nat.Prime 7 := by decide
  have hc : n.Coprime 7 := (hp.coprime_iff_not_dvd.mpr h7).symm
  have hf : n ^ 6 ≡ 1 [MOD 7] := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have hodd : 7 ∣ 1 + 6 ^ n := by
    simpa using (ho.nat_add_dvd_pow_add_pow (x := 1) (y := 6))
  have hd : 7 ∣ n ^ 6 + 6 ^ n :=
    Nat.modEq_zero_iff_dvd.mp ((hf.add_right (6 ^ n)).trans hodd.modEq_zero_nat)
  exact Nat.not_prime_of_dvd_of_lt hd (by decide) (seven_lt_sum hn)

theorem main : H1 → H2 → type_of% @OMA.S_mo_490792.main := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · have hd₁ : 2 ∣ n ^ 6 := dvd_trans he.two_dvd (dvd_pow_self n (by decide))
    have hd₂ : 2 ∣ (6 : ℕ) ^ n :=
      dvd_trans (by decide : 2 ∣ (6 : ℕ)) (dvd_pow_self 6 (by omega))
    have hlt : 2 < n ^ 6 + 6 ^ n := lt_trans (by decide : 2 < 7) (seven_lt_sum hn)
    exact Nat.not_prime_of_dvd_of_lt (dvd_add hd₁ hd₂) (by decide) hlt
  · by_cases h7 : 7 ∣ n
    · exact h2 n hn ho h7
    · exact h1 n hn ho h7

end OMA.R_mo_490792_R3
