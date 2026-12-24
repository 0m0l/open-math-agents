import OMAStatements.S_mse_4887134

/- Credit: @bigdegenenergy. The residue class `k ≡ 3 (mod 20)` is
   excluded by an obstruction modulo 25. Only the converse of Fermat's
   test outside this class is assumed in the remaining step. -/

namespace OMA.R_mse_4887134_R3

private theorem order_two_mod_twentyfive : orderOf (2 : ZMod 25) = 20 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) (by decide)
  intro p hp hd
  have hp' : p = 2 ∨ p = 5 := by
    have hd' : p ∣ 2 ^ 2 * 5 := hd
    rcases hp.dvd_mul.mp hd' with h | h
    · exact Or.inl (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two h)
    · exact Or.inr ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd p h |>.resolve_left hp.ne_one)
  rcases hp' with rfl | rfl <;> decide

/-- On this progression, a divisor of `3 * 2 ^ k + 1` already detects failure. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k % 20 = 3 →
    (25 ∣ 3 * 2 ^ k + 1) ∧ ¬ (2 ^ (3 * 2 ^ k) ≡ 1 [MOD 25])

/-- The complementary converse, with the progression removed. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k % 20 ≠ 3 →
    (2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1]) → (3 * 2 ^ k + 1).Prime

theorem special_case : H1 := by
  intro k _ hk
  have hdecomp : k = 20 * (k / 20) + 3 := by omega
  have hcycle : 2 ^ 20 ≡ 1 [MOD 25] := by decide
  have hres : 2 ^ k ≡ 8 [MOD 25] := by
    calc
      2 ^ k = (2 ^ 20) ^ (k / 20) * 2 ^ 3 := by
        conv_lhs => rw [hdecomp, pow_add, pow_mul]
      _ ≡ 1 ^ (k / 20) * 2 ^ 3 [MOD 25] :=
        (hcycle.pow (k / 20)).mul (Nat.ModEq.refl _)
      _ = 8 := by simp
  constructor
  · apply Nat.modEq_zero_iff_dvd.mp
    exact (((Nat.ModEq.refl 3).mul hres).add (Nat.ModEq.refl 1)).trans
      (by decide : 25 ≡ 0 [MOD 25])
  · intro h
    have hz := (ZMod.natCast_eq_natCast_iff _ _ 25).2 h
    have hpow : (2 : ZMod 25) ^ (3 * 2 ^ k) = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hz
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [order_two_mod_twentyfive] at hd
    have h5 : 5 ∣ 3 * 2 ^ k := dvd_trans (by decide : 5 ∣ 20) hd
    rcases (show Nat.Prime 5 by decide).dvd_mul.mp h5 with h3 | h2
    · exact (by decide : ¬ (5 ∣ 3)) h3
    · exact (by decide : (5 : ℕ) ≠ 2) (Nat.prime_eq_prime_of_dvd_pow (by decide) Nat.prime_two h2)

/-- Fermat's little theorem gives the forward direction in every residue class. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_4887134.main := by
  intro h1 h2 k hk
  constructor
  · intro hp
    have hbig : 2 < 3 * 2 ^ k + 1 := by
      have hpos : 0 < (2 : ℕ) ^ k := by positivity
      omega
    have hc : Nat.Coprime 2 (3 * 2 ^ k + 1) := by
      apply Nat.Coprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    simpa using Nat.ModEq.pow_card_sub_one_eq_one hp hc
  · intro ht
    by_cases hr : k % 20 = 3
    · obtain ⟨hd, hf⟩ := h1 k hk hr
      exact (hf (Nat.ModEq.of_dvd hd ht)).elim
    · exact h2 k hk hr ht

end OMA.R_mse_4887134_R3
