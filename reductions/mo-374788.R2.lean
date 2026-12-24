import OMAStatements.S_mo_374788

namespace OMA.R_mo_374788_R2

open OMA.S_mo_374788 (a)

-- Credit: @bigdegenenergy.
private theorem pow_two_eq_one_iff (q m : ℕ) :
    (2 : ZMod q) ^ m = 1 ↔ q ∣ (2 : ℕ) ^ m - 1 := by
  have hm : 1 ≤ (2 : ℕ) ^ m := Nat.one_le_pow' m 1
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, eq_comm] using
    (ZMod.natCast_eq_natCast_iff 1 (2 ^ m) q).trans (Nat.modEq_iff_dvd' hm)

private theorem a_eq_orderOf (q : ℕ) (hq : Odd q)
    (hpos : 0 < orderOf (2 : ZMod q)) :
    a ((q - 1) / 2) = orderOf (2 : ZMod q) := by
  have hq' : 2 * ((q - 1) / 2) + 1 = q := by
    obtain ⟨t, ht⟩ := hq
    omega
  unfold a
  rw [hq']
  let S : Set ℕ := {m : ℕ | 1 ≤ m ∧ q ∣ 2 ^ m - 1}
  have hmem : orderOf (2 : ZMod q) ∈ S :=
    ⟨hpos, (pow_two_eq_one_iff q _).1 (pow_orderOf_eq_one _)⟩
  change sInf S = orderOf (2 : ZMod q)
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨_, hmem⟩
  exact le_antisymm (Nat.sInf_le hmem)
    (orderOf_le_of_pow_eq_one hmin.1 ((pow_two_eq_one_iff q _).2 hmin.2))

private theorem orderOf_two_three_pow (n : ℕ) :
    orderOf (2 : ZMod (3 ^ (n + 1))) = 2 * 3 ^ n := by
  let x : ZMod (3 ^ (n + 1)) := 2
  have hsquare : orderOf (x ^ 2) = 3 ^ n := by
    have heq : x ^ 2 = (1 + ((3 : ℕ) : ZMod (3 ^ (n + 1)))) := by
      dsimp [x]
      push_cast
      ring
    rw [heq]
    exact ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide) n
  have hbase : orderOf (2 : ZMod 3) = 2 := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hthree : 3 ∣ 3 ^ (n + 1) := by
    rw [pow_succ']
    exact dvd_mul_right 3 _
  let f := ZMod.castHom hthree (ZMod 3)
  have hx : f x = (2 : ZMod 3) := map_ofNat f 2
  have heven : 2 ∣ orderOf x := by
    rw [← hbase]
    apply orderOf_dvd_of_pow_eq_one
    calc
      (2 : ZMod 3) ^ orderOf x = f (x ^ orderOf x) := by rw [map_pow, hx]
      _ = 1 := by rw [pow_orderOf_eq_one, map_one]
  have hlift : orderOf x / 2 = 3 ^ n :=
    (orderOf_pow_of_dvd (by decide) heven).symm.trans hsquare
  change orderOf x = 2 * 3 ^ n
  rw [← hlift, Nat.mul_div_cancel' heven]

/-- The exact positive order for the entire tower of powers of 3. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → a ((3 ^ k - 1) / 2) = 2 * 3 ^ (k - 1)

/-- The complementary open remainder, for odd primes other than 3. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ k →
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

/-- Mathlib's order formula for 4, together with reduction modulo 3, proves H1. -/
theorem h1_proved : H1 := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 1 := ⟨k - 1, by omega⟩
  have hpos : 0 < orderOf (2 : ZMod (3 ^ (n + 1))) := by
    rw [orderOf_two_three_pow]
    positivity
  rw [a_eq_orderOf _ ((by decide : Odd (3 : ℕ)).pow) hpos,
    orderOf_two_three_pow, Nat.add_sub_cancel]

theorem main : H1 → H2 → type_of% @OMA.S_mo_374788.main := by
  intro h1 h2 p k hp hp2 hk
  by_cases h : p = 3
  · subst p
    rw [h1 (k + 1) (by omega), h1 k (by omega)]
    have e : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [e, pow_succ]
    ac_rfl
  · exact h2 p k hp hp2 h hk

end OMA.R_mo_374788_R2
