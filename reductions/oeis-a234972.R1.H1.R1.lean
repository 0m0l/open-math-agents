import OMAReductions.R_oeis_a234972_R1

-- Credit: @mrcoven94
-- For complementary prime exponents a+b=q-1, the two Mersenne residues
-- differ by a factor of -2^a after division. When q=7 mod 8 this factor
-- is a nonsquare. Distinctness rules out the zero residue at exponent r.

namespace OMA.R_oeis_a234972_R1_H1_R1

private theorem cast_mersenne (q p : ℕ) :
    ((2^p-1 : ℕ) : ZMod q) = (2 : ZMod q)^p-1 := by
  rw [Nat.cast_sub (Nat.one_le_pow p 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

private theorem complementary {q r a b : ℕ} [Fact q.Prime] (hr : r.Prime)
    (hq : q = 2*r+1) (h8 : q % 8 = 7) (ha : a.Prime) (hab : a ≠ b)
    (hsum : a+b = 2*r) :
    ¬ IsSquare ((2^a-1 : ℕ) : ZMod q) ∨ ¬ IsSquare ((2^b-1 : ℕ) : ZMod q) := by
  letI : Fact r.Prime := ⟨hr⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    change (↑(2 : ℕ) : ZMod q) ≠ 0
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
    omega
  have sqtwo := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (Or.inr h8)
  have horder : orderOf (2 : ZMod q) = r := by
    apply orderOf_eq_prime_iff.mpr
    constructor
    · simpa only [show q/2 = r by omega] using (ZMod.euler_criterion q htwo).mp sqtwo
    · intro h
      exact one_ne_zero (show (1 : ZMod q) = 0 by linear_combination h)
  have hz : (2 : ZMod q)^a - 1 ≠ 0 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one (sub_eq_zero.mp h)
    rw [horder] at hd
    have := (Nat.prime_dvd_prime_iff_eq hr ha).mp hd
    omega
  have hprod : (2 : ZMod q)^a * 2^b = 1 := by
    rw [← pow_add, show a+b = q-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one htwo
  rw [cast_mersenne, cast_mersenne]
  by_contra! h
  have hs := ((sqtwo.pow a).mul h.2).div h.1
  have heq : (2 : ZMod q)^a * (2^b-1) / (2^a-1) = -1 := by
    apply (div_eq_iff hz).mpr
    linear_combination hprod
  rw [heq] at hs
  exact ZMod.exists_sq_eq_neg_one_iff.mp hs (by omega)

-- The remaining safe primes congruent to 3 mod 8 after testing exponent 5.
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 → q % 8 = 3 →
    ¬ IsSquare (q : ZMod 31) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

-- The remaining class 7 mod 8 requires only exceptions to a distinct-prime
-- Goldbach representation of q-1. Here exponent 5 has also been excluded.
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 → q % 8 = 7 →
    ¬ IsSquare (q : ZMod 31) →
    (¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a+b = 2*r) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

theorem main : H1 → H2 → OMA.R_oeis_a234972_R1.H1 := by
  intro h1 h2 q r primeq hr hq hlarge h7a h7b h7c
  letI : Fact q.Prime := ⟨primeq⟩
  letI : Fact (Nat.Prime 31) := ⟨by decide⟩
  have odd := hr.eq_two_or_odd
  have h4 : q % 4 = 3 := by omega
  by_cases h31 : IsSquare (q : ZMod 31)
  · refine ⟨5, by decide, by omega, ?_⟩
    change ¬ IsSquare ((31 : ℕ) : ZMod q)
    have hne : q ≠ 31 := by
      intro heq
      have : r = 15 := by omega
      exact (by decide : ¬ Nat.Prime 15) (this ▸ hr)
    exact fun h => (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three h4
      (by decide : 31 % 4 = 3) hne).mp h h31
  by_cases h8 : q % 8 = 3
  · exact h1 q r primeq hr hq hlarge h7a h7b h7c h8 h31
  have h8' : q % 8 = 7 := by omega
  by_cases hpair : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≠ b ∧ a+b = 2*r
  · obtain ⟨a, b, ha, hb, hab, hsum⟩ := hpair
    rcases complementary hr hq h8' ha hab hsum with h | h
    · exact ⟨a, ha, by omega, h⟩
    · exact ⟨b, hb, by omega, h⟩
  · exact h2 q r primeq hr hq hlarge h7a h7b h7c h8' h31 hpair

end OMA.R_oeis_a234972_R1_H1_R1
