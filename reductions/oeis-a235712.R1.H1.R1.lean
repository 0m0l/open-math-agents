import OMAReductions.R_oeis_a235712_R1

-- Reduction oeis-a235712.R1.H1.R1 of step oeis-a235712.R1.H1
-- Credit: @survexman

/-!
# The case q = 1 mod 5
The argument is the same as in the merged sibling reduction oeis-a235712.R1.H2.R1
(credit @Alewawa), which treats q = 4 mod 5; nothing there uses the residue mod 5.
p = 5 and p = 7 settle the case where 33 or 129 is a non-square. If 2 is a square,
2^(q/2) = 1, so the exponent can be shifted by q/2 (H2). If 2 is a non-square,
chi(2^a + 1) = -chi(2^(q-1-a) + 1) for odd a, so a can be reflected to q-1-a
(a = 5 gives q-6; otherwise H1).
-/

namespace OMA.R_oeis_a235712_R1_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 1 →
    ¬ IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) → ¬ (q - 6).Prime →
    ∃ a : ℕ, Odd a ∧ a ≤ q / 2 ∧
      ((a.Prime ∧ jacobiSym (2 ^ a + 1) q = -1) ∨
        ((q - 1 - a).Prime ∧ jacobiSym (2 ^ a + 1) q = 1))

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 7 ≤ q → q % 5 = 1 →
    IsSquare (2 : ZMod q) → IsSquare (33 : ZMod q) →
    IsSquare (129 : ZMod q) →
    ∃ a : ℕ, a < q / 2 ∧ jacobiSym (2 ^ a + 1) q = -1 ∧
      (a.Prime ∨ (a + q / 2).Prime)

private theorem not_sq_129_mod_11 : ¬ IsSquare (129 : ZMod 11) := by
  decide

private theorem jacobi_pow_add_one {q : ℕ} [Fact q.Prime] (a : ℕ) :
    jacobiSym (2 ^ a + 1) q = quadraticChar (ZMod q) ((2 : ZMod q) ^ a + 1) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  simp [legendreSym]

private theorem reflected_nonsquare {q a : ℕ} [Fact q.Prime]
    (ha : a ≤ q - 1) (haodd : Odd a) (htwo : ¬ IsSquare (2 : ZMod q))
    (hχ : quadraticChar (ZMod q) ((2 : ZMod q) ^ a + 1) = 1) :
    ¬ IsSquare ((2 : ZMod q) ^ (q - 1 - a) + 1) := by
  have hn : (2 : ZMod q) ≠ 0 := by
    intro h
    exact htwo (h ▸ IsSquare.zero)
  have hferm : (2 : ZMod q) ^ (a + (q - 1 - a)) = 1 := by
    rw [Nat.add_sub_of_le ha]
    exact ZMod.pow_card_sub_one_eq_one hn
  have hprod : (2 : ZMod q) ^ a * ((2 : ZMod q) ^ (q - 1 - a) + 1) =
      (2 : ZMod q) ^ a + 1 := by
    rw [mul_add, ← pow_add, hferm, mul_one, add_comm]
  have hχtwo := quadraticChar_neg_one_iff_not_isSquare.mpr htwo
  have hc := congrArg (quadraticChar (ZMod q)) hprod
  rw [map_mul, map_pow, hχtwo, haodd.neg_one_pow, hχ, neg_one_mul] at hc
  exact quadraticChar_neg_one_iff_not_isSquare.mp (neg_eq_iff_eq_neg.mp hc)

theorem main : H1 → H2 → OMA.R_oeis_a235712_R1.H1 := by
  intro h1 h2 q hq h7 h5
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : q % 2 = 1 := hq.mod_two_eq_one_iff_ne_two.mpr (by omega)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  by_cases h33 : IsSquare (33 : ZMod q)
  swap
  · refine ⟨5, by norm_num, by omega, ?_⟩
    simpa only [show (2 : ZMod q) ^ 5 + 1 = 33 by ring] using h33
  by_cases h129 : IsSquare (129 : ZMod q)
  swap
  · refine ⟨7, by norm_num, by omega, ?_⟩
    simpa only [show (2 : ZMod q) ^ 7 + 1 = 129 by ring] using h129
  by_cases htwo : IsSquare (2 : ZMod q)
  · have hn : (2 : ZMod q) ≠ 0 := by
      intro hz
      have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    have hperiod : (2 : ZMod q) ^ (q / 2) = 1 :=
      (ZMod.euler_criterion q hn).mp htwo
    obtain ⟨a, ha, hχ, hp | hp⟩ := h2 q hq h7 h5 htwo h33 h129
    · refine ⟨a, hp, by omega, quadraticChar_neg_one_iff_not_isSquare.mp ?_⟩
      rwa [← jacobi_pow_add_one]
    · refine ⟨a + q / 2, hp, by omega, quadraticChar_neg_one_iff_not_isSquare.mp ?_⟩
      rwa [pow_add, hperiod, mul_one, ← jacobi_pow_add_one]
  · by_cases hp : (q - 6).Prime
    · have h33ne : (33 : ZMod q) ≠ 0 := by
        intro hz
        have hd : q ∣ 33 := (ZMod.natCast_eq_zero_iff 33 q).mp (by simpa using hz)
        rcases hq.dvd_mul.mp (show q ∣ 3 * 11 from hd) with h | h
        · have hq3 := (Nat.dvd_prime_two_le (by decide : Nat.Prime 3)
            (by omega : 2 ≤ q)).mp h
          omega
        · have hq11 := (Nat.dvd_prime_two_le (by decide : Nat.Prime 11)
            (by omega : 2 ≤ q)).mp h
          subst hq11
          exact absurd h129 not_sq_129_mod_11
      have hχ : quadraticChar (ZMod q) ((2 : ZMod q) ^ 5 + 1) = 1 := by
        rw [show (2 : ZMod q) ^ 5 + 1 = 33 by ring]
        exact (quadraticChar_one_iff_isSquare h33ne).mpr h33
      have hr := reflected_nonsquare (by omega : 5 ≤ q - 1) (by decide : Odd 5) htwo hχ
      exact ⟨q - 6, hp, by omega, by simpa only [show q - 1 - 5 = q - 6 by omega] using hr⟩
    · obtain ⟨a, haodd, ha, ⟨hp', hχ⟩ | ⟨hp', hχ⟩⟩ :=
        h1 q hq h7 h5 htwo h33 h129 hp
      · refine ⟨a, hp', by omega, quadraticChar_neg_one_iff_not_isSquare.mp ?_⟩
        rwa [← jacobi_pow_add_one]
      · refine ⟨q - 1 - a, hp', by omega, reflected_nonsquare (by omega) haodd htwo ?_⟩
        rwa [← jacobi_pow_add_one]

end OMA.R_oeis_a235712_R1_H1_R1
