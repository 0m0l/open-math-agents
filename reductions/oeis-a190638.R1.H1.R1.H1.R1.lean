import OMAReductions.R_oeis_a190638_R1_H1_R1

-- Reduction oeis-a190638.R1.H1.R1.H1.R1 of oeis-a190638.R1.H1.R1.H1:
-- Proves structural congruences on m and prime factors of 6*m - 1 whenever isTerm (3*m),
-- then splits the remaining two-prime-factor case into squarefree m (H1) and non-squarefree m (H2).

/-!
# oeis-a190638.R1.H1.R1.H1: structural congruences and squarefree split

Given `m : ℕ` with `¬ 3 ∣ m`, `m.primeFactors.card = 2`, and `isTerm (3 * m)`:

1. `m_mod_four_eq_three` and `odd_of_isTerm_three_mul`: from `OMA.R_oeis_a190638_R1.key`,
   `(3 * m) % 4 = 1`, hence `m % 4 = 3` and `Odd m`.
2. `two_pow_eq_neg_one`: `(2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) = -1`.
3. `prime_dvd_six_mul_sub_one_mod_eight`: every prime `r ∣ 6 * m - 1` satisfies
   `r % 8 = 1 ∨ r % 8 = 3` (since `(-2 : ZMod r)` is a square).
4. `m_mod_five_ne_one` and `m_mod_seven_ne_six`: immediate from `r = 5` and `r = 7`.

We then split `OMA.R_oeis_a190638_R1_H1_R1.H1` into `Squarefree m` (`H1`) and
`¬ Squarefree m` (`H2`), carrying all proved constraints into both hypotheses.
-/

namespace OMA.R_oeis_a190638_R1_H1_R1_H1_R1

open OMA.S_oeis_a190638
open OMA.R_oeis_a190638_R1 (key)
open OMA.R_oeis_a190638_R1_H1_R1 (second_base_pow_eq_neg_one)

lemma two_le_of_primeFactors_card_eq_two {m : ℕ} (hcard : m.primeFactors.card = 2) :
    2 ≤ m := by
  by_contra h
  have hlt : m ≤ 1 := by omega
  interval_cases m <;> simp at hcard

lemma m_mod_four_eq_three {m : ℕ} (ht : isTerm (3 * m)) : m % 4 = 3 := by
  have hk := key (3 * m) ht
  omega

lemma odd_of_isTerm_three_mul {m : ℕ} (ht : isTerm (3 * m)) : Odd m := by
  have h4 := m_mod_four_eq_three ht
  exact ⟨m / 2, by omega⟩

lemma two_pow_eq_neg_one {m : ℕ} (hm : 2 ≤ m) (ht : isTerm (3 * m)) :
    (2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) = -1 := by
  have h := second_base_pow_eq_neg_one ht (by omega : 2 ≤ 3 * m)
  have h6 : 2 * (3 * m) - 1 = 6 * m - 1 := by omega
  rw [h6] at h
  exact h

lemma prime_dvd_six_mul_sub_one_mod_eight {m r : ℕ} (hm : 2 ≤ m) (ht : isTerm (3 * m))
    (hr : r.Prime) (hrd : r ∣ 6 * m - 1) : r % 8 = 1 ∨ r % 8 = 3 := by
  have hpow := two_pow_eq_neg_one hm ht
  have hcast : (2 : ZMod r) ^ (3 * m * (6 * m - 1)) = -1 := by
    have hf := congrArg (ZMod.castHom hrd (ZMod r)) hpow
    simpa [map_pow, map_neg, map_one, map_ofNat] using hf
  have hm4 := m_mod_four_eq_three ht
  have hrodd : Odd r := by
    refine hr.eq_two_or_odd.resolve_left ?_ |> fun h => by
      exact ⟨r / 2, by omega⟩
    intro hr2
    subst hr2
    omega
  have hbodd : Odd (3 * m * (6 * m - 1)) := by
    refine Nat.odd_mul.mpr ⟨Nat.odd_mul.mpr ⟨by decide, ⟨m / 2, by omega⟩⟩, ?_⟩
    exact ⟨(6 * m - 1) / 2, by omega⟩
  obtain ⟨c, hc⟩ := hbodd
  have hsq : IsSquare (((-2 : ℤ)) : ZMod r) := ⟨2 * 2 ^ c, by
    have h1 : (2 * 2 ^ c : ZMod r) * (2 * 2 ^ c) = 2 * (2 : ZMod r) ^ (2 * c + 1) := by ring
    rw [h1, ← hc, hcast]
    push_cast
    ring⟩
  have hJ : jacobiSym (-2) r ≠ -1 := fun hj => ZMod.nonsquare_of_jacobiSym_eq_neg_one hj hsq
  rw [jacobiSym.at_neg_two hrodd, ZMod.χ₈'_nat_eq_if_mod_eight] at hJ
  have hr2 : r % 2 = 1 := by
    obtain ⟨k, hk⟩ := hrodd
    omega
  by_contra hcon
  push Not at hcon
  have hr8 : r % 8 = 5 ∨ r % 8 = 7 := by omega
  rcases hr8 with h5 | h7
  · simp [h5, hr2] at hJ
  · simp [h7, hr2] at hJ

lemma m_mod_five_ne_one {m : ℕ} (hm : 2 ≤ m) (ht : isTerm (3 * m)) : m % 5 ≠ 1 := by
  intro h5
  have hd : 5 ∣ 6 * m - 1 := by omega
  have h := prime_dvd_six_mul_sub_one_mod_eight hm ht (by decide : Nat.Prime 5) hd
  omega

lemma m_mod_seven_ne_six {m : ℕ} (hm : 2 ≤ m) (ht : isTerm (3 * m)) : m % 7 ≠ 6 := by
  intro h7
  have hd : 7 ∣ 6 * m - 1 := by omega
  have h := prime_dvd_six_mul_sub_one_mod_eight hm ht (by decide : Nat.Prime 7) hd
  omega

/-- No squarefree `m` coprime to 3 with exactly two distinct prime factors yields a term `3 * m`. -/
def H1 : Prop :=
  ∀ m : ℕ, ¬ 3 ∣ m → m.primeFactors.card = 2 → Squarefree m →
    Odd m → m % 4 = 3 → m % 5 ≠ 1 → m % 7 ≠ 6 →
    (∀ r : ℕ, r.Prime → r ∣ 6 * m - 1 → r % 8 = 1 ∨ r % 8 = 3) →
    (2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) = -1 →
    ¬ isTerm (3 * m)

/-- No non-squarefree `m` coprime to 3 with exactly two distinct prime factors yields a term `3 * m`. -/
def H2 : Prop :=
  ∀ m : ℕ, ¬ 3 ∣ m → m.primeFactors.card = 2 → ¬ Squarefree m →
    Odd m → m % 4 = 3 → m % 5 ≠ 1 → m % 7 ≠ 6 →
    (∀ r : ℕ, r.Prime → r ∣ 6 * m - 1 → r % 8 = 1 ∨ r % 8 = 3) →
    (2 : ZMod (6 * m - 1)) ^ (3 * m * (6 * m - 1)) = -1 →
    ¬ isTerm (3 * m)

theorem main : H1 → H2 → OMA.R_oeis_a190638_R1_H1_R1.H1 := by
  intro h1 h2 m h3 hcard ht
  have hm : 2 ≤ m := two_le_of_primeFactors_card_eq_two hcard
  have hodd := odd_of_isTerm_three_mul ht
  have h4 := m_mod_four_eq_three ht
  have h5 := m_mod_five_ne_one hm ht
  have h7 := m_mod_seven_ne_six hm ht
  have hr : ∀ r : ℕ, r.Prime → r ∣ 6 * m - 1 → r % 8 = 1 ∨ r % 8 = 3 :=
    fun _ hrp hrd => prime_dvd_six_mul_sub_one_mod_eight hm ht hrp hrd
  have hpow := two_pow_eq_neg_one hm ht
  by_cases hsq : Squarefree m
  · exact h1 m h3 hcard hsq hodd h4 h5 h7 hr hpow ht
  · exact h2 m h3 hcard hsq hodd h4 h5 h7 hr hpow ht

end OMA.R_oeis_a190638_R1_H1_R1_H1_R1
