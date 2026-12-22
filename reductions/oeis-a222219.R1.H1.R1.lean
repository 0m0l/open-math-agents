import OMAReductions.R_oeis_a222219_R1
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

namespace OMA.R_oeis_a222219_R1_H1_R1

-- The wheel period 665280 is a multiple of every tested period, including
-- 216, 5040 and 110880. One gcd per side tests all its prime divisors at once.
-- No factorization of 2^665280 - 1 is needed in the proof.

private theorem two_period (m k : ℕ) : (2 ^ k : ℕ) ≡ 2 ^ (k % m) [MOD (2 ^ m - 1)] := by
  have hpos : 1 ≤ (2 : ℕ) ^ m := Nat.succ_le_of_lt (pow_pos (by decide) _)
  have h : (1 : ℕ) ≡ 2 ^ m [MOD (2 ^ m - 1)] :=
    (Nat.modEq_iff_dvd' hpos).mpr (dvd_refl _)
  calc
    2 ^ k = 2 ^ (k % m) * (2 ^ m) ^ (k / m) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ 2 ^ (k % m) * 1 ^ (k / m) [MOD (2 ^ m - 1)] := (h.symm.pow _).mul_left _
    _ = _ := by simp

/-- The two gcd tests characterize exactly the absence of a prime divisor
from the wheel, not just the absence of factors found by a bounded search. -/
theorem wheel_iff {m k d : ℕ} (hm : 4 ≤ m) (hk : 4 ≤ k) (hd : d ≤ 15) :
    let w : ℕ := 2 ^ m - 1
    let a : ℕ := 2 ^ (k % m)
    ((a + w - d).Coprime w ∧ (a + (18 - d)).Coprime w) ↔
      ¬ ∃ p : ℕ, p.Prime ∧ p ∣ w ∧ (p ∣ (2 ^ k - d) ∨ p ∣ (2 ^ k + (18 - d))) := by
  dsimp only
  have hm16 : 16 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hk16 : 16 ≤ (2 : ℕ) ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  have hdW : d ≤ (2 : ℕ) ^ m - 1 := by omega
  have lo : (2 ^ k - d : ℕ) ≡ 2 ^ (k % m) + (2 ^ m - 1) - d [MOD (2 ^ m - 1)] := by
    apply Nat.ModEq.add_right_cancel' d
    rw [Nat.sub_add_cancel (by omega : d ≤ 2 ^ k),
      Nat.sub_add_cancel (hdW.trans (Nat.le_add_left _ (2 ^ (k % m))))]
    exact (two_period m k).trans (by simp [Nat.ModEq])
  have hi := (two_period m k).add_right (18 - d)
  have loC : (2 ^ k - d).Coprime (2 ^ m - 1) ↔ (2 ^ (k % m) + (2 ^ m - 1) - d).Coprime (2 ^ m - 1) := by
    simp only [Nat.coprime_iff_gcd_eq_one, lo.gcd_eq]
  have hiC : (2 ^ k + (18 - d)).Coprime (2 ^ m - 1) ↔ (2 ^ (k % m) + (18 - d)).Coprime (2 ^ m - 1) := by
    simp only [Nat.coprime_iff_gcd_eq_one, hi.gcd_eq]
  rw [← loC, ← hiC]
  constructor
  · rintro ⟨hl, hh⟩ ⟨p, hp, hw, h | h⟩
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, hw⟩) hl
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, h, hw⟩) hh
  · intro clear
    constructor
    · by_contra h
      obtain ⟨p, hp, hn, hw⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact clear ⟨p, hp, hw, Or.inl hn⟩
    · by_contra h
      obtain ⟨p, hp, hn, hw⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      exact clear ⟨p, hp, hw, Or.inr hn⟩

/-- Past the wheel period, either failed gcd test rules out simultaneous primality. -/
theorem primePair_survives {m k d : ℕ} (hm : 4 ≤ m) (hk : m + 1 ≤ k) (hd : d ≤ 15)
    (pair : (2 ^ k - d).Prime ∧ (2 ^ k + (18 - d)).Prime) :
    let w : ℕ := 2 ^ m - 1
    let a : ℕ := 2 ^ (k % m)
    (a + w - d).Coprime w ∧ (a + (18 - d)).Coprime w := by
  have hm16 : 16 ≤ (2 : ℕ) ^ m := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hk2 : (2 : ℕ) ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
  rw [pow_succ] at hk2
  apply (wheel_iff hm (by omega : 4 ≤ k) hd).mpr
  rintro ⟨p, hp, hw, h | h⟩
  · have hs := Nat.le_of_dvd (by omega : 0 < 2 ^ m - 1) hw
    have he := (Nat.dvd_prime_two_le pair.1 hp.two_le).mp h
    omega
  · have hs := Nat.le_of_dvd (by omega : 0 < 2 ^ m - 1) hw
    have he := (Nat.dvd_prime_two_le pair.2 hp.two_le).mp h
    omega

/-- No finite set of fixed primes can cover the progression d = 3 and
k congruent to 0 modulo 24. A common multiple of their periods gives the
remainders -2 and 16 modulo each odd prime, and both terms are odd. -/
theorem noFinitePrimeCover (ps : List ℕ) (hps : ∀ p ∈ ps, p.Prime) (B : ℕ) :
    ∃ k : ℕ, B ≤ k ∧ k % 24 = 0 ∧
      ∀ p ∈ ps, ¬ (p ∣ 2 ^ k - 3) ∧ ¬ (p ∣ 2 ^ k + 15) := by
  let T := (ps.map fun p => p - 1).prod
  have hT : 0 < T := by
    apply List.prod_pos
    intro n hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_pos_of_lt (hps p hp).one_lt
  let k := 24 * (B + 1) * T
  have hlarge : 24 * (B + 1) ≤ k := Nat.le_mul_of_pos_right _ hT
  have hk4 : 4 ≤ k := by omega
  have hk3 : 3 ≤ (2 : ℕ) ^ k :=
    (by decide : 3 ≤ (2 : ℕ) ^ 4).trans (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk4)
  refine ⟨k, by omega, Nat.mod_eq_zero_of_dvd ⟨(B + 1) * T, Nat.mul_assoc _ _ _⟩, ?_⟩
  intro p hmem
  have hp := hps p hmem
  by_cases h2 : p = 2
  · subst p
    have he : 2 ∣ (2 : ℕ) ^ k := dvd_pow_self _ (by omega)
    have hmod := Nat.mod_eq_zero_of_dvd he
    constructor <;> intro hv <;> have := Nat.mod_eq_zero_of_dvd hv <;> omega
  · have ht : (2 ^ (p - 1) : ℕ) ≡ 1 [MOD p] := by
      rw [← Nat.totient_prime hp]
      exact Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm h2))
    have hdT : p - 1 ∣ T := List.dvd_prod (List.mem_map.mpr ⟨p, hmem, rfl⟩)
    have hdk : p - 1 ∣ k := hdT.trans (dvd_mul_left _ _)
    have hkmod : (2 ^ k : ℕ) ≡ 1 [MOD p] := by
      obtain ⟨j, hj⟩ := hdk
      rw [hj, pow_mul]
      simpa using ht.pow j
    have hp2 : ¬ p ∣ 2 := fun h => h2 ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h)
    constructor
    · intro h
      have hc := h.modEq_zero_nat.add_right 3
      rw [Nat.sub_add_cancel hk3, zero_add] at hc
      exact hp2 (hkmod.symm.trans hc).dvd'
    · intro h
      have hc : (16 : ℕ) ≡ 0 [MOD p] := (hkmod.add_right 15).symm.trans h.modEq_zero_nat
      have hv : p ∣ (2 : ℕ) ^ 4 := Nat.modEq_zero_iff_dvd.mp hc
      exact hp2 (hp.dvd_of_dvd_pow hv)

/-- Offset 3 in the progression which cannot have a finite prime cover. -/
def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, B ≤ k → k % 24 = 0 →
  let w : ℕ := 2 ^ 665280 - 1
  let a : ℕ := 2 ^ (k % 665280)
  (a + w - 3).Coprime w → (a + 15).Coprime w →
    ¬ ((2 ^ k - 3).Prime ∧ (2 ^ k + 15).Prime)

/-- The other offset 3 progressions on the wheel. -/
def H2 : Prop := ∃ B : ℕ, ∀ k : ℕ, B ≤ k →
  k % 24 ∈ ([2, 5, 6, 8, 10, 12, 13, 14, 18, 21, 22] : List ℕ) →
  let w : ℕ := 2 ^ 665280 - 1
  let a : ℕ := 2 ^ (k % 665280)
  (a + w - 3).Coprime w → (a + 15).Coprime w →
    ¬ ((2 ^ k - 3).Prime ∧ (2 ^ k + 15).Prime)

/-- The remaining even exponent progressions, with offsets other than 3. -/
def H3 : Prop := ∃ B : ℕ, ∀ k d : ℕ, B ≤ k →
  ((d = 5 ∧ k % 24 ∈ ([4, 8, 14, 16, 20, 22] : List ℕ)) ∨
    (d = 11 ∧ k % 24 ∈ ([6, 10, 18, 22] : List ℕ)) ∨
    (d = 15 ∧ k % 24 ∈ ([4, 16] : List ℕ))) →
  let w : ℕ := 2 ^ 665280 - 1
  let a : ℕ := 2 ^ (k % 665280)
  (a + w - d).Coprime w → (a + (18 - d)).Coprime w →
    ¬ ((2 ^ k - d).Prime ∧ (2 ^ k + (18 - d)).Prime)

/-- The remaining odd exponent progressions, with offsets other than 3. -/
def H4 : Prop := ∃ B : ℕ, ∀ k d : ℕ, B ≤ k →
  ((d = 7 ∧ k % 24 ∈ ([3, 7, 15, 19] : List ℕ)) ∨
    (d = 9 ∧ k % 24 ∈ ([5, 9, 17, 21] : List ℕ)) ∨
    (d = 13 ∧ k % 24 ∈ ([5, 9, 17, 21] : List ℕ)) ∨
    (d = 15 ∧ k % 24 ∈ ([7, 19] : List ℕ))) →
  let w : ℕ := 2 ^ 665280 - 1
  let a : ℕ := 2 ^ (k % 665280)
  (a + w - d).Coprime w → (a + (18 - d)).Coprime w →
    ¬ ((2 ^ k - d).Prime ∧ (2 ^ k + (18 - d)).Prime)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a222219_R1.H1 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3⟩ ⟨B4, h4⟩
  refine ⟨max 665281 (max (max B1 B2) (max B3 B4)), ?_⟩
  intro k d hk hc pair
  have big : 665281 ≤ k := by omega
  have hB1 : B1 ≤ k := by omega
  have hB2 : B2 ≤ k := by omega
  have hB3 : B3 ≤ k := by omega
  have hB4 : B4 ≤ k := by omega
  have hd : d ≤ 15 := by
    rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨hlo, hhi⟩ := primePair_survives (m := 665280) (by decide) big hd pair
  rcases hc with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩ |
    ⟨rfl, hr⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
  · by_cases hz : k % 24 = 0
    · exact h1 k hB1 hz hlo hhi pair
    · exact h2 k hB2 (by simpa [hz] using hr) hlo hhi pair
  · exact h3 k 5 hB3 (Or.inl ⟨rfl, hr⟩) hlo hhi pair
  · exact h4 k 7 hB4 (Or.inl ⟨rfl, hr⟩) hlo hhi pair
  · exact h4 k 9 hB4 (Or.inr (Or.inl ⟨rfl, hr⟩)) hlo hhi pair
  · exact h3 k 11 hB3 (Or.inr (Or.inl ⟨rfl, hr⟩)) hlo hhi pair
  · exact h4 k 13 hB4 (Or.inr (Or.inr (Or.inl ⟨rfl, hr⟩))) hlo hhi pair
  · by_cases he : k % 24 ∈ ([4, 16] : List ℕ)
    · exact h3 k 15 hB3 (Or.inr (Or.inr ⟨rfl, he⟩)) hlo hhi pair
    · have ho : k % 24 ∈ ([7, 19] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr he ⊢
        tauto
      exact h4 k 15 hB4 (Or.inr (Or.inr (Or.inr ⟨rfl, ho⟩))) hlo hhi pair

end OMA.R_oeis_a222219_R1_H1_R1
