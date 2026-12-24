import OMAReductions.R_oeis_a116020_R1

-- Reduction oeis-a116020.R1.H1.R1 of step oeis-a116020.R1.H1
-- Credit: @EN1AK
--
-- Five further periodic obstructions are proved here:
--   n % 60 = 46 gives 61 ∣ Q, n % 44 = 38 gives 89 ∣ P,
--   n % 78 = 74 gives 157 ∣ Q, n % 98 = 86 gives 197 ∣ P,
--   n % 99 = 54 gives 397 ∣ P.
-- The two remaining hypotheses are the disjoint classes modulo 12.

namespace OMA.R_oeis_a116020_R1_H1_R1

open OMA.R_oeis_a116020_R1

/-- The surviving class divisible by three. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 12 = 6 → n % 5 ≠ 1 → n % 13 ≠ 7 → n % 21 ≠ 2 →
    n % 22 ≠ 18 → n % 60 ≠ 46 → n % 44 ≠ 38 → n % 78 ≠ 74 → n % 98 ≠ 86 →
    n % 99 ≠ 54 → ¬ ((4 * 10 ^ n + 1).Prime ∧ ((4 * 10 ^ n - 13) / 9).Prime)

/-- The surviving class congruent to two modulo three. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 12 = 2 → n % 5 ≠ 1 → n % 13 ≠ 7 → n % 21 ≠ 2 →
    n % 22 ≠ 18 → n % 60 ≠ 46 → n % 44 ≠ 38 → n % 78 ≠ 74 → n % 98 ≠ 86 →
    n % 99 ≠ 54 → ¬ ((4 * 10 ^ n + 1).Prime ∧ ((4 * 10 ^ n - 13) / 9).Prime)

lemma extra_core (n : ℕ) (hn : 4 ≤ n) (hP : (4 * 10 ^ n + 1).Prime)
    (hQ : ((4 * 10 ^ n - 13) / 9).Prime) :
    n % 60 ≠ 46 ∧ n % 44 ≠ 38 ∧ n % 78 ≠ 74 ∧ n % 98 ≠ 86 ∧ n % 99 ≠ 54 := by
  have hbig : 10000 ≤ 10 ^ n := by
    calc 10000 = 10 ^ 4 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have m61 := pmod n 60 (9 * 61) (by norm_num)
  have m89 := pmod n 44 89 (by norm_num)
  have m157 := pmod n 78 (9 * 157) (by norm_num)
  have m197 := pmod n 98 197 (by norm_num)
  have m397 := pmod n 99 397 (by norm_num)
  generalize 10 ^ n = T at hP hQ hbig m61 m89 m157 m197 m397
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h] at m61
    norm_num at m61
    exact np hQ (r := 61) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m89
    norm_num at m89
    exact np hP (r := 89) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m157
    norm_num at m157
    exact np hQ (r := 157) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m197
    norm_num at m197
    exact np hP (r := 197) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m397
    norm_num at m397
    exact np hP (r := 397) (by omega) (by norm_num) (by omega)

lemma classes (n : ℕ) (h4 : n % 4 = 2) (h3 : n % 3 ≠ 1) :
    n % 12 = 6 ∨ n % 12 = 2 := by
  omega

theorem main : H1 → H2 → OMA.R_oeis_a116020_R1.H1 := by
  intro h0 h2 n hn h4 h3 h5 h13 h21 h22 hprime
  obtain ⟨hP, hQ⟩ := hprime
  obtain ⟨c60, c44, c78, c98, c99⟩ := extra_core n hn hP hQ
  have hc := classes n h4 h3
  rcases hc with hc | hc
  · exact h0 n hn hc h5 h13 h21 h22 c60 c44 c78 c98 c99 ⟨hP, hQ⟩
  · exact h2 n hn hc h5 h13 h21 h22 c60 c44 c78 c98 c99 ⟨hP, hQ⟩

end OMA.R_oeis_a116020_R1_H1_R1
