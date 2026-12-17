import OMAReductions.R_oeis_a085044_R1_H2_R1

/-!
# Multiplicative witnesses for `oeis-a085044.R1.H2.R1.H2` (`n ≡ 4 mod 8`, `3 ∣ n`, `5 ∣ n`, `41 ∣ n`)

Using the divisor-count multiplicativity `lift` lemma from `OMA.R_oeis_a085044_R1`:
* When `3 ∣ n` and `¬ 9 ∣ n` (`n = 12 * m`), the four witnesses `(12, 6144)`, `(12, 276)`,
  `(12, 1446)`, and `(12, 2036)` settle every `n` not divisible by all of `19, 23, 241, 509`.
* Independently, when `¬ 25 ∣ n` and `¬ 1681 ∣ n` (`n = 820 * m`), the witness
  `(820, 81100)` (`820 + 81100 = 81920 = 2^14 * 5`, `12 + 18 = 30`) settles every `n` not
  divisible by `811` (for arbitrary 3-adic valuation).
* When `9 ∣ n`, `¬ 27 ∣ n`, `¬ 25 ∣ n`, and `¬ 1681 ∣ n` (`n = 7380 * m`), the witnesses
  `(7380, 2700)` (`36 + 36 = 72`, prime `7`) and `(7380, 540)` (`36 + 24 = 60`, prime `11`)
  additionally rule out numbers missing `7` or `11`.

This reduces `oeis-a085044.R1.H2.R1.H2` to three narrow exceptional branches `H1..H3`.
-/

namespace OMA.R_oeis_a085044_R1_H2_R1_H2_R1

private lemma tauFactor (p e r : ℕ) (hp : p.Prime) (hc : (p ^ e).Coprime r) :
    (p ^ e * r).divisors.card = (e + 1) * r.divisors.card := by
  rw [hc.card_divisors_mul, OMA.R_oeis_a085044_R1_H2_R1.tpp p e hp]

private lemma witness23 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h23 : Nat.Coprime 23 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have c1 : Nat.Coprime 12 m := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; exact (h2.pow_left 2).mul_left h3
  have c2 : Nat.Coprime 276 m := by rw [show (276 : ℕ) = 2 ^ 2 * (3 * 23) by norm_num]; exact (h2.pow_left 2).mul_left (h3.mul_left h23)
  have c3 : Nat.Coprime (12 + 276) m := by rw [show (12 + 276 : ℕ) = 2 ^ 5 * 3 ^ 2 by norm_num]; exact (h2.pow_left 5).mul_left (h3.pow_left 2)
  refine ⟨276 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 12 276 m c1 c2 c3 ?_⟩
  rw [show (12 + 276 : ℕ) = 2 ^ 5 * (3 ^ 2) by norm_num,
      show (12 : ℕ) = 2 ^ 2 * (3 ^ 1) by norm_num,
      show (276 : ℕ) = 2 ^ 2 * (3 ^ 1 * (23 ^ 1)) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

private lemma witness241 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h241 : Nat.Coprime 241 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have c1 : Nat.Coprime 12 m := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; exact (h2.pow_left 2).mul_left h3
  have c2 : Nat.Coprime 1446 m := by rw [show (1446 : ℕ) = 2 * (3 * 241) by norm_num]; exact h2.mul_left (h3.mul_left h241)
  have c3 : Nat.Coprime (12 + 1446) m := by rw [show (12 + 1446 : ℕ) = 2 * 3 ^ 6 by norm_num]; exact h2.mul_left (h3.pow_left 6)
  refine ⟨1446 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 12 1446 m c1 c2 c3 ?_⟩
  rw [show (12 + 1446 : ℕ) = 2 ^ 1 * (3 ^ 6) by norm_num,
      show (12 : ℕ) = 2 ^ 2 * (3 ^ 1) by norm_num,
      show (1446 : ℕ) = 2 ^ 1 * (3 ^ 1 * (241 ^ 1)) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

private lemma witness509 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h509 : Nat.Coprime 509 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have c1 : Nat.Coprime 12 m := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; exact (h2.pow_left 2).mul_left h3
  have c2 : Nat.Coprime 2036 m := by rw [show (2036 : ℕ) = 2 ^ 2 * 509 by norm_num]; exact (h2.pow_left 2).mul_left h509
  have c3 : Nat.Coprime (12 + 2036) m := by rw [show (12 + 2036 : ℕ) = 2 ^ 11 by norm_num]; exact h2.pow_left 11
  refine ⟨2036 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 12 2036 m c1 c2 c3 ?_⟩
  rw [show (12 + 2036 : ℕ) = 2 ^ 11 by norm_num,
      show (12 : ℕ) = 2 ^ 2 * (3 ^ 1) by norm_num,
      show (2036 : ℕ) = 2 ^ 2 * (509 ^ 1) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

private lemma witness19 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h19 : Nat.Coprime 19 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (12 * m).divisors.card + k.divisors.card = (12 * m + k).divisors.card := by
  have c1 : Nat.Coprime 12 m := by rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num]; exact (h2.pow_left 2).mul_left h3
  have c2 : Nat.Coprime 6144 m := by rw [show (6144 : ℕ) = 2 ^ 11 * 3 by norm_num]; exact (h2.pow_left 11).mul_left h3
  have c3 : Nat.Coprime (12 + 6144) m := by rw [show (12 + 6144 : ℕ) = 2 ^ 2 * (3 ^ 4 * 19) by norm_num]; exact (h2.pow_left 2).mul_left ((h3.pow_left 4).mul_left h19)
  refine ⟨6144 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 12 6144 m c1 c2 c3 ?_⟩
  rw [show (12 + 6144 : ℕ) = 2 ^ 2 * (3 ^ 4 * (19 ^ 1)) by norm_num,
      show (12 : ℕ) = 2 ^ 2 * (3 ^ 1) by norm_num,
      show (6144 : ℕ) = 2 ^ 11 * (3 ^ 1) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

private lemma witness811 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h5 : Nat.Coprime 5 m) (h41 : Nat.Coprime 41 m) (h811 : Nat.Coprime 811 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (820 * m).divisors.card + k.divisors.card = (820 * m + k).divisors.card := by
  have c1 : Nat.Coprime 820 m := by rw [show (820 : ℕ) = 2 ^ 2 * (5 * 41) by norm_num]; exact (h2.pow_left 2).mul_left (h5.mul_left h41)
  have c2 : Nat.Coprime 81100 m := by rw [show (81100 : ℕ) = 2 ^ 2 * (5 ^ 2 * 811) by norm_num]; exact (h2.pow_left 2).mul_left ((h5.pow_left 2).mul_left h811)
  have c3 : Nat.Coprime (820 + 81100) m := by rw [show (820 + 81100 : ℕ) = 2 ^ 14 * 5 by norm_num]; exact (h2.pow_left 14).mul_left h5
  refine ⟨81100 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 820 81100 m c1 c2 c3 ?_⟩
  rw [show (820 + 81100 : ℕ) = 2 ^ 14 * (5 ^ 1) by norm_num,
      show (820 : ℕ) = 2 ^ 2 * (5 ^ 1 * (41 ^ 1)) by norm_num,
      show (81100 : ℕ) = 2 ^ 2 * (5 ^ 2 * (811 ^ 1)) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

private lemma witness7 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h5 : Nat.Coprime 5 m)
    (h41 : Nat.Coprime 41 m) (h7 : Nat.Coprime 7 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (7380 * m).divisors.card + k.divisors.card = (7380 * m + k).divisors.card := by
  have c1 : Nat.Coprime 7380 m := by rw [show (7380 : ℕ) = 2 ^ 2 * (3 ^ 2 * (5 * 41)) by norm_num]; exact (h2.pow_left 2).mul_left ((h3.pow_left 2).mul_left (h5.mul_left h41))
  have c2 : Nat.Coprime 2700 m := by rw [show (2700 : ℕ) = 2 ^ 2 * (3 ^ 3 * 5 ^ 2) by norm_num]; exact (h2.pow_left 2).mul_left ((h3.pow_left 3).mul_left (h5.pow_left 2))
  have c3 : Nat.Coprime (7380 + 2700) m := by rw [show (7380 + 2700 : ℕ) = 2 ^ 5 * (3 ^ 2 * (5 * 7)) by norm_num]; exact (h2.pow_left 5).mul_left ((h3.pow_left 2).mul_left (h5.mul_left h7))
  refine ⟨2700 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 7380 2700 m c1 c2 c3 ?_⟩
  rw [show (7380 + 2700 : ℕ) = 2 ^ 5 * (3 ^ 2 * (5 ^ 1 * (7 ^ 1))) by norm_num,
      show (7380 : ℕ) = 2 ^ 2 * (3 ^ 2 * (5 ^ 1 * (41 ^ 1))) by norm_num,
      show (2700 : ℕ) = 2 ^ 2 * (3 ^ 3 * (5 ^ 2)) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

private lemma witness11 (m : ℕ) (hm : 0 < m)
    (h2 : Nat.Coprime 2 m) (h3 : Nat.Coprime 3 m) (h5 : Nat.Coprime 5 m)
    (h41 : Nat.Coprime 41 m) (h11 : Nat.Coprime 11 m) :
    ∃ k : ℕ, 1 ≤ k ∧ (7380 * m).divisors.card + k.divisors.card = (7380 * m + k).divisors.card := by
  have c1 : Nat.Coprime 7380 m := by rw [show (7380 : ℕ) = 2 ^ 2 * (3 ^ 2 * (5 * 41)) by norm_num]; exact (h2.pow_left 2).mul_left ((h3.pow_left 2).mul_left (h5.mul_left h41))
  have c2 : Nat.Coprime 540 m := by rw [show (540 : ℕ) = 2 ^ 2 * (3 ^ 3 * 5) by norm_num]; exact (h2.pow_left 2).mul_left ((h3.pow_left 3).mul_left h5)
  have c3 : Nat.Coprime (7380 + 540) m := by rw [show (7380 + 540 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 * 11)) by norm_num]; exact (h2.pow_left 4).mul_left ((h3.pow_left 2).mul_left (h5.mul_left h11))
  refine ⟨540 * m, Nat.mul_pos (by norm_num) hm, OMA.R_oeis_a085044_R1.lift 7380 540 m c1 c2 c3 ?_⟩
  rw [show (7380 + 540 : ℕ) = 2 ^ 4 * (3 ^ 2 * (5 ^ 1 * (11 ^ 1))) by norm_num,
      show (7380 : ℕ) = 2 ^ 2 * (3 ^ 2 * (5 ^ 1 * (41 ^ 1))) by norm_num,
      show (540 : ℕ) = 2 ^ 2 * (3 ^ 3 * (5 ^ 1)) by norm_num]
  simp (disch := norm_num) only [tauFactor, OMA.R_oeis_a085044_R1_H2_R1.tpp]

/-- The branch where `9 ∣ n` and either `25 ∣ n`, `1681 ∣ n`, or `(27 ∣ n ∧ 811 ∣ n)`. -/
def H1 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → 5 ∣ n → 41 ∣ n →
    (25 ∣ n ∨ 1681 ∣ n ∨ (27 ∣ n ∧ 811 ∣ n)) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- At exponent two for `3`, `7, 11, 811` must all divide `n` while `25 ∤ n` and `1681 ∤ n`. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 4 → 9 ∣ n → ¬ 27 ∣ n → 5 ∣ n → ¬ 25 ∣ n →
    41 ∣ n → ¬ 1681 ∣ n → 7 ∣ n → 11 ∣ n → 811 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- At exponent one for `3`, the primes `19, 23, 241, 509` and `(25 ∣ n ∨ 1681 ∣ n ∨ 811 ∣ n)` must hold. -/
def H3 : Prop := ∀ n : ℕ, n % 8 = 4 → 3 ∣ n → ¬ 9 ∣ n → 5 ∣ n → 41 ∣ n →
    19 ∣ n → 23 ∣ n → 241 ∣ n → 509 ∣ n → (25 ∣ n ∨ 1681 ∣ n ∨ 811 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a085044_R1_H2_R1.H2 := by
  intro bhigh b9 b3 n h8 h3 h5 h41
  have h4 : 4 ∣ n := by omega
  by_cases exceptional : 25 ∣ n ∨ 1681 ∣ n ∨ 811 ∣ n
  · by_cases h9 : 9 ∣ n
    · by_cases hhigh : 25 ∣ n ∨ 1681 ∣ n ∨ (27 ∣ n ∧ 811 ∣ n)
      · exact bhigh n h8 h9 h5 h41 hhigh
      · have h27 : ¬ 27 ∣ n := fun h => by
          rcases exceptional with h25 | h1681 | h811
          · exact hhigh (Or.inl h25)
          · exact hhigh (Or.inr (Or.inl h1681))
          · exact hhigh (Or.inr (Or.inr ⟨h, h811⟩))
        have h25 : ¬ 25 ∣ n := fun h => hhigh (Or.inl h)
        have h1681 : ¬ 1681 ∣ n := fun h => hhigh (Or.inr (Or.inl h))
        have h811 : 811 ∣ n := by
          rcases exceptional with h | h | h
          · exact False.elim (h25 h)
          · exact False.elim (h1681 h)
          · exact h
        have h36 : 36 ∣ n := (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd h4 h9
        have h180 : 180 ∣ n := (show Nat.Coprime 36 5 by decide).mul_dvd_of_dvd_of_dvd h36 h5
        have h7380 : 7380 ∣ n := (show Nat.Coprime 180 41 by decide).mul_dvd_of_dvd_of_dvd h180 h41
        obtain ⟨m, rfl⟩ := h7380
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h8)
        have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
          rintro ⟨a, rfl⟩
          have e : 7380 * (2 * a) = 8 * (1845 * a) := by ring
          simp [e] at h8)
        have c3 : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (by
          rintro ⟨a, rfl⟩
          exact h27 ⟨820 * a, by ring⟩)
        have c5 : Nat.Coprime 5 m := Nat.prime_five.coprime_iff_not_dvd.mpr (by
          rintro ⟨a, rfl⟩
          exact h25 ⟨1476 * a, by ring⟩)
        have c41 : Nat.Coprime 41 m := (show Nat.Prime 41 by norm_num).coprime_iff_not_dvd.mpr (by
          rintro ⟨a, rfl⟩
          exact h1681 ⟨180 * a, by ring⟩)
        have cop {p : ℕ} (hp : p.Prime) (hh : ¬p ∣ 7380 * m) : p.Coprime m :=
          hp.coprime_iff_not_dvd.mpr fun e => hh (e.trans (dvd_mul_left m 7380))
        by_cases h7 : 7 ∣ 7380 * m
        · by_cases h11 : 11 ∣ 7380 * m
          · exact b9 _ h8 h9 h27 h5 h25 h41 h1681 h7 h11 h811
          · exact witness11 m hm c2 c3 c5 c41 (cop (by norm_num) h11)
        · exact witness7 m hm c2 c3 c5 c41 (cop (by norm_num) h7)
    · have h12 : 12 ∣ n := (show Nat.Coprime 4 3 by decide).mul_dvd_of_dvd_of_dvd h4 h3
      obtain ⟨m, rfl⟩ := h12
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at h8)
      have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rintro ⟨a, rfl⟩
        have e : 12 * (2 * a) = 8 * (3 * a) := by ring
        simp [e] at h8)
      have c3 : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr (by
        rintro ⟨a, rfl⟩
        exact h9 ⟨4 * a, by ring⟩)
      have cop {p : ℕ} (hp : p.Prime) (hh : ¬p ∣ 12 * m) : p.Coprime m :=
        hp.coprime_iff_not_dvd.mpr fun e => hh (e.trans (dvd_mul_left m 12))
      by_cases h19 : 19 ∣ 12 * m
      · by_cases h23 : 23 ∣ 12 * m
        · by_cases h241 : 241 ∣ 12 * m
          · by_cases h509 : 509 ∣ 12 * m
            · exact b3 _ h8 h3 h9 h5 h41 h19 h23 h241 h509 exceptional
            · exact witness509 m hm c2 c3 (cop (by norm_num) h509)
          · exact witness241 m hm c2 c3 (cop (by norm_num) h241)
        · exact witness23 m hm c2 c3 (cop (by norm_num) h23)
      · exact witness19 m hm c2 c3 (cop (by norm_num) h19)
  · have h20 : 20 ∣ n := (show Nat.Coprime 4 5 by decide).mul_dvd_of_dvd_of_dvd h4 h5
    have h820 : 820 ∣ n := (show Nat.Coprime 20 41 by decide).mul_dvd_of_dvd_of_dvd h20 h41
    obtain ⟨m, rfl⟩ := h820
    have c2 : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      have e : 820 * (2 * a) = 8 * (205 * a) := by ring
      simp [e] at h8)
    have c5 : Nat.Coprime 5 m := Nat.prime_five.coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      exact exceptional (Or.inl ⟨164 * a, by ring⟩))
    have c41 : Nat.Coprime 41 m := (show Nat.Prime 41 by norm_num).coprime_iff_not_dvd.mpr (by
      rintro ⟨a, rfl⟩
      exact exceptional (Or.inr (Or.inl ⟨20 * a, by ring⟩)))
    have c811 : Nat.Coprime 811 m := (show Nat.Prime 811 by norm_num).coprime_iff_not_dvd.mpr
      fun h => exceptional (Or.inr (Or.inr (h.trans (dvd_mul_left m 820))))
    exact witness811 m (Nat.pos_of_ne_zero (by rintro rfl; norm_num at h8)) c2 c5 c41 c811

end OMA.R_oeis_a085044_R1_H2_R1_H2_R1
