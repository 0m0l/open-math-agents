import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1_H2_R1

/-- Fullness descends to each coprime factor. -/
def H1 : Prop :=
  ∀ x y : ℕ, Nat.Coprime x y → Nat.Full 3 (x * y) → Nat.Full 3 x

/-- A square search with three free parameters. The exponents cover every
integer at least three by starting from 3, 4 or 5 and adding threes.
The threshold on the square root corresponds to n > 100000. -/
def H2 : Prop :=
  ∃ a b c t : ℕ, 200001 < t ∧ t ^ 2 = 4 * (a ^ 3 * b ^ 4 * c ^ 5) + 1

theorem descent : H1 := by
  intro x y hxy h p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hc : Nat.Coprime p y := Nat.Coprime.of_dvd_left hd hxy
  by_cases hy : y = 0
  · subst y
    exact False.elim (hpr.ne_one (by simpa using hc))
  apply (hc.pow_left 3).dvd_of_dvd_mul_right
  exact h p (hpr.mem_primeFactors (dvd_mul_of_dvd_left hd y)
    (mul_ne_zero (Nat.mem_primeFactors.mp hp).2.2 hy))

lemma full_monomial (a b c : ℕ) : Nat.Full 3 (a ^ 3 * b ^ 4 * c ^ 5) := by
  intro p hp
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hpr.dvd_mul.mp hd with hab | hc
  · apply dvd_mul_of_dvd_left
    rcases hpr.dvd_mul.mp hab with ha | hb
    · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow ha) 3) _
    · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow hb) 3).trans
        (pow_dvd_pow b (by decide : 3 ≤ 4))) _
  · exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hpr.dvd_of_dvd_pow hc) 3).trans
      (pow_dvd_pow c (by decide : 3 ≤ 5))) _

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1.H2 := by
  rintro splitFull ⟨a, b, c, t, ht, he⟩
  let n := t / 2
  have hodd : t = 2 * n + 1 := by
    by_contra h
    have hev : t = 2 * n := by unfold n at *; omega
    rw [hev, mul_pow] at he
    omega
  have hn : 100000 < n := by omega
  have hprod : n * (n + 1) = a ^ 3 * b ^ 4 * c ^ 5 := by
    rw [hodd] at he
    nlinarith only [he]
  have hf : Nat.Full 3 (n * (n + 1)) := hprod.symm ▸ full_monomial a b c
  have hc : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1.abc_radical_of_r1h2
  exact ⟨n, hn, splitFull _ _ hc hf, splitFull _ _ hc.symm (by rwa [mul_comm])⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R1_H2_R1_H2_R1
