import OMAReductions.R_oeis_a246827_R1_H1_R1
import Mathlib

/-! The construction with the triperfect numbers 120 and 672 is due to @dogaozden.
Both witnesses follow from the same coprimality argument for the odd part of n. -/

open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a246827_R1_H1_R1.H1 := by
  intro n hn h4 hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm : 0 < m := by omega
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have coprime {t : ℕ} (k : ℕ) (h : Nat.Coprime (2 * m) t) :
      Nat.Coprime (2 ^ k * t) m :=
    Nat.Coprime.mul (Nat.Coprime.pow_left k c2)
      (Nat.Coprime.coprime_dvd_left (show m ∣ 2 * m from Dvd.intro_left 2 rfl) h).symm
  obtain ⟨P, hP, hσ, hcop⟩ : ∃ P : ℕ, 0 < P ∧ sigma 1 P = 3 * P ∧ Nat.Coprime P m := by
    rcases hc with h | h
    · exact ⟨120, by decide, by decide +kernel, coprime 3 h⟩
    · exact ⟨672, by decide, by decide +kernel, coprime 5 h⟩
  refine ⟨P * m, Nat.mul_pos hP hm, ?_⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
    isMultiplicative_sigma.map_mul_of_coprime c2, hσ, show sigma 1 2 = 3 by decide +kernel]
  have hP' : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp
