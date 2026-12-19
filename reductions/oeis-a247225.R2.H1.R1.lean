import OMAReductions.R_oeis_a247225_R2

-- Reduction oeis-a247225.R2.H1.R1 of step oeis-a247225.R2.H1
-- Credit: @EN1AK

namespace OMA.R_oeis_a247225_R2_H1_R1

open OMA.S_oeis_a247225

/-- Every individual prime occurs in the prime support of arbitrarily late terms. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ B : ℕ, ∃ i ≥ B, p ∣ a i

/-- A genuinely new prime can be adjoined to any persistent finite prime support. -/
def H2 : Prop :=
  ∀ m p : ℕ, 1 < m → p.Prime → ¬p ∣ m →
    (∀ B : ℕ, ∃ i ≥ B, ∀ q : ℕ, q.Prime → q ∣ m → q ∣ a i) →
    ∀ B : ℕ, ∃ i ≥ B, ∀ q : ℕ, q.Prime → q ∣ m * p → q ∣ a i

theorem main : H1 → H2 → OMA.R_oeis_a247225_R2.H1 := by
  intro hPrime hExtend m hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hmpos : 0 < m := by omega
    have hdpos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hmpos hpm) hp.pos
    by_cases hd1 : m / p = 1
    · have hmeq : m = p := by
        calc
          m = m / p * p := (Nat.div_mul_cancel hpm).symm
          _ = p := by rw [hd1, Nat.one_mul]
      intro B
      obtain ⟨i, hi, hpi⟩ := hPrime p hp B
      refine ⟨i, hi, ?_⟩
      intro q hq hqm
      rw [hmeq] at hqm
      rcases (Nat.dvd_prime hp).mp hqm with hq1 | hqp
      · exact (hq.ne_one hq1).elim
      · rwa [hqp]
    · have hdgt : 1 < m / p := by omega
      have hdlt : m / p < m := Nat.div_lt_self hmpos hp.one_lt
      have hGood := ih (m / p) hdlt hdgt
      by_cases hpd : p ∣ m / p
      · intro B
        obtain ⟨i, hi, hSupport⟩ := hGood B
        refine ⟨i, hi, ?_⟩
        intro q hq hqm
        apply hSupport q hq
        have hdecomp : m / p * p = m := Nat.div_mul_cancel hpm
        rw [← hdecomp] at hqm
        rcases (Nat.Prime.dvd_mul hq).mp hqm with hqd | hqp
        · exact hqd
        · rcases (Nat.dvd_prime hp).mp hqp with hq1 | hqp
          · exact (hq.ne_one hq1).elim
          · rwa [hqp]
      · have hdecomp : m / p * p = m := Nat.div_mul_cancel hpm
        rw [← hdecomp]
        exact hExtend (m / p) p hdgt hp hpd hGood

end OMA.R_oeis_a247225_R2_H1_R1
