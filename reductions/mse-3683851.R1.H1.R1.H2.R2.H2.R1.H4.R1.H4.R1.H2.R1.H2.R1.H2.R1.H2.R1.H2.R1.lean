import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- H1: every prime p with 16000000000 < p at most 18000000000 has a later prime r with
-- (r - p - 1) ^ 2 at most p (Pocklington chain certificate).
-- H2: the open tail: record gaps above 18000000000 of length at least 134166.

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 16000000000 < p → p ≤ 18000000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H2 : Prop :=
  ∀ p q : ℕ, 18000000000 < p → p.Prime → q.Prime → q < 2 * p →
    Nat.Coprime p 223092870 → Nat.Coprime q 223092870 →
    2 ∣ q - p → 134166 ≤ q - p →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    (∀ r : ℕ, p < r → r < q → r.minFac.Prime ∧ r.minFac ∣ r ∧ r.minFac ^ 2 ≤ r) →
    (∀ a b : ℕ, 127 ≤ a → a < p → a.Prime → b.Prime → a < b →
      (∀ r : ℕ, a < r → r < b → ¬ r.Prime) → b - a < q - p) →
    (q - p - 1) ^ 2 ≤ p

private lemma bound_of_short_successor {p q : ℕ}
    (hbetween : ∀ r : ℕ, p < r → r < q → ¬ r.Prime)
    (hex : ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p) :
    (q - p - 1) ^ 2 ≤ p := by
  obtain ⟨r, hrPrime, hpr, hrbound⟩ := hex
  have hqr : q ≤ r := by
    by_contra! hrq
    exact hbetween r hpr hrq hrPrime
  exact (Nat.pow_le_pow_left (by omega : q - p - 1 ≤ r - p - 1) 2).trans hrbound

theorem main : H1 → H2 → OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p q hp160 hpPrime hqPrime hq2 hcp hcq heven hge hbetween hmin hrec
  by_cases hp180 : p ≤ 18000000000
  · exact bound_of_short_successor hbetween (h1 p hp160 hp180 hpPrime)
  · by_cases hsmall : q - p ≤ 134165
    · have hsub : q - p - 1 ≤ 134164 := by omega
      calc
        (q - p - 1) ^ 2 ≤ 134164 ^ 2 := Nat.pow_le_pow_left hsub 2
        _ ≤ p := by omega
    · have hge134166 : 134166 ≤ q - p := by
        obtain ⟨m, hm⟩ := heven
        omega
      exact h2 p q (by omega) hpPrime hqPrime hq2 hcp hcq heven hge134166 hbetween hmin hrec

end OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
