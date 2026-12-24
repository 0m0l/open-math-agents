import OMAReductions.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 18000000000 < p → p ≤ 22000000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H2 : Prop :=
  ∀ p : ℕ, 22000000000 < p → p ≤ 26000000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H3 : Prop :=
  ∀ p : ℕ, 26000000000 < p → p ≤ 30000000000 → p.Prime →
    ∃ r : ℕ, r.Prime ∧ p < r ∧ (r - p - 1) ^ 2 ≤ p

def H4 : Prop :=
  ∀ p q : ℕ, 30000000000 < p → p.Prime → q.Prime → q < 2 * p →
    Nat.Coprime p 223092870 → Nat.Coprime q 223092870 →
    2 ∣ q - p → 173208 ≤ q - p →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p q hp18 hp hq hq2 hcp hcq heven _ hbetween hmin hrec
  by_cases hpFirst : p ≤ 22000000000
  · exact bound_of_short_successor hbetween (h1 p hp18 hpFirst hp)
  by_cases hpSecond : p ≤ 26000000000
  · exact bound_of_short_successor hbetween (h2 p (by omega) hpSecond hp)
  by_cases hpThird : p ≤ 30000000000
  · exact bound_of_short_successor hbetween (h3 p (by omega) hpThird hp)
  by_cases hshort : q - p ≤ 173206
  · have hsub : q - p - 1 ≤ 173205 := by omega
    calc
      (q - p - 1) ^ 2 ≤ 173205 ^ 2 := Nat.pow_le_pow_left hsub 2
      _ ≤ p := by omega
  · have hgap : 173208 ≤ q - p := by
      obtain ⟨m, hm⟩ := heven
      omega
    exact h4 p q (by omega) hp hq hq2 hcp hcq heven hgap hbetween hmin hrec

end OMA.R_mse_3683851_R1_H1_R1_H2_R2_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
