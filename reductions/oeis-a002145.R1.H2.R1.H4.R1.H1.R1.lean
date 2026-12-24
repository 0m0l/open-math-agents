import OMAReductions.R_oeis_a002145_R1_H2_R1_H4_R1

namespace OMA.R_oeis_a002145_R1_H2_R1_H4_R1_H1_R1

/-- Residue class `n % 3 = 0` of `oeis-a002145.R1.H2.R1.H4.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 99999990 < n → n ≤ 1000000000000 → n % 24 = 18 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 1 ∧ r % 4 = 1 ∧ n = q + r

/-- Residue class `n % 3 = 1` of `oeis-a002145.R1.H2.R1.H4.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 99999990 < n → n ≤ 1000000000000 → n % 24 = 18 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 1 ∧ r % 4 = 1 ∧ n = q + r

/-- Residue class `n % 3 = 2` of `oeis-a002145.R1.H2.R1.H4.R1.H1`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 99999990 < n → n ≤ 1000000000000 → n % 24 = 18 →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q % 4 = 1 ∧ r % 4 = 1 ∧ n = q + r

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002145_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_oeis_a002145_R1_H2_R1_H4_R1_H1_R1
