import OMAReductions.R_oeis_a005115_R1_H1_R1

namespace OMA.R_oeis_a005115_R1_H1_R1_H1_R1

/-- Residue class `n % 3 = 0` of `oeis-a005115.R1.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 28 ≤ n → Even n → (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

/-- Residue class `n % 3 = 1` of `oeis-a005115.R1.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 28 ≤ n → Even n → (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

/-- Residue class `n % 3 = 2` of `oeis-a005115.R1.H1.R1.H1`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 28 ≤ n → Even n → (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005115_R1_H1_R1.H1 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_oeis_a005115_R1_H1_R1_H1_R1
