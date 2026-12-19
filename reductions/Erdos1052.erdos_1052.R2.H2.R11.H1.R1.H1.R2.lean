import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R11.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R11.H1.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2

open scoped Classical

-- Every residual prime descends from a seed divisor along shifted-prime factors.
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 14 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) →
    (2 ^ a + 1) * 2 ^ 15 * (∏ p ∈ P, (p + 1)) = 2 ^ (a + 1) * 19683 * (∏ p ∈ P, p) →
    let reach := fun p : ℕ => ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1) t p
    let C := (Finset.Icc 5 (2 ^ a + 1)).filter reach
    P = C

-- Test the product equation on the canonical support for each exponent.
def H2 : Prop :=
  {a : ℕ |
    let reach := fun p : ℕ => ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
      Relation.ReflTransGen (fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1) t p
    let C := (Finset.Icc 5 (2 ^ a + 1)).filter reach
    ((a.Prime ∧ 269 ≤ a ∧ a ∉ ({271, 283, 293, 311, 331, 337, 367, 373, 397, 419, 421, 433, 439, 449, 461, 479, 499, 509, 541, 557, 569, 577, 587} : Finset ℕ)) ∨
     (a % 16 = 8 ∧ ((a / 8).Prime ∨ ∃ r : ℕ, r.Prime ∧ a / 8 = r ^ 2) ∧
      ∀ r ∈ ({3, 5, 7, 11, 17, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131} : Finset ℕ), ¬ r ∣ a / 8)) ∧
    14 ≤ a ∧ (∀ p ∈ C, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3, 5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ)) ∧
    (2 ^ a + 1) * 2 ^ 15 * (∏ p ∈ C, (p + 1)) = 2 ^ (a + 1) * 19683 * (∏ p ∈ C, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1.H1 := by
  intro hsupport hfinite
  apply hfinite.subset
  rintro a ⟨hshape, ha, S, _, _, hpr, he⟩
  obtain ⟨P, ha14, hgood, hprod, _, _⟩ :=
    Core1594323Seed.of_test (by omega : 0 < a) hpr he
  have hP := hsupport a P ha14 hgood hprod
  exact ⟨hshape, ha14, hP ▸ hgood, hP ▸ hprod⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2
