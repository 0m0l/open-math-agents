import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R2.H1.R1.H2.R1.H2.R1.H2
-- Credit: @JinhyeokYun
/-!
# Prime factors forced by the 67-present frontier

This refines @ChristFollower873461's #83028. For binary exponent at least 64,
the finite H1 consists of three prime-frontier searches which test that both 103 and 127 divide the
number and that at least one of 271 and 487 divides it. The searches start
from the eight prescribed simple primes. The closed-5 condition follows
from successor closure and the hypothesis that 5 does not divide the number.
The search in the finite H1 uses the published checker by
@aroth01 and @cristian-frunze as used in the merged z = 19 proof ending in
H4.R1.H4.R1.H2.R1.H1.R2.H3.R5.H2.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-- The finite frontier outside the two cores. -/
def H1 : Prop := ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 →
    padicValNat 2 n % 8 = 4 →
    20 ≤ padicValNat 2 n →
    ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61} : Finset ℕ) → p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 11 ≠ 10 ∧ p % 31 ≠ 30) →
    (∀ q ∈ ({13, 43, 61} : Finset ℕ), ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ q ∣ p + 1) →
    ¬ 17 ∣ padicValNat 2 n →
    (∃ C ∈ ([{67}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (¬ 103 ∣ n ∨ ¬ 127 ∣ n ∨ (¬ 271 ∣ n ∧ ¬ 487 ∣ n)) → padicValNat 2 n ≤ 63

/-- The core containing 103, 127 and 271. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 →
    padicValNat 2 n % 8 = 4 →
    20 ≤ padicValNat 2 n →
    ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61} : Finset ℕ) → p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 11 ≠ 10 ∧ p % 31 ≠ 30) →
    (∀ q ∈ ({13, 43, 61} : Finset ℕ), ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ q ∣ p + 1) →
    ¬ 17 ∣ padicValNat 2 n →
    (∃ C ∈ ([{67}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (∀ p ∈ ({103, 127, 271} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

/-- The core containing 103, 127 and 487. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 →
    padicValNat 2 n % 8 = 4 →
    20 ≤ padicValNat 2 n →
    ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 7, 11, 13, 17, 31, 43, 61} : Finset ℕ) → p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 11 ≠ 10 ∧ p % 31 ≠ 30) →
    (∀ q ∈ ({13, 43, 61} : Finset ℕ), ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ q ∣ p + 1) →
    ¬ 17 ∣ padicValNat 2 n →
    (∃ C ∈ ([{67}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) →
    (∀ p ∈ ({103, 127, 487} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rintro hF ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max 63 (max A B), fun n h hS he4 ha h20 h5 hXin he hRes17 hRes hSup h17 hcore => ?_⟩
  have hf := hF n h hS he4 ha h20 h5 hXin he hRes17 hRes hSup h17 hcore
  by_cases h103 : 103 ∣ n
  · by_cases h127 : 127 ∣ n
    · by_cases h271 : 271 ∣ n
      · apply (le_trans · (le_trans (le_max_left A B) (le_max_right 63 _)))
        apply hA n h hS he4 ha h20 h5 hXin he hRes17 hRes hSup h17 hcore
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · by_cases h487 : 487 ∣ n
        · apply (le_trans · (le_trans (le_max_right A B) (le_max_right 63 _)))
          apply hB n h hS he4 ha h20 h5 hXin he hRes17 hRes hSup h17 hcore
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> assumption
        · exact (hf (Or.inr (Or.inr ⟨h271, h487⟩))).trans (le_max_left _ _)
    · exact (hf (Or.inr (Or.inl h127))).trans (le_max_left _ _)
  · exact (hf (Or.inl h103)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1_H2_R1_H2_R1_H2_R1
