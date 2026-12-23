import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3

/-! Reduce the uniform binary-exponent bound to the dyadic levels that survive twenty obstructions. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4
-- Credit: @tharunekam

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3

/-- Twenty obstructions for the exponent of 53, independent of the exponent of 2. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    ∀ k ∈ ([12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
      n.factorization 53 % (2 * 2^k) ≠ 2^k

/-- The remaining bound on the exponent of 2, at level 18 or at the surviving
levels from 24 upwards. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    (n.factorization 53 % 524288 = 262144 ∨
      (16777216 ∣ n.factorization 53 ∧
        ∀ k ∈ ([29, 32, 34, 36, 38, 40, 43, 45, 49] : List ℕ),
          n.factorization 53 % (2 * 2^k) ≠ 2^k)) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3.H4 := by
  intro obstructions remainder
  obtain ⟨A, bound⟩ := remainder
  refine ⟨A, ?_⟩
  intro n hn unique multiple a20 a28 a4
  refine bound n hn unique ?_ a20 a28 a4
  have noneAt := obstructions n hn unique
  by_cases early : n.factorization 53 % 524288 = 262144
  · exact Or.inl early
  right
  constructor
  ·
    have h12 : n.factorization 53 % 8192 ≠ 4096 := noneAt 12 (by decide)
    have d13 : 8192 ∣ n.factorization 53 := by
      clear * - multiple h12
      omega
    have h13 : n.factorization 53 % 16384 ≠ 8192 := noneAt 13 (by decide)
    have d14 : 16384 ∣ n.factorization 53 := by
      clear * - d13 h13
      omega
    have h14 : n.factorization 53 % 32768 ≠ 16384 := noneAt 14 (by decide)
    have d15 : 32768 ∣ n.factorization 53 := by
      clear * - d14 h14
      omega
    have h15 : n.factorization 53 % 65536 ≠ 32768 := noneAt 15 (by decide)
    have d16 : 65536 ∣ n.factorization 53 := by
      clear * - d15 h15
      omega
    have h16 : n.factorization 53 % 131072 ≠ 65536 := noneAt 16 (by decide)
    have d17 : 131072 ∣ n.factorization 53 := by
      clear * - d16 h16
      omega
    have h17 : n.factorization 53 % 262144 ≠ 131072 := noneAt 17 (by decide)
    have d18 : 262144 ∣ n.factorization 53 := by
      clear * - d17 h17
      omega
    have d19 : 524288 ∣ n.factorization 53 := by
      clear * - d18 early
      omega
    have h19 : n.factorization 53 % 1048576 ≠ 524288 := noneAt 19 (by decide)
    have d20 : 1048576 ∣ n.factorization 53 := by
      clear * - d19 h19
      omega
    have h20 : n.factorization 53 % 2097152 ≠ 1048576 := noneAt 20 (by decide)
    have d21 : 2097152 ∣ n.factorization 53 := by
      clear * - d20 h20
      omega
    have h21 : n.factorization 53 % 4194304 ≠ 2097152 := noneAt 21 (by decide)
    have d22 : 4194304 ∣ n.factorization 53 := by
      clear * - d21 h21
      omega
    have h22 : n.factorization 53 % 8388608 ≠ 4194304 := noneAt 22 (by decide)
    have d23 : 8388608 ∣ n.factorization 53 := by
      clear * - d22 h22
      omega
    have h23 : n.factorization 53 % 16777216 ≠ 8388608 := noneAt 23 (by decide)
    have d24 : 16777216 ∣ n.factorization 53 := by
      clear * - d23 h23
      omega
    exact d24
  · intro k hk
    apply noneAt k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    tauto

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R3
