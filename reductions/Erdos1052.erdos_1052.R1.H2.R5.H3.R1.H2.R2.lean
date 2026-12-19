import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R5.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R5.H3.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R2

/-- Two elementary congruence tests for prime-power suppliers. -/
def H1 : Prop :=
  (∀ q e : ℕ, 3 ∣ 1 + q ^ e → q % 3 = 2 ∧ Odd e) ∧
  (∀ a : ℕ, Odd a → 3 ∣ 1 + 2 ^ a)

/-- At the bottom prime three both incoming terms have odd exponents. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n q r : ℕ, Erdos1052.IsUnitaryPerfect n →
    q ∈ n.primeFactors → r ∈ n.primeFactors → r ≠ q →
    q % 3 = 2 → Odd (n.factorization q) →
    r % 3 = 2 → Odd (n.factorization r) → n.primeFactors.card ≤ K

/-- With a larger bottom prime the exponent of two must be even. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n p q r : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even (n.factorization 2) → p ∈ n.primeFactors → 3 < p →
    (∀ s ∈ n.primeFactors, s ≠ 2 → p ≤ s) →
    q ∈ n.primeFactors → r ∈ n.primeFactors → r ≠ q →
    p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1.H2 := by
  rintro ⟨hmod, htwo⟩ ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n p q r hn hp hp2 hmin hq hr hne hdq hdr
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨hqmod, hqo⟩ := hmod _ _ hdq
    obtain ⟨hrmod, hro⟩ := hmod _ _ hdr
    exact (hA n q r hn hq hr hne hqmod hqo hrmod hro).trans (le_max_left _ _)
  · have hple := (Nat.prime_of_mem_primeFactors hp).two_le
    have hbig : 3 < p := by omega
    apply (le_max_right A B).trans'
    apply hB n p q r hn _ hp hbig hmin hq hr hne hdq hdr
    by_contra he
    have ho := Nat.not_even_iff_odd.mp he
    have hm : 2 ∈ n.primeFactors := by
      by_contra hm
      have hz : n.factorization 2 = 0 := by
        by_contra h
        apply hm
        simpa using (Finsupp.mem_support_iff.mpr h : 2 ∈ n.factorization.support)
      rw [hz] at he
      exact he (by decide)
    have hd := Finset.dvd_prod_of_mem (fun s : ℕ => 1 + s ^ n.factorization s) hm
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
    have hdn := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp ((htwo _ ho).trans hd)
    have h3n : 3 ∣ n := hdn.resolve_left (by decide)
    have hle := hmin 3 (Nat.mem_primeFactors.mpr ⟨by decide, h3n, hn.2.ne'⟩) (by decide)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H2_R2
